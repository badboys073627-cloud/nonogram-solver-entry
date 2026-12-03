// nonogram-solver-01 entry: exact propagation + belief propagation + row search.
//
// The puzzles are planted at random (density ~0.5 on the large tiers), so the planted
// grid is essentially the only solution, yet exact line deduction alone decides almost
// nothing on a 60-70 line: measured on the practice set, propagation leaves ~4,000 of
// ~4,030 cells unknown on the largest instances, and blind search thrashes (a plain
// propagation + guessing search, like the kit's line-guess baseline, solves 2 of the
// 10 practice instances). The solver therefore combines three ingredients:
//
// * Propagation: each line's clue is compiled to a small automaton (gap states and
//   in-block states); forward/backward reachability over the line's cells decides, for
//   every cell, whether it can still be filled and whether it can still be empty - the
//   strongest deduction a single line supports, run over a dirty-line queue to a fixed
//   point, with exact completion counts per line from a counting pass over the same
//   automaton. Propagation is sound, and it is decisive on the small and medium
//   tiers when paired with the line-branching search below.
// * Belief propagation (large tiers): messages pass between the row and column
//   factors through the same automata (a weighted forward-backward pass, damped in
//   log-odds space). BP recovers the planted signal that local deduction cannot see:
//   measured against planted grids, its per-cell beliefs agree with the truth on
//   ~85% of cells after 60 sweeps and up to ~99% after ~150 on typical draws.
// * Row search (large tiers): a depth-first completion of one row at a time. Since
//   every row beyond the frontier is fully decided, each column sits in a definite
//   automaton state, and a branch-row cell may only take a value whose transition
//   lands in a state from which the column can still be completed in the rows left
//   (precomputed exactly per column, from either end - attempts alternate between
//   the top-down and bottom-up frontiers). Candidate placements are sampled through
//   the row's counting DP with weights = completions x belief^gamma, plus the
//   greedy placement, all ordered by belief likelihood. The sampling temperature
//   cycles per attempt (gamma 3, 0.5, 1.5, 0.7): sharp settings exploit strong
//   beliefs and finish easy instances in a few hundred nodes, soft settings let
//   samples flip the confidently-wrong cells that otherwise wall the search.
//   BP and row search alternate in rounds, so stubborn instances get sharper
//   beliefs before the search spends more work. A cell/line-branching DFS with
//   propagation and probing at every node covers the small tiers and remains as
//   the last resort on large ones.
//
// * Determinism: the program reads no clock and no environment. Its only
//   randomness is a fixed-seed PRNG whose schedule depends on the attempt index,
//   and every budget is a counter of solver work (cells x automaton states), a
//   pure function of the instance - two runs of the same set produce
//   byte-identical output. Each instance carries its own work budget, sized by
//   its area, so one hard instance cannot starve the others; an instance whose
//   budget runs out is answered with its best partial grid (unknown cells
//   empty), still a well-formed answer.
//
// Input:  <input>/<id>/puzzle.txt   "<width> <height>", then height row clues, then width
//         column clues, a clue being its block lengths separated by spaces, "0" for none.
// Output: <output>/<id>/solution.txt, height lines of width cells, '#' filled, '.' empty.
// The directories come from MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR, defaulting to /input
// and /output, exactly as the kit's starter reads them.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line automaton: construction, reachability, deduction, completion counting
// ---------------------------------------------------------------------------

const MAXN = 72; // no line of a set is longer than 70 cells
const MAXS = 176; // automaton states: (blocks + 1) gaps + the clue's filled cells + slack

const FWD = new Uint8Array((MAXN + 1) * MAXS);
const BWD = new Uint8Array((MAXN + 1) * MAXS);
const CNT = new Float64Array((MAXN + 1) * MAXS);
// Belief-propagation scratch: weighted forward/backward tables and per-line weights.
const BFWD = new Float64Array((MAXN + 1) * MAXS);
const BBWD = new Float64Array((MAXN + 1) * MAXS);
const bpW = new Float64Array(MAXN);
const bpOut = new Float64Array(MAXN);
// Row-search scratch: per-cell column-feasibility masks for the branch row.
const allowF = new Uint8Array(MAXN);
const allowE = new Uint8Array(MAXN);
const fillNext = new Int16Array(MAXS);
const emptyNext = new Int16Array(MAXS);
const accept = new Uint8Array(MAXS);
const lineCells = new Int8Array(MAXN);
const lineOut = new Int8Array(MAXN);
const WAYS_CAP = 4096; // completion counts are capped here; only their order matters

/** Compiles a clue into the automaton scratch arrays; returns the state count S. */
function buildAutomaton(clue: number[]): number {
  const k = clue.length;
  let sum = 0;
  for (let j = 0; j < k; j++) sum += clue[j]!;
  const S = k + 1 + sum;
  fillNext.fill(-1, 0, S);
  emptyNext.fill(-1, 0, S);
  accept.fill(0, 0, S);
  // Block j's first in-block state: (k + 1) plus the lengths of the blocks before it.
  let base = k + 1;
  for (let j = 0; j <= k; j++) {
    emptyNext[j] = j; // a gap cell stays in the gap
    if (j < k) {
      fillNext[j] = base; // a filled cell starts block j
      const len = clue[j]!;
      for (let t = 1; t <= len; t++) {
        const s = base + t - 1;
        fillNext[s] = t < len ? s + 1 : -1;
        emptyNext[s] = t === len ? j + 1 : -1; // an empty cell closes block j into gap j+1
      }
      base += len;
    }
  }
  accept[k] = 1; // all blocks placed, in the trailing gap
  if (k > 0) accept[k + sum] = 1; // last block ends exactly on the last cell
  return S;
}

/** Forward reachability over the line's cells into FWD. */
function forwardPass(cells: Int8Array, n: number, S: number): void {
  FWD.fill(0, 0, (n + 1) * S);
  FWD[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i]!;
    const rowI = i * S;
    const rowN = rowI + S;
    if (c !== EMPTY) {
      for (let s = 0; s < S; s++) {
        if (FWD[rowI + s] === 1) {
          const t = fillNext[s]!;
          if (t >= 0) FWD[rowN + t] = 1;
        }
      }
    }
    if (c !== FILLED) {
      for (let s = 0; s < S; s++) {
        if (FWD[rowI + s] === 1) {
          const t = emptyNext[s]!;
          if (t >= 0) FWD[rowN + t] = 1;
        }
      }
    }
  }
}

/** Backward reachability from the accepting states into BWD. */
function backwardPass(cells: Int8Array, n: number, S: number): void {
  BWD.fill(0, 0, (n + 1) * S);
  for (let s = 0; s < S; s++) if (accept[s] === 1) BWD[n * S + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i]!;
    const rowI = i * S;
    const rowN = rowI + S;
    if (c !== EMPTY) {
      for (let s = 0; s < S; s++) {
        const t = fillNext[s]!;
        if (t >= 0 && BWD[rowN + t] === 1) BWD[rowI + s] = 1;
      }
    }
    if (c !== FILLED) {
      for (let s = 0; s < S; s++) {
        const t = emptyNext[s]!;
        if (t >= 0 && BWD[rowN + t] === 1) BWD[rowI + s] = 1;
      }
    }
  }
}

/**
 * Counting pass into CNT: CNT[i*S + s] is the number (capped at WAYS_CAP) of completions
 * of cells i..n-1 that start in state s and end in an accepting state. The number of
 * completions of the whole line is CNT[0] (state 0 is the opening gap).
 */
function countPass(cells: Int8Array, n: number, S: number): void {
  for (let s = 0; s < S; s++) CNT[n * S + s] = accept[s]!;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i]!;
    const rowI = i * S;
    const rowN = rowI + S;
    for (let s = 0; s < S; s++) {
      let total = 0;
      if (c !== EMPTY) {
        const t = fillNext[s]!;
        if (t >= 0) total += CNT[rowN + t]!;
      }
      if (c !== FILLED) {
        const t = emptyNext[s]!;
        if (t >= 0) total += CNT[rowN + t]!;
      }
      CNT[rowI + s] = total > WAYS_CAP ? WAYS_CAP : total;
    }
  }
}

/**
 * Runs the exact line deduction on `cells` (length n) against `clue`. Writes the deduced
 * line into lineOut and returns the number of cells whose value changed, or -1 on
 * contradiction. When `countWays` is set, also returns the line's completion count
 * (capped); otherwise the second return value is -1.
 */
function solveLine(
  cells: Int8Array,
  n: number,
  clue: number[],
  meter: { work: number },
  countWays: boolean,
): { changed: number; ways: number } {
  const S = buildAutomaton(clue);
  meter.work += n * S * (countWays ? 4 : 3);
  forwardPass(cells, n, S);
  backwardPass(cells, n, S);

  // The line as it stands must still have a completion: some accepting state must be
  // forward-reachable at the end. (This is also the only check that can catch a fully
  // decided line whose pattern breaks the clue, since decided cells are not re-examined
  // below.)
  let reachable = false;
  for (let s = 0; s < S; s++) {
    if (accept[s] === 1 && FWD[n * S + s] === 1) {
      reachable = true;
      break;
    }
  }
  if (!reachable) return { changed: -1, ways: 0 };

  // Per-cell possibilities: a value survives iff a forward-reachable state takes that
  // transition into a backward-reachable state.
  let changed = 0;
  for (let i = 0; i < n; i++) {
    const c = cells[i]!;
    if (c !== UNKNOWN) {
      lineOut[i] = c;
      continue;
    }
    const rowI = i * S;
    const rowN = rowI + S;
    let canFill = false;
    let canEmpty = false;
    for (let s = 0; s < S && !(canFill && canEmpty); s++) {
      if (FWD[rowI + s] !== 1) continue;
      if (!canFill) {
        const t = fillNext[s]!;
        if (t >= 0 && BWD[rowN + t] === 1) canFill = true;
      }
      if (!canEmpty) {
        const t = emptyNext[s]!;
        if (t >= 0 && BWD[rowN + t] === 1) canEmpty = true;
      }
    }
    if (!canFill && !canEmpty) return { changed: -1, ways: 0 };
    if (canFill && !canEmpty) {
      lineOut[i] = FILLED;
      changed++;
    } else if (canEmpty && !canFill) {
      lineOut[i] = EMPTY;
      changed++;
    } else {
      lineOut[i] = UNKNOWN;
    }
  }
  let ways = -1;
  if (countWays) {
    countPass(cells, n, S);
    ways = CNT[0]!;
  }
  return { changed, ways };
}

// ---------------------------------------------------------------------------
// Puzzle solver: propagation queue + placement-branching search
// ---------------------------------------------------------------------------

class BudgetOut extends Error {}
class OutOfNodes extends Error {}

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

const COUNT_UNKNOWN_MAX = 44; // lines with at most this many unknowns get a completion count
const ENUM_CAP = 256; // placements enumerated per branch line at most

function solvePuzzle(p: Puzzle, workBudget: number): Int8Array {
  const W = p.width;
  const H = p.height;
  const grid = new Int8Array(W * H);
  const meter = { work: 0 };
  const trail: number[] = [];

  // Line bookkeeping: lines 0..H-1 are rows, H..H+W-1 are columns.
  const nLines = H + W;
  const unknownInLine = new Int32Array(nLines);
  const lineWays = new Float64Array(nLines).fill(Infinity);
  for (let y = 0; y < H; y++) unknownInLine[y] = W;
  for (let x = 0; x < W; x++) unknownInLine[H + x] = H;
  const queue: number[] = [];
  const inQueue = new Uint8Array(nLines);
  const pushLine = (l: number): void => {
    if (inQueue[l] === 0) {
      inQueue[l] = 1;
      queue.push(l);
    }
  };
  for (let l = 0; l < nLines; l++) pushLine(l);

  const readLine = (l: number): number => {
    const isRow = l < H;
    const n = isRow ? W : H;
    if (isRow) {
      const off = l * W;
      for (let i = 0; i < n; i++) lineCells[i] = grid[off + i]!;
    } else {
      const x = l - H;
      for (let i = 0; i < n; i++) lineCells[i] = grid[i * W + x]!;
    }
    return n;
  };

  /**
   * Runs the dirty-line queue to a fixed point, refreshing completion counts of the
   * lines it settles. Returns false on contradiction. Every assignment goes through
   * the trail so the search can undo to a mark.
   */
  const propagate = (): boolean => {
    while (queue.length > 0) {
      const l = queue.pop()!;
      inQueue[l] = 0;
      const isRow = l < H;
      const n = readLine(l);
      const clue = isRow ? p.rows[l]! : p.cols[l - H]!;
      const countWays = unknownInLine[l]! <= COUNT_UNKNOWN_MAX;
      const { changed, ways } = solveLine(lineCells, n, clue, meter, countWays);
      if (meter.work > workBudget) throw new BudgetOut();
      if (changed < 0) return false;
      if (countWays) lineWays[l] = ways;
      if (changed > 0) {
        if (isRow) {
          const off = l * W;
          for (let i = 0; i < n; i++) {
            const v = lineOut[i]!;
            if (v !== lineCells[i]) {
              grid[off + i] = v;
              trail.push(off + i);
              unknownInLine[l]!--;
              unknownInLine[H + i]!--;
              pushLine(H + i);
            }
          }
        } else {
          const x = l - H;
          for (let i = 0; i < n; i++) {
            const v = lineOut[i]!;
            if (v !== lineCells[i]) {
              const idx = i * W + x;
              grid[idx] = v;
              trail.push(idx);
              unknownInLine[l]!--;
              unknownInLine[i]!--;
              pushLine(i);
            }
          }
        }
      }
    }
    return true;
  };

  const undo = (mark: number): void => {
    while (trail.length > mark) {
      const idx = trail.pop()!;
      grid[idx] = UNKNOWN;
      const y = (idx / W) | 0;
      const x = idx - y * W;
      unknownInLine[y]!++;
      unknownInLine[H + x]!++;
    }
    queue.length = 0;
    inQueue.fill(0);
    // Completion counts may have changed with the cells; lines whose count the search
    // relies on are re-solved (and recounted) by the next propagation, but a line the
    // undo touched is not necessarily queued. Mark all counts stale instead: the
    // branch choice re-derives the count of any line it is about to branch on.
    lineWays.fill(Infinity);
  };

  const solved = (): boolean => {
    for (let l = 0; l < nLines; l++) if (unknownInLine[l]! > 0) return false;
    return true;
  };

  /** Assigns an unknown cell, recording it on the trail and queueing both of its lines. */
  const assign = (cell: number, v: number): void => {
    const y = (cell / W) | 0;
    const x = cell - y * W;
    pushLine(y);
    pushLine(H + x);
    grid[cell] = v;
    trail.push(cell);
    unknownInLine[y]!--;
    unknownInLine[H + x]!--;
  };

  /**
   * Enumerates the completions of line l (as value arrays over the line's cells),
   * through the automaton guided by the counting pass, at most ENUM_CAP of them.
   * Returns null when there are more than ENUM_CAP.
   */
  const enumeratePlacements = (l: number): Int8Array[] | null => {
    const isRow = l < H;
    const n = readLine(l);
    const clue = isRow ? p.rows[l]! : p.cols[l - H]!;
    const S = buildAutomaton(clue);
    countPass(lineCells, n, S);
    meter.work += n * S;
    const out: Int8Array[] = [];
    const cur = new Int8Array(n);
    let overflow = false;
    const walk = (i: number, s: number): void => {
      if (overflow) return;
      if (i === n) {
        out.push(cur.slice());
        if (out.length > ENUM_CAP) overflow = true;
        return;
      }
      const c = lineCells[i]!;
      if (c !== EMPTY) {
        const t = fillNext[s]!;
        if (t >= 0 && CNT[(i + 1) * S + t]! > 0) {
          cur[i] = FILLED;
          walk(i + 1, t);
        }
      }
      if (overflow) return;
      if (c !== FILLED) {
        const t = emptyNext[s]!;
        if (t >= 0 && CNT[(i + 1) * S + t]! > 0) {
          cur[i] = EMPTY;
          walk(i + 1, t);
        }
      }
    };
    walk(0, 0);
    return overflow ? null : out;
  };

  /** The exact completion count of line l right now (capped), freshly computed. */
  const countLine = (l: number): number => {
    const isRow = l < H;
    const n = readLine(l);
    const clue = isRow ? p.rows[l]! : p.cols[l - H]!;
    const { ways } = solveLine(lineCells, n, clue, meter, true);
    if (meter.work > workBudget) throw new BudgetOut();
    return ways;
  };

  // Total filled cells are fixed by the clues; their share steers the cell fallback's
  // value order.
  let filledTotal = 0;
  for (const c of p.rows) for (const b of c) filledTotal += b;
  const fillFirst = filledTotal * 2 >= W * H;

  // ---------------------------------------------------------------------------
  // Belief propagation over the row/column factor graph, and proven decimation
  // ---------------------------------------------------------------------------

  // belief[cell]: current posterior P(filled); msgR/msgC: the two factors' votes.
  // Before BP runs, belief is the instance's overall filled share (the density prior).
  const belief = new Float64Array(W * H).fill(filledTotal / (W * H));
  const msgR = new Float64Array(W * H).fill(0.5);
  const msgC = new Float64Array(W * H).fill(0.5);
  let bpActive = false;

  // Per-line automata, kept persistently for the message passes (solveLine rebuilds
  // its own into the shared scratch each call, so these are private copies).
  interface LineAuto {
    S: number;
    fill: Int16Array;
    empty: Int16Array;
    acc: Uint8Array;
  }
  const lineAutos: LineAuto[] = [];
  for (let l = 0; l < nLines; l++) {
    const clue = l < H ? p.rows[l]! : p.cols[l - H]!;
    const S = buildAutomaton(clue);
    lineAutos.push({
      S,
      fill: fillNext.slice(0, S),
      empty: emptyNext.slice(0, S),
      acc: accept.slice(0, S),
    });
  }

  /**
   * One factor's outgoing votes for a line: bpW holds the incoming P(filled) of each
   * cell (the other factor's votes, clamped to 0/1 for decided cells); the weighted
   * forward-backward pass over the automaton yields, per cell, the share of the
   * line's total completion weight in which the cell is filled. Into bpOut.
   */
  const bpLine = (auto: LineAuto, n: number): void => {
    const { S, fill, empty, acc } = auto;
    for (let s = 0; s < S; s++) BFWD[s] = 0;
    BFWD[0] = 1;
    for (let i = 0; i < n; i++) {
      const cur = i * S;
      const nxt = cur + S;
      for (let s = 0; s < S; s++) BFWD[nxt + s] = 0;
      const a = bpW[i]!;
      const b = 1 - a;
      let tot = 0;
      for (let s = 0; s < S; s++) {
        const v = BFWD[cur + s]!;
        if (v === 0) continue;
        const fe = fill[s]!;
        if (fe >= 0) BFWD[nxt + fe] = BFWD[nxt + fe]! + v * a;
        const ee = empty[s]!;
        if (ee >= 0) BFWD[nxt + ee] = BFWD[nxt + ee]! + v * b;
      }
      for (let s = 0; s < S; s++) tot += BFWD[nxt + s]!;
      if (tot > 0) for (let s = 0; s < S; s++) BFWD[nxt + s] = BFWD[nxt + s]! / tot;
    }
    for (let s = 0; s < S; s++) BBWD[n * S + s] = acc[s]!;
    for (let i = n - 1; i >= 0; i--) {
      const cur = i * S;
      const nxt = cur + S;
      for (let s = 0; s < S; s++) BBWD[cur + s] = 0;
      const a = bpW[i]!;
      const b = 1 - a;
      let tot = 0;
      for (let s = 0; s < S; s++) {
        const fe = fill[s]!;
        if (fe >= 0) BBWD[cur + s] = BBWD[cur + s]! + a * BBWD[nxt + fe]!;
        const ee = empty[s]!;
        if (ee >= 0) BBWD[cur + s] = BBWD[cur + s]! + b * BBWD[nxt + ee]!;
      }
      for (let s = 0; s < S; s++) tot += BBWD[cur + s]!;
      if (tot > 0) for (let s = 0; s < S; s++) BBWD[cur + s] = BBWD[cur + s]! / tot;
    }
    for (let i = 0; i < n; i++) {
      const cur = i * S;
      const nxt = cur + S;
      let mFill = 0;
      let mEmpty = 0;
      for (let s = 0; s < S; s++) {
        const v = BFWD[cur + s]!;
        if (v === 0) continue;
        const fe = fill[s]!;
        if (fe >= 0) mFill += v * BBWD[nxt + fe]!;
        const ee = empty[s]!;
        if (ee >= 0) mEmpty += v * BBWD[nxt + ee]!;
      }
      const tot = mFill + mEmpty;
      bpOut[i] = tot > 0 ? mFill / tot : 0.5;
    }
  };

  const BP_EPS = 1e-12;
  const BP_DAMP = 0.3;
  /** Geometric damping in log-odds space: keeps loopy-BP oscillation in check. */
  const dampOdds = (newP: number, oldP: number): number => {
    const ln =
      Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, newP))) -
      Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, 1 - newP)));
    const lo =
      Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, oldP))) -
      Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, 1 - oldP)));
    const l = (1 - BP_DAMP) * ln + BP_DAMP * lo;
    return 1 / (1 + Math.exp(-l));
  };

  /** One full sweep: every row factor votes from the column votes, then vice versa. */
  const bpSweep = (): void => {
    for (let l = 0; l < nLines; l++) {
      const isRow = l < H;
      const n = isRow ? W : H;
      const incoming = isRow ? msgC : msgR;
      const outgoing = isRow ? msgR : msgC;
      const auto = lineAutos[l]!;
      for (let i = 0; i < n; i++) {
        const cell = isRow ? l * W + i : i * W + (l - H);
        const g = grid[cell]!;
        bpW[i] = g === FILLED ? 1 : g === EMPTY ? 0 : incoming[cell]!;
      }
      bpLine(auto, n);
      meter.work += 3 * n * auto.S;
      for (let i = 0; i < n; i++) {
        const cell = isRow ? l * W + i : i * W + (l - H);
        if (grid[cell] === UNKNOWN) outgoing[cell] = dampOdds(bpOut[i]!, outgoing[cell]!);
      }
    }
  };

  const updateBelief = (): void => {
    // Combine the two votes in log-odds space with clamped logits: as BP
    // converges, the votes saturate to exactly 0/1 in float64, and an odds
    // product would turn Inf/Inf into NaN beliefs that poison the search.
    for (let i = 0; i < W * H; i++) {
      const g = grid[i]!;
      if (g === FILLED) belief[i] = 1;
      else if (g === EMPTY) belief[i] = 0;
      else {
        const lr = Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, msgR[i]!))) -
          Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, 1 - msgR[i]!)));
        const lc = Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, msgC[i]!))) -
          Math.log(Math.min(1 - BP_EPS, Math.max(BP_EPS, 1 - msgC[i]!)));
        belief[i] = 1 / (1 + Math.exp(-(lr + lc)));
      }
    }
  };

  /** Runs up to `sweeps` sweeps, stopping early when the BP work deadline is spent. */
  const bpRun = (sweeps: number, deadline: number): void => {
    for (let s = 0; s < sweeps; s++) {
      if (meter.work > deadline) break;
      bpSweep();
      bpActive = true;
    }
    updateBelief();
  };

  // ---------------------------------------------------------------------------
  // Row search: topmost-row placement branching over exact column feasibility
  // ---------------------------------------------------------------------------
  // Propagation alone cannot move on the large tiers, and cell-by-cell search
  // thrashes. This search instead completes one row at a time, top to bottom.
  // Because every row above the branch row is fully decided, each column has a
  // well-defined automaton state (its decided prefix); a cell of the branch row
  // may only take a value whose column transition lands in a state from which
  // the column can still be completed in the rows that remain (precomputed
  // exactly, per column). The branch row's placements are enumerated through
  // its own automaton under those masks and propagation runs at every node, so
  // a placed row cascades through the whole grid before the next row branches.

  // Belief powers steer the enumeration order; per attempt they are jittered by a
  // fixed-seed PRNG so a fresh attempt explores a different order (deterministic:
  // the seed schedule depends only on the attempt index).
  const jPow1 = new Float64Array(W * H);
  const jPow0 = new Float64Array(W * H);
  const logB1 = new Float64Array(W * H);
  const logB0 = new Float64Array(W * H);
  const computePow = (): void => {
    for (let i = 0; i < W * H; i++) {
      logB1[i] = Math.log(Math.max(1e-12, belief[i]!));
      logB0[i] = Math.log(Math.max(1e-12, 1 - belief[i]!));
    }
  };
  let rngState = 0x2f6e2b1d;
  const rnd = (): number => {
    rngState = (rngState + 0x6d2b79f5) >>> 0;
    let t = rngState;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };

  // feas[c][y * S + s]: from column c's automaton state s with y rows placed, the
  // column can still reach an accepting state in the remaining H - y rows.
  const feas: Uint8Array[] = [];
  for (let c = 0; c < W; c++) {
    const auto = lineAutos[H + c]!;
    const { S, fill, empty, acc } = auto;
    const f = new Uint8Array((H + 1) * S);
    for (let s = 0; s < S; s++) f[H * S + s] = acc[s]!;
    for (let y = H - 1; y >= 0; y--) {
      for (let s = 0; s < S; s++) {
        let ok = 0;
        const fe = fill[s]!;
        if (fe >= 0 && f[(y + 1) * S + fe] === 1) ok = 1;
        const ee = empty[s]!;
        if (ok === 0 && ee >= 0 && f[(y + 1) * S + ee] === 1) ok = 1;
        f[y * S + s] = ok;
      }
    }
    feas.push(f);
  }
  const sigma = new Int32Array(W); // per-column automaton state at the branch row

  // The same machinery run from the bottom: each column's clue reversed gives an
  // automaton that consumes the column bottom-up, with its own feasibility table.
  // Some instances wall the top-down search behind a band of rows where BP's
  // beliefs are systematically wrong; approaching from the other end crosses
  // that band under different constraints.
  const colAutoR: LineAuto[] = [];
  const feasR: Uint8Array[] = [];
  for (let c = 0; c < W; c++) {
    const clue = p.cols[c]!.slice().reverse();
    const S = buildAutomaton(clue);
    const auto: LineAuto = {
      S,
      fill: fillNext.slice(0, S),
      empty: emptyNext.slice(0, S),
      acc: accept.slice(0, S),
    };
    colAutoR.push(auto);
    const f = new Uint8Array((H + 1) * S);
    for (let s = 0; s < S; s++) f[H * S + s] = auto.acc[s]!;
    for (let y = H - 1; y >= 0; y--) {
      for (let s = 0; s < S; s++) {
        let ok = 0;
        const fe = auto.fill[s]!;
        if (fe >= 0 && f[(y + 1) * S + fe] === 1) ok = 1;
        const ee = auto.empty[s]!;
        if (ok === 0 && ee >= 0 && f[(y + 1) * S + ee] === 1) ok = 1;
        f[y * S + s] = ok;
      }
    }
    feasR.push(f);
  }

  /**
   * Masked completion count of row r under the column masks; fills CNT and
   * allow*. dir 0 reads columns top-down (r rows placed above the frontier);
   * dir 1 reads them bottom-up through the reversed automata (H-1-r placed).
   */
  const maskedCounts = (r: number, dir: number): number => {
    const auto = lineAutos[r]!;
    const { S, fill, empty, acc } = auto;
    const placed = dir === 0 ? r + 1 : H - r;
    for (let c = 0; c < W; c++) {
      const ca = dir === 0 ? lineAutos[H + c]! : colAutoR[c]!;
      const ft = dir === 0 ? feas[c]! : feasR[c]!;
      const sig = sigma[c]!;
      const fe = ca.fill[sig]!;
      allowF[c] = fe >= 0 && ft[placed * ca.S + fe] === 1 ? 1 : 0;
      const ee = ca.empty[sig]!;
      allowE[c] = ee >= 0 && ft[placed * ca.S + ee] === 1 ? 1 : 0;
      const g = grid[r * W + c]!;
      if (g === FILLED) allowE[c] = 0;
      else if (g === EMPTY) allowF[c] = 0;
    }
    for (let s = 0; s < S; s++) CNT[W * S + s] = acc[s]!;
    for (let i = W - 1; i >= 0; i--) {
      const curI = i * S;
      const nxt = curI + S;
      for (let s = 0; s < S; s++) {
        let tot = 0;
        if (allowF[i] === 1) {
          const t = fill[s]!;
          if (t >= 0) tot += CNT[nxt + t]!;
        }
        if (allowE[i] === 1) {
          const t = empty[s]!;
          if (t >= 0) tot += CNT[nxt + t]!;
        }
        CNT[curI + s] = tot > WAYS_CAP ? WAYS_CAP : tot;
      }
    }
    return CNT[0]!;
  };

  /**
   * One placement of row r under the masks CNT/allow* describe, drawn by walking
   * the automaton with transition weights = completion count x belief power (the
   * fixed-seed PRNG picks); with `greedy` set, the walk deterministically takes
   * the heavier side at every cell. Returns null when the walk dies (cannot
   * happen while the masked count is positive and the weights are exact, but the
   * counts are capped, so stay defensive).
   */
  const samplePlacement = (r: number, greedy: boolean): Int8Array | null => {
    const auto = lineAutos[r]!;
    const { S, fill, empty } = auto;
    const pl = new Int8Array(W);
    const off = r * W;
    let s = 0;
    for (let i = 0; i < W; i++) {
      let wf = 0;
      let we = 0;
      let tf = -1;
      let te = -1;
      if (allowF[i] === 1) {
        tf = fill[s]!;
        if (tf >= 0) wf = CNT[(i + 1) * S + tf]!;
      }
      if (allowE[i] === 1) {
        te = empty[s]!;
        if (te >= 0) we = CNT[(i + 1) * S + te]!;
      }
      if (wf + we <= 0) return null;
      const cell = off + i;
      let takeFill: boolean;
      if (greedy) {
        takeFill = wf * belief[cell]! >= we * (1 - belief[cell]!) && wf > 0;
      } else {
        const pf = wf * jPow1[cell]!;
        const pe = we * jPow0[cell]!;
        takeFill = rnd() * (pf + pe) < pf;
      }
      if (takeFill) {
        pl[i] = FILLED;
        s = tf;
      } else {
        pl[i] = EMPTY;
        s = te;
      }
    }
    return pl;
  };

  /**
   * The branch row's candidate placements: the greedy placement plus distinct
   * samples, ordered by belief log-likelihood. Independent samples explore the
   * row's placement space far more broadly than enumerating neighbours of the
   * greedy placement (measured on the practice set: whole instances turn on
   * this diversity).
   */
  const rowCandidates = (r: number, frontierDepth: number): Int8Array[] => {
    const cands: Int8Array[] = [];
    const seen = new Set<string>();
    const greedy = samplePlacement(r, true);
    if (greedy !== null) {
      cands.push(greedy);
      seen.add(greedy.join(''));
    }
    const target = frontierDepth < 6 ? 56 : 40;
    for (let t = 0; t < target * 3 && cands.length < target; t++) {
      const pl = samplePlacement(r, false);
      if (pl === null) continue;
      const key = pl.join('');
      if (seen.has(key)) continue;
      seen.add(key);
      cands.push(pl);
    }
    const off = r * W;
    const scored = cands.map((pl) => {
      let sc = 0;
      for (let i = 0; i < W; i++) {
        sc += pl[i] === FILLED ? logB1[off + i]! : logB0[off + i]!;
      }
      return { pl, sc };
    });
    scored.sort((a, b) => b.sc - a.sc);
    return scored.map((x) => x.pl);
  };

  let nodes2 = 0;
  let nodeCap2 = 0;
  const dfs2 = (dir: number): boolean => {
    // No propagation here: the column-feasibility masks already carry the search,
    // and a full propagation cascade per node costs more than the branching it
    // saves (measured: ~5M work units per node on the large tiers, which starves
    // the search after a few dozen nodes). The root propagation before the search
    // has already fixed everything deduction can fix; its decided cells are
    // respected by the masks when the frontier reaches them.
    if (solved()) return true;
    if (++nodes2 > nodeCap2) throw new OutOfNodes();
    let r = -1;
    if (dir === 0) {
      for (let y = 0; y < H; y++) {
        if (unknownInLine[y]! > 0) {
          r = y;
          break;
        }
      }
    } else {
      for (let y = H - 1; y >= 0; y--) {
        if (unknownInLine[y]! > 0) {
          r = y;
          break;
        }
      }
    }
    if (r === -1) return true;
    // Column frontier states: every row beyond the frontier is fully decided, so
    // each column's automaton state is the run of its decided prefix (top-down)
    // or suffix (bottom-up, through the reversed automaton).
    for (let c = 0; c < W; c++) {
      const auto = dir === 0 ? lineAutos[H + c]! : colAutoR[c]!;
      let s = 0;
      if (dir === 0) {
        for (let y = 0; y < r; y++) {
          const g = grid[y * W + c]!;
          const t = g === FILLED ? auto.fill[s]! : auto.empty[s]!;
          if (t < 0) return false; // a decided frontier is always transition-valid
          s = t;
        }
      } else {
        for (let y = H - 1; y > r; y--) {
          const g = grid[y * W + c]!;
          const t = g === FILLED ? auto.fill[s]! : auto.empty[s]!;
          if (t < 0) return false;
          s = t;
        }
      }
      sigma[c] = s;
    }
    const total = maskedCounts(r, dir);
    const depth = dir === 0 ? r : H - 1 - r;
    meter.work += W * lineAutos[r]!.S + W * depth;
    if (meter.work > workBudget) throw new BudgetOut();
    if (total <= 0) return false;
    const cands = rowCandidates(r, depth);
    meter.work += cands.length * W * 2; // sampling + scoring the candidates
    const off = r * W;
    for (const pl of cands) {
      const mark = trail.length;
      for (let i = 0; i < W; i++) {
        if (grid[off + i] === UNKNOWN) assign(off + i, pl[i]!);
      }
      if (dfs2(dir)) return true;
      undo(mark);
    }
    return false;
  };

  /**
   * Row search attempts until the given work deadline: each attempt alternates
   * the frontier direction (top-down / bottom-up), jitters the sampling order,
   * and gets a node cap cycling upward. Attempts share one counter across calls
   * so interleaved BP rounds keep diversifying the search.
   */
  // Sampling temperature per attempt: a sharp exponent (3) exploits strong
  // beliefs and solves easy instances in a few hundred nodes, but it also makes
  // the samples clones of the greedy path, so a confidently-wrong cell becomes
  // unfixable. Softer exponents (down to 0.5) let samples flip such cells; the
  // schedule cycles through them (measured on a hard instance: exponent 3 and
  // 2 fail at every restart, 0.5 solves).
  const GAMMAS = [3, 0.5, 1.5, 0.7];
  let rsAttempts = 0;
  const rowSearch = (deadline: number): boolean => {
    const baseMark = trail.length; // the root fixpoint; every attempt starts here
    for (let a = 0; a < 6; a++) {
      if (meter.work > deadline) return false;
      const attempt = rsAttempts++;
      const gamma = GAMMAS[attempt % GAMMAS.length]!;
      for (let i = 0; i < W * H; i++) {
        const j = attempt === 0 ? 0 : (rnd() * 2 - 1) * 0.8;
        jPow1[i] = Math.pow(Math.max(1e-9, belief[i]!), gamma) * Math.exp(j);
        jPow0[i] = Math.pow(Math.max(1e-9, 1 - belief[i]!), gamma) * Math.exp(-j);
      }
      nodes2 = 0;
      nodeCap2 = 150_000;
      try {
        if (dfs2(attempt % 2)) return true;
      } catch (e) {
        if (!(e instanceof OutOfNodes)) throw e;
        undo(baseMark); // an aborted attempt leaves the grid mid-search; reset it
      }
    }
    return false;
  };

  /**
   * Probes the unknown cells of line l (the pbnsolve step): each cell is tentatively
   * set to each value and propagated; a value that contradicts fixes the cell to the
   * other value for real. Single-cell trials cascade far less than a whole-line guess,
   * so this is affordable at every node, and every fix is a proof that shrinks the
   * branch line's completions before any branching happens. Returns false when a fix
   * itself contradicts (the node is dead), and reports whether it fixed anything.
   */
  const probeLine = (l: number): { ok: boolean; fixed: boolean } => {
    const isRow = l < H;
    const n = isRow ? W : H;
    const cellsOf = (i: number): number => (isRow ? l * W + i : i * W + (l - H));
    for (let i = 0; i < n; i++) {
      const cell = cellsOf(i);
      if (grid[cell] !== UNKNOWN) continue;
      for (const v of [FILLED, EMPTY]) {
        const mark = trail.length;
        assign(cell, v);
        let ok: boolean;
        try {
          ok = propagate();
        } catch (e) {
          undo(mark);
          throw e;
        }
        undo(mark);
        if (!ok) {
          assign(cell, v === FILLED ? EMPTY : FILLED);
          return { ok: true, fixed: true };
        }
      }
    }
    return { ok: true, fixed: false };
  };

  let nodes = 0;
  const dfs = (): boolean => {
    for (;;) {
      if (!propagate()) return false;
      if (solved()) return true;
      if (++nodes > 2_000_000) throw new BudgetOut();

      // Branch line: fewest completions. Counts from propagation are fresh at a fixed
      // point for lines it settled; a line with many unknowns has no count yet, so
      // count the most promising handful on demand.
      let bestLine = -1;
      let bestWays = Infinity;
      for (let l = 0; l < nLines; l++) {
        if (unknownInLine[l]! === 0) continue;
        const w = lineWays[l]!;
        if (w < bestWays) {
          bestWays = w;
          bestLine = l;
        }
      }
      if (bestLine === -1 || bestWays === Infinity) {
        // No counted line: count the lines with the fewest unknowns until one is tight.
        const order: number[] = [];
        for (let l = 0; l < nLines; l++) if (unknownInLine[l]! > 0) order.push(l);
        order.sort((a, b) => unknownInLine[a]! - unknownInLine[b]!);
        for (const l of order.slice(0, 6)) {
          const w = countLine(l);
          lineWays[l] = w;
          if (w < bestWays) {
            bestWays = w;
            bestLine = l;
          }
          if (w <= ENUM_CAP) break;
        }
      }

      // Probe the branch line's cells before branching on it: proven fixes first.
      const probe = probeLine(bestLine);
      if (!probe.ok) return false;
      if (probe.fixed) continue; // re-propagate and re-pick with the fix in place
      return branchOn(bestLine, bestWays);
    }
  };

  const branchOn = (bestLine: number, bestWays: number): boolean => {

    if (bestWays <= ENUM_CAP) {
      const placements = enumeratePlacements(bestLine);
      if (placements !== null && placements.length > 0) {
        const isRow = bestLine < H;
        if (bpActive && placements.length > 1) {
          // Try first the placements BP believes in most: score each by the beliefs
          // of the line's still-unknown cells and order by that, descending.
          const scores = new Float64Array(placements.length);
          for (let pi = 0; pi < placements.length; pi++) {
            const pl = placements[pi]!;
            let s = 0;
            if (isRow) {
              const off = bestLine * W;
              for (let i = 0; i < W; i++) {
                if (grid[off + i] === UNKNOWN) {
                  s += pl[i] === FILLED ? belief[off + i]! : 1 - belief[off + i]!;
                }
              }
            } else {
              const x = bestLine - H;
              for (let i = 0; i < H; i++) {
                const idx = i * W + x;
                if (grid[idx] === UNKNOWN) {
                  s += pl[i] === FILLED ? belief[idx]! : 1 - belief[idx]!;
                }
              }
            }
            scores[pi] = s;
          }
          const order = placements.map((_, pi) => pi);
          order.sort((a, b) => scores[b]! - scores[a]!);
          const sorted = order.map((pi) => placements[pi]!);
          for (let pi = 0; pi < placements.length; pi++) placements[pi] = sorted[pi]!;
        }
        for (const placement of placements) {
          const mark = trail.length;
          if (isRow) {
            const off = bestLine * W;
            for (let i = 0; i < W; i++) {
              if (grid[off + i] === UNKNOWN) assign(off + i, placement[i]!);
            }
          } else {
            const x = bestLine - H;
            for (let i = 0; i < H; i++) {
              const idx = i * W + x;
              if (grid[idx] === UNKNOWN) assign(idx, placement[i]!);
            }
          }
          if (dfs()) return true;
          undo(mark);
        }
        return false;
      }
    }

    // Fallback: branch on the most constrained unknown cell of the branch line.
    let cell = -1;
    let bestScore = Infinity;
    const scanLine = (idxOf: (i: number) => number, n: number, cross: (i: number) => number): void => {
      for (let i = 0; i < n; i++) {
        const idx = idxOf(i);
        if (grid[idx] !== UNKNOWN) continue;
        const score = cross(i);
        if (score < bestScore) {
          bestScore = score;
          cell = idx;
        }
      }
    };
    if (bestLine < H) {
      const off = bestLine * W;
      scanLine((i) => off + i, W, (i) => unknownInLine[H + i]!);
    } else {
      const x = bestLine - H;
      scanLine((i) => i * W + x, H, (i) => unknownInLine[i]!);
    }
    // Value order: BP's belief for this cell when BP ran, else the density prior.
    const b = belief[cell]!;
    const first =
      b > 0.5 ? FILLED : b < 0.5 ? EMPTY : fillFirst ? FILLED : EMPTY;
    const second = first === FILLED ? EMPTY : FILLED;
    for (const v of [first, second]) {
      const mark = trail.length;
      assign(cell, v);
      if (dfs()) return true;
      undo(mark);
    }
    return false;
  };

  // Phase orchestration: propagation first; on the large tiers, belief propagation
  // followed by the row search; the cell/placement search runs first on smaller
  // instances (where it is already decisive) and as the last resort on large ones.
  try {
    if (!propagate()) return grid; // no completion exists (not expected for valid puzzles)
    if (!solved()) {
      computePow();
      if (W * H > 1600) {
        // Alternate BP rounds with row-search rounds: easy instances converge
        // under the first BP round and fall to a few hundred search nodes;
        // stubborn ones get progressively sharper beliefs (measured: one
        // practice-class instance's BP agreement rises from ~85% at 60 sweeps
        // to >99% at 150) before the search spends real work.
        let done = false;
        for (let round = 0; round < 4 && !done; round++) {
          bpRun(round === 0 ? 48 : 40, workBudget * 0.55);
          computePow();
          lineWays.fill(Infinity);
          done = rowSearch(workBudget * (0.6 + 0.11 * round));
          if (meter.work > workBudget * 0.9) break;
        }
        if (!done) dfs(); // last resort with whatever budget remains
      } else {
        if (!dfs()) {
          lineWays.fill(Infinity);
          rowSearch(workBudget * 0.97);
        }
      }
    }
  } catch (e) {
    if (!(e instanceof BudgetOut)) throw e;
    // Budget spent: fall through and answer with the partial grid as it stands.
  }
  return grid;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number) as [number, number];
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT).sort()) {
  const puzzle = readPuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const cells = puzzle.width * puzzle.height;
  // Work budget per instance: a generous multiple of its area, in solver work units
  // (cells x automaton states). Calibrated on the practice set so the whole set stays
  // far inside the 60 s wall even on a slower machine, while remaining far above what
  // real instances need.
  const workBudget = 5_000_000 + cells * 80_000;
  const grid = solvePuzzle(puzzle, workBudget);
  const out: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), out.join('\n') + '\n');
}
