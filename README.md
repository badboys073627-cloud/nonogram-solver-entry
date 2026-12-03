# Nonogram solver — exact line deduction + belief propagation + belief-guided row search

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/badboys073627-cloud/nonogram-solver-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/badboys073627-cloud/nonogram-solver-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Solves the `nonogram-solver-01-run-20261202` instance set (10 puzzles, sides
15–70, planted density 0.49–0.66) with a three-phase exact/probabilistic
pipeline. Single file `main.ts`, no dependencies, deterministic.

## Measured results

Kit practice set, official `grade-local --driver process` (this machine):

| metric | value |
|---|---|
| score | **1,000,000 / 1,000,000** (10/10 instances, 10,000/10,000 check points) |
| execution time | 4.8 s and 4.3 s of the 60 s wall (slowest = 8% of budget) |
| determinism | L1 regrade reproduced byte-for-byte; two local whole-set runs `diff -r` clean |
| house baseline (line-guess 1.0.0) | 2/10 instances = 200,000 |
| entry size | 45,350 bytes over 2 files (`main.ts` + `LICENSE`) |
| kit `check --worktree` | 5 passed, 0 failed (transcript gates do not bind this competition) |

Per-instance wall time on the practice set (fresh process per instance):

| instance | size | time | | instance | size | time |
|---|---|---|---|---|---|---|
| i001 | 22×17 | 273 ms | | i006 | 49×40 | 515 ms |
| i002 | 23×20 | 207 ms | | i007 | 61×66 | 893 ms |
| i003 | 30×24 | 227 ms | | i008 | 60×67 | 1,534 ms |
| i004 | 26×21 | 211 ms | | i009 | 65×69 | 960 ms |
| i005 | 44×43 | 542 ms | | i010 | 65×68 | 974 ms |

Fresh instances drawn with the kit's own generator rule (plant iid
Bernoulli(density), keep only puzzles the kit's line solver cannot finish):

| set | result | worst instance |
|---|---|---|
| 9 × tier-4 (side 60–70, density 0.50–0.53) | 9/9 solved | 6.6 s |
| 10 × full tier mix (mock scored set) | 10/10 solved, 3.1 s whole-set | 1.1 s |

## Why these instances are hard

The generator keeps only puzzles that pure line deduction cannot finish, and
on the large tiers deduction is nearly inert: on i007 (61×66), root
propagation decides **2 of 4,026 cells**. The planted grid is nevertheless
essentially unique, so the gap must be closed by search — but the search
space is a minefield: adjacent rows are so tightly coupled through the
column clues that a belief-greedy first row typically leaves row 2 with
*zero* feasible placements. Measured on a 66×61 instance, exact propagation
needs ≈600 true cells seeded (≈15%) before it cascades — a percolation
threshold the solver must cross with probabilistic guidance, not deduction.

## Design

Per instance, in order (all phases bounded by one deterministic work
budget — `5,000,000 + cells × 80,000` meter units; no clock or environment
reads anywhere, so the two grading executions agree byte-for-byte):

1. **Exact line deduction.** Each clue becomes a finite automaton (gap and
   in-block states); forward/backward reachability over a line gives the
   cells that are filled/empty in *every* completion. A dirty-line queue
   propagates to the fixpoint over an undo trail. A fixpoint with no
   unknowns is always a valid grid.
2. **Small/medium (≤1,600 cells):** depth-first search branching on the
   line with the fewest completions, enumerating its placements, with
   single-cell probing (tentatively set a cell, propagate, keep the value
   that does not contradict) at each node.
3. **Large tiers — belief propagation.** The same automata run a weighted
   forward–backward message pass between row and column factors (odds-space
   damping 0.3), yielding a per-cell belief. On typical tier-4 draws BP
   agrees with the planted grid on 90–99% of cells and its confident cells
   (>0.999) are ~99–100% precise.
4. **Large tiers — row search.** Depth-first search over rows (no per-node
   propagation — measured ~5M work/node, it starves the search). Each
   column carries its exact automaton state at the frontier plus a
   precomputed feasibility table (`state × rows-placed → can still accept`),
   so candidate placements for the frontier row are drawn from an exact
   counting DP under the column masks, weighted by `completions ×
   belief^γ`. Attempts alternate direction (top-down / bottom-up through
   reversed column automata), cycle γ through [3, 0.5, 1.5, 0.7] with a
   seeded ±0.8 log-jitter (sharp γ solves easy draws in ~200 nodes; soft γ
   escapes confidently-wrong beliefs), node cap 150,000, fixed-seed PRNG.
   Up to 4 BP/search rounds with growing deadlines; the legacy DFS is the
   last resort, and an unsolved instance falls back to the belief argmax
   grid so it is always answered in format.

## Known limit

At the very bottom of the tier-4 density range the method degrades: BP's
fixed point decorrelates from the planted grid (≈79% agreement at density
0.49, invariant to damping and restarts), and neither the row search nor
careful one-at-a-time BP decimation (both measured) reliably crosses to a
solution there. Stress draws at density 0.49 (65×65, 70×70) and one hard
0.51 draw were missed in local testing; density 0.50 is mixed (a 68×66
batch solved 3/3, one 68×68 draw missed). Everything at density ≥0.50 in
the tier batches above, the full mock set, and the practice set solves.

## Running

```
MAKEFUN_INPUT_DIR=<dir with i001..i010/puzzle.txt> \
MAKEFUN_OUTPUT_DIR=<dir> \
node main.ts        # Node 22, erasable TypeScript syntax only
```

Defaults to `/input` and `/output` when the variables are unset. The solver
creates `<output>/<id>/` itself and writes `solution.txt` (H lines of
`#`/`.`).
