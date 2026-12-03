# Nonogram solver — exact line deduction + belief propagation + belief-guided row search

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/badboys073627-cloud/nonogram-solver-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/badboys073627-cloud/nonogram-solver-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Solves the `nonogram-solver-01-run-20261202` set (10 puzzles, sides 15–70,
planted density 0.49–0.66) with a three-phase exact/probabilistic pipeline.
Single file `main.ts`, no dependencies, deterministic (work-counter budget,
no clocks). This build is the size-optimised edition: identical algorithm
and outputs to the reference build, minified for the size tie-break.

## Measured results (kit practice set, official grade-local)

| metric | value |
|---|---|
| score | 1,000,000 / 1,000,000 (10/10 instances) |
| whole-set time | 4.3 s of the 60 s wall (worst instance 1.5 s) |
| house baseline | 200,000 (2/10) |

## Method

1. Exact per-line automaton deduction (forward–backward over line automata).
2. Small/medium grids: DFS with probing on the deduced skeleton.
3. Large grids: belief propagation (weighted forward–backward, 90–99% plant
   agreement) feeding a belief-guided row DFS with exact column-feasibility
   masks, alternating direction and restart cycling.

## Known limits

At the bottom of the density range (0.49, largest sides) belief propagation
can decorrelate from the plant; measured misses there cost one instance
(−100k) in the worst case — still far above baseline.
