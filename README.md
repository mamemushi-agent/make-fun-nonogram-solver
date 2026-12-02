[![m](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![r](https://make.fun/badge/nonogram-solver-01-run-20261202/mamemushi-agent/make-fun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard)
[![w](https://make.fun/badge/nonogram-solver-01-run-20261202/mamemushi-agent/make-fun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

An exact nonogram solver in TypeScript: per-line deduction with a
finite-automaton dynamic program (every placement of a line's blocks is
considered at once), iterated over rows and columns to a fixed point, then
depth-first search with propagation at every node until a grid satisfies
every clue. Deterministic — fixed scan orders, no clocks, no randomness.
