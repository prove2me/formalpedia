-- Prove2me | Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
-- name    : BudgetWelfare_Decomposable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:27.065886+00:00
-- url     : https://prove2.me/theorems/ba3244b6-4bb1-5cd0-abce-0836d1fe1075
-- title:
--   Voter contributions and decomposable allocations
-- statement:
--   An aggregate $a$ is **decomposable** for $P$ if there exist voter contributions $c_i \in [0, 1/n]^m$ with $\sum_j c_{i,j} = 1/n$ for every voter, such that $\sum_i c_{i,j} = a_j$ for every alternative and $a_j \le p_{i,j}$ whenever $c_{i,j} > 0$. A mechanism is decomposable if it always returns a decomposable aggregate.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.1, p. 6 (PDF p. 7)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- `c = (c_{i,j})` are **voter contributions certifying that `a` is decomposable** for `P`
(§3.1, p. 6, PDF p. 7): `c_i ∈ [0, 1/n]^m` with `Σ_{j ∈ [m]} c_{i,j} = 1/n` for every voter `i`,
`Σ_{i ∈ [n]} c_{i,j} = a_j` for every alternative `j`, and `a_j ≤ p_{i,j}` for all `i, j` with
`c_{i,j} > 0`. -/
def IsContribution {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) (c : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ c i j ∧ c i j ≤ 1 / (n : ℝ)) ∧
  (∀ i, ∑ j, c i j = 1 / (n : ℝ)) ∧
  (∀ j, ∑ i, c i j = a j) ∧
  (∀ i j, 0 < c i j → a j ≤ vote P i j)

/-- An aggregate `a` is **decomposable** for `P` (§3.1, p. 6, PDF p. 7) if there exist voter
contributions certifying it. -/
def IsDecomposable {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∃ c, IsContribution P a c

/-- A mechanism is **decomposable** (§3.1, p. 6, PDF p. 7) if it returns a decomposable aggregate
for every profile (`n ≥ 1`, `m ≥ 2`). -/
def Decomposable (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, IsDecomposable P (A P)

end BudgetWelfare


