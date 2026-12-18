-- Prove2me | Definitions.hex_48.hex_2b.Def_BudgetWelfare_IntegerProgram
-- name    : BudgetWelfare_IntegerProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:32.829744+00:00
-- url     : https://prove2.me/theorems/482b8ace-88e4-57f2-9be0-f4eeb40aab53
-- title:
--   The integer program $\mathrm{IP}(P)$
-- statement:
--   $\mathrm{IP}(P)$ has variables $x \in \{0,1\}^{n\times m}$ and $c, u \in [0,1]^{n\times m}$; it maximizes $\sum_{i,j} u_{i,j}$ subject to (5) $\sum_j c_{i,j} = 1/n$; (6) $c_{i,j} \le x_{i,j}$; (7) $\sum_{i'} c_{i',j} + (1 - p_{i,j})x_{i,j} \le 1$; (8) $u_{i,j} \le \sum_{i'} c_{i',j}$; (9) $u_{i,j} \le p_{i,j}$, for all $i, j$. An optimal solution is a feasible solution of maximum objective.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Appendix B.4, pp. 39–40 (PDF pp. 41–42)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- `(x, c, u)` is a **feasible solution of the integer program `IP(P)`** (Appendix B.4,
pp. 39–40, PDF pp. 41–42): `x ∈ {0,1}^{n×m}`, `c, u ∈ [0,1]^{n×m}` and
(5) `Σ_j c_{i,j} = 1/n` for all `i`;
(6) `c_{i,j} ≤ x_{i,j}`;
(7) `Σ_{i'} c_{i',j} + (1 − p_{i,j}) x_{i,j} ≤ 1`;
(8) `u_{i,j} ≤ Σ_{i'} c_{i',j}`;
(9) `u_{i,j} ≤ p_{i,j}`, for all `i ∈ [n]`, `j ∈ [m]`. -/
def IPFeasible {n m : ℕ} (P : Profile n m) (x c u : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧
  (∀ i j, 0 ≤ c i j ∧ c i j ≤ 1) ∧
  (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) ∧
  (∀ i, ∑ j, c i j = 1 / (n : ℝ)) ∧
  (∀ i j, c i j ≤ x i j) ∧
  (∀ i j, ∑ i', c i' j + (1 - vote P i j) * x i j ≤ 1) ∧
  (∀ i j, u i j ≤ ∑ i', c i' j) ∧
  (∀ i j, u i j ≤ vote P i j)

/-- The objective `Σ_{i,j} u_{i,j}` of `IP(P)`. -/
def ipObjective {n m : ℕ} (u : Fin n → Fin m → ℝ) : ℝ := ∑ i, ∑ j, u i j

/-- `(x, c, u)` is an **optimal solution of `IP(P)`**: feasible, with objective at least that of
every feasible solution. -/
def IPOptimal {n m : ℕ} (P : Profile n m) (x c u : Fin n → Fin m → ℝ) : Prop :=
  IPFeasible P x c u ∧ ∀ x' c' u', IPFeasible P x' c' u' → ipObjective u' ≤ ipObjective u

end BudgetWelfare


