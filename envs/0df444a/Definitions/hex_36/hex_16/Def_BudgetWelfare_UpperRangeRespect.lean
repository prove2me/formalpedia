-- Prove2me | Definitions.hex_36.hex_16.Def_BudgetWelfare_UpperRangeRespect
-- name    : BudgetWelfare_UpperRangeRespect
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:40.538879+00:00
-- url     : https://prove2.me/theorems/361691aa-f0ea-5998-9b85-16070eee69a3
-- title:
--   Upper range respect
-- statement:
--   A mechanism is **upper range respecting** if $A(P)_j \le \max_i p_{i,j} = \mu^n_j$ for every profile and alternative. `UpperRangeRespectAt P a` is the condition for one allocation at one profile.
--
--   **Formalization Note** $a_j \le \max_i p_{i,j}$ is written $\exists i,\ a_j \le p_{i,j}$ (equivalent for a nonempty finite set of voters).
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.4.1, pp. 12–13 (PDF pp. 13–14)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- At the profile `P`, the allocation `a` lies below the maximum vote on each alternative:
`a_j ≤ max_{i ∈ [n]} p_{i,j} = μ^n_j` (§3.4.1, pp. 12–13, PDF pp. 13–14).

**Formalization Note** `a_j ≤ max_i p_{i,j}` is written `∃ i, a_j ≤ p_{i,j}` (equivalent, the
maximum being over the nonempty finite set of voters). -/
def UpperRangeRespectAt {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∀ j, ∃ i, a j ≤ vote P i j

/-- A mechanism is **upper range respecting** (§3.4.1, pp. 12–13, PDF pp. 13–14) if for every
profile `P ∈ 𝒫_{n,m}` (`n ≥ 1`, `m ≥ 2`), `A(P)_j ≤ max_{i ∈ [n]} p_{i,j}` for every `j`. -/
def UpperRangeRespecting (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, UpperRangeRespectAt P (A P)

end BudgetWelfare


