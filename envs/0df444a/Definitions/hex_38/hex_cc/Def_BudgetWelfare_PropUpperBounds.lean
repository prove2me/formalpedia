-- Prove2me | Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds
-- name    : BudgetWelfare_PropUpperBounds
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:40.27648+00:00
-- url     : https://prove2.me/theorems/38cc11d0-eb95-5638-a537-e6f0274fc3af
-- title:
--   Proportional upper bounds
-- statement:
--   A mechanism satisfies **proportional upper bounds** if for every profile and alternative $j$, $A(P)_j \le \frac{|\{i \in [n] \mid p_{i,j} \ge A(P)_j\}|}{n}$. `PropUpperBoundsAt P a` is the condition for one allocation at one profile.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.4.2, p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- At the profile `P`, the allocation `a` satisfies `a_j ≤ |{i ∈ [n] | p_{i,j} ≥ a_j}| / n` for
every alternative `j` (§3.4.2, p. 16, PDF p. 17). -/
def PropUpperBoundsAt {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∀ j, a j ≤ ((Finset.univ.filter (fun i => a j ≤ vote P i j)).card : ℝ) / n

/-- A mechanism satisfies **proportional upper bounds** (§3.4.2, p. 16, PDF p. 17) if for every
profile `P ∈ 𝒫_{n,m}` (`n ≥ 1`, `m ≥ 2`) and alternative `j`,
`A(P)_j ≤ |{i ∈ [n] | p_{i,j} ≥ A(P)_j}| / n`. -/
def PropUpperBounds (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, PropUpperBoundsAt P (A P)

end BudgetWelfare


