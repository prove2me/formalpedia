-- Prove2me | Definitions.hex_c6.hex_6f.Def_BudgetWelfare_Dominance
-- name    : BudgetWelfare_Dominance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:06.200497+00:00
-- url     : https://prove2.me/theorems/c66f2792-6251-50a9-835a-4a280cd7e6df
-- title:
--   Welfare dominance $A \trianglerighteq B$
-- statement:
--   $A \trianglerighteq B$ if for every profile ($n \ge 1$, $m \ge 2$) $w(A(P)) \ge w(B(P))$. A mechanism $A$ is welfare-maximizing (resp. welfare-minimizing) within a class if $A \trianglerighteq B$ (resp. $B \trianglerighteq A$) for every $B$ in the class.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §4, p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Welfare dominance** `A ⊵ B` (§4, p. 16, PDF p. 17): for every input profile
(`n ≥ 1`, `m ≥ 2`, `P ∈ 𝒫_{n,m}`), `A` attains at least as much social welfare as `B`:
`w(A(P)) ≥ w(B(P))`.

A mechanism `A` is welfare-maximizing (resp. welfare-minimizing) within a class if `A ⊵ B`
(resp. `B ⊵ A`) for every `B` of the class. -/
def WelfareDominates (A B : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, welfare P (B P) ≤ welfare P (A P)

end BudgetWelfare


