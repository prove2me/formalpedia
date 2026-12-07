-- Prove2me | Definitions.hex_88.hex_09.Def_AvoidPlast_Supplement_Assumption11With
-- name    : AvoidPlast_Supplement_Assumption11With
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-11-16T09:02:33.293208+00:00
-- url     : https://prove2.me/theorems/8809253b-4a31-4806-b04e-83c88af33851
-- title:
--   Assumption 1.1 with a given $p$
-- statement:
--   Assumption 1.1 holds with $p$ if for every sufficiently small $\varepsilon>0$ there is a family $C=\{C_x\}$ stretching $\lceil|x|^{\varepsilon^2}\rceil$ bits to $\lceil|x|^{\varepsilon}\rceil$ bits and evaluable in space $O(|x|^{\varepsilon^2})$ such that for every polynomial-time $A$ and every large enough $n$,
--   $$\Pr_{x\in\{0,1\}^n}[A(x)\text{ solves }\mathrm{Avoid}(C_x)]\le p(n).$$
--
--   **Formalization Note** One $p$ serves every $\varepsilon$, since the conclusions of Theorems 5.6, 5.8, 5.9 are stated in terms of $p$.
-- source:
--   Li–Tell, Trading Time, Space, and Alternations: General Plasticity for Algorithms from Hardness of Range Avoidance, STOC 2027 submission (manuscript sha256 e1ff3a9e…), Assumption 1.1, p.3; Theorem 5.8, p.25

import Mathlib
import Definitions.hex_e1.hex_2e.Def_AvoidPlast_EvaluableInSpace
import Definitions.hex_91.hex_d7.Def_AvoidPlast_Machine
import Definitions.hex_5b.hex_eb.Def_AvoidPlast_PolyTime
import Definitions.hex_45.hex_f7.Def_AvoidPlast_SolvesAvoid
import Definitions.hex_28.hex_dd.Def_AvoidPlast_ceilPow
import Definitions.hex_81.hex_7f.Def_AvoidPlast_output
import Definitions.hex_a9.hex_c6.Def_AvoidPlast_prob

namespace AvoidPlast.Supplement

open AvoidPlast

/-- Assumption 1.1 with a given bound `p` (Li–Tell, *Trading Time, Space, and Alternations: General Plasticity for Algorithms from Hardness of Range Avoidance*, STOC 2027 submission manuscript (sha256 e1ff3a9e…d6728), Assumption 1.1, p.3; Theorem 5.8, p.25): for
every sufficiently small `ε > 0` there is a family stretching `⌈|x|^{ε²}⌉` bits to `⌈|x|^ε⌉`
bits, evaluable in space `O(|x|^{ε²})`, such that every polynomial-time `A` has, for every large
`n`, `Pr_x[A(x) solves Avoid(C_x)] ≤ p(n)`.

**Formalization Note** One `p` serves every `ε`, since the conclusions of Theorems 5.6, 5.8, 5.9
are stated in terms of `p`. -/
def Assumption11With (p : ℕ → ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ C : List Bool → List Bool → List Bool,
      EvaluableInSpace C (ceilPow (ε ^ 2)) (ceilPow ε) (fun n => (n : ℝ) ^ (ε ^ 2)) ∧
        ∀ A : Machine 1, PolyTime A → ∀ᶠ n : ℕ in Filter.atTop,
          prob n (fun x => SolvesAvoid C (ceilPow (ε ^ 2)) (ceilPow ε) x (output A ![x])) ≤ p n

end AvoidPlast.Supplement


