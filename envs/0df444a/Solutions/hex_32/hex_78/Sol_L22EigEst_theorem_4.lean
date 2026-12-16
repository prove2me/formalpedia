-- Prove2me | solution 1 for L22EigEst.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:11:03.445782+00:00
-- url     : https://prove2.me/submissions/fb838d66-54ce-4766-b9d9-99c2b3d2f8ea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3f.hex_c3.Def_L22EigEst_rowSq
import Definitions.hex_1c.hex_e1.Def_L22EigEst_QueryPlan
import Definitions.hex_ce.hex_d0.Def_WainwrightHDS_EigPert_gamma
import Theorems.hex_cf.hex_29.Thm_L22EigEst_theorem_5
import Theorems.hex_97.hex_e0.Thm_L22EigEstAux_theorem4_of_theorem5

set_option autoImplicit false
open L22EigEst WainwrightHDS.EigPert

/-- **Theorem 4** from the Open milestone `theorem_5` and the Algorithm 2
reduction bridge. -/
theorem solution :
    ∃ C : ℝ, ∃ alg : QueryAlg, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
      (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (2 / 3 : ENNReal) ≤ (alg n ε (fun i => rowSq A i)).toOuterMeasure
        {P | (P.Q.card : ℝ) ≤ C * Real.log (1 / ε) ^ (3 / 2 : ℝ) / ε ^ 4 ∧
          (∃ T : Finset (Fin n), (T.card : ℝ) ≤ C * Real.log (1 / ε) / ε ^ 2 ∧ P.Q ⊆ T ×ˢ T) ∧
          ∀ i, |P.out (respond A P) i - gamma A hA i| ≤ ε * frob A} := by
  exact L22EigEstAux.theorem4_of_theorem5 L22EigEst.theorem_5
