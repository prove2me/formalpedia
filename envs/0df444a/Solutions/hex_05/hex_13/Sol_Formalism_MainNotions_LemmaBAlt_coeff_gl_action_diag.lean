-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.coeff_gl_action_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:34:39.764496+00:00
-- url     : https://prove2.me/submissions/de486f7e-60e8-4fcf-9406-74b451288480

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_39.hex_7a.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_diag_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (S : Set (Fin N)) (a : Fin n) (m : Fin N × Fin n →₀ ℕ) (G : MvPolynomial (Fin N × Fin n) ℤ) :
    coeff m (glAct ℤ LL S a a G) = wtS LL S m a * coeff m G := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial m' c =>
    rw [gl_action_diag_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]
end Formalism.MainNotions.LemmaBAlt
