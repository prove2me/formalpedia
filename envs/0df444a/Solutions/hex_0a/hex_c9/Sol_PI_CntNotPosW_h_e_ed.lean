-- Prove2me | solution 1 for PI.CntNotPosW.h_e_ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:37:11.084356+00:00
-- url     : https://prove2.me/submissions/b895f46a-e440-47af-b3fe-dcc22fbf0e0a

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Theorems.hex_4f.hex_06.Thm_PI_CntNotPosW_hr_smul
import Theorems.hex_70.hex_a7.Thm_PI_CntNotPosW_hr_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))
namespace PI.CntNotPosW
theorem _root_.solution (hP : (Pm F F').det ≠ 0) (a b : Fin r) :
    S.hT (F.e a) (ed F F' b) = if a = b then 1 else 0 := by
  have h1 : Pm F F' * (Pm F F')⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP)
  have h2 := congrFun (congrFun h1 a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← h2]
  unfold ed
  rw [hr_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hr_smul, mul_comm]
  rfl
end PI.CntNotPosW
