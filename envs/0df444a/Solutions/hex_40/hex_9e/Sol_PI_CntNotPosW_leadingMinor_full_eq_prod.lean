-- Prove2me | solution 1 for PI.CntNotPosW.leadingMinor_full_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:33.971979+00:00
-- url     : https://prove2.me/submissions/67906fcb-fd53-4385-88be-82683170bdaf

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
import Theorems.hex_67.hex_14.Thm_PI_CntNotPosW_leadingMinor_full_eq_det
import Theorems.hex_39.hex_fa.Thm_PI_CntNotPosW_zhat_eq_mul
import Theorems.hex_5c.hex_8b.Thm_PI_CntNotPosW_det_Um
import Theorems.hex_a5.hex_28.Thm_PI_CntNotPosW_det_Zt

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
namespace PI.CntNotPosW
theorem _root_.solution (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (hP : (Pm F F').det ≠ 0) :
    leadMinorE (Zhat F F') (r + 1) = beta F F' * (Pm F F').det := by
  rw [leadingMinor_full_eq_det, zhat_eq_mul, Matrix.det_mul, det_Um, mul_one, det_Zt F F' hP]
end PI.CntNotPosW
