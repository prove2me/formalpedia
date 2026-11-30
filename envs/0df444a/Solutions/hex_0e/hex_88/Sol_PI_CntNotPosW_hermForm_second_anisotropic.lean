-- Prove2me | solution 1 for PI.CntNotPosW.hermForm_second_anisotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:30.721953+00:00
-- url     : https://prove2.me/submissions/43d2f442-44e6-4868-b674-6511ff600e6f

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Theorems.hex_91.hex_5b.Thm_PI_CntNotPosW_hl_add
import Theorems.hex_0c.hex_5c.Thm_PI_CntNotPosW_hl_smul
import Theorems.hex_5b.hex_fa.Thm_PI_CntNotPosW_hr_add
import Theorems.hex_4f.hex_06.Thm_PI_CntNotPosW_hr_smul
import Theorems.hex_ca.hex_10.Thm_PI_CntNotPosW_h_swap
import Theorems.hex_fb.hex_c7.Thm_PI_CntNotPosW_h_zt_zt
import Theorems.hex_18.hex_5f.Thm_P2M_PI_CntNotPosW_h_zt__zt__b6cfeb57a426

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
theorem _root_.solution (hT : (T : E) ≠ 0) :
    S.hT (zt2 F F') (zt2 F F') = -(T' : E) + beta F F' * star (beta F F') / (T : E) := by
  have hb : S.hT (zt' F F') (zt F F') = star (beta F F') := h_swap S (zt F F') (zt' F F')
  have hb' : S.hT (zt F F') (zt' F F') = beta F F' := rfl
  unfold zt2
  rw [hl_add, hl_smul, hr_add, hr_add, hr_smul, hr_smul, h_zt'_zt', h_zt_zt, hb, hb',
    star_div₀, star_natCast]
  field_simp
  ring
end PI.CntNotPosW
