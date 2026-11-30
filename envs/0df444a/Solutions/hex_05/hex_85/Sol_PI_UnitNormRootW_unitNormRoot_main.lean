-- Prove2me | solution 1 for PI.UnitNormRootW.unitNormRoot_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:19.270425+00:00
-- url     : https://prove2.me/submissions/db93aa20-c5b3-4d7a-9943-cdc079cc3ed7

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_78.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitNormRoot_UnitNormRootMain
import Theorems.hex_f5.hex_9c.Thm_PI_UnitNormRootW_norm_shift
import Theorems.hex_8c.hex_20.Thm_PI_UnitNormRootW_nat_eq_of
import Theorems.hex_66.hex_92.Thm_PI_UnitNormRootW_root_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitNormRootW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.UnitNormRootW
theorem _root_.solution : Formalism.L2.SG.IdCell.NormRoot E := by
  intro S r T T' F F' c ζ hC hT _ hS hc
  have h := norm_shift F F' (c (Fin.last r)) (hS (Fin.last r))
  rw [hc] at h
  have hTT := nat_eq_of ζ h
  subst hTT
  refine ⟨rfl, root_of hC ζ ?_⟩
  have hT0 : (T : E) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  exact mul_right_cancel₀ hT0 (h.symm.trans (one_mul _).symm)
end PI.UnitNormRootW
