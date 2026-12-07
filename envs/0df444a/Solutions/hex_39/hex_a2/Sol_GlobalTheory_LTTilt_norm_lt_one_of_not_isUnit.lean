-- Prove2me | solution 1 for GlobalTheory.LTTilt.norm_lt_one_of_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:24.824674+00:00
-- url     : https://prove2.me/submissions/e09d6d67-f2e7-494f-ae54-fb7b55d017b1

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_LTTilt_mem_OC_iff
import Theorems.hex_63.hex_63.Thm_GlobalTheory_LTTilt_norm_OC_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (π : OC l) (hπ : ¬ IsUnit π) : ‖(π : ℂ_[l])‖ < 1 := by
  refine lt_of_le_of_ne (norm_OC_le_one π) fun h => hπ ?_
  have h0 : (π : ℂ_[l]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  refine isUnit_iff_exists_inv.2 ⟨⟨(π : ℂ_[l])⁻¹, (mem_OC_iff _).2 (by rw [norm_inv, h, inv_one])⟩,
    Subtype.ext ?_⟩
  show (π : ℂ_[l]) * (π : ℂ_[l])⁻¹ = 1
  exact mul_inv_cancel₀ h0
end GlobalTheory.LTTilt
