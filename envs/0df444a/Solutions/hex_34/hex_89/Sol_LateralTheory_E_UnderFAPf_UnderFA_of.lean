-- Prove2me | solution 1 for LateralTheory.E.UnderFAPf.UnderFA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:46:55.959692+00:00
-- url     : https://prove2.me/submissions/1efd5607-bccb-49bf-aa7b-ec035890947c

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
import Theorems.hex_b9.hex_49.Thm_LateralTheory_E_UnderFAPf_fpSmall
import Theorems.hex_f2.hex_a2.Thm_LateralTheory_E_UnderFAPf_fp_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
open LateralTheory LateralTheory.E LateralTheory.E.UnderFAPf
attribute [local instance] fact_isRegular_aleph0
namespace LateralTheory.E.UnderFAPf
theorem _root_.solution (hC : FPColim) : LateralTheory.E.IECompPf.UnderFA := by
  intro X
  have := fpSmall X
  have hg : (FP X).IsCardinalFilteredGenerator (ℵ₀ : Cardinal.{0}) :=
    { le_isCardinalPresentable := fp_le X
      exists_colimitsOfShape := fun S => by
        obtain ⟨J, _, _, h⟩ := hC X S
        refine ⟨J, inferInstance, ?_, h⟩
        rw [isCardinalFiltered_aleph0_iff]; infer_instance }
  exact { toHasCardinalFilteredGenerator := hg.hasCardinalFilteredGenerator }
end LateralTheory.E.UnderFAPf
