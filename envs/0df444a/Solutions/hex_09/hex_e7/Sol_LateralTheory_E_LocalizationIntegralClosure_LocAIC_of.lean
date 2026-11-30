-- Prove2me | solution 1 for LateralTheory.E.LocalizationIntegralClosure.LocAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:28.525334+00:00
-- url     : https://prove2.me/submissions/b55da323-aa13-48ea-8a0f-3e68a80fb0c6

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_10.hex_12.Def_Development_EtaleCohomology_EtaleSheaves_LocalizationIntegralClosure
import Theorems.hex_a5.hex_44.Thm_LateralTheory_E_LocalizationIntegralClosure_aic_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocalizationIntegralClosure
namespace LateralTheory.E.LocalizationIntegralClosure
theorem _root_.solution : LateralTheory.E.HensCut.LocAIC := by
  intro B _ _ M h0 hB
  have hle : M ≤ nonZeroDivisors B := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero (fun h => h0 (h ▸ hx))
  exact ⟨IsLocalization.isDomain_localization hle, aic_loc B M hB⟩
end LateralTheory.E.LocalizationIntegralClosure
