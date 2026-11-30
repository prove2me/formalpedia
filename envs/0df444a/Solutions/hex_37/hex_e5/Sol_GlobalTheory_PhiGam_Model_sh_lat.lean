-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.sh_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:00:29.415579+00:00
-- url     : https://prove2.me/submissions/a166c19b-5587-4b69-9bf1-4c239898c8e3

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution (a b : ℤ) : sh a (lat k b) = lat k (a + b) := by
  unfold sh lat
  rw [Submodule.map_span, Set.image_singleton, zpow_add₀ (vv_ne k)]
  congr 1
end GlobalTheory.PhiGam.Model
