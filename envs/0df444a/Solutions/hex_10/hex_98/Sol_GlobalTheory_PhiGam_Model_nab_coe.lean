-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.nab_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:33.296348+00:00
-- url     : https://prove2.me/submissions/bb62c83f-583c-42a0-b147-a7b6e766fffe

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne
import Theorems.hex_e0.hex_06.Thm_GlobalTheory_PhiGam_Model_nab_apply
import Theorems.hex_86.hex_6e.Thm_GlobalTheory_PhiGam_Model_sb_sub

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
theorem _root_.solution (a : k⟦X⟧) : ∃ b : k⟦X⟧, nab (lin (gA k)) (a : k⸨X⸩) = b := by
  obtain ⟨b, hb⟩ := sb_sub a
  refine ⟨b, ?_⟩
  rw [nab_apply]
  change (vv k)⁻¹ * (gE k (a : k⸨X⸩) - (a : k⸨X⸩)) = _
  rw [gE_coe, show ((sb k 1 a : k⟦X⟧) : k⸨X⸩) - (a : k⸨X⸩) = ((sb k 1 a - a : k⟦X⟧) : k⸨X⸩) from
    (map_sub _ _ _).symm, hb, map_mul, ← vv_eq, inv_mul_cancel_left₀ (vv_ne k)]
end GlobalTheory.PhiGam.Model
