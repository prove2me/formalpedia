-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.pull_of_isOpenImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:31:03.31505+00:00
-- url     : https://prove2.me/submissions/abe50dc9-e2d4-425f-bc01-76e3c3dd85d6

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_5c.hex_73.Thm_GlobalTheory_IsAmpleLB_exists_affine_le
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (f : Y ⟶ X) [IsOpenImmersion f] [CompactSpace Y] :
    IsAmpleLB (L.pull f) := by
  refine ⟨LB.isLB_pull h.isLB f, inferInstance, fun y => ?_⟩
  obtain ⟨n, hn, s, hs, hle, ha⟩ := h.exists_affine_le (x := f y) (U := f.opensRange) ⟨y, rfl⟩
  have e := nonzeroLocus_secPowPull s f
  exact ⟨n, hn, secPowPull s f, e.ge hs, e ▸ ha.preimage_of_isOpenImmersion f hle⟩
end IsAmpleLB
end GlobalTheory
