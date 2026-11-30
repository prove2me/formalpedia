-- Prove2me | solution 1 for ThreeSum.WeightedGlobalColoredSolverNeed.fixed_polyNeed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T22:41:00.586361+00:00
-- url     : https://prove2.me/submissions/33b5dac1-7054-436e-a1f3-b46f1fc8be34

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_a4.hex_e7.Def_Submission_Weighted_Global_TernaryArenaAllocationResources
import Definitions.hex_d7.hex_c2.Def_Submission_Weighted_Global_LightTernaryColorPreparationProof
import Definitions.hex_bf.hex_80.Def_Submission_ThreeSum_TernaryColorPreludeResources_w3sum_ac885d1
import Definitions.hex_c8.hex_14.Def_Submission_Weighted_Global_TernaryColoredSolverNeed
import Theorems.hex_07.hex_c9.Thm_ThreeSum_WeightedGlobalColoredSolverNeed_polyNeed
import Theorems.hex_6d.hex_98.Thm_ThreeSum_WeightedGlobalColoredSolverNeed_polyNeed_power
import Theorems.hex_76.hex_ee.Thm_ThreeSum_TernaryColorPreludeResources_polyNeed
import Theorems.hex_61.hex_00.Thm_ThreeSum_WeightedFrontendResources_polyNeed
import Theorems.hex_16.hex_a5.Thm_ThreeSum_WeightedGlobalArenaAllocationResources_polyNeed
import Theorems.hex_83.hex_14.Thm_ThreeSum_WeightedGlobalFrontendResources_polyNeed
import Theorems.hex_68.hex_7e.Thm_ThreeSum_WeightedGlobalMomentChannelResources_polyNeed
import Theorems.hex_08.hex_5c.Thm_ThreeSum_WeightedGlobalMomentDetectorResources_polyNeed


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalColoredSolverNeed
open Light WeightedGlobalArenaLayout WeightedGlobalArenaAllocation WeightedGlobalArenaPrefixFootprints
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters LightWeightedGlobalColorPreparation
set_option maxHeartbeats 500000
set_option maxRecDepth 24000
variable {p m F : ℕ} [Fact p.Prime]
namespace ThreeSum.WeightedGlobalColoredSolverNeed
theorem _root_.solution {maps : Fin F→Weight m p} {τ cap M b K H drift scale : ℕ}
    (Alloc : Allocation maps τ cap M b K H drift scale) (hM : 1<M) (hb : 1<b) (κ : ℕ) :
    PolyNeed (fixedNeed Alloc κ) := polyNeed_power (polyNeed Alloc hM hb) κ
end ThreeSum.WeightedGlobalColoredSolverNeed
