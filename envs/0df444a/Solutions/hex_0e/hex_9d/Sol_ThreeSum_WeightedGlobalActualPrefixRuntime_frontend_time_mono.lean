-- Prove2me | solution 1 for ThreeSum.WeightedGlobalActualPrefixRuntime.frontend_time_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:23:23.738594+00:00
-- url     : https://prove2.me/submissions/bc1106ff-efb8-4907-b20c-a152c3f2599a

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Definitions.hex_a6.hex_c5.Def_Submission_ThreeSum_TernaryWantedDictionaryFiber
import Definitions.hex_a2.hex_52.Def_Submission_Weighted_Global_TernaryArenaQueryTime
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_52.hex_cc.Def_Submission_Weighted_Global_TernaryMomentReporterBudget
import Definitions.hex_40.hex_a6.Def_Submission_Weighted_Global_LightTernarySeedControllerBudget
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_45.hex_6d.Def_Submission_Weighted_Global_TernarySignedPreparationBudget
import Definitions.hex_13.hex_bf.Def_Submission_Weighted_Global_TernaryExtensionBudget
import Definitions.hex_d1.hex_5b.Def_Submission_Weighted_Global_TernaryActualPrefixRuntime

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualPrefixRuntime
open Light Real Filter Asymptotics
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend
open WeightedGlobalEntropyRates WeightedGlobalDimensionBounds WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace ThreeSum.WeightedGlobalActualPrefixRuntime
theorem _root_.solution (groups N L bank count s t : ℕ) (h : s≤t) :
    LightWeightedCountFrontend.time groups N L bank count s≤
      LightWeightedCountFrontend.time groups N L bank count t :=by
  unfold LightWeightedCountFrontend.time LightWeightedWantedRows.time LightWeightedWantedRowDispatch.time
  gcongr
end ThreeSum.WeightedGlobalActualPrefixRuntime
