-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixFootprints.prefixCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T21:11:07.49978+00:00
-- url     : https://prove2.me/submissions/76596d91-1fe3-48e7-a3f3-31cc83b70681

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_69.hex_31.Def_Submission_Weighted_Global_LightTernaryDimensionsBudget
import Definitions.hex_38.hex_e1.Def_Submission_ThreeSum_LightTernaryInitialBudgets
import Definitions.hex_7d.hex_8d.Def_Submission_Weighted_Global_TernaryMomentWeightBounds
import Definitions.hex_51.hex_d3.Def_Submission_Weighted_Global_TernaryArenaCapacity
import Definitions.hex_71.hex_b6.Def_Submission_ThreeSum_LightTernaryPairedPotential
import Definitions.hex_c5.hex_c7.Def_Submission_Weighted_Global_TernaryMomentChannelResources
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_a5.hex_a5.Def_Submission_Weighted_Global_TernaryArenaPrefixFootprints
import Theorems.hex_47.hex_0a.Thm_ThreeSum_WeightedGlobalArenaPrefixFootprints_Uniform_mono
import Theorems.hex_23.hex_78.Thm_ThreeSum_WeightedGlobalArenaPrefixFootprints_inputN
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_11.hex_cf.Thm_Light_Need_Ok_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_37.hex_d6.Thm_Light_SolvedIn_mono
import Theorems.hex_af.hex_24.Thm_ThreeSum_LightWeightedGlobalDimensions_r_le
import Theorems.hex_f4.hex_94.Thm_ThreeSum_StageBounds_PowerBound_pow


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
attribute [local semireducible] Uniform

namespace ThreeSum.WeightedGlobalArenaPrefixFootprints
theorem _root_.solution {M : ℕ} (hM : 1<M) : Uniform M (fun _ _ j=>j) := by
  refine (inputN M |>.pow 2).mono ?_
  intro n U j hj
  exact hj.trans (LightWeightedGlobalDimensions.r_le hM n)
end ThreeSum.WeightedGlobalArenaPrefixFootprints
