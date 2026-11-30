-- Prove2me | solution 1 for ThreeSum.LightLocalCoverResources.depth_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:49:12.656541+00:00
-- url     : https://prove2.me/submissions/51dd556b-639b-4a6f-8048-f563e5b64430

import Definitions.hex_8e.hex_d1.Def_Submission_ThreeSum_LightLocalCoverSetup
import Definitions.hex_67.hex_f8.Def_Submission_ThreeSum_LightLocalCoverCost
import Definitions.hex_c7.hex_1e.Def_Submission_ThreeSum_LightLocalCoverMagnitude
import Definitions.hex_5d.hex_6f.Def_Submission_ThreeSum_LightLocalCoverResources
import Theorems.hex_4b.hex_2a.Thm_ThreeSum_LightLocalCoverResources_time_bound
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_90.hex_c0.Thm_ThreeSum_LightLocalCounts_time_bound
import Theorems.hex_dc.hex_c7.Thm_ThreeSum_LightLocalCoverRow_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_de.hex_9c.Thm_ThreeSum_LightPairFlags_time_bound
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Definitions.hex_ac.hex_42.Def_WeightedCache3SUM_Alias_ea9db4f154655ba6
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_9e.hex_4a.Thm_ThreeSum_LightWeightDecode_time_bound
import Theorems.hex_ba.hex_13.Thm_ThreeSum_LightWeightGather_time_bound
import Definitions.hex_6a.hex_e6.Def_WeightedCache3SUM_Alias_e3ac3137889c3add


set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverResources
open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout LightLocalCoverMagnitude
set_option maxHeartbeats 1800000
namespace ThreeSum.LightLocalCoverResources
theorem _root_.solution (h : ℕ) : 512*h+8 ≤ envelope h := by
  have ht : 512*h+8 ≤ LightLocalCoverSetup.time h := by
    unfold LightLocalCoverSetup.time LightNatPower.time
    omega
  exact ht.trans (time_bound h)
end ThreeSum.LightLocalCoverResources
