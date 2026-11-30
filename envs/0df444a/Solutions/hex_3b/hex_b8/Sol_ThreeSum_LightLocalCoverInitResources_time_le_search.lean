-- Prove2me | solution 1 for ThreeSum.LightLocalCoverInitResources.time_le_search
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:58:03.655845+00:00
-- url     : https://prove2.me/submissions/024a7338-686c-4113-8727-52f00713c4be

import Definitions.hex_19.hex_8f.Def_Submission_ThreeSum_LightLocalCoverInit
import Definitions.hex_5d.hex_6f.Def_Submission_ThreeSum_LightLocalCoverResources
import Definitions.hex_e0.hex_6e.Def_Submission_ThreeSum_LightLocalCoverInitResources
import Theorems.hex_eb.hex_d7.Thm_ThreeSum_LightLocalCoverInitResources_time_bound
import Theorems.hex_e2.hex_19.Thm_ThreeSum_LightLocalCoverInitResources_envelope_le_search
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_90.hex_c0.Thm_ThreeSum_LightLocalCounts_time_bound
import Theorems.hex_d5.hex_ea.Thm_ThreeSum_LightLocalCoverResources_envelope_le_search
import Theorems.hex_4b.hex_2a.Thm_ThreeSum_LightLocalCoverResources_time_bound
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
import Theorems.hex_ad.hex_6e.Thm_ThreeSum_LocalParameterBounds_envelope_le_search
import Definitions.hex_6a.hex_e6.Def_WeightedCache3SUM_Alias_e3ac3137889c3add


set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverInitResources
open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
open LightLocalCoverLayout
set_option maxHeartbeats 1500000
namespace ThreeSum.LightLocalCoverInitResources
theorem _root_.solution {n : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    LightLocalCoverInit.time (Scales.microHalf (Scales.inputBits n)) ≤ Scales.localSearch 5000000 n :=
  (time_bound _).trans (envelope_le_search hh)
end ThreeSum.LightLocalCoverInitResources
