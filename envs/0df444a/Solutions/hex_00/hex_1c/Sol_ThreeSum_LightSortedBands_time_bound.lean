-- Prove2me | solution 1 for ThreeSum.LightSortedBands.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:44:36.813358+00:00
-- url     : https://prove2.me/submissions/65771308-1210-4449-b9ee-dd51b6c24cce

import Definitions.hex_f5.hex_e3.Def_Submission_ThreeSum_LightNormalize
import Definitions.hex_f1.hex_97.Def_Submission_ThreeSum_LightBandPartition
import Definitions.hex_8a.hex_8e.Def_Submission_ThreeSum_LightBandEnumeration
import Definitions.hex_6f.hex_1c.Def_Submission_ThreeSum_LightSortedBands
import Theorems.hex_5f.hex_9d.Thm_ThreeSum_LightBandEnumeration_time_bound
import Theorems.hex_42.hex_0f.Thm_ThreeSum_LightBandPartition_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_e6.hex_54.Thm_ThreeSum_LightNormalize_time_bound
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.LightSortedBands
open Light ThreeSum.BandPartition
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightSortedBands
theorem _root_.solution (n : ℕ) : time n ≤ 700*(n+1)*(Nat.clog 2 n+1) := by
  have h := LightNormalize.time_bound n
  unfold time
  nlinarith [Nat.zero_le (n*Nat.clog 2 n)]
end ThreeSum.LightSortedBands
