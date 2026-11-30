-- Prove2me | solution 1 for ThreeSum.LightLocalCoverSchedule.rightCount_candidateAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:53:03.048776+00:00
-- url     : https://prove2.me/submissions/8649bd63-311e-4361-8892-5922cab0edd8

import Definitions.hex_5f.hex_f7.Def_Submission_ThreeSum_LightLocalCoverTransport
import Definitions.hex_5e.hex_d8.Def_Submission_ThreeSum_LocalCoverMatrix
import Definitions.hex_15.hex_95.Def_Submission_ThreeSum_WeightEnumeration
import Definitions.hex_e3.hex_6d.Def_Submission_ThreeSum_LightCoverGreedy
import Definitions.hex_c3.hex_eb.Def_Submission_ThreeSum_LightLocalCoverSchedule
import Theorems.hex_38.hex_7e.Thm_ThreeSum_LightLocalCoverSchedule_candidateAt_mapAt
import Theorems.hex_a0.hex_bf.Thm_ThreeSum_LocalMaskHashes_right_count


set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverSchedule
open Finset LocalHashMoments LocalCoverBounds GlobalEncoding
namespace ThreeSum.LightLocalCoverSchedule
theorem _root_.solution (h : ℕ) (s : Occurrence h) {r : ℕ} (hr : r < localPrime h) :
    LocalCoverMatrix.rightCount (candidate h (candidateAt h s)) h r =
      HashFamily.bucketSize (LocalGraph.rightVertices (512*h) h) (mapAt h s) (r : LocalField h) := by
  unfold LocalCoverMatrix.rightCount
  rw [LocalMaskHashes.right_count _ hr,candidateAt_mapAt]
end ThreeSum.LightLocalCoverSchedule
