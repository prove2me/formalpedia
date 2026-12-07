-- Prove2me | solution 2 for ThreeSum.LightSourceBucketOriginal.program_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:38.436+00:00
-- url     : https://prove2.me/submissions/28b527a4-fd0e-420d-bcf0-daf144cb5dce

import Definitions.hex_89.hex_55.Def_Submission_ThreeSum_LightSourceBucketFromHistogram
import Definitions.hex_04.hex_2f.Def_Submission_ThreeSum_LightSourceHistogram
import Definitions.hex_8c.hex_28.Def_Submission_ThreeSum_LightSourceBucketOriginal
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBucketOriginal
open Light SourceBuckets LightHistogram
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution : program.length = 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
