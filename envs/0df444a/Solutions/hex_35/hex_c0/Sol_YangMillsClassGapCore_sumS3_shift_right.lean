-- Prove2me | solution 1 for YangMillsClassGapCore.sumS3_shift_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:20.071366+00:00
-- url     : https://prove2.me/submissions/ca454757-030f-4d41-8775-24035d63ab60

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (b : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul u b)) = sumS3 f := by
  cases b <;> simp only [sumS3, s3Mul] <;> omega
