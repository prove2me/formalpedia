-- Prove2me | solution 1 for YangMillsClassGapCore.sumS3_shift_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:18.503567+00:00
-- url     : https://prove2.me/submissions/656ef777-590d-4905-92b4-a013b8cee281

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (a : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul a u)) = sumS3 f := by
  cases a <;> simp only [sumS3, s3Mul] <;> omega
