-- Prove2me | solution 2 for YangMillsClassGapCore.sumS3_shift_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:14:18.955824+00:00
-- url     : https://prove2.me/submissions/9ddb2243-67f7-42d2-a3e4-81d9854115c7

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (b : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul u b)) = sumS3 f := by
  cases b
  · rfl
  all_goals (unfold sumS3; dsimp only [s3Mul]; omega)
