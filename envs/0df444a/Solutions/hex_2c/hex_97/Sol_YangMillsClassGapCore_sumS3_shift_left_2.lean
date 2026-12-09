-- Prove2me | solution 2 for YangMillsClassGapCore.sumS3_shift_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:13:46.49431+00:00
-- url     : https://prove2.me/submissions/c9c80ef9-815b-421d-99ea-0c30c676d7a2

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (a : S3) (f : S3 → Int) :
    sumS3 (fun u => f (s3Mul a u)) = sumS3 f := by
  cases a
  · rfl
  all_goals (unfold sumS3; dsimp only [s3Mul]; omega)
