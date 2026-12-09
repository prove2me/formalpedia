-- Prove2me | solution 1 for YangMillsClassGapCore.s3_character_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:36:16.679212+00:00
-- url     : https://prove2.me/submissions/e4e68522-2adf-446c-8eae-2eb40e5fc68e

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (i j : S3Irrep) :
    sumS3 (fun g => s3Chi i g * s3Chi j g) = if i = j then 6 else 0 := by
  cases i <;> cases j <;> decide
