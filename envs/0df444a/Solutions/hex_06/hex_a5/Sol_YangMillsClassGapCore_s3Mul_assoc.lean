-- Prove2me | solution 1 for YangMillsClassGapCore.s3Mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:16.882238+00:00
-- url     : https://prove2.me/submissions/a643c64c-acb5-4c45-9bb1-a880aec30b5d

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (a b c : S3) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
