-- Prove2me | solution 2 for YangMillsClassGapCore.s3Mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:12:05.102508+00:00
-- url     : https://prove2.me/submissions/625023d2-8279-47b2-9b19-dbb6a80f86a7

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (a b c : S3) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) :=
  s3Group.mul_assoc a b c
