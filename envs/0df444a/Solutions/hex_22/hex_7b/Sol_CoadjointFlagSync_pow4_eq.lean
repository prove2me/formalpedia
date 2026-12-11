-- Prove2me | solution 1 for CoadjointFlagSync.pow4_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:57:47.524678+00:00
-- url     : https://prove2.me/submissions/0c7bcdc3-31c9-4b13-805a-b6cbca6d2f7e

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (x : Int) : x ^ 4 = (x * x) * (x * x) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
