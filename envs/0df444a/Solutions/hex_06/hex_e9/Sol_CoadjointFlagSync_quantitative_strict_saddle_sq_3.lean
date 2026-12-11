-- Prove2me | solution 1 for CoadjointFlagSync.quantitative_strict_saddle_sq_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:26:49.443664+00:00
-- url     : https://prove2.me/submissions/2399fca6-30f3-4745-81eb-1211e189e4e5

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (a b c : Int) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
