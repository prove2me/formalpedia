-- Prove2me | solution 2 for CoadjointFlagSync.quantitative_strict_saddle_sq_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:51:18.968038+00:00
-- url     : https://prove2.me/submissions/d5af6aa4-3c75-4c1b-93b8-e07086f93f8b

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (a b c : Int) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]
