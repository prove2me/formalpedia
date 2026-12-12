-- Prove2me | solution 1 for MatroidHStarCore.sumRange_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:35:14.198956+00:00
-- url     : https://prove2.me/submissions/8bec4679-d328-438c-a715-2dcc094ddc0b

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore
theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange]; rw [ih]; simp [Int.add_mul, Int.mul_add]
