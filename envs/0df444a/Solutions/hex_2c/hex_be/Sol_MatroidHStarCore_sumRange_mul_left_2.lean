-- Prove2me | solution 2 for MatroidHStarCore.sumRange_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:36:18.151268+00:00
-- url     : https://prove2.me/submissions/7b10464e-eef8-4485-8e28-d1ac43c1f360

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Int.mul_add]
