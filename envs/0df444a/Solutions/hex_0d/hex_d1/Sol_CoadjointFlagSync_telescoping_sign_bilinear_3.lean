-- Prove2me | solution 1 for CoadjointFlagSync.telescoping_sign_bilinear_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:47:28.755208+00:00
-- url     : https://prove2.me/submissions/70308700-ac41-452d-b9b7-ae4316e7217d

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution
    (D1 D2 b12 b13 b21 b22 b23 b31 b32 : Int) :
    let l1 := D1 + D2
    let l2 := D2
    let l3 := (0 : Int)
    let lhs :=
      (l1 - l2) * (l1 - l2) * (b12 * b21) +
      (l1 - l2) * (l1 - l3) * (b13 * b21) +
      (l1 - l2) * (l2 - l3) * (b13 * b22) +
      (l1 - l3) * (l1 - l2) * (b12 * b31) +
      (l1 - l3) * (l1 - l3) * (b13 * b31) +
      (l1 - l3) * (l2 - l3) * (b13 * b32) +
      (l2 - l3) * (l1 - l2) * (b22 * b31) +
      (l2 - l3) * (l1 - l3) * (b23 * b31) +
      (l2 - l3) * (l2 - l3) * (b23 * b32)
    let rhs :=
      D1 * D1 * ((b12 + b13) * (b21 + b31)) +
      D1 * D2 * (b13 * (b21 + b22 + b31 + b32)) +
      D2 * D1 * ((b12 + b13 + b22 + b23) * b31) +
      D2 * D2 * ((b13 + b23) * (b31 + b32))
    lhs = rhs := by
  intro l1 l2 l3 lhs rhs; simp only [lhs, rhs, l1, l2, l3]; ring
