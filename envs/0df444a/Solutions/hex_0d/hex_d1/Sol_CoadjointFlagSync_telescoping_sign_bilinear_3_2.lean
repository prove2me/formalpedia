-- Prove2me | solution 2 for CoadjointFlagSync.telescoping_sign_bilinear_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:49:03.03949+00:00
-- url     : https://prove2.me/submissions/bcea3dbd-b839-4d8a-b5fd-0231bef44551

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
  dsimp only
  have h1 : D1 + D2 - D2 = D1 := by omega
  have h2 : D1 + D2 - 0 = D1 + D2 := by omega
  have h3 : D2 - 0 = D2 := by omega
  rw [h1, h2, h3]
  have c : D2 * D1 = D1 * D2 := Int.mul_comm D2 D1
  simp only [Int.mul_add, Int.add_mul, c]
  omega
