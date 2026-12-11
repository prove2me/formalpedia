-- Prove2me | solution 4 for CoadjointFlagSync.cs_weighted_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:46:54.759434+00:00
-- url     : https://prove2.me/submissions/70b158ae-9df8-4e59-ae0b-64163ff16066

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_26.hex_b3.Thm_CoadjointFlagSync_mul_pair_sq

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 x1 x2 : Int) :
    (D1 + D2) * (D1 * (x1 * x1) + D2 * (x2 * x2)) - (D1 * x1 + D2 * x2) * (D1 * x1 + D2 * x2)
      = D1 * D2 * ((x1 - x2) * (x1 - x2)) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h1 : D1 * (D1 * (x1 * x1)) = D1 * x1 * (D1 * x1) := by
    rw [← Int.mul_assoc D1 D1 (x1 * x1), ← mul_pair_sq D1 x1]
  have h2 : D2 * (D2 * (x2 * x2)) = D2 * x2 * (D2 * x2) := by
    rw [← Int.mul_assoc D2 D2 (x2 * x2), ← mul_pair_sq D2 x2]
  have h3 : D2 * (D1 * (x1 * x1)) = D1 * D2 * (x1 * x1) := by
    rw [← Int.mul_assoc D2 D1 (x1 * x1), Int.mul_comm D2 D1]
  have h4 : D1 * (D2 * (x2 * x2)) = D1 * D2 * (x2 * x2) := by
    rw [← Int.mul_assoc D1 D2 (x2 * x2)]
  have h5 : D1 * x1 * (D2 * x2) = D1 * D2 * (x1 * x2) := by
    rw [Int.mul_assoc D1 x1 (D2 * x2), ← Int.mul_assoc x1 D2 x2,
        Int.mul_comm x1 D2, Int.mul_assoc D2 x1 x2, ← Int.mul_assoc D1 D2 (x1 * x2)]
  have h6 : D2 * x2 * (D1 * x1) = D1 * D2 * (x1 * x2) := by
    rw [Int.mul_comm (D2 * x2) (D1 * x1), h5]
  have h7 : D1 * D2 * (x2 * x1) = D1 * D2 * (x1 * x2) := by
    rw [Int.mul_comm x2 x1]
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega
