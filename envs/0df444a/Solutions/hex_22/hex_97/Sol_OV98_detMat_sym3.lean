-- Prove2me | solution 1 for OV98.detMat_sym3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:53:19.331382+00:00
-- url     : https://prove2.me/submissions/7d3aec0a-12ad-4c71-897a-889cd2311771

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (d1 d2 d3 x y z : Int) :
    detMat 3 (sym3 d1 d2 d3 x y z) =
    d1 * d2 * d3 - d1 * (z * z) - d2 * (y * y) - d3 * (x * x) + 2 * (x * y * z) := by
  simp only [detMat, sumRange, minor, sym3]
  have hred :
      d1 * (d2 * d3 + -(z * z)) + (-(x * (x * d3 + -(z * y))) + y * (x * z + -(d2 * y))) =
      d1 * d2 * d3 - d1 * (z * z) - d2 * (y * y) - d3 * (x * x) + 2 * (x * y * z) := by
    have c1 : d1 * (d2 * d3 + -(z * z)) = d1 * d2 * d3 - d1 * (z * z) := by
      rw [Int.mul_add, Int.mul_neg, Int.mul_assoc]; omega
    have c2 : -(x * (x * d3 + -(z * y))) = -(d3 * (x * x)) + x * y * z := by
      rw [Int.mul_add, Int.mul_neg]
      have a1 : x * (x * d3) = d3 * (x * x) := by rw [Int.mul_comm x (x * d3), Int.mul_comm x d3, Int.mul_assoc]
      have a2 : x * (z * y) = x * y * z := by rw [Int.mul_comm z y, Int.mul_assoc]
      rw [a1, a2]; omega
    have c3 : y * (x * z + -(d2 * y)) = x * y * z - d2 * (y * y) := by
      rw [Int.mul_add, Int.mul_neg]
      have a1 : y * (x * z) = x * y * z := by rw [Int.mul_left_comm y x z, Int.mul_assoc]
      have a2 : y * (d2 * y) = d2 * (y * y) := by rw [Int.mul_left_comm y d2 y]
      rw [a1, a2]; omega
    rw [c1, c2, c3]
    omega
  simpa [Int.neg_mul] using hred
