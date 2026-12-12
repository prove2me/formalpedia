-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_palindromic_decomp_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:47:16.792829+00:00
-- url     : https://prove2.me/submissions/b4f28ed7-044d-41d1-b1ec-021191099028

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) :
    aNum m k + bNum m k + binom5Num k = dNum m k := by
  unfold aNum bNum binom5Num dNum
  generalize (k + 1) * (k + 2) * (k + 3) = P
  have h1 : P * (k + 4) * (5 * m - 5 - k) = P * ((k + 4) * (5 * m - 5 - k)) := Int.mul_assoc _ _ _
  have h2 : P * (k + 4) * (k + 5) = P * ((k + 4) * (k + 5)) := Int.mul_assoc _ _ _
  rw [h1, h2, ← Int.mul_add, ← Int.mul_add]
  congr 1
  have e1 : (k + 4) * (5 * m - 5 - k) + (k + 4) * (k + 5) = (k + 4) * (5 * m) := by
    rw [← Int.mul_add]
    congr 1; omega
  have e2 : (k + 4) * (5 * m) = 5 * (k * m) + 20 * m := by
    rw [Int.add_mul, Int.mul_left_comm k 5 m]; omega
  have e3 : 10 * k * m = 10 * (k * m) := Int.mul_assoc 10 k m
  have e4 : 5 * k * m = 5 * (k * m) := Int.mul_assoc 5 k m
  rw [Int.add_assoc _ ((k + 4) * (5 * m - 5 - k)) ((k + 4) * (k + 5)), e1, e2, e3, e4]
  omega
