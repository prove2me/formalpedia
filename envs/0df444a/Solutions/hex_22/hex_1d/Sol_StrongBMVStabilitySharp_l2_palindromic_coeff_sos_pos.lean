-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_palindromic_coeff_sos_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:48:29.841475+00:00
-- url     : https://prove2.me/submissions/63ecb0f3-5037-4dbf-a97d-d6c511cacda2

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_37.hex_85.Thm_StrongBMVStabilitySharp_sq_nonneg

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) (hm : m >= 0) (hk : k >= 0) :
    4 * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)
      = (2 * k - 5 * m) * (2 * k - 5 * m) + 15 * ((m - 2) * (m - 2)) + 20 * m + 36 * k + 20 ∧
    k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20 >= 5 := by
  have heq : 4 * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)
      = (2 * k - 5 * m) * (2 * k - 5 * m) + 15 * ((m - 2) * (m - 2)) + 20 * m + 36 * k + 20 := by
    have s1 : (2 * k - 5 * m) * (2 * k - 5 * m) = 4 * (k * k) - 20 * (k * m) + 25 * (m * m) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : 2 * k * (2 * k) = 4 * (k * k) := by
        calc 2 * k * (2 * k) = 2 * (k * (2 * k)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (k * k)) := by rw [Int.mul_left_comm k 2 k]
        _ = 4 * (k * k) := by rw [← Int.mul_assoc]; rfl
      have a2 : 2 * k * (5 * m) = 10 * (k * m) := by
        calc 2 * k * (5 * m) = 2 * (k * (5 * m)) := Int.mul_assoc _ _ _
        _ = 2 * (5 * (k * m)) := by rw [Int.mul_left_comm k 5 m]
        _ = 10 * (k * m) := by rw [← Int.mul_assoc]; rfl
      have a3 : 5 * m * (2 * k) = 10 * (k * m) := by
        calc 5 * m * (2 * k) = 5 * (m * (2 * k)) := Int.mul_assoc _ _ _
        _ = 5 * (2 * (m * k)) := by rw [Int.mul_left_comm m 2 k]
        _ = 10 * (m * k) := by rw [← Int.mul_assoc]; rfl
        _ = 10 * (k * m) := by rw [Int.mul_comm m k]
      have a4 : 5 * m * (5 * m) = 25 * (m * m) := by
        calc 5 * m * (5 * m) = 5 * (m * (5 * m)) := Int.mul_assoc _ _ _
        _ = 5 * (5 * (m * m)) := by rw [Int.mul_left_comm m 5 m]
        _ = 25 * (m * m) := by rw [← Int.mul_assoc]; rfl
      omega
    have s2 : (m - 2) * (m - 2) = m * m - 4 * m + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hkm : 5 * k * m = 5 * (k * m) := Int.mul_assoc 5 k m
    rw [s1, s2, hkm]
    omega
  refine ⟨heq, ?_⟩
  have sq1 := sq_nonneg (2 * k - 5 * m)
  have sq2 := sq_nonneg (m - 2)
  omega
