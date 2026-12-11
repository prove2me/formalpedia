-- Prove2me | solution 2 for StrassenSpectrumObstruction.naive_cubic_divergence_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:45:49.775257+00:00
-- url     : https://prove2.me/submissions/44342231-5bdf-43e0-9b8d-99c063020f34

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_97.hex_3c.Thm_StrassenSpectrumObstruction_mul_reassoc4

open StrassenSpectrumObstruction

theorem solution (m : Int) :
    (2 * m + 1) ^ 3 - 27 * m ^ 2 = (m - 1) ^ 2 * (8 * m + 1) ∧
    (2 ≤ m → 27 * m ^ 2 < (2 * m + 1) ^ 3) := by
  have hid : (2 * m + 1) ^ 3 - 27 * m ^ 2 = (m - 1) ^ 2 * (8 * m + 1) := by
    have hL : (2 * m + 1) ^ 3 = 8 * (m * m * m) + 12 * (m * m) + 6 * m + 1 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hsq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, mul_reassoc4]
        omega
      rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_one]
      have a1 : (4 * (m * m)) * (2 * m) = 8 * (m * m * m) := by rw [mul_reassoc4]; rfl
      have a2 : (4 * m) * (2 * m) = 8 * (m * m) := by rw [mul_reassoc4]; rfl
      rw [a1, a2, Int.one_mul]
      omega
    have hR : (m - 1) ^ 2 * (8 * m + 1) = 8 * (m * m * m) - 15 * (m * m) + 6 * m + 1 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hs : (m - 1) * (m - 1) = m * m - 2 * m + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      rw [hs, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have b1 : (m * m) * (8 * m) = 8 * (m * m * m) := by
        rw [Int.mul_comm (m * m) (8 * m), Int.mul_assoc, Int.mul_comm m (m * m)]
      have b2 : (2 * m) * (8 * m) = 16 * (m * m) := by rw [mul_reassoc4]; rfl
      rw [b1, b2]
      omega
    have hm2 : 27 * m ^ 2 = 27 * (m * m) := by simp [Int.pow_succ, Int.pow_zero]
    rw [hL, hR, hm2]
    omega
  refine ⟨hid, fun hm => ?_⟩
  have h1 : 1 ≤ m - 1 := by omega
  have hsq : 1 ≤ (m - 1) ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.mul_le_mul h1 h1 (by omega) (by omega)
  have h2 : 17 ≤ 8 * m + 1 := by omega
  have hprod : 17 ≤ (m - 1) ^ 2 * (8 * m + 1) := by
    have := Int.mul_le_mul hsq h2 (by omega) (by omega)
    omega
  omega
