-- Prove2me | solution 1 for NonPerronKyFan.mohar_improvement_all_k_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:37:01.618411+00:00
-- url     : https://prove2.me/submissions/40381415-54e9-4511-a346-86f498b95e75

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (k : Int) (hk : 2 ≤ k) :
    (k + 1) * (k + 1) * k - (k - 1) * (k - 1) * (k + 2)
      = 2 * k * k + 4 * k - 2 ∧
    0 < 2 * k * k + 4 * k - 2 := by
  have h1 : (k + 1) * (k + 1) * k = k * k * k + 2 * k * k + k := by
    have s1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    rw [s1, Int.add_mul, Int.add_mul, Int.one_mul]
  have h2 : (k - 1) * (k - 1) * (k + 2) = k * k * k - 3 * k + 2 := by
    have s2 : (k - 1) * (k - 1) = k * k - 2 * k + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [s2, Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul,
        Int.add_mul, Int.sub_mul, Int.one_mul]
    have m1 : k * k * 2 = 2 * k * k := by
      rw [Int.mul_comm (k * k) 2, ← Int.mul_assoc]
    have m2 : 2 * k * 2 = 4 * k := by
      rw [Int.mul_comm (2 * k) 2, ← Int.mul_assoc]; rfl
    rw [m1, m2]; omega
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; omega
  · have hkk : 4 ≤ k * k := by
      have hge : 2 * 2 ≤ k * k := Int.mul_le_mul hk hk (by decide) (by omega)
      omega
    have h2kk : 8 ≤ 2 * k * k := by
      rw [Int.mul_assoc 2 k k]; omega
    omega
