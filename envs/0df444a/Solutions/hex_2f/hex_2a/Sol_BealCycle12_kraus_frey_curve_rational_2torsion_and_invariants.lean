-- Prove2me | solution 1 for BealCycle12.kraus_frey_curve_rational_2torsion_and_invariants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:48:04.688838+00:00
-- url     : https://prove2.me/submissions/b8bc1bc4-ab10-4582-9ba4-eab0dc0ea2c1

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution (a b : Int) :
    (a - b) ^ 3 + 3 * a * b * (a - b) + (b ^ 3 - a ^ 3) = 0 ∧
    (-3 * (a - b)) ^ 3 + 27 * a * b * (-3 * (a - b)) - 27 * (b ^ 3 - a ^ 3) = 0 ∧
    -16 * (4 * (3 * a * b) ^ 3 + 27 * (b ^ 3 - a ^ 3) ^ 2) = -432 * (a ^ 3 + b ^ 3) ^ 2 ∧
    (-48 * (3 * a * b)) ^ 3 = -432 * (6912 * a ^ 3 * b ^ 3) := by
  have hcubic : (a - b) ^ 3 + 3 * a * b * (a - b) + (b ^ 3 - a ^ 3) = 0 := by
    have h1 : (a - b) ^ 3 = (a - b) * (a - b) * (a - b) := by
      simp [Int.pow_succ]
    have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h3 : (a - b) ^ 3 = a * a * a - 3 * (a * a * b) + 3 * (a * b * b) - b * b * b := by
      rw [h1, h2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul,
          Int.add_mul, Int.sub_mul, Int.sub_mul]
      have c1 : b * a = a * b := Int.mul_comm b a
      have c2 : a * b * a = a * a * b := by rw [Int.mul_assoc, Int.mul_comm b a, ← Int.mul_assoc]
      have c3 : b * a * a = a * a * b := by rw [c1, c2]
      have c4 : b * b * a = a * b * b := by rw [Int.mul_comm (b * b) a, ← Int.mul_assoc]
      have c5 : b * a * b = a * b * b := by rw [c1]
      rw [c2, c3, c4, c5]
      omega
    have h4 : 3 * a * b * (a - b) = 3 * (a * a * b) - 3 * (a * b * b) := by
      rw [Int.mul_sub]
      have d1 : 3 * a * b * a = 3 * (a * a * b) := by
        rw [Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) a, Int.mul_assoc a b a, Int.mul_comm b a, ← Int.mul_assoc a a b]
      have d2 : 3 * a * b * b = 3 * (a * b * b) := by
        rw [Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) b]
      rw [d1, d2]
    have ha3 : a ^ 3 = a * a * a := by simp [Int.pow_succ]
    have hb3 : b ^ 3 = b * b * b := by simp [Int.pow_succ]
    rw [h3, h4, ha3, hb3]
    omega
  refine ⟨hcubic, ?_, ?_, ?_⟩
  · have ht1 : (-3 * (a - b)) ^ 3 = -27 * (a - b) ^ 3 := by
      rw [Int.mul_pow]
      have : (-3 : Int) ^ 3 = -27 := by decide
      rw [this]
    have ht2 : 27 * a * b * (-3 * (a - b)) = -27 * (3 * a * b * (a - b)) := by
      calc
        27 * a * b * (-3 * (a - b)) = 27 * (a * b) * (-3 * (a - b)) := by rw [Int.mul_assoc 27 a b]
        _ = (27 * -3) * ((a * b) * (a - b)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a * b) (-3) (a - b), ← Int.mul_assoc]
        _ = (-27 * 3) * ((a * b) * (a - b)) := by rfl
        _ = -27 * (3 * a * b * (a - b)) := by rw [Int.mul_assoc (-27) 3, Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) (a - b)]
    rw [ht1, ht2]
    omega
  · have hA : (3 * a * b) ^ 3 = 27 * (a ^ 3 * b ^ 3) := by
      rw [Int.mul_assoc 3 a b, Int.mul_pow, Int.mul_pow]
      rfl
    have hB : (b ^ 3 - a ^ 3) ^ 2 = b ^ 3 * b ^ 3 - 2 * (a ^ 3 * b ^ 3) + a ^ 3 * a ^ 3 := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : b ^ 3 * a ^ 3 = a ^ 3 * b ^ 3 := Int.mul_comm (b ^ 3) (a ^ 3)
      rw [this]; omega
    have hC : (a ^ 3 + b ^ 3) ^ 2 = a ^ 3 * a ^ 3 + 2 * (a ^ 3 * b ^ 3) + b ^ 3 * b ^ 3 := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have : b ^ 3 * a ^ 3 = a ^ 3 * b ^ 3 := Int.mul_comm (b ^ 3) (a ^ 3)
      rw [this]; omega
    rw [hA, hB, hC]
    omega
  · rw [Int.mul_assoc 3 a b, ← Int.mul_assoc (-48) 3 (a * b), Int.mul_pow, Int.mul_pow, Int.mul_pow]
    have hc : (-48 : Int) ^ 3 * 3 ^ 3 = -432 * 6912 := by decide
    rw [hc, Int.mul_assoc (-432) 6912, ← Int.mul_assoc 6912 (a ^ 3) (b ^ 3)]
