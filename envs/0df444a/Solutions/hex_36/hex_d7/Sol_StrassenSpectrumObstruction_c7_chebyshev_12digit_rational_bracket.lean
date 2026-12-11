-- Prove2me | solution 1 for StrassenSpectrumObstruction.c7_chebyshev_12digit_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:47:20.876019+00:00
-- url     : https://prove2.me/submissions/e48d07dd-dcc2-4d4b-a96c-bc4f939fa70f

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_97.hex_3c.Thm_StrassenSpectrumObstruction_mul_reassoc4

open StrassenSpectrumObstruction

theorem solution :
    cheb7Num 900968867902 1000000000000 < 0 ∧
    0 < cheb7Num 900968867903 1000000000000 ∧
    (∀ a b : Int, 0 < b → 9 * b ≤ 10 * a → 0 < 24 * a ^ 2 - 8 * a * b - 4 * b ^ 2) ∧
    (∀ a1 b1 a2 b2 : Int, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a1 * b2 < a2 * b1 → (7 * a1) * (b2 + a2) < (7 * a2) * (b1 + a1)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro a b hb hab
    let d : Int := 10 * a - 9 * b
    have hd : 0 ≤ d := by omega
    have h10a : 10 * a = 9 * b + d := by omega
    have hident : 100 * (24 * a ^ 2 - 8 * a * b - 4 * b ^ 2) =
        24 * (10 * a) ^ 2 - 80 * ((10 * a) * b) - 400 * (b * b) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h10 : (10 * a) * (10 * a) = 100 * (a * a) := by rw [mul_reassoc4]; rfl
      have h80 : 80 * ((10 * a) * b) = 800 * (a * b) := by
        rw [Int.mul_assoc 10 a b, ← Int.mul_assoc 80 10 (a * b)]; rfl
      have hL1 : 100 * (24 * (a * a)) = 24 * (100 * (a * a)) := by
        rw [← Int.mul_assoc, Int.mul_comm 100 24, Int.mul_assoc]
      have hL2 : 100 * (8 * a * b) = 800 * (a * b) := by
        rw [Int.mul_assoc 8 a b, ← Int.mul_assoc 100 8 (a * b)]; rfl
      have hL3 : 100 * (4 * (b * b)) = 400 * (b * b) := by rw [← Int.mul_assoc]; rfl
      rw [h10, h80, Int.mul_sub, Int.mul_sub, hL1, hL2, hL3]
    rw [h10a] at hident
    have hexp : 24 * (9 * b + d) ^ 2 - 80 * ((9 * b + d) * b) - 400 * (b * b) =
        824 * (b * b) + 352 * (b * d) + 24 * (d * d) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hsq : (9 * b + d) * (9 * b + d) = 81 * (b * b) + 18 * (b * d) + d * d := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, mul_reassoc4]
        have hdb : d * (9 * b) = 9 * (b * d) := by rw [Int.mul_comm d (9 * b), Int.mul_assoc]
        have hbd : (9 * b) * d = 9 * (b * d) := by rw [Int.mul_assoc]
        have h81 : (9 * 9 : Int) = 81 := rfl
        rw [hdb, hbd, h81]; omega
      have hlin : (9 * b + d) * b = 9 * (b * b) + b * d := by
        rw [Int.add_mul, Int.mul_assoc, Int.mul_comm d b]
      have c1 : (24 * 81 : Int) = 1944 := rfl
      have c2 : (24 * 18 : Int) = 432 := rfl
      have c3 : (80 * 9 : Int) = 720 := rfl
      rw [hsq, hlin, Int.mul_add, Int.mul_add, Int.mul_add,
          ← Int.mul_assoc 24 81, ← Int.mul_assoc 24 18, ← Int.mul_assoc 80 9, c1, c2, c3]
      omega
    have hb1 : 1 ≤ b := by omega
    have hb2 : 1 ≤ b * b := Int.mul_le_mul hb1 hb1 (by omega) (by omega)
    have hbd : 0 ≤ b * d := Int.mul_nonneg (by omega) hd
    have hd2 : 0 ≤ d * d := Int.mul_nonneg hd hd
    omega
  · intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hlt
    rw [Int.mul_add, Int.mul_add]
    have h1 : (7 * a1) * b2 < (7 * a2) * b1 := by
      rw [Int.mul_assoc, Int.mul_assoc]
      exact Int.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : (7 * a1) * a2 = (7 * a2) * a1 := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a1 a2]
    omega
