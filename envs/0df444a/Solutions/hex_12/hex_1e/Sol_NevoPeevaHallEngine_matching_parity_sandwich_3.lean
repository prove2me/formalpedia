-- Prove2me | solution 3 for NevoPeevaHallEngine.matching_parity_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:45.45588+00:00
-- url     : https://prove2.me/submissions/cb85ec93-edc4-4982-b587-47b174c874e8

import Mathlib
import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine
theorem solution (n ν : Nat) (μ : Int)
    (hlo : -μ ≤ (n : Int) - 2 * (ν : Int))
    (hhi : (n : Int) - 2 * (ν : Int) ≤ -μ + 1) :
    (ν : Int) = ((n : Int) + μ) / 2 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
