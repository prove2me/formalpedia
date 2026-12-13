-- Prove2me | solution 2 for NonTracialAsymmetricBsm.thm12_ising_q2_universal_criticality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:58.597163+00:00
-- url     : https://prove2.me/submissions/68d6e394-b305-422b-a983-69930c677c5c

import Mathlib
import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2
theorem solution (a b : Int) (ha : 0 < a) (hb : a ≤ b) :
    (2 * a - b < 0 ↔ 2 * a < b) ∧
    (2 * (3 * a - b) ≤ 2 * a - b ↔ 4 * a ≤ b) ∧
    0 < 2 * b - a ∧ 0 < 3 * b - a ∧ 0 < a + b := by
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
