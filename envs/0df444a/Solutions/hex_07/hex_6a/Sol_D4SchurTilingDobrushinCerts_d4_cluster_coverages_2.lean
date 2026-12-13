-- Prove2me | solution 2 for D4SchurTilingDobrushinCerts.d4_cluster_coverages
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.376153+00:00
-- url     : https://prove2.me/submissions/6708366a-f728-426b-9178-111e65b1ae45

import Mathlib
theorem solution :
    (32 * 6 = 192) ∧
    (192 * 8 = 1536) ∧
    (32 * 40 = 1280) ∧
    (1280 * 16 = 5 * 4096) ∧
    (16 * 24 = 384) ∧
    (384 * 4 = 1536) ∧
    (16 * 128 = 2048) ∧
    (2048 * 2 = 4096) ∧
    (64 * 9 = 576) ∧
    (576 * 8 = 3 * 1536) ∧
    (512 + 3584 = 4096) := by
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
