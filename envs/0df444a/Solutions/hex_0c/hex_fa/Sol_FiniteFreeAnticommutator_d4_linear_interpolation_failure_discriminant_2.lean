-- Prove2me | solution 2 for FiniteFreeAnticommutator.d4_linear_interpolation_failure_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.025096+00:00
-- url     : https://prove2.me/submissions/3b8a43fd-a730-4b06-b0ec-18bc5fc03936

import Mathlib
theorem solution :
    let a : Int := 120; let b : Int := -240; let c : Int := 64; let d : Int := 16; let e : Int := 1
    let disc4 :=
      256 * a * a * a * e * e * e
      - 192 * a * a * b * d * e * e
      - 128 * a * a * c * c * e * e
      + 144 * a * a * c * d * d * e
      - 27 * a * a * d * d * d * d
      + 144 * a * b * b * c * e * e
      - 6 * a * b * b * d * d * e
      - 80 * a * b * c * c * d * e
      + 18 * a * b * c * d * d * d
      + 16 * a * c * c * c * c * e
      - 4 * a * c * c * c * d * d
      - 27 * b * b * b * b * e * e
      + 18 * b * b * b * c * d * e
      - 4 * b * b * b * d * d * d
      - 4 * b * b * c * c * c * e
      + b * b * c * c * d * d
    disc4 < 0 := by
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
