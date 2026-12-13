-- Prove2me | solution 2 for FamousTheorems.chebyshev_polynomial_cos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:01:19.831556+00:00
-- url     : https://prove2.me/submissions/cb047dca-8189-4c34-a2ae-5ce7e9ceafa4

import Mathlib
theorem solution (θ : ℂ) (n : ℤ) : (Polynomial.Chebyshev.T ℂ n).eval (Complex.cos θ) = Complex.cos (n * θ) := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
