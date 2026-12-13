-- Prove2me | solution 2 for YMKStringTensions.binding_ak_factor_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:11.608483+00:00
-- url     : https://prove2.me/submissions/bf85eace-b7a5-4dfd-99ba-1c8ecfd362d8

import Mathlib
import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions
theorem solution (N j : Nat) (hj : 1 <= j) (hjn : j < N) :
    N - j < N := by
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
