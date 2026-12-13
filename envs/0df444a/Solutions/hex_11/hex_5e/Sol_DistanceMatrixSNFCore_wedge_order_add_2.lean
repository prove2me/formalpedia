-- Prove2me | solution 2 for DistanceMatrixSNFCore.wedge_order_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:50.524293+00:00
-- url     : https://prove2.me/submissions/96ea2729-8935-47f4-8d48-36663d8e493c

import Mathlib
theorem solution (n1 n2 : Nat) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1) :
    1 + (n1 - 1) + (n2 - 1) = n1 + n2 - 1 := by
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
