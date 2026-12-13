-- Prove2me | solution 3 for LovaszTriangleFree.hoffman_singleton_subgraphs_petersen_boundary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:20.94658+00:00
-- url     : https://prove2.me/submissions/6784f09b-206a-46e4-9aac-fd97e25d9e3c

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4
theorem solution (n d k eD : Nat)
    (_h1 : 2 * eD ≤ 2 * d * k)
    (h2 : 2 * d * k - 2 * eD ≤ n * d) :
    (n * d - (2 * d * k - 2 * eD) + (2 * d * k - 2 * eD) = n * d) ∧
    (50 * 7 - (2 * 7 * 10 - 2 * 15) = 40 * 6) := by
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
