-- Prove2me | solution 3 for FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:12.715659+00:00
-- url     : https://prove2.me/submissions/091282d1-60e4-40f5-a51d-b3317db227de

import Mathlib
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes
theorem solution (q t d : Nat)
    (hd1 : 1 ≤ d) (hdt : d ≤ t) (ht : 2 * t ≤ q + 2) :
    d + 2 * (t - d) ≤ q + 1 := by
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
