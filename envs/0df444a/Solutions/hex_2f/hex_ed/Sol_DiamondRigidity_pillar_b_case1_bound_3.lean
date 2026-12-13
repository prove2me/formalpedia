-- Prove2me | solution 3 for DiamondRigidity.pillar_b_case1_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.782197+00:00
-- url     : https://prove2.me/submissions/ba836332-90b1-47ca-a354-e599a3c723cd

import Mathlib
import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset
theorem solution (n maxA minX fsize : Nat)
    (hXle : minX ≤ n)
    (hsep : maxA ≥ minX + 1 → fsize ≥ (maxA + 1) + (n - minX + 1))
    (hcomp : minX ≥ maxA → fsize ≥ n + 2 + minX - maxA) :
    fsize ≥ n + 2 := by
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
