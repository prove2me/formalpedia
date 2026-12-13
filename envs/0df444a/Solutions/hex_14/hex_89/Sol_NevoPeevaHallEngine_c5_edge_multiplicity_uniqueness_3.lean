-- Prove2me | solution 3 for NevoPeevaHallEngine.c5_edge_multiplicity_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:37.151515+00:00
-- url     : https://prove2.me/submissions/11889ff4-6364-478c-8b93-9028203427bf

import Mathlib
import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine
theorem solution (m0 m1 m2 m3 m4 : Nat)
    (hsum : m0 + m1 + m2 + m3 + m4 = 5)
    (h0 : 2 ≤ m4 + m0) (h1 : 2 ≤ m0 + m1) (h2 : 2 ≤ m1 + m2)
    (h3 : 2 ≤ m2 + m3) (h4 : 2 ≤ m3 + m4) :
    m0 = 1 ∧ m1 = 1 ∧ m2 = 1 ∧ m3 = 1 ∧ m4 = 1 := by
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
