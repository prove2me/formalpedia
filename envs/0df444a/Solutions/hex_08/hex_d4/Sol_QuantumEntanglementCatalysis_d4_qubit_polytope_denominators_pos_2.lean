-- Prove2me | solution 2 for QuantumEntanglementCatalysis.d4_qubit_polytope_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.598411+00:00
-- url     : https://prove2.me/submissions/d1421d3d-d334-4b86-b0bf-498f018624a1

import Mathlib
theorem solution (p1 p2 p3 p4 q1 q2 q3 q4 : Int)
    (hp14 : p4 ≤ p1) (hp34 : p4 ≤ p3) (hq4 : 0 ≤ q4) (h1 : p1 < q1)
    (h2 : q1 + q2 < p1 + p2) (h4 : q4 < p4) (hsum : p1 + p2 + p3 + p4 = q1 + q2 + q3 + q4) :
    0 < q1 ∧
    0 < q1 - p1 ∧
    0 < (p1 + p2) - (q1 + q2) ∧
    0 < p3 + p4 - q4 ∧
    (q3 + q4) - (p3 + p4) = (p1 + p2) - (q1 + q2) := by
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
