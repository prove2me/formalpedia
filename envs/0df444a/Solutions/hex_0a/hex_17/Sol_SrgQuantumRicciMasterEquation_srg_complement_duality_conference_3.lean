-- Prove2me | solution 3 for SrgQuantumRicciMasterEquation.srg_complement_duality_conference
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:32.754988+00:00
-- url     : https://prove2.me/submissions/42e15829-2d83-4acd-a6fd-a1485deec9b7

import Mathlib
theorem solution (t : Int) :
    let v := 4 * t + 1
    let k := 2 * t
    let lam := t - 1
    let mu := t
    v - k - 1 = k ∧
    v - 2 * k + mu - 2 = lam ∧
    v - 2 * k + lam = mu := by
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
