-- Prove2me | solution 3 for PathJoinMonoid.T20_greens_eggbox_and_P2_consistency
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.013495+00:00
-- url     : https://prove2.me/submissions/8a77f3a3-925a-48ed-8068-f22c3416293b

import Mathlib
import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid
theorem solution :
    (M13.filter (fun x => intEq (det x) 1)).length = 4 ∧
    (M13.filter (fun x => intEq (det x) 0 && !(x == ⟨0, 0, 0, 0⟩))).length = 8 ∧
    psi ⟨-1, 0, 0, 1⟩ = ⟨-1, 0, 0, -1⟩ ∧
    M13.contains (psi ⟨-1, 0, 0, 1⟩) = true := by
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
