-- Prove2me | solution 3 for HypercubeBirkhoffGapV3.cert_L2_non_antipodal_submaximal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.759877+00:00
-- url     : https://prove2.me/submissions/bb38ee3b-99df-400d-abb0-dd380f764e0d

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3
theorem solution :
    let σ  : Nat → Int := fun _ => 1
    let σ' : Nat → Int := fun _ => -1
    let τ  : Nat → Int := fun j => if j = 0 then 1 else -1
    let τ' : Nat → Int := fun j => if j = 0 then -1 else 1
    hypercubeCrossExp σ σ' σ σ' 2 = 8 ∧
    hypercubeCrossExp σ σ' τ τ' 2 = 0 := by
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
