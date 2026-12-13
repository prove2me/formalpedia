-- Prove2me | solution 2 for Immanant3CycleRG.global_graph_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:15.479884+00:00
-- url     : https://prove2.me/submissions/a0970d02-eb2a-48fe-8e2e-dea7ba9d5e7c

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG
theorem solution (v n2 n_other : Int) (hcap : n2 ≤ v) (hoth : 0 ≤ n_other) :
    -v ≤ -n2 + n_other ∧ (-n2 + n_other = -v ↔ n2 = v ∧ n_other = 0) := by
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
