-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra8
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:41:47.878934+00:00
-- url     : https://prove2.me/submissions/c31510a1-16f6-4aec-891f-327b6c457c35

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

attribute [local simp] Matrix.cons_val_two

set_option maxHeartbeats 0 in
theorem solution (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ))
    (hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ))
    (hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-78475 / 8274 : ℝ) * a + (-19375 / 8274 : ℝ) * b + (-78475 / 8274 : ℝ) * m + (78475 / 8274 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (45800 / 4137 : ℝ) * a + (16250 / 4137 : ℝ) * b + (80275 / 4137 : ℝ) * m + (-66485 / 4137 : ℝ), (-8125 / 1182 : ℝ) * a + (-8125 / 1182 : ℝ) * b + (-17975 / 1182 : ℝ) * m + (15217 / 1182 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
