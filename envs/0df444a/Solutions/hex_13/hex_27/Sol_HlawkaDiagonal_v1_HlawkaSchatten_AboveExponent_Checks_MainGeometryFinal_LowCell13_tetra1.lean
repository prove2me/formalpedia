-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:37:17.748865+00:00
-- url     : https://prove2.me/submissions/300d1f5a-0bfe-4560-862b-fefd2d52fe90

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
    (hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ))
    (hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ))
    (hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ))
    (hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (223 / 51 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-5162 / 1785 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (1262 / 663 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (58832 / 23205 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (2339 / 663 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-8503 / 3315 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
