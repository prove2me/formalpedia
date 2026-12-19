-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra11
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:43:43.118713+00:00
-- url     : https://prove2.me/submissions/afeae3e3-1fe6-42bb-814a-54eb0662c60a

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
    (hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ))
    (hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ))
    (hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ))
    (hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-19700 / 2611 : ℝ) * a + (-16250 / 7833 : ℝ) * b + (6175 / 7833 : ℝ) * m + (6645 / 2611 : ℝ), (12350 / 7833 : ℝ) * a + (-32500 / 7833 : ℝ) * b + (-52925 / 7833 : ℝ) * m + (34648 / 7833 : ℝ), (18750 / 2611 : ℝ) * a + (23750 / 7833 : ℝ) * b + (18750 / 2611 : ℝ) * m + (-18750 / 2611 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
