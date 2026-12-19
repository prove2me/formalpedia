-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra3
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:38:39.284474+00:00
-- url     : https://prove2.me/submissions/f824b29f-dd41-4698-8328-6e604cc4c46a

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
    (hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ))
    (hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ))
    (hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-100 / 13 : ℝ) * a + (-1900 / 767 : ℝ) * m + (3234 / 767 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-2586 / 767 : ℝ) * m + (29739 / 19175 : ℝ), (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (1236 / 767 : ℝ) * m + (-54039 / 19175 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
