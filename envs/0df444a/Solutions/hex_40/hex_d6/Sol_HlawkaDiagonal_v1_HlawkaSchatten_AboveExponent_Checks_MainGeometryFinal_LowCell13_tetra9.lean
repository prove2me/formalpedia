-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra9
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-14T23:42:26.371723+00:00
-- url     : https://prove2.me/submissions/b383a1d7-53b0-4dd3-a445-a90cbc82e709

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
    (hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ))
    (hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ))
    (hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-74725 / 15366 : ℝ) * a + (-15625 / 15366 : ℝ) * b + (-15625 / 15366 : ℝ) * m + (39265 / 15366 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (25975 / 8274 : ℝ) * a + (-33125 / 8274 : ℝ) * b + (25975 / 8274 : ℝ) * m + (-17701 / 8274 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (-191675 / 53781 : ℝ) * a + (-14375 / 53781 : ℝ) * b + (-398525 / 53781 : ℝ) * m + (315785 / 53781 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
