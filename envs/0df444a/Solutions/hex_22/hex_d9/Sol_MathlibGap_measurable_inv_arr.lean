-- Prove2me | solution 1 for MathlibGap.measurable_inv_arr
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:02.000734+00:00
-- url     : https://prove2.me/submissions/2da1f136-6e7d-4bd8-833b-2838385eee47

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution (p : ℕ) :
    Measurable (fun M : Fin p → Fin p → ℝ => Matrix.of.symm ((Matrix.of M)⁻¹)) := by
  have h : (fun M : Fin p → Fin p → ℝ => Matrix.of.symm ((Matrix.of M)⁻¹)) =
      fun M => Matrix.of.symm (((Matrix.of M).det)⁻¹ • (Matrix.of M).adjugate) := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  have hd : Continuous (fun M : Fin p → Fin p → ℝ => (Matrix.of M).det) :=
    continuous_id.matrix_det
  have ha : Continuous (fun M : Fin p → Fin p → ℝ => (Matrix.of M).adjugate) :=
    continuous_id.matrix_adjugate
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.smul_apply, Matrix.of_symm_apply, smul_eq_mul]
  exact hd.measurable.inv.mul ((continuous_apply j).comp ((continuous_apply i).comp ha)).measurable
