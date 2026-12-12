-- Prove2me | solution 1 for Figure8.circ_not_isFigureEight
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-11T23:09:26.067933+00:00
-- url     : https://prove2.me/submissions/4e80bc6c-bb8a-41c9-99d6-0b24d6359581

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate Complex

namespace Figure8Sol
open Figure8

theorem norm_circ (r ω t : ℝ) (hr : 0 < r) : ‖circ r ω t‖ = r := by
  simp only [circ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_one]

/-- The circle is not a figure-eight: it never passes through the origin. -/
theorem circ_not_isFigureEight' (r ω T : ℝ) (hr : 0 < r) : ¬ IsFigureEight 3 (circ r ω) T := by
  intro h
  have h0 : circ r ω 0 = 0 := by
    have h1 := h.odd 0
    rw [neg_zero] at h1
    have h2 : (2 : ℂ) * circ r ω 0 = 0 := by linear_combination h1
    simpa using h2
  have := norm_circ r ω 0 hr
  rw [h0, norm_zero] at this
  linarith


end Figure8Sol

theorem solution (r ω T : ℝ) (hr : 0 < r) : ¬ Figure8.IsFigureEight 3 (Figure8.circ r ω) T :=
  Figure8Sol.circ_not_isFigureEight' r ω T hr
