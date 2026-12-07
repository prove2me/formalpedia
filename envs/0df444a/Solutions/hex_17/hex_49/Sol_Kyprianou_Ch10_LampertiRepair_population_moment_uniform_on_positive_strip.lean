-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_moment_uniform_on_positive_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:50:21.102385+00:00
-- url     : https://prove2.me/submissions/7867c418-467a-4064-93eb-41d4a0e0e6a7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (d q : ℝ) (hd : 0 < d) (hq : d ≤ q) :
    ‖∫ w, (Z w).toReal * Real.exp (-(q*(Z w).toReal)) ∂P‖ ≤ d⁻¹ := by
  let G (w : Ω) := (Z w).toReal * Real.exp (-(q*(Z w).toReal))
  have hB (w : Ω) : ‖G w‖ ≤ d⁻¹ := by
    let x := (Z w).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    change ‖x*Real.exp (-(q*x))‖ ≤ d⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg hx (Real.exp_nonneg _)),inv_eq_one_div]
    refine (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hq hx))) hx).trans ?_
    apply (le_div_iff₀ hd).mpr
    rw [show x * Real.exp (-(d*x))*d = (d*x)*Real.exp (-(d*x)) by ring]
    exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  simpa [G] using (norm_integral_le_of_norm_le_const
    (μ := P) (f := G) (Eventually.of_forall hB))
