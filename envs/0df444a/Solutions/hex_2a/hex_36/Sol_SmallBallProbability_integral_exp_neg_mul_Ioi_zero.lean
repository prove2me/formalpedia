-- Prove2me | solution 1 for SmallBallProbability.integral_exp_neg_mul_Ioi_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:28.921223+00:00
-- url     : https://prove2.me/submissions/8a952ebc-3b02-40d8-b4ec-aa40e21ad733

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
open SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace SmallBallProbability
theorem _root_.solution (t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, exp (-t * x) = 1 / t := by
  have h1 : ∫ x : ℝ in Ioi 0, exp (-t * x) = t⁻¹ • ∫ y : ℝ in Ioi 0, exp (-y) := by
    have heq : ∀ x, exp (-t * x) = (fun y => exp (-y)) (t * x) := fun x => by ring_nf
    simp_rw [heq]
    rw [integral_comp_mul_left_Ioi (fun y => exp (-y)) 0 ht]
    simp [mul_zero]
  rw [h1, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one, one_div]
end SmallBallProbability
