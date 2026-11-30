-- Prove2me | solution 1 for SYK.GaussianConcentration.integrable_exp_c_sum_abs_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:02.025058+00:00
-- url     : https://prove2.me/submissions/9734ea1d-0006-41ec-b4fe-b4377f84dbfd

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_8c.hex_c3.Thm_SYK_GaussianConcentration_integrable_exp_abs_gaussianReal

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (c * ∑ j, |y j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have : (fun y : ι → ℝ => Real.exp (c * ∑ j, |y j|))
      = (fun y : ι → ℝ => ∏ j, Real.exp (c * |y j|)) := by
    funext y
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [this]
  exact Integrable.fintype_prod (fun j => integrable_exp_abs_gaussianReal c)
end SYK.GaussianConcentration
