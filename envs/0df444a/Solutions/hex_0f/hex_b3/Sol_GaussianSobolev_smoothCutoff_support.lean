-- Prove2me | solution 1 for GaussianSobolev.smoothCutoff_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:51.037766+00:00
-- url     : https://prove2.me/submissions/96e609b9-c17a-44ee-8879-e0b5fa030fa1

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_0f.hex_cc.Thm_GaussianSobolev_smoothCutoff_eq_zero_of_ge

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : Function.support smoothCutoff ⊆ Set.Icc (-2) 2 := by
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra h
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  cases h with
  | inl h =>
    have : 2 ≤ |x| := by simp [abs_of_neg (lt_trans h (neg_lt_zero.mpr two_pos))]; linarith
    exact hx (smoothCutoff_eq_zero_of_ge this)
  | inr h =>
    have : 2 ≤ |x| := by simp [abs_of_pos (lt_trans two_pos h)]; linarith
    exact hx (smoothCutoff_eq_zero_of_ge this)
end GaussianSobolev
