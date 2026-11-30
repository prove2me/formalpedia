-- Prove2me | solution 1 for GaussianSobolev.stdMollifierKernel_integrableOn_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:19.185142+00:00
-- url     : https://prove2.me/submissions/d1821455-96f6-4c5e-bfeb-1514deb87944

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
import Theorems.hex_ae.hex_9b.Thm_GaussianSobolev_stdMollifierKernel_nonneg
import Theorems.hex_8a.hex_6a.Thm_GaussianSobolev_stdMollifierKernel_measurable
import Theorems.hex_bc.hex_39.Thm_GaussianSobolev_stdMollifierKernel_le_one

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution : IntegrableOn stdMollifierKernel (Set.Ioo (-1) 1) := by
  refine IntegrableOn.of_bound ?_ stdMollifierKernel_measurable.aestronglyMeasurable.restrict 1 ?_
  · rw [Real.volume_Ioo]
    simp only [sub_neg_eq_add, one_add_one_eq_two]
    exact ENNReal.ofReal_lt_top
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (stdMollifierKernel_nonneg x)]
    exact stdMollifierKernel_le_one x
end GaussianSobolev
