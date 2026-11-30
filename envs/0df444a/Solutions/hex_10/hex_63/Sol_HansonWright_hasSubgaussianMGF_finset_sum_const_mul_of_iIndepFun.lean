-- Prove2me | solution 1 for HansonWright.hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:11.054128+00:00
-- url     : https://prove2.me/submissions/f386eca1-33b1-437c-a8fd-9630974336f8

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {ι : Type*} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (a : ι → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, a i * X i ω)
      (∑ i ∈ s, Real.toNNReal (a i ^ 2) * c i) μ := by
  have h_indep_mul :
      iIndepFun (fun i => fun ω => a i * X i ω) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun i x => a i * x) (fun i => by fun_prop)
  have h_subG_mul :
      ∀ i ∈ s, HasSubgaussianMGF (fun ω => a i * X i ω)
      (Real.toNNReal (a i ^ 2) * c i) μ := by
    intro i hi
    convert (h_subG i hi).const_mul (a i) using 1
    rw [Real.toNNReal_of_nonneg (sq_nonneg (a i))]
    congr 1
  exact HasSubgaussianMGF.sum_of_iIndepFun h_indep_mul h_subG_mul
end HansonWright
