-- Prove2me | Definitions.hex_71.hex_1d.Def_Chemotaxis_Paper2_IntervalMildPicardRegularityEndpoint
-- name    : Chemotaxis_Paper2_IntervalMildPicardRegularityEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:59.813898+00:00
-- url     : https://prove2.me/theorems/711d64d5-de06-5c43-b4be-8ef88fb321dd
-- title:
--   Differentiation under the integral sign on a convex parameter set
-- statement:
--   Let $(X,\mathcal A,\mu)$ be a measure space, let $S\subseteq\mathbb R$ be convex, and fix $a_0\in S$. Let $F$ and $G$ be real-valued functions on $X\times\mathbb R$, and let $b$ be a real-valued $\mu$-integrable function on $X$. Assume that $F(\cdot,a)$ is $\mu$-almost everywhere strongly measurable for every $a\in S$ and that $F(\cdot,a_0)$ is $\mu$-integrable. For $\mu$-almost every $x$, assume that for every $a\in S$, the function $F(x,\cdot)$ has derivative $G(x,a)$ at $a$ relative to $S$ and $|G(x,a)|\le b(x)$. The auxiliary integrability result gives $\mu$-integrability of $F(\cdot,a)$ for every $a\in S$. If $G(\cdot,a_0)$ is also $\mu$-almost everywhere strongly measurable, then the map
--   $$
--   a\longmapsto\int_X F(x,a)\,\mathrm{d}\mu(x)
--   $$
--   has derivative $\int_X G(x,a_0)\,\mathrm{d}\mu(x)$ at $a_0$ relative to $S$.
--
--   The auxiliary result ensures that the parameter integral is defined throughout $S$ from integrability at a single parameter. The differentiation theorem permits the pointwise derivative to depend on the parameter and identifies a derivative of the integral along $S$ using one integrable bound uniform over $S$, with almost-everywhere strong measurability of the derivative field required only at $a_0$.
-- source:
--   Chemotaxis/Paper2/IntervalMildPicardRegularityEndpoint.lean, lines 11-94, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory Filter Topology Set
noncomputable section
namespace Chemotaxis.IntervalMildPicardRegularityEndpoint
 lemma integrable_of_mem_var
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ℝ}
    (hs : Convex ℝ s) {F F' : α → ℝ → ℝ} {a₀ a : ℝ}
    (ha₀ : a₀ ∈ s) (ha : a ∈ s) {bound : α → ℝ}
    (hF_meas : ∀ a ∈ s, AEStronglyMeasurable (fun x => F x a) μ)
    (hF_int : Integrable (fun x => F x a₀) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ a ∈ s, |F' x a| ≤ bound x)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ a ∈ s,
      HasDerivWithinAt (fun a => F x a) (F' x a) s a) :
    Integrable (fun x => F x a) μ := by
  have hdiff_bound :
      ∀ᵐ x ∂μ, ‖F x a₀ - F x a‖ ≤ ‖a - a₀‖ * |bound x| := by
    filter_upwards [h_diff, h_bound] with x hx_diff hx_bound
    have hmvt : ‖F x a - F x a₀‖ ≤ |bound x| * ‖a - a₀‖ := by
      refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun b => F x b) (f' := fun b => F' x b) (C := |bound x|)
        hx_diff (fun b hb => ?_) ha₀ ha
      have hle : |F' x b| ≤ |bound x| := (hx_bound b hb).trans (le_abs_self _)
      simpa [Real.norm_eq_abs] using hle
    simpa [norm_sub_rev, mul_comm] using hmvt
  exact integrable_of_norm_sub_le (hF_meas a ha) hF_int
    (bound_int.norm.const_mul ‖a - a₀‖) hdiff_bound
/-- Variant of W7b with a parameter-dependent derivative field. -/
theorem hasDerivWithinAt_integral_of_dominated_loc_var
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ℝ}
    (hs : Convex ℝ s) {F F' : α → ℝ → ℝ} {a₀ : ℝ} (ha₀ : a₀ ∈ s)
    {bound : α → ℝ}
    (hF_meas : ∀ a ∈ s, AEStronglyMeasurable (fun x => F x a) μ)
    (hF_int : Integrable (fun x => F x a₀) μ)
    (hF'_meas : AEStronglyMeasurable (fun x => F' x a₀) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ a ∈ s, |F' x a| ≤ bound x)
    (bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ a ∈ s,
      HasDerivWithinAt (fun a => F x a) (F' x a) s a) :
    HasDerivWithinAt (fun a => ∫ x, F x a ∂μ)
      (∫ x, F' x a₀ ∂μ) s a₀ := by
  have hF'_int : Integrable (fun x => F' x a₀) μ := by
    refine bound_int.mono' hF'_meas ?_
    exact h_bound.mono fun x hx => by
      simpa [Real.norm_eq_abs] using hx a₀ ha₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h_integral_slope :
      (fun a => slope (fun b => ∫ x, F x b ∂μ) a₀ a)
        =ᶠ[𝓝[s \ {a₀}] a₀]
      fun a => ∫ x, slope (fun b => F x b) a₀ a ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_s : a ∈ s := ha.1
    have hFa : Integrable (fun x => F x a) μ :=
      integrable_of_mem_var hs ha₀ ha_s hF_meas hF_int h_bound bound_int h_diff
    rw [slope_def_module]
    calc
      (a - a₀)⁻¹ • (∫ x, F x a ∂μ - ∫ x, F x a₀ ∂μ)
          = (a - a₀)⁻¹ • ∫ x, F x a - F x a₀ ∂μ := by
            rw [integral_sub hFa hF_int]
      _ = ∫ x, (a - a₀)⁻¹ • (F x a - F x a₀) ∂μ := by
            rw [integral_smul]
      _ = ∫ x, slope (fun b => F x b) a₀ a ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards with x
            rw [slope_def_module]
  refine Tendsto.congr' h_integral_slope.symm ?_
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => |bound x|)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hsimpa := (((hF_meas a ha.1).sub (hF_meas a₀ ha₀)).const_smul ((a - a₀)⁻¹ : ℝ))
    simp only [slope_def_module, smul_eq_mul] at hsimpa ⊢; exact hsimpa
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_s : a ∈ s := ha.1
    have ha_ne : a ≠ a₀ := by simpa using ha.2
    filter_upwards [h_diff, h_bound] with x hx_diff hx_bound
    have hmvt : ‖F x a - F x a₀‖ ≤ |bound x| * ‖a - a₀‖ := by
      refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun b => F x b) (f' := fun b => F' x b) (C := |bound x|)
        hx_diff (fun b hb => ?_) ha₀ ha_s
      have hle : |F' x b| ≤ |bound x| := (hx_bound b hb).trans (le_abs_self _)
      simpa [Real.norm_eq_abs] using hle
    have hapos : 0 < |a - a₀| := abs_pos.mpr (sub_ne_zero.mpr ha_ne)
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
      inv_mul_le_iff₀ hapos]
    simpa [Real.norm_eq_abs, mul_comm] using hmvt
  · exact bound_int.norm
  · exact h_diff.mono fun x hx => hasDerivWithinAt_iff_tendsto_slope.mp
      (hx a₀ ha₀)
end Chemotaxis.IntervalMildPicardRegularityEndpoint
end
end


