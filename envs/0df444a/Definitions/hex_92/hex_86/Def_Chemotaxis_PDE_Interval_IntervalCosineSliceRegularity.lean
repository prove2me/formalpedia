-- Prove2me | Definitions.hex_92.hex_86.Def_Chemotaxis_PDE_Interval_IntervalCosineSliceRegularity
-- name    : Chemotaxis_PDE_Interval_IntervalCosineSliceRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:43.124484+00:00
-- url     : https://prove2.me/theorems/9286188b-d77d-5de5-b3ba-60dc8e781e67
-- title:
--   Cosine Series Regularity and Neumann Traces
-- statement:
--   Let $\widetilde w$ be the zero extension of a slice on $[0,1]$. At either endpoint, a nonzero slice value makes the extension discontinuous, and the ordinary derivative is assigned the value zero by convention. If $\widetilde w$ agrees on $[0,1]$ with the cosine series $g$ and the eigenvalue-weighted coefficients are summable, then $\widetilde w$ is $C^2$ on $(0,1)$.
--
--   $$
--   g(x)=\sum_{n=0}^{\infty}b_n\cos(n\pi x),\qquad \sum_{n=0}^{\infty}(n\pi)^2|b_n|<\infty
--   $$
--
--   Agreement on $[0,1]$ alone gives equality of the ordinary derivatives sufficiently near each endpoint from within the interval. Under the weighted summability condition, the ordinary derivative of the extension tends to zero as $x\to0^+$ and as $x\to1^-$. If both endpoint values are nonzero, the slice also satisfies the combined requirement of $C^2$ regularity on $[0,1]$ and zero conventionally assigned ordinary derivatives at both endpoints.
--
--   These auxiliary facts supply interior spatial regularity and genuine one-sided Neumann traces while distinguishing those traces from conventionally assigned endpoint derivative values.
-- source:
--   Chemotaxis/PDE/Interval/IntervalCosineSliceRegularity.lean, lines 38-194, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_85.hex_a5.Def_Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalDuhamelClosedC2
namespace Chemotaxis.IntervalCosineSliceRegularity
/-- **Junk-value endpoint derivative at the left endpoint.**  If the lift of a
slice is nonzero at `0`, then — since `intervalDomainLift` zero-extends to the
left of `0` — the lift is discontinuous at `0`, hence not differentiable, hence
`deriv = 0` by the Mathlib junk-value convention.  (Generalises
`intervalDomainLift_const_deriv_endpoint_zero`.) -/
theorem intervalDomainLift_deriv_left_endpoint_zero_of_ne
    {w : intervalDomainPoint → ℝ} (hne : intervalDomainLift w 0 ≠ 0) :
    deriv (intervalDomainLift w) 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro hdiff
  have hcont : ContinuousAt (intervalDomainLift w) 0 := hdiff.continuousAt
  have hlim : Filter.Tendsto (intervalDomainLift w)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds (intervalDomainLift w 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Filter.Tendsto (intervalDomainLift w)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Iio 0, self_mem_nhdsWithin, fun y hy => ?_⟩
    have hmem : y ∉ Set.Icc (0 : ℝ) 1 := fun hmem => absurd hmem.1 (not_le.mpr hy)
    simp [intervalDomainLift, hmem]
  exact hne (tendsto_nhds_unique hlim hzero)
/-- **Junk-value endpoint derivative at the right endpoint.**  Symmetric to
`intervalDomainLift_deriv_left_endpoint_zero_of_ne`: the lift zero-extends to the
right of `1`, so a nonzero value at `1` forces a discontinuity there. -/
theorem intervalDomainLift_deriv_right_endpoint_zero_of_ne
    {w : intervalDomainPoint → ℝ} (hne : intervalDomainLift w 1 ≠ 0) :
    deriv (intervalDomainLift w) 1 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro hdiff
  have hcont : ContinuousAt (intervalDomainLift w) 1 := hdiff.continuousAt
  have hlim : Filter.Tendsto (intervalDomainLift w)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (intervalDomainLift w 1)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Filter.Tendsto (intervalDomainLift w)
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi 1, self_mem_nhdsWithin, fun y hy => ?_⟩
    have hmem : y ∉ Set.Icc (0 : ℝ) 1 := fun hmem => absurd hmem.2 (not_le.mpr hy)
    simp [intervalDomainLift, hmem]
  exact hne (tendsto_nhds_unique hlim hzero)
/-- **Conjunct-(7) bridge.**  A slice whose lift agrees on `Icc 0 1` with a
cosine series `∑ bₙ cos(nπx)` of summable eigenvalue-weighted coefficients
(`∑ λₙ|bₙ| < ∞`) satisfies the closed-domain spatial-`C²` + endpoint-Neumann
conjunct (7) of `intervalDomainClassicalRegularity`, provided the slice's
endpoint values are nonzero (faithful for a positive classical solution).

* `ContDiffOn ℝ 2` on `Icc 0 1` — the engine's `ContDiff ℝ 2` restricted and
  transported along the `Icc 0 1` agreement.
* endpoint `deriv = 0` — junk-value non-differentiability of the zero-extension.

Instantiate with `b = (e^{−tλₙ}û₀ₙ + duhamelSpectralCoeff a t n)` for the full
mild-solution slice `S_t u₀ + D_t` (T6 atom + homogeneous semigroup). -/
theorem intervalDomainCosineSlice_conjunct7
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|))
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hne0 : intervalDomainLift w 0 ≠ 0)
    (hne1 : intervalDomainLift w 1 ≠ 0) :
    ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1)
      ∧ deriv (intervalDomainLift w) 0 = 0
      ∧ deriv (intervalDomainLift w) 1 = 0 := by
  refine ⟨?_, intervalDomainLift_deriv_left_endpoint_zero_of_ne hne0,
            intervalDomainLift_deriv_right_endpoint_zero_of_ne hne1⟩
  exact ((cosineCoeffSeries_contDiff_two hb).contDiffOn).congr hagree
/-- **Conjunct-(3) bridge.**  Open-interval spatial `C²` for a cosine-series
slice — the restriction of conjunct (7)'s closed `ContDiffOn` to `Ioo 0 1`.
Needs no endpoint hypotheses (the interior never sees the zero-extension jump). -/
theorem intervalDomainCosineSlice_contDiffOn_Ioo
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|))
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (intervalDomainLift w) (Set.Ioo (0 : ℝ) 1) :=
  (((cosineCoeffSeries_contDiff_two hb).contDiffOn).congr hagree).mono
    Set.Ioo_subset_Icc_self
/-- **Eventual deriv agreement near an endpoint.**  On the open interior the lift
agrees with the cosine series `g` on an open neighbourhood of each point, so the
derivatives agree on the one-sided neighbourhood filter at the endpoint. -/
 theorem deriv_lift_eventuallyEq_cosineSeries_left
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1)) :
    deriv (intervalDomainLift w)
      =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] deriv (fun x => ∑' n, b n * cosineMode n x) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, by
      intro z hz; exact ⟨hz.2, hz.1⟩⟩
  filter_upwards [hmem] with y hy
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact hagree (Set.Ioo_subset_Icc_self hz)
 theorem deriv_lift_eventuallyEq_cosineSeries_right
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1)) :
    deriv (intervalDomainLift w)
      =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)] deriv (fun x => ∑' n, b n * cosineMode n x) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, by
      intro z hz; exact ⟨hz.1, hz.2⟩⟩
  filter_upwards [hmem] with y hy
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact hagree (Set.Ioo_subset_Icc_self hz)
/-- **Conjunct-(6) bridge, left endpoint.**  The genuine one-sided Neumann limit
`deriv(lift w) → 0` as `x → 0⁺`: on the interior the lift's derivative equals the
cosine series' derivative, which is globally continuous (the series is `C²`) and
vanishes at `0` (`cosineCoeffSeries_deriv_at_zero`). -/
theorem intervalDomainCosineSlice_neumann_limit_left
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|))
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hcont : Continuous (deriv (fun x => ∑' n, b n * cosineMode n x)) :=
    (cosineCoeffSeries_contDiff_two hb).continuous_deriv (by norm_num)
  have htend : Filter.Tendsto (deriv (fun x => ∑' n, b n * cosineMode n x))
      (nhds 0) (nhds 0) := by
    have := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    rwa [cosineCoeffSeries_deriv_at_zero hb] at this
  exact Filter.Tendsto.congr' (deriv_lift_eventuallyEq_cosineSeries_left hagree).symm
    (htend.mono_left nhdsWithin_le_nhds)
/-- **Conjunct-(6) bridge, right endpoint.**  Symmetric: `deriv(lift w) → 0` as
`x → 1⁻` (`cosineCoeffSeries_deriv_at_one`). -/
theorem intervalDomainCosineSlice_neumann_limit_right
    {b : ℕ → ℝ} {w : intervalDomainPoint → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|))
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (deriv (intervalDomainLift w))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hcont : Continuous (deriv (fun x => ∑' n, b n * cosineMode n x)) :=
    (cosineCoeffSeries_contDiff_two hb).continuous_deriv (by norm_num)
  have htend : Filter.Tendsto (deriv (fun x => ∑' n, b n * cosineMode n x))
      (nhds 1) (nhds 0) := by
    have := hcont.continuousAt (x := (1 : ℝ)) |>.tendsto
    rwa [cosineCoeffSeries_deriv_at_one hb] at this
  exact Filter.Tendsto.congr' (deriv_lift_eventuallyEq_cosineSeries_right hagree).symm
    (htend.mono_left nhdsWithin_le_nhds)
end Chemotaxis.IntervalCosineSliceRegularity
end


