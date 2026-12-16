-- Prove2me | solution 1 for Chemotaxis.Paper2.fixedOldHistory_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:17.431117+00:00
-- url     : https://prove2.me/submissions/a95aa539-7f45-47ad-9f9b-95f104475082

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_ab.hex_b7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivLinfty
import Definitions.hex_a8.hex_9c.Def_Chemotaxis_Paper2_IntervalDuhamelIntegrability
import Definitions.hex_4d.hex_f9.Def_Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Filter Topology
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondPointWeight)
open Chemotaxis.IntervalDuhamelClosedC2 (cosineCoeffSeries_contDiff_two cosineCoeffSeries_deriv2_eq
  cosineCoeffSeries_grad_hasDerivAt unitIntervalCosineHeatValue_spatial_second_deriv
  unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The propagator's second `x`-derivative equals the spectral second value on the
OPEN interval, via an open-neighbourhood `deriv`-congruence: `S(σ)h` and the
cosine heat value agree on the open `Ioo 0 1` (`…_eq_cosineHeatValue_Icc`), hence so
do their first derivatives near each interior point, hence the second derivatives at
each interior point coincide.  The spectral side is then `unitIntervalCosineHeatSecondValue`
(`unitIntervalCosineHeatValue_spatial_second_deriv`). -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  -- The two functions agree on the open set `Ioo 0 1`.
  have hEqOn : Set.EqOn (fun w : ℝ => intervalFullSemigroupOperator σ h w)
      (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) (Set.Ioo (0:ℝ) 1) :=
    fun w hw => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hσ hh hM
      (Set.Ioo_subset_Icc_self hw)
  -- first derivatives agree near every interior point.
  have hderiv1 : Set.EqOn
      (deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w))
      (deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w))
      (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  -- second derivatives at `x` coincide.
  have hstep : deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = deriv (fun z : ℝ => deriv (fun w : ℝ => unitIntervalCosineHeatValue σ (cosineCoeffs h) w) z)
          x :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx) hderiv1)
  rw [hstep, unitIntervalCosineHeatValue_spatial_second_deriv hσ hM]
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.FullKernelCosineExpansion
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue unitIntervalCosineHeatSecondValue_continuous)
open Chemotaxis.Paper2 (intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The propagator's second `x`-derivative `∂ₓₓS(σ)h`, written as the spectral second
value `unitIntervalCosineHeatSecondValue σ ĥ` — a globally `C²` cosine series, hence
CONTINUOUS on all of `ℝ` (incl. the endpoints `0,1`).  On the OPEN interior the two
agree (`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo`); this spectral
form is the endpoint-robust representative used to close the `Icc` estimate. -/
theorem neumannHeatSecondValue_continuous {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ n, |cosineCoeffs h n| ≤ M) :
    Continuous (fun x : ℝ => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x) :=
  unitIntervalCosineHeatSecondValue_continuous hσ hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The literal second derivative of the propagator equals the spectral second value
on the closed interval. -/
theorem intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc
    {σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs h n| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => deriv
        (fun w : ℝ => intervalFullSemigroupOperator σ h w) z) x
      = unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) x := by
  set S : ℝ → ℝ := fun w => intervalFullSemigroupOperator σ h w with hS
  set F : ℝ → ℝ := fun w => unitIntervalCosineHeatSecondValue σ (cosineCoeffs h) w with hF
  have hS2 : ContDiff ℝ 2 S := by
    rw [hS]
    exact intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      hσ hh hM
  have hSderiv : ContDiff ℝ 1 (deriv S) := by
    simpa using (hS2.deriv' : ContDiff ℝ 1 (deriv S))
  have hLcont : Continuous (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) :=
    hSderiv.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hFcont : Continuous F := by
    rw [hF]
    exact neumannHeatSecondValue_continuous hσ hM
  have hEqOn : Set.EqOn
      (fun w : ℝ => deriv (fun z : ℝ => deriv S z) w) F
      (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [hS, hF]
    exact intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Ioo hσ hh hM hy
  have hclos := hEqOn.closure hLcont hFcont
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hclos
  simpa [hS, hF] using hclos hx
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At positive time, the target-time derivative of the full Neumann semigroup
is its literal second spatial derivative at every point of the closed interval.

This is the public endpoint-safe wrapper around
`unitIntervalCosineHeatValue_hasDerivAt_time` and
`intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc`. -/
theorem intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x)
      t := by
  have htime :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t :=
    Chemotaxis.IntervalDuhamelClosedC2.unitIntervalCosineHeatValue_hasDerivAt_time
      ht hM
  have htime_semigroup :
      HasDerivAt
        (fun r : ℝ => intervalFullSemigroupOperator r f x)
        (unitIntervalCosineHeatSecondValue t (cosineCoeffs f) x) t := by
    refine htime.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact
      Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        hr hf hM hx
  rw [intervalFullSemigroupOperator_secondDeriv_eq_secondValue_Icc ht hf hM hx]
  exact htime_semigroup
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem source_cosineCoeff_bound
    {CQ : ℝ} (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_bound : ∀ s y, |H s y| ≤ CQ) :
    ∀ s n, |Chemotaxis.IntervalNeumannFullKernel.cosineCoeffs (H s) n| ≤ 2 * CQ := by
  intro s n
  exact cosineCoeffs_abs_le_of_continuous_bounded
    (hH_cont s).continuousOn hCQ (fun y _hy => hH_bound s y) n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem fullDuhamelValueIntegrand_hasDerivAt_time
    {CQ : ℝ} (hCQ : 0 ≤ CQ) {H : ℝ → ℝ → ℝ}
    (hH_cont : ∀ s, Continuous (H s))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    {r s x : ℝ} (hsr : s < r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun q : ℝ => fullDuhamelValueIntegrand H q s x)
      (fullDuhamelHessIntegrand H r s x) r := by
  have hbase := intervalFullSemigroupOperator_hasDerivAt_time_secondDeriv_Icc
    (t := r - s) (x := x) (sub_pos.mpr hsr) (hH_cont s)
    (source_cosineCoeff_bound hCQ hH_cont hH_bound s) hx
  have hshift : HasDerivAt (fun q : ℝ => q - s) 1 r :=
    (hasDerivAt_id r).sub_const s
  have hsimpa := hbase.comp r hshift
  simp only [mul_one, fullDuhamelValueIntegrand, fullDuhamelHessIntegrand] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper2
end
end

open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_abs_le_of_continuous_bounded)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t) in

theorem solution
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (hCQ : 0 ≤ CQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => ∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H r s x)
      (∫ s in (0 : ℝ)..a, fullDuhamelHessIntegrand H t s x) t := by
  let d : ℝ := (t - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let Cmix : ℝ := 5 * Real.sqrt 2 / 2
  let B : ℝ := Cmix * d ^ (-(1 : ℝ)) * CQ
  have hval_t : IntervalIntegrable
      (fun s : ℝ => fullDuhamelValueIntegrand H t s x) volume 0 a := by
    have ht0 : 0 < t := lt_of_le_of_lt ha0 hat
    have hfull :=
      Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
        ht0 hH_meas hCQ hH_bound x
    exact hfull.mono_set (by
      rw [Set.uIcc_of_le ha0, Set.uIcc_of_le ht0.le]
      exact Set.Icc_subset_Icc le_rfl hat.le)
  have hslope_tendsto : Tendsto
      (fun r : ℝ => ∫ s in (0 : ℝ)..a,
        slope (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)
      (𝓝[≠] t)
      (𝓝 (∫ s in (0 : ℝ)..a, fullDuhamelHessIntegrand H t s x)) := by
    have hball_ne : ∀ᶠ r in 𝓝[≠] t, r ∈ Metric.ball t d :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds t hd)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[≠] t) (bound := fun _ : ℝ => B) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hball_ne, self_mem_nhdsWithin] with r hr hrne
      have hra : a < r := by
        rw [Metric.mem_ball, Real.dist_eq] at hr
        dsimp [d] at hr
        have habs := abs_lt.mp hr
        linarith
      have hr0 : 0 < r := lt_of_le_of_lt ha0 hra
      have hval_r_full :=
        Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
          hr0 hH_meas hCQ hH_bound x
      have hval_r : IntervalIntegrable
          (fun s : ℝ => fullDuhamelValueIntegrand H r s x) volume 0 a :=
        hval_r_full.mono_set (by
          rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hr0.le]
          exact Set.Icc_subset_Icc le_rfl hra.le)
      have hsl : IntervalIntegrable
          (fun s : ℝ => slope
            (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r)
          volume 0 a := by
        rw [show (fun s : ℝ => slope
              (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
            fun s : ℝ =>
              (fullDuhamelValueIntegrand H r s x -
                fullDuhamelValueIntegrand H t s x) / (r - t) by
          funext s
          rw [slope_def_field]]
        exact (hval_r.sub hval_t).div_const (r - t)
      simpa [Set.uIoc_of_le ha0] using hsl.aestronglyMeasurable
    · filter_upwards [hball_ne, self_mem_nhdsWithin] with r hr hrne
      filter_upwards with s hsa
      rw [Set.uIoc_of_le ha0] at hsa
      have hsa_le : s ≤ a := hsa.2
      have htball : t ∈ Metric.ball t d := Metric.mem_ball_self hd
      have hdiff : ∀ q ∈ Metric.ball t d,
          DifferentiableAt ℝ (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q := by
        intro q hq
        rw [Metric.mem_ball, Real.dist_eq] at hq
        have habs := abs_lt.mp hq
        have hsq : s < q := by
          dsimp [d] at habs
          linarith [hat, hsa_le]
        exact (fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
          hsq hx).differentiableAt
      have hderiv : ∀ q ∈ Metric.ball t d,
          ‖deriv (fun w : ℝ => fullDuhamelValueIntegrand H w s x) q‖ ≤ B := by
        intro q hq
        rw [Metric.mem_ball, Real.dist_eq] at hq
        have habs := abs_lt.mp hq
        have hlag : 0 < q - s := by
          dsimp [d] at habs
          linarith [hat, hsa_le]
        have hdlag : d ≤ q - s := by
          dsimp [d] at habs ⊢
          linarith [hat, hsa_le]
        have hp : (q - s) ^ (-(1 : ℝ)) ≤ d ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hd hdlag (by norm_num)
        have hraw :=
          intervalFullSemigroupOperator_secondDeriv_Linfty_pointwise_inv_t
            hlag (hH_int s).aestronglyMeasurable (hH_bound s) x
        rw [(fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
          (sub_pos.mp hlag) hx).deriv, Real.norm_eq_abs]
        exact hraw.trans (by
          dsimp [B, Cmix]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp (by positivity)) hCQ)
      have hmv := (convex_ball t d).norm_image_sub_le_of_norm_deriv_le
        hdiff hderiv htball hr
      have hden : 0 < ‖r - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hrne)
      rw [slope_def_field, norm_div]
      exact (div_le_iff₀ hden).2 hmv
    · filter_upwards with s hsa
      rw [Set.uIoc_of_le ha0] at hsa
      exact (fullDuhamelValueIntegrand_hasDerivAt_time hCQ hH_cont hH_bound
        (hsa.2.trans_lt hat) hx).tendsto_slope
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hslope_tendsto.congr' ?_
  have hball_ne : ∀ᶠ r in 𝓝[≠] t, r ∈ Metric.ball t d :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds t hd)
  filter_upwards [hball_ne, self_mem_nhdsWithin] with r hr hrne
  have hra : a < r := by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    dsimp [d] at hr
    have habs := abs_lt.mp hr
    linarith
  have hr0 : 0 < r := lt_of_le_of_lt ha0 hra
  have hval_r_full :=
    Chemotaxis.IntervalDuhamelIntegrability.valueDuhamel_intervalIntegrable_of_joint_measurable
      hr0 hH_meas hCQ hH_bound x
  have hval_r : IntervalIntegrable
      (fun s : ℝ => fullDuhamelValueIntegrand H r s x) volume 0 a :=
    hval_r_full.mono_set (by
      rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hr0.le]
      exact Set.Icc_subset_Icc le_rfl hra.le)
  rw [show (fun s : ℝ => slope
        (fun q : ℝ => fullDuhamelValueIntegrand H q s x) t r) =
      fun s : ℝ =>
        (fullDuhamelValueIntegrand H r s x -
          fullDuhamelValueIntegrand H t s x) / (r - t) by
    funext s
    rw [slope_def_field], intervalIntegral.integral_div,
    intervalIntegral.integral_sub hval_r hval_t]
  rw [slope_def_field]
