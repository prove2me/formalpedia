-- Prove2me | Definitions.hex_5c.hex_f4.Def_Chemotaxis_Paper2_IntervalConjugateMildSpatialC1
-- name    : Chemotaxis_Paper2_IntervalConjugateMildSpatialC1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:48:31.209676+00:00
-- url     : https://prove2.me/theorems/5cf4b1bc-bc90-5484-a639-15eb05f8f0ab
-- title:
--   Positive-time spatial differentiation of the conjugate mild solution
-- statement:
--   Consider the conjugate mild solution on $[0,1]$ with the Neumann heat evolution, under the stated uniform bound and almost-everywhere strong measurability of the spatial representative of the initial datum. Write $H$, $C$, and $R$ for the initial heat evolution and the signed chemotaxis and logistic Duhamel contributions. At the positive times covered by the spatial differentiation results, the chemotaxis contribution is differentiable at every interior point, and its derivative integral is uniformly bounded on $[0,1]$ for each fixed time. The logistic contribution is differentiable at every real spatial point for $0<t\le T$. Its derivative is the integral of the differentiated heat profile and satisfies an absolute bound independent of the spatial point. The solution satisfies
--   $$
--   \partial_x u(t,x)=\partial_x H(t,x)+\partial_x C(t,x)+\partial_x R(t,x),\qquad 0<x<1.
--   $$
--
--   These results identify the interior spatial derivative directly from the three contributions to the mild equation and give it a finite uniform bound on each positive-time slice.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateMildSpatialC1.lean, lines 37-562, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_02.hex_ea.Def_Chemotaxis_PDE_Interval_IntervalCoupledDuhamelSliceAgreement
import Definitions.hex_49.hex_7c.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC1
import Definitions.hex_3e.hex_cd.Def_Chemotaxis_Paper2_IntervalConjugateMildCthetaFlux
import Definitions.hex_d7.hex_23.Def_Chemotaxis_Paper2_IntervalDuhamelSpatialLeibniz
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator intervalConjugateDuhamelMap)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugatePicard (ConjugateMildSolutionData)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The actual chemotaxis Duhamel leg of a faithful conjugate mild solution is
spatially differentiable at every positive time and every interior point. -/
theorem conjugateMild_chemDuhamel_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {θ t x : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < (1 / 2 : ℝ))
    (ht : 0 < t) (htT : t ≤ D.T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z)
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ =>
          intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z) x)
      x := by
  set CQ : ℝ := D.M * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ))) with hCQ
  have hCQ_nn : 0 ≤ CQ := by
    rw [hCQ]
    exact mul_nonneg D.hM.le
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg p.hν.le
          (Real.rpow_nonneg D.hM.le _))))
  set F : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then chemFluxLifted p (D.u s) y else 0 with hF
  have hF_eq : ∀ {s : ℝ}, 0 < s → s ≤ D.T →
      F s = chemFluxLifted p (D.u s) := by
    intro s hs0 hsT
    funext y
    simp [hF, hs0, hsT]
  have hF_bound : ∀ s y, |F s y| ≤ CQ := by
    intro s y
    simp only [hF]
    split_ifs with hs
    · rw [hCQ]
      exact Chemotaxis.IntervalConjugateChemFluxIntegrable.chemFluxLifted_sup_bound_of_ball
        p D.hM.le (D.hbound s hs.1 hs.2) (D.hnonneg s hs.1 hs.2)
          (D.hcont s hs.1 hs.2) y
    · simpa using hCQ_nn
  have hF_meas : Measurable (Function.uncurry F) := by
    have hbase :=
      Chemotaxis.Paper2.chemFluxLifted_uncurry_measurable
        (p := p) (u := D.u) D.hmeas
    simp only [hF]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    intro s
    simp only [hF]
    split_ifs with hs
    · exact Chemotaxis.IntervalDuhamelIntegrability.chemFluxLifted_integrable_of_continuous
        p (D.hbound s hs.1 hs.2) D.hM.le (D.hcont s hs.1 hs.2)
          (D.hnonneg s hs.1 hs.2)
    · simp
  have ht2 : 0 < t / 2 := by positivity
  obtain ⟨HQ, hHQ_nn, hQholder⟩ :=
    conjugateMild_chemFlux_positiveTime_holder D hu₀ hu₀_meas
      hθ0 hθhalf ht2
  have hF_cont : ∀ s, t / 2 < s → s < t →
      ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs2 hst
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact (Chemotaxis.IntervalDuhamelIntegrability.chemFluxLifted_continuous_of_continuous
      p (D.hcont s hs0 hsT) (D.hnonneg s hs0 hsT)).continuousOn
  have hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        |F s a - F s b| ≤ HQ * |a - b| ^ θ := by
    intro s hs2 hst a b ha hb
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact hQholder s ⟨le_of_lt hs2, hsT⟩ a b ha hb
  have hF0 : ∀ s, F s 0 = 0 := by
    intro s
    simp only [hF]
    split_ifs
    · exact Chemotaxis.IntervalCoupledRegularityBootstrap.chemFluxLifted_endpoint_zero
        p (D.u s)
    · rfl
  have hF1 : ∀ s, F s 1 = 0 := by
    intro s
    simp only [hF]
    split_ifs
    · exact Chemotaxis.IntervalCoupledRegularityBootstrap.chemFluxLifted_endpoint_one
        p (D.u s)
    · rfl
  have hcut :=
    Chemotaxis.IntervalNeumannFullKernel.intervalConjugateDuhamel_hasDerivAt_fst_of_late_holder
      ht hθ0 (by linarith : θ < 1) hCQ_nn hHQ_nn hF_meas hF_int hF_bound
        hF_cont hF_holder hF0 hF1 hx
  have hfun_eq : ∀ z : ℝ,
      (∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z) =
      ∫ s in (0 : ℝ)..t, intervalConjugateKernelOperator (t - s) (F s) z := by
    intro z
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hder_eq :
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ =>
          intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s) (F s) z) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hev :
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z)
        =ᶠ[𝓝 x]
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalConjugateKernelOperator (t - s) (F s) z) :=
    Filter.Eventually.of_forall hfun_eq
  exact (hev.hasDerivAt_iff.mpr hcut).congr_deriv hder_eq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
open Chemotaxis.IntervalNeumannFullKernel (intervalConjugateDuhamel_deriv_integral_uniformBound_of_late_holder) in
/-- The derivative integral in the actual chemotaxis leg is uniformly bounded
over the closed spatial interval at each positive time. -/
theorem conjugateMild_chemDuhamel_deriv_uniformBound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {θ t : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < (1 / 2 : ℝ))
    (ht : 0 < t) (htT : t ≤ D.T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxLifted p (D.u s)) z) x| ≤ C := by
  set CQ : ℝ := D.M * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * D.M ^ p.γ))) with hCQ
  have hCQ_nn : 0 ≤ CQ := by
    rw [hCQ]
    exact mul_nonneg D.hM.le
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg p.hν.le
          (Real.rpow_nonneg D.hM.le _))))
  set F : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then chemFluxLifted p (D.u s) y else 0 with hF
  have hF_eq : ∀ {s : ℝ}, 0 < s → s ≤ D.T →
      F s = chemFluxLifted p (D.u s) := by
    intro s hs0 hsT
    funext y
    simp [hF, hs0, hsT]
  have hF_bound : ∀ s y, |F s y| ≤ CQ := by
    intro s y
    simp only [hF]
    split_ifs with hs
    · rw [hCQ]
      exact Chemotaxis.IntervalConjugateChemFluxIntegrable.chemFluxLifted_sup_bound_of_ball
        p D.hM.le (D.hbound s hs.1 hs.2) (D.hnonneg s hs.1 hs.2)
          (D.hcont s hs.1 hs.2) y
    · simpa using hCQ_nn
  have hF_meas : Measurable (Function.uncurry F) := by
    have hbase := Chemotaxis.Paper2.chemFluxLifted_uncurry_measurable
      (p := p) (u := D.u) D.hmeas
    simp only [hF]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    intro s
    simp only [hF]
    split_ifs with hs
    · exact Chemotaxis.IntervalDuhamelIntegrability.chemFluxLifted_integrable_of_continuous
        p (D.hbound s hs.1 hs.2) D.hM.le (D.hcont s hs.1 hs.2)
          (D.hnonneg s hs.1 hs.2)
    · simp
  have ht2 : 0 < t / 2 := by positivity
  obtain ⟨HQ, hHQ_nn, hQholder⟩ :=
    conjugateMild_chemFlux_positiveTime_holder D hu₀ hu₀_meas
      hθ0 hθhalf ht2
  have hF_cont : ∀ s, t / 2 < s → s < t →
      ContinuousOn (F s) (Set.Icc (0 : ℝ) 1) := by
    intro s hs2 hst
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact (Chemotaxis.IntervalDuhamelIntegrability.chemFluxLifted_continuous_of_continuous
      p (D.hcont s hs0 hsT) (D.hnonneg s hs0 hsT)).continuousOn
  have hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
        |F s a - F s b| ≤ HQ * |a - b| ^ θ := by
    intro s hs2 hst a b ha hb
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact hQholder s ⟨le_of_lt hs2, hsT⟩ a b ha hb
  have hF0 : ∀ s, F s 0 = 0 := by
    intro s
    simp only [hF]
    split_ifs
    · exact Chemotaxis.IntervalCoupledRegularityBootstrap.chemFluxLifted_endpoint_zero
        p (D.u s)
    · rfl
  have hF1 : ∀ s, F s 1 = 0 := by
    intro s
    simp only [hF]
    split_ifs
    · exact Chemotaxis.IntervalCoupledRegularityBootstrap.chemFluxLifted_endpoint_one
        p (D.u s)
    · rfl
  obtain ⟨C, hC, hbound⟩ :=
    intervalConjugateDuhamel_deriv_integral_uniformBound_of_late_holder
        ht hθ0 (by linarith : θ < 1) hCQ_nn hHQ_nn hF_meas hF_int hF_bound
          hF_cont hF_holder hF0 hF1
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hder_eq :
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s) (F s) z) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  rw [hder_eq]
  exact hbound x hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The reaction Duhamel leg of the faithful mild solution is spatially
differentiable at every positive time. -/
theorem conjugateMild_logisticDuhamel_hasDerivAt
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    HasDerivAt
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z)
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z) x)
      x := by
  set CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α) with hCL
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  set F : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then logisticLifted p (D.u s) y else 0 with hF
  have hF_eq : ∀ {s : ℝ}, 0 < s → s ≤ D.T →
      F s = logisticLifted p (D.u s) := by
    intro s hs0 hsT
    funext y
    simp [hF, hs0, hsT]
  have hF_bound : ∀ s y, |F s y| ≤ CL := by
    intro s y
    simp only [hF]
    split_ifs with hs
    · rw [hCL]
      exact logisticLifted_orderBox_bound D.hM D.hbound s hs.1 hs.2 y
    · simpa using hCL_nn
  have hF_meas : Measurable (Function.uncurry F) := by
    have hbase :=
      logisticLifted_uncurry_measurable (p := p) (u := D.u) D.hmeas
    simp only [hF]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    intro s
    simp only [hF]
    split_ifs with hs
    · exact Chemotaxis.IntervalDuhamelIntegrability.logisticLifted_integrable_of_continuous
        p (D.hbound s hs.1 hs.2) D.hM.le (D.hcont s hs.1 hs.2)
    · simp
  have hcut :=
    Chemotaxis.IntervalDuhamelSpatialLeibniz.intervalFullDuhamel_hasDerivAt_fst
      ht hF_meas hF_int hCL_nn hF_bound x
  have hfun_eq : ∀ z : ℝ,
      (∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z) =
      ∫ s in (0 : ℝ)..t, intervalFullSemigroupOperator (t - s) (F s) z := by
    intro z
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hder_eq :
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ =>
          intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hev :
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z)
        =ᶠ[𝓝 x]
      (fun z : ℝ => ∫ s in (0 : ℝ)..t,
        intervalFullSemigroupOperator (t - s) (F s) z) :=
    Filter.Eventually.of_forall hfun_eq
  exact (hev.hasDerivAt_iff.mpr hcut).congr_deriv hder_eq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform bound for the differentiated reaction Duhamel leg. -/
theorem conjugateMild_logisticDuhamel_deriv_abs_le
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    |∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) x| ≤
      Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        (2 * Real.sqrt t) * (D.M * (p.a + p.b * D.M ^ p.α)) := by
  set CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α) with hCL
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  set F : ℝ → ℝ → ℝ := fun s y =>
    if 0 < s ∧ s ≤ D.T then logisticLifted p (D.u s) y else 0 with hF
  have hF_eq : ∀ {s : ℝ}, 0 < s → s ≤ D.T →
      F s = logisticLifted p (D.u s) := by
    intro s hs0 hsT
    funext y
    simp [hF, hs0, hsT]
  have hF_bound : ∀ s y, |F s y| ≤ CL := by
    intro s y
    simp only [hF]
    split_ifs with hs
    · rw [hCL]
      exact logisticLifted_orderBox_bound D.hM D.hbound s hs.1 hs.2 y
    · simpa using hCL_nn
  have hF_meas : Measurable (Function.uncurry F) := by
    have hbase := logisticLifted_uncurry_measurable (p := p) (u := D.u) D.hmeas
    simp only [hF]
    refine Measurable.ite ?_ hbase measurable_const
    exact ((isOpen_Ioi.preimage continuous_fst).measurableSet).inter
      ((isClosed_Iic.preimage continuous_fst).measurableSet)
  have hF_int : ∀ s, Integrable (F s) (intervalMeasure 1) := by
    intro s
    simp only [hF]
    split_ifs with hs
    · exact Chemotaxis.IntervalDuhamelIntegrability.logisticLifted_integrable_of_continuous
        p (D.hbound s hs.1 hs.2) D.hM.le (D.hcont s hs.1 hs.2)
    · simp
  have hGrad_int : IntervalIntegrable
      (fun s : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x)
      volume 0 t :=
    Chemotaxis.IntervalDuhamelIntegrability.gradDuhamel_intervalIntegrable_of_joint_measurable
      ht hF_meas hCL_nn hF_bound x
  have hcut := Chemotaxis.IntervalGradDuhamelBound.gradDuhamel_sup_bound
    ht le_rfl hF_int hCL_nn hF_bound x hGrad_int
  have hder_eq :
      (∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (F s) z) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  rw [hder_eq, hCL]
  exact hcut
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- At every positive time, the faithful conjugate mild solution is spatially
differentiable at every interior point, with the derivative obtained by
differentiating each of the three actual mild-equation legs. -/
theorem conjugateMild_intervalDomainLift_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {θ t x : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < (1 / 2 : ℝ))
    (ht : 0 < t) (htT : t ≤ D.T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (D.u t))
      ((∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
          intervalDomainLift u₀ y ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalConjugateKernelOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x)
        + ∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) x)
      x := by
  have hinit :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
      ht hu₀_meas hu₀ x
  have hchem := conjugateMild_chemDuhamel_hasDerivAt_interior
    D hu₀ hu₀_meas hθ0 hθhalf ht htT hx
  have hreact := conjugateMild_logisticDuhamel_hasDerivAt D ht htT (x := x)
  let rhs : ℝ → ℝ := fun z =>
    intervalFullSemigroupOperator t (intervalDomainLift u₀) z
      + (-p.χ₀) * (∫ s in (0 : ℝ)..t,
          intervalConjugateKernelOperator (t - s) (chemFluxLifted p (D.u s)) z)
      + ∫ s in (0 : ℝ)..t,
          intervalFullSemigroupOperator (t - s) (logisticLifted p (D.u s)) z
  have hrhs : HasDerivAt rhs
      ((∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
          intervalDomainLift u₀ y ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalConjugateKernelOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x)
        + ∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) x) x := by
    dsimp [rhs]
    exact (hinit.add (hchem.const_mul (-p.χ₀))).add hreact
  have hev : intervalDomainLift (D.u t) =ᶠ[𝓝 x] rhs := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hm := D.hmild t ht htT ⟨z, hzIcc⟩
    simpa [rhs, intervalDomainLift, hzIcc, intervalConjugateDuhamelMap] using hm
  exact hev.hasDerivAt_iff.mpr hrhs
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On each fixed positive-time slice, the interior spatial derivative of the
faithful mild solution has a finite uniform bound. -/
theorem conjugateMild_intervalDomainLift_deriv_uniformBound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionData p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalDomainLift (D.u t)) x| ≤ C := by
  obtain ⟨Cchem, hCchem, hchem_bound⟩ :=
    conjugateMild_chemDuhamel_deriv_uniformBound D hu₀ hu₀_meas
      (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) ht htT
  set Cinit : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
      t ^ (-(1 / 2) : ℝ) * D.M with hCinit
  set CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α) with hCL
  set Creact : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
      (2 * Real.sqrt t) * CL with hCreact
  set C : ℝ := Cinit + |p.χ₀| * Cchem + Creact with hC
  have hCinit_nn : 0 ≤ Cinit := by
    rw [hCinit]
    exact mul_nonneg
      (mul_nonneg
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
        (Real.rpow_nonneg ht.le _)) D.hM.le
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  have hCreact_nn : 0 ≤ Creact := by
    rw [hCreact]
    exact mul_nonneg
      (mul_nonneg
        Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg t))) hCL_nn
  have hC_nn : 0 ≤ C := by
    rw [hC]
    exact add_nonneg
      (add_nonneg hCinit_nn (mul_nonneg (abs_nonneg _) hCchem)) hCreact_nn
  refine ⟨C, hC_nn, ?_⟩
  intro x hx
  have hwhole := conjugateMild_intervalDomainLift_hasDerivAt_interior
    D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) ht htT hx
  have hinit :=
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
      ht hu₀_meas hu₀ x
  have hinit_bound :
      |∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
          intervalDomainLift u₀ y ∂(intervalMeasure 1)| ≤ Cinit := by
    have h :=
      IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_Linfty_pointwise_sqrt_t
          ht hu₀_meas hu₀ x
    rw [hinit.deriv] at h
    simpa [Cinit] using h
  have hchem_bound_x := hchem_bound x (Set.Ioo_subset_Icc_self hx)
  have hreact_bound := conjugateMild_logisticDuhamel_deriv_abs_le D ht htT (x := x)
  rw [hwhole.deriv]
  calc
    |(∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
          intervalDomainLift u₀ y ∂(intervalMeasure 1))
        + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalConjugateKernelOperator (t - s)
              (chemFluxLifted p (D.u s)) z) x)
        + ∫ s in (0 : ℝ)..t, deriv
            (fun z : ℝ => intervalFullSemigroupOperator (t - s)
              (logisticLifted p (D.u s)) z) x|
        ≤ |∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
              intervalDomainLift u₀ y ∂(intervalMeasure 1)|
          + |(-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
              (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                (chemFluxLifted p (D.u s)) z) x)|
          + |∫ s in (0 : ℝ)..t, deriv
              (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) x| := by
            linarith [abs_add_le
              ((∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
                intervalDomainLift u₀ y ∂(intervalMeasure 1)) +
                  (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
                    (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                      (chemFluxLifted p (D.u s)) z) x))
              (∫ s in (0 : ℝ)..t, deriv
                (fun z : ℝ => intervalFullSemigroupOperator (t - s)
                  (logisticLifted p (D.u s)) z) x),
              abs_add_le
                (∫ y, deriv (fun z : ℝ => intervalNeumannFullKernel t z y) x *
                  intervalDomainLift u₀ y ∂(intervalMeasure 1))
                ((-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
                  (fun z : ℝ => intervalConjugateKernelOperator (t - s)
                    (chemFluxLifted p (D.u s)) z) x))]
    _ ≤ Cinit + |p.χ₀| * Cchem + Creact := by
      rw [abs_mul, abs_neg, hCreact, hCL]
      gcongr
    _ = C := hC.symm
end Chemotaxis.Paper2
end
end


