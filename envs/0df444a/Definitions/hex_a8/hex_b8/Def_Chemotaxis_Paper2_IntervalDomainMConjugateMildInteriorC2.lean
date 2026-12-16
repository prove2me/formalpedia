-- Prove2me | Definitions.hex_a8.hex_b8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildInteriorC2
-- name    : Chemotaxis_Paper2_IntervalDomainMConjugateMildInteriorC2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:09:15.082121+00:00
-- url     : https://prove2.me/theorems/a8b81d76-be04-572d-b12c-0e5ad8162959
-- title:
--   Second spatial regularity and one-sided Neumann limits
-- statement:
--   For a general power conjugate mild solution with lifted initial data bounded in absolute value by $M$ and almost everywhere strongly measurable on $[0,1]$, the logistic source is uniformly spatially Hölder on the physical interior of each positive-time strip. The scalar reaction is Lipschitz on the nonnegative range $[0,M]$ without imposing $\alpha\ge1$. At each $0<t\le T$, the first spatial derivative of the reaction Duhamel contribution is differentiable in the interior, and its first and second derivative profiles are continuous on $[0,1]$. The mild solution slice is twice continuously differentiable on the closed interval in the one-sided sense at the endpoints and satisfies
--   $$
--   \lim_{x\downarrow0}u_x(t,x)=0,\qquad \lim_{x\uparrow1}u_x(t,x)=0.
--   $$
--
--   The reaction estimates identify its contribution to the first and second spatial derivatives. The slice regularity and limits specify the closed-interval spatial regularity and the homogeneous Neumann boundary condition at every positive time in the solution window.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildInteriorC2.lean, lines 33-753, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_11.hex_07.Def_Chemotaxis_Paper2_IntervalConjugateMildInteriorC2
import Definitions.hex_92.hex_9b.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildPositiveTimeC2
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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- On every positive-time strip, the actual logistic source is spatially
Holder on the physical interior.  No assumption `1 ≤ alpha` is needed: the
solution is nonnegative and the one-sided scalar reaction is Lipschitz on
`[0,M]`. -/
theorem conjugateMildM_logisticLifted_positiveTime_holder_uniform
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t, τ ≤ t → t ≤ D.T →
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        |logisticLifted p (D.u t) x - logisticLifted p (D.u t) y| ≤
          H * |x - y| ^ (1 / 4 : ℝ) := by
  obtain ⟨CU, hCU_nn, hUderiv_bound⟩ :=
    conjugateMildM_intervalDomainLift_deriv_positiveTime_uniformBound
      D hu₀ hu₀_meas hτ
  obtain ⟨L, hLpos, hL⟩ :=
    Chemotaxis.IntervalLogisticLipschitz.intervalLogisticReaction_lipschitz_on_nonneg_bounded
      p D.hM
  set H : ℝ := L * CU with hH
  have hH_nn : 0 ≤ H := by rw [hH]; exact mul_nonneg hLpos.le hCU_nn
  refine ⟨H, hH_nn, ?_⟩
  intro t hτt htT x hx y hy
  have ht : 0 < t := lt_of_lt_of_le hτ hτt
  let U : ℝ → ℝ := intervalDomainLift (D.u t)
  have hUdiff : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ U z := by
    intro z hz
    simpa [U] using
      (conjugateMildM_intervalDomainLift_hasDerivAt_interior
        D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
          ht htT hz).differentiableAt
  have hUd_bound : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ‖deriv U z‖ ≤ CU := by
    intro z hz
    simpa [U, Real.norm_eq_abs] using hUderiv_bound t hτt htT z hz
  have hUlip : |U x - U y| ≤ CU * |x - y| :=
    abs_sub_le_mul_abs_sub_of_deriv_bound_Ioo hUdiff hUd_bound hx hy
  have hxIcc := Set.Ioo_subset_Icc_self hx
  have hyIcc := Set.Ioo_subset_Icc_self hy
  have hUx_nn : 0 ≤ U x := by
    simpa [U, intervalDomainLift, hxIcc] using
      D.hc.le.trans (D.hfloor t ht htT ⟨x, hxIcc⟩)
  have hUy_nn : 0 ≤ U y := by
    simpa [U, intervalDomainLift, hyIcc] using
      D.hc.le.trans (D.hfloor t ht htT ⟨y, hyIcc⟩)
  have hUx_le : U x ≤ D.M := by
    have h := D.hbound t ht htT ⟨x, hxIcc⟩
    simpa [U, intervalDomainLift, hxIcc] using (abs_le.mp h).2
  have hUy_le : U y ≤ D.M := by
    have h := D.hbound t ht htT ⟨y, hyIcc⟩
    simpa [U, intervalDomainLift, hyIcc] using (abs_le.mp h).2
  have hscalar := hL (U x) (U y) hUx_nn hUx_le hUy_nn hUy_le
  have hsrc_x : logisticLifted p (D.u t) x =
      U x * (p.a - p.b * (U x) ^ p.α) := by
    simp [logisticLifted,
      Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
      U, intervalDomainLift, hxIcc]
  have hsrc_y : logisticLifted p (D.u t) y =
      U y * (p.a - p.b * (U y) ^ p.α) := by
    simp [logisticLifted,
      Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
      U, intervalDomainLift, hyIcc]
  rw [hsrc_x, hsrc_y]
  calc
    |U x * (p.a - p.b * U x ^ p.α) -
        U y * (p.a - p.b * U y ^ p.α)|
        ≤ L * |U x - U y| := hscalar
    _ ≤ L * (CU * |x - y|) :=
      mul_le_mul_of_nonneg_left hUlip hLpos.le
    _ = H * |x - y| := by rw [hH]; ring
    _ ≤ H * |x - y| ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (unitInterval_abs_sub_le_rpow (by norm_num) (by norm_num) hxIcc hyIcc)
        hH_nn
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The first spatial derivative of the actual reaction Duhamel leg is
differentiable at every positive-time interior point. -/
theorem conjugateMildM_logisticDuhamel_deriv_hasDerivAt_interior
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y)
      (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x)
      x := by
  set CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α) with hCL
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  set F : ℝ → ℝ → ℝ := fun s y ↦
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
    have hbase := logisticLifted_uncurry_measurable
      (p := p) (u := D.u) D.hmeas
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
  have ht2 : 0 < t / 2 := by positivity
  obtain ⟨HQ, hHQ_nn, hQholder⟩ :=
    conjugateMildM_logisticLifted_positiveTime_holder_uniform
      D hu₀ hu₀_meas ht2
  have hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F s a - F s b| ≤ HQ * |a - b| ^ (1 / 4 : ℝ) := by
    intro s hs2 hst a ha b hb
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact hQholder s (le_of_lt hs2) hsT a ha b hb
  have hcut := intervalFullDuhamel_deriv_hasDerivAt_of_late_holder
    ht (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      hCL_nn hHQ_nn hF_meas hF_int hF_bound hF_holder hx
  have hfun_eq : ∀ y : ℝ,
      (∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y := by
    intro y
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hder_eq :
      (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x) =
      ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have hev :
      (fun y ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) =ᶠ[nhds x]
      (fun y ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) :=
    Filter.Eventually.of_forall hfun_eq
  exact (hev.hasDerivAt_iff.mpr hcut).congr_deriv hder_eq.symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- The first and second spatial derivative profiles of the actual reaction
Duhamel leg are continuous on the closed physical interval. -/
theorem conjugateMildM_logisticDuhamel_spatialDerivs_continuousOn_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    (ContinuousOn
        (fun x ↦ ∫ s in (0 : ℝ)..t, deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s)
            (logisticLifted p (D.u s)) z) x)
        (Set.Icc (0 : ℝ) 1)) ∧
      ContinuousOn
        (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
          (fun z ↦ intervalFullSemigroupOperator (t - s)
            (logisticLifted p (D.u s)) z) y) x)
        (Set.Icc (0 : ℝ) 1) := by
  set CL : ℝ := D.M * (p.a + p.b * D.M ^ p.α) with hCL
  have hCL_nn : 0 ≤ CL := by
    rw [hCL]
    exact mul_nonneg D.hM.le
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg D.hM.le _)))
  set F : ℝ → ℝ → ℝ := fun s y ↦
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
    have hbase := logisticLifted_uncurry_measurable
      (p := p) (u := D.u) D.hmeas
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
  have ht2 : 0 < t / 2 := by positivity
  obtain ⟨HQ, hHQ_nn, hQholder⟩ :=
    conjugateMildM_logisticLifted_positiveTime_holder_uniform
      D hu₀ hu₀_meas ht2
  have hF_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |F s a - F s b| ≤ HQ * |a - b| ^ (1 / 4 : ℝ) := by
    intro s hs2 hst a ha b hb
    have hs0 : 0 < s := lt_trans ht2 hs2
    have hsT : s ≤ D.T := (le_of_lt hst).trans htT
    rw [hF_eq hs0 hsT]
    exact hQholder s (le_of_lt hs2) hsT a ha b hb
  have hcut₁ := intervalFullDuhamel_firstDeriv_continuousOn_Icc_of_bounded
    ht hCL_nn hF_meas hF_int hF_bound
  have hcut₂ := intervalFullDuhamel_secondDeriv_continuousOn_Icc_of_late_holder
    ht (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      hCL_nn hHQ_nn hF_meas hF_int hF_bound hF_holder
  have heq₁ : ∀ x,
      (∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) x) =
      ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) x := by
    intro x
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  have heq₂ : ∀ x,
      (∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x) =
      ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s) (F s) z) y) x := by
    intro x
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    rw [hF_eq hs.1 (hs.2.trans htT)]
  exact ⟨hcut₁.congr (fun x _hx ↦ heq₁ x),
    hcut₂.congr (fun x _hx ↦ heq₂ x)⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed-interval continuity of the first derivative profile of the actual
reaction Duhamel leg. -/
theorem conjugateMildM_logisticDuhamel_firstDeriv_continuousOn_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) x)
      (Set.Icc (0 : ℝ) 1) :=
  (conjugateMildM_logisticDuhamel_spatialDerivs_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Closed-interval continuity of the second derivative profile of the actual
reaction Duhamel leg. -/
theorem conjugateMildM_logisticDuhamel_secondDeriv_continuousOn_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContinuousOn
      (fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x)
      (Set.Icc (0 : ℝ) 1) :=
  (conjugateMildM_logisticDuhamel_spatialDerivs_continuousOn_Icc
    D hu₀ hu₀_meas ht htT).2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded) in
/-- Every positive-time faithful mild slice is spatially `C²` on the closed
physical interval.  The endpoint derivatives are obtained by extending the
two interior differentiation identities through the continuous first- and
second-derivative profiles. -/
theorem conjugateMildM_intervalDomainLift_contDiffOn_two_closed
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    ContDiffOn ℝ 2 (intervalDomainLift (D.u t)) (Set.Icc (0 : ℝ) 1) := by
  let U : ℝ → ℝ := intervalDomainLift (D.u t)
  let I₁ : ℝ → ℝ := fun x ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) x
  let C₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) x
  let R₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) x
  let D₁ : ℝ → ℝ := fun x ↦ I₁ x + (-p.χ₀) * C₁ x + R₁ x
  let I₂ : ℝ → ℝ := fun x ↦ deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) y) x
  let C₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) y) x
  let R₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv (fun y ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) y) x
  let D₂ : ℝ → ℝ := fun x ↦ I₂ x + (-p.χ₀) * C₂ x + R₂ x
  have hu₀_int : Integrable (intervalDomainLift u₀) (intervalMeasure 1) :=
    Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound hu₀_meas hu₀
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    exact intervalDomainLift_continuousOn_Icc_of_continuous_slice
      (D.hcont t ht htT)
  have hI₁cont : ContinuousOn I₁ (Set.Icc (0 : ℝ) 1) := by
    exact
      (IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_continuous_of_bounded
        ht hu₀_meas hu₀).continuousOn
  have hC₁cont : ContinuousOn C₁ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_firstDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hR₁cont : ContinuousOn R₁ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_firstDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hD₁cont : ContinuousOn D₁ (Set.Icc (0 : ℝ) 1) := by
    dsimp [D₁]
    exact (hI₁cont.add (continuousOn_const.mul hC₁cont)).add hR₁cont
  have hI₂cont : ContinuousOn I₂ (Set.Icc (0 : ℝ) 1) := by
    exact
      intervalFullSemigroupOperator_secondDeriv_continuousOn_Icc_of_bounded
        ht hu₀_int hu₀
  have hC₂cont : ContinuousOn C₂ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_secondDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hR₂cont : ContinuousOn R₂ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_secondDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hD₂cont : ContinuousOn D₂ (Set.Icc (0 : ℝ) 1) := by
    dsimp [D₂]
    exact (hI₂cont.add (continuousOn_const.mul hC₂cont)).add hR₂cont
  have hUder : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt U (D₁ x) x := by
    intro x hx
    have hwhole := conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hx
    have hinit :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
        ht hu₀_meas hu₀ x
    have hcoef :
        ((∫ y, deriv (fun z : ℝ ↦ intervalNeumannFullKernel t z y) x *
            intervalDomainLift u₀ y ∂(intervalMeasure 1))
          + (-p.χ₀) * (∫ s in (0 : ℝ)..t, deriv
              (fun z ↦ intervalConjugateKernelOperator (t - s)
                (chemFluxMLifted p (D.u s)) z) x)
          + ∫ s in (0 : ℝ)..t, deriv
              (fun z ↦ intervalFullSemigroupOperator (t - s)
                (logisticLifted p (D.u s)) z) x) = D₁ x := by
      dsimp [D₁, I₁, C₁, R₁]
      rw [hinit.deriv]
    exact (show HasDerivAt U _ x from hwhole).congr_deriv hcoef
  have hD₁der : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt D₁ (D₂ x) x := by
    intro x hx
    have hinit :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_deriv_fst
        ht hu₀_meas hu₀ x
    have hinit' : HasDerivAt I₁ (I₂ x) x := by
      dsimp [I₁, I₂]
      exact hinit.congr_deriv hinit.deriv.symm
    have hchem : HasDerivAt C₁ (C₂ x) x := by
      exact conjugateMildM_chemDuhamel_deriv_hasDerivAt_interior
        D hu₀ hu₀_meas ht htT hx
    have hreact : HasDerivAt R₁ (R₂ x) x := by
      exact conjugateMildM_logisticDuhamel_deriv_hasDerivAt_interior
        D hu₀ hu₀_meas ht htT hx
    dsimp [D₁, D₂]
    exact (hinit'.add (hchem.const_mul (-p.χ₀))).add hreact
  have hUwithin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt U (D₁ x) (Set.Icc (0 : ℝ) 1) x := by
    intro x hx
    exact hasDerivWithinAt_Icc_of_interior_hasDerivAt
      hUcont hD₁cont hUder hx
  have hD₁within : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt D₁ (D₂ x) (Set.Icc (0 : ℝ) 1) x := by
    intro x hx
    exact hasDerivWithinAt_Icc_of_interior_hasDerivAt
      hD₁cont hD₂cont hD₁der hx
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  have hUdiff : DifferentiableOn ℝ U (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hUwithin x hx).differentiableWithinAt
  have hD₁diff : DifferentiableOn ℝ D₁ (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hD₁within x hx).differentiableWithinAt
  have hUdw : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin U (Set.Icc (0 : ℝ) 1) x = D₁ x := by
    intro x hx
    exact (hUwithin x hx).derivWithin (huniq x hx)
  have hD₁dw : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin D₁ (Set.Icc (0 : ℝ) 1) x = D₂ x := by
    intro x hx
    exact (hD₁within x hx).derivWithin (huniq x hx)
  have hD₁C1 : ContDiffOn ℝ 1 D₁ (Set.Icc (0 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨hD₁diff, ?_, ?_⟩
    · norm_num
    exact (contDiffOn_zero.mpr hD₂cont).congr hD₁dw
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨hUdiff, ?_, ?_⟩
  · norm_num
  exact hD₁C1.congr hUdw
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Genuine one-sided homogeneous Neumann limits for every positive-time
faithful mild slice. -/
theorem conjugateMildM_intervalDomainLift_neumannLimits
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ D.T) :
    Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (deriv (intervalDomainLift (D.u t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  let U : ℝ → ℝ := intervalDomainLift (D.u t)
  let I₁ : ℝ → ℝ := fun x ↦ deriv
    (fun z ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) z) x
  let C₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv
    (fun z ↦ intervalConjugateKernelOperator (t - s)
      (chemFluxMLifted p (D.u s)) z) x
  let R₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..t, deriv
    (fun z ↦ intervalFullSemigroupOperator (t - s)
      (logisticLifted p (D.u s)) z) x
  let D₁ : ℝ → ℝ := fun x ↦ I₁ x + (-p.χ₀) * C₁ x + R₁ x
  have hI₁cont : ContinuousOn I₁ (Set.Icc (0 : ℝ) 1) := by
    exact
      (IntervalNeumannFullKernel.intervalFullSemigroupOperator_deriv_continuous_of_bounded
        ht hu₀_meas hu₀).continuousOn
  have hC₁cont : ContinuousOn C₁ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_chemDuhamel_firstDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hR₁cont : ContinuousOn R₁ (Set.Icc (0 : ℝ) 1) := by
    exact conjugateMildM_logisticDuhamel_firstDeriv_continuousOn_Icc
      D hu₀ hu₀_meas ht htT
  have hD₁cont : ContinuousOn D₁ (Set.Icc (0 : ℝ) 1) := by
    dsimp [D₁]
    exact (hI₁cont.add (continuousOn_const.mul hC₁cont)).add hR₁cont
  have hder_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv U x = D₁ x := by
    intro x hx
    have hwhole := conjugateMildM_intervalDomainLift_hasDerivAt_interior
      D hu₀ hu₀_meas (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ht htT hx
    have hinit :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_hasDerivAt_fst
        ht hu₀_meas hu₀ x
    dsimp [U, D₁, I₁, C₁, R₁]
    rw [hwhole.deriv, hinit.deriv]
  have hI₁0 : I₁ 0 = 0 := by
    exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_zero_eq_zero
      t (intervalDomainLift u₀)
  have hI₁1 : I₁ 1 = 0 := by
    exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_one_eq_zero
      t (intervalDomainLift u₀)
  have hC₁0 : C₁ 0 = 0 := by
    dsimp [C₁]
    rw [show (fun s ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) 0) = fun _ ↦ 0 from by
      funext s
      exact
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_deriv_at_zero_eq_zero
        (t - s) (chemFluxMLifted p (D.u s))]
    simp
  have hC₁1 : C₁ 1 = 0 := by
    dsimp [C₁]
    rw [show (fun s ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) 1) = fun _ ↦ 0 from by
      funext s
      exact
        Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_deriv_at_one_eq_zero
        (t - s) (chemFluxMLifted p (D.u s))]
    simp
  have hR₁0 : R₁ 0 = 0 := by
    dsimp [R₁]
    rw [show (fun s ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) 0) = fun _ ↦ 0 from by
      funext s
      exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_zero_eq_zero
        (t - s) (logisticLifted p (D.u s))]
    simp
  have hR₁1 : R₁ 1 = 0 := by
    dsimp [R₁]
    rw [show (fun s ↦ deriv
        (fun z ↦ intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) 1) = fun _ ↦ 0 from by
      funext s
      exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_one_eq_zero
        (t - s) (logisticLifted p (D.u s))]
    simp
  have hD₁0 : D₁ 0 = 0 := by
    dsimp [D₁]
    rw [hI₁0, hC₁0, hR₁0]
    ring
  have hD₁1 : D₁ 1 = 0 := by
    dsimp [D₁]
    rw [hI₁1, hC₁1, hR₁1]
    ring
  have hIoo_right : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hIoo_left : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (by norm_num)
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  constructor
  · have hIccR : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset hIoo_right Set.Ioo_subset_Icc_self
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] (0 : ℝ) :=
      (nhdsWithin_le_iff).mpr hIccR
    have hlim : Tendsto D₁ (𝓝[>] (0 : ℝ)) (𝓝 (D₁ 0)) :=
      (hD₁cont 0 h0Icc).tendsto.mono_left hle
    rw [hD₁0] at hlim
    have heq : (fun x ↦ deriv U x) =ᶠ[𝓝[>] (0 : ℝ)] D₁ := by
      filter_upwards [hIoo_right] with x hx
      exact hder_eq x hx
    exact hlim.congr' heq.symm
  · have hIccL : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset hIoo_left Set.Ioo_subset_Icc_self
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] (1 : ℝ) :=
      (nhdsWithin_le_iff).mpr hIccL
    have hlim : Tendsto D₁ (𝓝[<] (1 : ℝ)) (𝓝 (D₁ 1)) :=
      (hD₁cont 1 h1Icc).tendsto.mono_left hle
    rw [hD₁1] at hlim
    have heq : (fun x ↦ deriv U x) =ᶠ[𝓝[<] (1 : ℝ)] D₁ := by
      filter_upwards [hIoo_left] with x hx
      exact hder_eq x hx
    exact hlim.congr' heq.symm
end Chemotaxis.Paper2
end
end


