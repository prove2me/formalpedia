-- Prove2me | Definitions.hex_b9.hex_8c.Def_Chemotaxis_Paper3_IntervalDomainClassicalRestartPointwise
-- name    : Chemotaxis_Paper3_IntervalDomainClassicalRestartPointwise
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:47:41.88695+00:00
-- url     : https://prove2.me/theorems/b98c73b0-323a-5b41-bd0f-405ca1cc44b9
-- title:
--   Pointwise Duhamel restart on the closed Neumann interval
-- statement:
--   For a window starting at $a$ with length $h\ge0$, define the relative-time trajectory by
--   $$
--   U(r,x)=u\bigl(a+\min\{h,\max\{0,r\}\},x\bigr),\qquad x\in[0,1].
--   $$
--   For $r\in[0,h]$, this is $u(a+r,x)$. If $(u,v)$ is a classical solution up to $T$ with homogeneous Neumann conditions, $a>0$, and $a+h<T$, the relative trajectory has continuous spatial slices on the window and is jointly measurable. On $[0,h]\times[0,1]$ the logistic sources agree, and for $m=1$ under the stated solution and window conditions the physical flux agrees with the flux obtained from the Neumann elliptic signal. The auxiliary kernel identities depend only on the input restricted to $[0,1]$. For $m=1$ the physical restart expression agrees with the weak Duhamel expression on the relative-time window and is continuous in space on $[0,1]$ for $0<r\le h$. Writing $\mathcal D_{u(a)}[U]$ for that Duhamel expression with initial slice $u(a,\cdot)$, the pointwise identity is
--   $$
--   u(a+r,x)=\mathcal D_{u(a)}[U](r,x),\qquad 0<r\le h,\quad x\in[0,1].
--   $$
--
--   The restart identity gives equality at every spatial point, including both Neumann endpoints, using only a window strictly inside the positive-time interval of classical existence.
-- source:
--   Chemotaxis/Paper3/IntervalDomainClassicalRestartPointwise.lean, lines 29-314, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_10.hex_ef.Def_Chemotaxis_Paper2_IntervalChiNegPointwiseResolverBounds
import Definitions.hex_2e.hex_80.Def_Chemotaxis_Paper2_IntervalConjugateConePreserved
import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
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
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateDuhamelMap intervalConjugateKernelOperator)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The globally clamped relative-time trajectory attached to a positive
classical restart window. -/
def intervalDomainRestartTrajectory
    (a h : ℝ) (u : ℝ → intervalDomainPoint → ℝ) :
    ℝ → intervalDomainPoint → ℝ :=
  fun r x ↦ u (a + restartTimeClamp h r) x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainRestartTrajectory_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) h) :
    intervalDomainRestartTrajectory a h u r = u (a + r) := by
  funext x
  simp [intervalDomainRestartTrajectory, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainRestartTrajectory_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (intervalDomainRestartTrajectory a h u) := by
  intro r hr _hrh
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint ↦
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint ↦ restartField a h u r x.1) =
      intervalDomainRestartTrajectory a h u r := by
    funext x
    simp [restartField, intervalDomainRestartTrajectory, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainRestartTrajectory_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (intervalDomainRestartTrajectory a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ ↦
      intervalDomainLift (intervalDomainRestartTrajectory a h u q.1) q.2) =
      fun q : ℝ × ℝ ↦
        if q.2 ∈ Set.Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Set.Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, intervalDomainRestartTrajectory,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the faithful `m=1` flux is exactly the
resolver-based flux used by the weak B-form map. -/
theorem restartFluxM_eq_chemFluxLifted_restartTrajectory
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hh : 0 ≤ h)
    (hahT : a + h < T)
    (hr : r ∈ Set.Icc (0 : ℝ) h) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxLifted p (intervalDomainRestartTrajectory a h u r) y := by
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  have ht : a + r ∈ Set.Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hy
  have hvalue :=
    Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds.solution_v_eq_resolver_pointwise_Icc
      hsol ht hy
  have htraj : intervalDomainRestartTrajectory a h u r = u (a + r) :=
    intervalDomainRestartTrajectory_eq hr
  unfold restartFluxM chemFluxLifted
  rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
    restartChemGrad_eq_deriv hsolM ha hh hahT hr hy, hm, Real.rpow_one,
    hgrad, htraj]
  simp only [intervalDomainLift, hy, dif_pos]
  rw [hvalue]
  simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The clamped logistic restart source agrees with the standard weak-map
source on the same physical rectangle. -/
theorem restartLogisticM_eq_logisticLifted_restartTrajectory
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) h) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (intervalDomainRestartTrajectory a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    intervalDomainRestartTrajectory_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_Icc
    {t x : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        y ∈ Set.Icc (0 : ℝ) 1)] with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_Icc
    {t x : ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc (0 : ℝ) 1)) :
    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t f x =
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator t g x := by
  unfold Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        y ∈ Set.Icc (0 : ℝ) 1)] with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical faithful restart candidate is the standard conjugate weak
map evaluated on the clamped relative trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMap
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hh : 0 ≤ h)
    (hahT : a + h < T) (hr : r ∈ Set.Icc (0 : ℝ) h)
    (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMap p (u a)
        (intervalDomainRestartTrajectory a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMap
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxLifted p (intervalDomainRestartTrajectory a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_Icc
    intro y hy
    exact restartFluxM_eq_chemFluxLifted_restartTrajectory
      hsol hm ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator (r - s)
          (logisticLifted p (intervalDomainRestartTrajectory a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_Icc
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectory
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem semigroupRestartDuhamelM_continuousOn_Icc
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hh : 0 ≤ h)
    (hahT : a + h < T) (hr0 : 0 < r) (hrh : r ≤ h) :
    ContinuousOn (semigroupRestartDuhamelM p a h u v r)
      (Set.Icc (0 : ℝ) 1) := by
  let w := intervalDomainRestartTrajectory a h u
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  obtain ⟨M₀, hM₀, hu₀⟩ := exists_solutionLift_abs_bound hsolM
    (t := a) ⟨ha, by linarith [hahT, hh]⟩
  obtain ⟨CQ, hCQ, hq⟩ := exists_restartFluxM_bound hsolM ha hh hahT
  obtain ⟨CL, hCL, hell⟩ := exists_restartLogisticM_bound hsolM ha hh hahT
  have huaCont : Continuous (u a) := solutionSlice_continuous hsolM
    ⟨ha, by linarith [hahT, hh]⟩
  have hLiftMeas : Measurable (intervalDomainLift (u a)) :=
    Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
      huaCont
  have hwCont : HasContinuousSlices h w := by
    simpa [w] using intervalDomainRestartTrajectory_hasContinuousSlices
      hsolM ha hh hahT
  have hwMeas : HasJointMeasurability w := by
    simpa [w] using intervalDomainRestartTrajectory_hasJointMeasurability
      hsolM ha hh hahT
  have hQMeas : Measurable
      (Function.uncurry (fun s y ↦ chemFluxLifted p (w s) y)) :=
    Chemotaxis.Paper2.chemFluxLifted_uncurry_measurable hwMeas
  have hLMeas : Measurable
      (Function.uncurry (fun s y ↦ logisticLifted p (w s) y)) :=
    Chemotaxis.Paper2.logisticLifted_uncurry_measurable hwMeas
  have hQBound : ∀ s, 0 < s → s ≤ h → ∀ y,
      |chemFluxLifted p (w s) y| ≤ CQ := by
    intro s hs0 hsh y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [← restartFluxM_eq_chemFluxLifted_restartTrajectory
          hsol hm ha hh hahT ⟨hs0.le, hsh⟩ hy]
      exact hq s y
    · simp only [chemFluxLifted, intervalDomainLift, dif_neg hy,
        zero_mul, zero_div, abs_zero]
      exact hCQ
  have hLBound : ∀ s, 0 < s → s ≤ h → ∀ y,
      |logisticLifted p (w s) y| ≤ CL := by
    intro s hs0 hsh y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [← restartLogisticM_eq_logisticLifted_restartTrajectory
          (p := p) (a := a) ⟨hs0.le, hsh⟩ hy]
      exact hell s y
    · simp only [logisticLifted, intervalDomainLift, dif_neg hy, abs_zero]
      exact hCL
  have hQInt : ∀ s, 0 < s → s ≤ h →
      Integrable (chemFluxLifted p (w s)) (intervalMeasure 1) := by
    intro s hs hsh
    have hsmeas : Measurable (chemFluxLifted p (w s)) := by
      exact hQMeas.comp
                ((measurable_const.prodMk measurable_id) :
                  Measurable (fun y : ℝ ↦ (s, y)))
    exact intervalMeasure_integrable_of_abs_bound
      hsmeas.aestronglyMeasurable (hQBound s hs hsh)
  have hLslice : ∀ s, AEStronglyMeasurable
      (logisticLifted p (w s)) (intervalMeasure 1) := by
    intro s
    exact (hLMeas.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmapCont : Continuous (fun x : intervalDomainPoint ↦
      intervalConjugateDuhamelMap p (u a) w r x) :=
    IntervalConjugateConePreserved.intervalConjugateDuhamelMap_hasContinuousSlices_of_ball
      hM₀ hCQ hCL hu₀ hLiftMeas hQMeas hLMeas hQInt hLslice hQBound hLBound
      r hr0 hrh
  rw [continuousOn_iff_continuous_domRestrict]
  let e : Set.Icc (0 : ℝ) 1 → intervalDomainPoint := fun x ↦ ⟨x.1, x.2⟩
  have he : Continuous e := by fun_prop
  have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1)
      (semigroupRestartDuhamelM p a h u v r) =
      (fun x ↦ intervalConjugateDuhamelMap p (u a) w r (e x)) := by
    funext x
    exact semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMap
      hsol hm ha hh hahT ⟨hr0.le, hrh⟩ (e x)
  rw [heq]
  exact hmapCont.comp he
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The existing a.e. physical restart identity upgrades to equality at every
point of the closed interval.  No zero-time regularity is used. -/
theorem intervalDomain_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hh : 0 ≤ h)
    (hahT : a + h < T) (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMap p (u a)
          (intervalDomainRestartTrajectory a h u) r x := by
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsolM ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_Icc
    hsol hm ha hh hahT hr0 hrh
  have ht : a + r ∈ Set.Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Set.Icc (0 : ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 (a + r) ht).1.1).continuousOn
  have heqOn : Set.EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMap
    hsol hm ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end
end Chemotaxis.Paper3
end


