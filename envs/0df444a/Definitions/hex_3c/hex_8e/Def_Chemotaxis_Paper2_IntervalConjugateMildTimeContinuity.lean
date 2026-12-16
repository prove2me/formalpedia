-- Prove2me | Definitions.hex_3c.hex_8e.Def_Chemotaxis_Paper2_IntervalConjugateMildTimeContinuity
-- name    : Chemotaxis_Paper2_IntervalConjugateMildTimeContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:21:41.267626+00:00
-- url     : https://prove2.me/theorems/3c8e9ad9-2238-5719-aa28-84458542d1bb
-- title:
--   Positive-time continuity of the conjugate mild trajectory
-- statement:
--   The Neumann heat evolution of a bounded integrable fixed source on $[0,1]$ is jointly continuous on $[\tau_0,T]\times[0,1]$ when $0<\tau_0\le T$, without a continuity assumption on the source. For $0\le c<\ell\le h$, the early Duhamel integrals over $[0,c]$ for the conjugate flux operator and the Neumann heat operator are continuous in the target time on $[\ell,h]$ at each fixed point of $[0,1]$. Their sources are jointly measurable, spatially integrable at every source time, and uniformly bounded in absolute value. For $c<t$, the conjugate tail with the same source assumptions has an absolute bound proportional to $C_Q\sqrt{t-c}$, where $C_Q\ge0$ bounds the flux source. The heat tail with source bounded in absolute value by $C_F\ge0$ satisfies
--   $$
--   \left|\int_c^t (S(t-s)F(s,\cdot))(x)\,ds\right|\le (t-c)C_F,\qquad x\in\mathbb R.
--   $$
--
--   Together these estimates yield continuity of the mild trajectory on $(0,T]$ at each fixed spatial point, including continuity from the left at $T$, under the stated initial-datum boundedness and almost-everywhere strong measurability assumptions.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateMildTimeContinuity.lean, lines 52-304, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3a.hex_20.Def_Chemotaxis_Paper2_IntervalChiNegKernelContinuityOnWindows
import Definitions.hex_61.hex_b0.Def_Chemotaxis_Paper2_IntervalChiNegValueOpCont
import Definitions.hex_34.hex_55.Def_Chemotaxis_Paper2_IntervalConjugateChemFluxIntegrable
import Definitions.hex_8c.hex_16.Def_Chemotaxis_Paper2_IntervalMildPicardThreshold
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set intervalIntegral
open scoped Topology Interval
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateKernelJointMeas (intervalConjugateKernelOperator_s_param_joint_measurable)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_s_param_joint_measurable_prime
  logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound chemFluxLifted_sup_bound_of_ball)
open Chemotaxis.IntervalDuhamelIntegrability (valueDuhamel_sup_bound_universal valueDuhamel_intervalIntegrable_of_joint_measurable)
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A bounded integrable fixed source gives a jointly continuous Neumann heat
profile on every compact positive-time slab.  Unlike `valueOp_src_jointCont`,
no continuity of the source itself is needed because it does not move with the
time parameter. -/
theorem fullSemigroup_fixedSource_jointContinuousOn
    {tau0 T : ℝ} (htau0 : 0 < tau0) (htau0T : tau0 ≤ T)
    {f : ℝ → ℝ} {Cf : ℝ}
    (hf_int : Integrable f (intervalMeasure 1))
    (hf_bound : ∀ y, |f y| ≤ Cf) :
    ContinuousOn
      (fun q : ℝ × ℝ => intervalFullSemigroupOperator q.1 f q.2)
      (Set.Icc tau0 T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (intervalMeasure 1) :=
    ⟨Chemotaxis.IntervalDomain.intervalMeasure_univ_lt_top 1⟩
  have hCf : 0 ≤ Cf := le_trans (abs_nonneg (f 0)) (hf_bound 0)
  open Chemotaxis.Paper2.IntervalChiNegValueOpCont in
    apply MeasureTheory.continuousOn_of_dominated
      (bound := fun _ : ℝ => valueKernelBound tau0 T * Cf)
    · intro q _hq
      have hm : Measurable
          (fun y : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel
              q.1 q.2 y) :=
        fullKernel_joint_measurable.comp
          (f := fun y : ℝ => ((q.1, q.2), y))
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)
      exact hm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
    · intro q hq
      rw [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet,
        MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hqpos : 0 < q.1 := lt_of_lt_of_le htau0 hq.1.1
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg
          (Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_nonneg
            hqpos _ _)]
      exact mul_le_mul
        (fullKernel_le htau0 htau0T hq.1 hq.2 hy)
        (hf_bound y) (abs_nonneg _)
        (valueKernelBound_nonneg htau0)
    · exact integrable_const _
    · change ∀ᵐ y ∂(intervalMeasure 1), ContinuousOn
          (fun q : ℝ × ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel
              q.1 q.2 y * f y)
          (Set.Icc tau0 T ×ˢ Set.Icc (0 : ℝ) 1)
      rw [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet,
        MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun y hy => ?_
      exact (fullKernel_jointCont htau0 htau0T y hy).mul continuousOn_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On a target-time window lying strictly to the right of the fixed integration
upper bound `c`, the conjugate Duhamel early piece is continuous.  For each
integration time the source is fixed; only the positive lag varies. -/
theorem conjugateEarly_continuousOn
    {c lo hi : ℝ} (hc0 : 0 ≤ c) (hclo : c < lo) (hlohi : lo ≤ hi)
    {Q : ℝ → ℝ → ℝ} {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ_meas : Measurable (Function.uncurry Q))
    (hQ_int : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQ_bound : ∀ s y, |Q s y| ≤ CQ)
    (x : intervalDomainPoint) :
    ContinuousOn
      (fun t : ℝ => ∫ s in (0 : ℝ)..c,
        intervalConjugateKernelOperator (t - s) (Q s) x.1)
      (Set.Icc lo hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set Cg : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant
  have hCg0 : 0 ≤ Cg :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hgap : 0 < lo - c := sub_pos.mpr hclo
  have hgap_hi : lo - c ≤ hi := by linarith
  have hjoint : Measurable
      (fun r : (ℝ × ℝ) × ℝ =>
        intervalConjugateKernelOperator (r.1.1 - r.2) (Q r.2) r.1.2) :=
    intervalConjugateKernelOperator_s_param_joint_measurable hQ_meas
  refine intervalIntegral.continuous_of_dominated_interval
    (μ := volume)
    (F := fun t : ↥(Set.Icc lo hi) => fun s : ℝ =>
      intervalConjugateKernelOperator (t.1 - s) (Q s) x.1)
    (bound := fun _ : ℝ => Cg * CQ * (lo - c) ^ (-(1 / 2) : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · intro t
    have hmap : Measurable
        (fun s : ℝ => (((t.1, x.1), s) : (ℝ × ℝ) × ℝ)) :=
      measurable_const.prodMk measurable_id
    exact (hjoint.comp hmap).aestronglyMeasurable
  · intro t
    filter_upwards [] with s hs
    rw [Set.uIoc_of_le hc0] at hs
    have hlower : lo - c ≤ t.1 - s := by linarith [t.2.1, hs.2]
    have hlag : 0 < t.1 - s := lt_of_lt_of_le hgap hlower
    have hpow :
        (t.1 - s) ^ (-(1 / 2) : ℝ) ≤
          (lo - c) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hgap hlower (by norm_num)
    rw [Real.norm_eq_abs]
    have hraw :=
      Chemotaxis.IntervalConjugateDuhamelMap.intervalConjugateKernelOperator_abs_le
        hlag (hQ_int s) (hQ_bound s) x.1
    calc
      |intervalConjugateKernelOperator (t.1 - s) (Q s) x.1|
          ≤ Cg * (t.1 - s) ^ (-(1 / 2) : ℝ) * CQ := by
              simpa [Cg] using hraw
      _ ≤ Cg * (lo - c) ^ (-(1 / 2) : ℝ) * CQ := by
            gcongr
      _ = Cg * CQ * (lo - c) ^ (-(1 / 2) : ℝ) := by ring
  · filter_upwards [] with s hs
    rw [Set.uIoc_of_le hc0] at hs
    have hbase :=
      Chemotaxis.Paper2.IntervalChiNegKernelContinuity.kernelOp_jointCont
        hgap hgap_hi (hQ_int s) (hQ_bound s)
    have hmap : Continuous
        (fun t : ↥(Set.Icc lo hi) => ((t.1 - s, x.1) : ℝ × ℝ)) := by
      fun_prop
    exact hbase.comp_continuous hmap (fun t => by
      refine ⟨⟨?_, ?_⟩, x.2⟩
      · linarith [t.2.1, hs.2]
      · linarith [t.2.2, hs.1])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The analogous early-piece continuity for the value semigroup. -/
theorem valueEarly_continuousOn
    {c lo hi : ℝ} (hc0 : 0 ≤ c) (hclo : c < lo) (hlohi : lo ≤ hi)
    {F : ℝ → ℝ → ℝ} {CF : ℝ} (hCF : 0 ≤ CF)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CF)
    (x : intervalDomainPoint) :
    ContinuousOn
      (fun t : ℝ => ∫ s in (0 : ℝ)..c,
        intervalFullSemigroupOperator (t - s) (F s) x.1)
      (Set.Icc lo hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hgap : 0 < lo - c := sub_pos.mpr hclo
  have hgap_hi : lo - c ≤ hi := by linarith
  have hjoint : Measurable
      (fun r : (ℝ × ℝ) × ℝ =>
        intervalFullSemigroupOperator (r.1.1 - r.2) (F r.2) r.1.2) :=
    intervalFullSemigroupOperator_s_param_joint_measurable_prime hF_meas
  refine intervalIntegral.continuous_of_dominated_interval
    (μ := volume)
    (F := fun t : ↥(Set.Icc lo hi) => fun s : ℝ =>
      intervalFullSemigroupOperator (t.1 - s) (F s) x.1)
    (bound := fun _ : ℝ => CF)
    ?_ ?_ intervalIntegrable_const ?_
  · intro t
    have hmap : Measurable
        (fun s : ℝ => (((t.1, x.1), s) : (ℝ × ℝ) × ℝ)) :=
      measurable_const.prodMk measurable_id
    exact (hjoint.comp hmap).aestronglyMeasurable
  · intro t
    filter_upwards [] with s hs
    rw [Set.uIoc_of_le hc0] at hs
    have hlag : 0 < t.1 - s := by linarith [t.2.1, hs.2]
    rw [Real.norm_eq_abs]
    exact
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator_Linfty_bound
        hlag hCF (hF_bound s) x.1
  · filter_upwards [] with s hs
    rw [Set.uIoc_of_le hc0] at hs
    have hbase := fullSemigroup_fixedSource_jointContinuousOn
      hgap hgap_hi (hF_int s) (hF_bound s)
    have hmap : Continuous
        (fun t : ↥(Set.Icc lo hi) => ((t.1 - s, x.1) : ℝ × ℝ)) := by
      fun_prop
    exact hbase.comp_continuous hmap (fun t => by
      refine ⟨⟨?_, ?_⟩, x.2⟩
      · linarith [t.2.1, hs.2]
      · linarith [t.2.2, hs.1])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A translated conjugate Duhamel tail has the expected square-root bound. -/
theorem conjugateTail_abs_le
    {c t : ℝ} (hct : c < t)
    {Q : ℝ → ℝ → ℝ} {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ_meas : Measurable (Function.uncurry Q))
    (hQ_int : ∀ s, Integrable (Q s) (intervalMeasure 1))
    (hQ_bound : ∀ s y, |Q s y| ≤ CQ)
    (x : ℝ) :
    |∫ s in c..t, intervalConjugateKernelOperator (t - s) (Q s) x|
      ≤ Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (2 * Real.sqrt (t - c)) * CQ := by
  let Qshift : ℝ → ℝ → ℝ := fun r => Q (r + c)
  have hshift_meas : Measurable (Function.uncurry Qshift) := by
    exact hQ_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have hshift_int : ∀ r, Integrable (Qshift r) (intervalMeasure 1) :=
    fun r => hQ_int (r + c)
  have hshift_bound : ∀ r y, |Qshift r y| ≤ CQ :=
    fun r y => hQ_bound (r + c) y
  have hlen : 0 < t - c := sub_pos.mpr hct
  have hint :=
    conjugateDuhamel_intervalIntegrable_of_measurable_bound
      hlen hCQ hshift_meas hshift_int hshift_bound (x := x)
  have hbd :=
    Chemotaxis.IntervalConjugateDuhamelMap.conjugateDuhamel_sup_bound
      hlen (le_refl (t - c))
      (fun r _hr _hrT => hshift_int r) hCQ
      (fun r _hr _hrT => hshift_bound r) x hint
  have hshift :
      (∫ r in (0 : ℝ)..(t - c),
        intervalConjugateKernelOperator ((t - c) - r) (Qshift r) x) =
        (∫ s in c..t,
          intervalConjugateKernelOperator (t - s) (Q s) x) := by
    have hintegrand_shift :
        (fun r : ℝ =>
          intervalConjugateKernelOperator ((t - c) - r) (Qshift r) x) =
        fun r : ℝ =>
          intervalConjugateKernelOperator (t - (r + c)) (Q (r + c)) x := by
      funext r
      dsimp [Qshift]
      rw [show (t - c) - r = t - (r + c) by ring]
    rw [hintegrand_shift]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ => intervalConjugateKernelOperator (t - s) (Q s) x)
      (a := (0 : ℝ)) (b := t - c) c
    simpa using h
  rwa [hshift] at hbd
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A translated value-Duhamel tail has the linear bound. -/
theorem valueTail_abs_le
    {c t : ℝ} (hct : c < t)
    {F : ℝ → ℝ → ℝ} {CF : ℝ} (hCF : 0 ≤ CF)
    (hF_bound : ∀ s y, |F s y| ≤ CF)
    (x : ℝ) :
    |∫ s in c..t, intervalFullSemigroupOperator (t - s) (F s) x|
      ≤ (t - c) * CF := by
  let Fshift : ℝ → ℝ → ℝ := fun r => F (r + c)
  have hlen : 0 < t - c := sub_pos.mpr hct
  have hbd :=
    valueDuhamel_sup_bound_universal hlen (le_refl (t - c)) hCF
      (fun r y => hF_bound (r + c) y) x
  have hshift :
      (∫ r in (0 : ℝ)..(t - c),
        intervalFullSemigroupOperator ((t - c) - r) (Fshift r) x) =
        (∫ s in c..t,
          intervalFullSemigroupOperator (t - s) (F s) x) := by
    have hintegrand_shift :
        (fun r : ℝ =>
          intervalFullSemigroupOperator ((t - c) - r) (Fshift r) x) =
        fun r : ℝ =>
          intervalFullSemigroupOperator (t - (r + c)) (F (r + c)) x := by
      funext r
      dsimp [Fshift]
      rw [show (t - c) - r = t - (r + c) by ring]
    rw [hintegrand_shift]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ => intervalFullSemigroupOperator (t - s) (F s) x)
      (a := (0 : ℝ)) (b := t - c) c
    simpa using h
  rwa [hshift] at hbd
end Chemotaxis.Paper2
end
end


