-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_thetaDissipation_uniform_small_of_integral_small
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:46:52.023056+00:00
-- url     : https://prove2.me/submissions/f5249703-0712-4770-b750-d7af1f94143e

import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
import Definitions.hex_c6.hex_af.Def_Chemotaxis_Paper3_IntervalDomainTailReactionCoercivity
import Definitions.hex_56.hex_60.Def_Chemotaxis_Paper3_IntervalDomainThetaMomentUniform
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Set
open Chemotaxis.IntervalDomain
open scoped Interval
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise algebra behind the theta-dissipation nonnegativity:
`s ↦ s^theta` is monotone on `[0,∞)` when `theta ≥ 0`. -/
theorem thetaDissipationIntegrand_nonneg
    {uStar theta s : ℝ}
    (huStar : 0 ≤ uStar) (htheta : 0 ≤ theta) (hs : 0 ≤ s) :
    0 ≤ (s - uStar) * (s ^ theta - uStar ^ theta) := by
  by_cases hle : s ≤ uStar
  · have hpow : s ^ theta ≤ uStar ^ theta :=
      Real.rpow_le_rpow hs hle htheta
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hle) (sub_nonpos.mpr hpow)
  · have hlt : uStar < s := lt_of_not_ge hle
    have hpow : uStar ^ theta ≤ s ^ theta :=
      Real.rpow_le_rpow huStar hlt.le htheta
    exact mul_nonneg
      (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hpow)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainTailReactionMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous function on the closed unit interval has an interval-
integrable zero extension. -/
theorem intervalDomainLift_intervalIntegrable_of_continuous
    (f : C(intervalDomainPoint, ℝ)) :
    IntervalIntegrable (intervalDomainLift f) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext x
    simp [intervalDomainLift]
    rfl
  rw [heq]
  exact f.continuous
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform convergence of continuous closed-interval profiles passes through
the concrete interval-domain integral. -/
theorem intervalDomain_integral_tendsto_of_tendstoUniformly
    {f : ℕ → C(intervalDomainPoint, ℝ)} {g : C(intervalDomainPoint, ℝ)}
    (hfg : TendstoUniformly (fun n x => f n x) g atTop) :
    Tendsto (fun n => intervalDomain.integral (f n)) atTop
      (𝓝 (intervalDomain.integral g)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hu := (Metric.tendstoUniformly_iff.mp hfg (ε / 2) hhalf)
  rcases eventually_atTop.1 hu with ⟨N, hN⟩
  refine ⟨N, fun n hnN => ?_⟩
  have hn := hN n hnN
  rw [Real.dist_eq]
  change |(∫ y in (0 : ℝ)..1, intervalDomainLift (f n) y) -
      ∫ y in (0 : ℝ)..1, intervalDomainLift g y| < ε
  rw [← intervalIntegral.integral_sub
    (intervalDomainLift_intervalIntegrable_of_continuous (f n))
    (intervalDomainLift_intervalIntegrable_of_continuous g)]
  have hbound : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖intervalDomainLift (f n) y - intervalDomainLift g y‖ ≤ ε / 2 := by
    intro y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hpoint := hn ⟨y, hyIcc⟩
    simpa [intervalDomainLift, hyIcc, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm]
      using hpoint.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have : ‖∫ y in (0 : ℝ)..1,
      (intervalDomainLift (f n) y - intervalDomainLift g y)‖ ≤ ε / 2 := by
    simpa using hint
  simpa [Real.norm_eq_abs] using lt_of_le_of_lt this (by linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous nonnegative interval-domain profile with one positive value
has strictly positive integral, including when the supplied positive point is
an endpoint. -/
theorem intervalDomain_integral_pos_of_continuous_nonneg_of_exists_pos
    (f : C(intervalDomainPoint, ℝ))
    (hnonneg : ∀ x, 0 ≤ f x) (hpos : ∃ x, 0 < f x) :
    0 < intervalDomain.integral f := by
  have hcont : ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
      funext x
      simp [intervalDomainLift]
      rfl
    rw [heq]
    exact f.continuous
  have hnonneg_lift : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ intervalDomainLift f y := by
    intro y hy
    rw [intervalDomainLift, dif_pos ⟨hy.1.le, hy.2⟩]
    exact hnonneg _
  have hpos_interior : ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      0 < intervalDomainLift f y := by
    let xm : intervalDomainPoint := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
    by_cases hm : 0 < f xm
    · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      exact ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩,
        by simpa only [intervalDomainLift, dif_pos hmem, xm] using hm⟩
    · obtain ⟨x, hx⟩ := hpos
      by_cases hxi : x.1 ∈ Set.Ioo (0 : ℝ) 1
      · exact ⟨x.1, hxi, by simpa [intervalDomainLift, x.2] using hx⟩
      · have hfm : f xm = 0 := le_antisymm (le_of_not_gt hm) (hnonneg xm)
        have hx_endpoint : x.1 = 0 ∨ x.1 = 1 := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hxi
          rcases hxi with hx0 | hx1
          · exact Or.inl (le_antisymm hx0 x.2.1)
          · exact Or.inr (le_antisymm x.2.2 hx1)
        rcases hx_endpoint with hx0 | hx1
        · let xzero : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
          have hx_eq : x = xzero := Subtype.ext hx0
          have hxpos : 0 < f xzero := by simpa only [hx_eq] using hx
          have hzero : intervalDomainLift f 0 = f xzero := by
            have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
            simp only [intervalDomainLift, dif_pos hmem, xzero]
          have hhalf : intervalDomainLift f ((1 : ℝ) / 2) = 0 := by
            have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
            simpa only [intervalDomainLift, dif_pos hmem, xm] using hfm
          have htarget : f xzero / 2 ∈
              Set.Icc (intervalDomainLift f ((1 : ℝ) / 2))
                (intervalDomainLift f 0) := by
            rw [hzero, hhalf]
            constructor <;> linarith
          obtain ⟨y, hyIcc, hyval⟩ :=
            intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))) htarget
          refine ⟨y, ⟨?_, lt_of_le_of_lt hyIcc.2 (by norm_num)⟩, ?_⟩
          · by_contra hy0
            have : y = 0 := le_antisymm (le_of_not_gt hy0) hyIcc.1
            subst y
            rw [hzero] at hyval
            linarith
          · rw [hyval]
            linarith
        · let xone : intervalDomainPoint := ⟨1, ⟨by norm_num, le_rfl⟩⟩
          have hx_eq : x = xone := Subtype.ext hx1
          have hxpos : 0 < f xone := by simpa only [hx_eq] using hx
          have hone : intervalDomainLift f 1 = f xone := by
            have hmem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
            simp only [intervalDomainLift, dif_pos hmem, xone]
          have hhalf : intervalDomainLift f ((1 : ℝ) / 2) = 0 := by
            have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
            simpa only [intervalDomainLift, dif_pos hmem, xm] using hfm
          have htarget : f xone / 2 ∈
              Set.Icc (intervalDomainLift f ((1 : ℝ) / 2))
                (intervalDomainLift f 1) := by
            rw [hone, hhalf]
            constructor <;> linarith
          obtain ⟨y, hyIcc, hyval⟩ :=
            intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
              (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))) htarget
          refine ⟨y, ⟨lt_of_lt_of_le (by norm_num) hyIcc.1, ?_⟩, ?_⟩
          · by_contra hy1
            have : y = 1 := le_antisymm hyIcc.2 (le_of_not_gt hy1)
            subst y
            rw [hone] at hyval
            linarith
          · rw [hyval]
            linarith
  unfold intervalDomain intervalDomainIntegral
  exact intervalIntegral.integral_pos (by norm_num) hcont hnonneg_lift
    (by
      obtain ⟨y, hy, hfy⟩ := hpos_interior
      exact ⟨y, ⟨hy.1.le, hy.2.le⟩, hfy⟩)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A uniformly bounded, uniformly Lipschitz sequence of continuous profiles
on the closed unit interval has a uniformly convergent subsequence. -/
theorem intervalDomain_exists_uniform_convergent_subseq_of_lipschitz
    (f : ℕ → C(intervalDomainPoint, ℝ)) {K G : ℝ}
    (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hbound : ∀ n x, |f n x| ≤ K)
    (hlip : ∀ n, LipschitzWith ⟨G, hG⟩ (f n)) :
    ∃ g : C(intervalDomainPoint, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n x => f (φ n) x) g atTop := by
  have _ := hK
  let S : Set C(intervalDomainPoint, ℝ) :=
    Set.range f
  have hcompact : IsCompact (closure S) := by
    have hcover :
        ⋃₀ {A : Set intervalDomainPoint | IsCompact A} = Set.univ := by
      ext x
      constructor
      · exact fun _ => Set.mem_univ x
      · intro _
        exact Set.mem_sUnion_of_mem (Set.mem_singleton x) isCompact_singleton
    let : T2Space
        (UniformOnFun intervalDomainPoint ℝ
          {A : Set intervalDomainPoint | IsCompact A}) :=
      UniformOnFun.t2Space_of_covering hcover
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (X := intervalDomainPoint) (α := ℝ)
      (ι := C(intervalDomainPoint, ℝ))
      (F := fun q : C(intervalDomainPoint, ℝ) => (q : intervalDomainPoint → ℝ))
      (𝔖 := {A : Set intervalDomainPoint | IsCompact A})
      (fun A hA => hA) ?_ ?_ ?_
    · exact (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact :
                IsUniformEmbedding
                  (ContinuousMap.toUniformOnFunIsCompact :
                    C(intervalDomainPoint, ℝ) →
                      UniformOnFun intervalDomainPoint ℝ
                        {A : Set intervalDomainPoint | IsCompact A})).isClosedEmbedding
    · intro A hA
      have hequi : UniformEquicontinuous
          (fun n x => f n x) :=
        LipschitzWith.uniformEquicontinuous
          (fun n x => f n x) ⟨G, hG⟩ hlip
      intro x hx U hU
      have heq : Equicontinuous (fun n x => f n x) := hequi.equicontinuous
      filter_upwards [(heq x U hU).filter_mono nhdsWithin_le_nhds] with y hy
      intro q
      rcases q.2 with ⟨n, hn⟩
      change (q.1 x, q.1 y) ∈ U
      rw [← hn]
      exact hy n
    · intro A hA x hx
      refine ⟨Set.Icc (-K) K, isCompact_Icc, ?_⟩
      intro q hq
      rcases hq with ⟨n, rfl⟩
      exact (abs_le.mp (hbound n x))
  obtain ⟨g, _hg, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq
      (x := f) (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨g, φ, hφ, ?_⟩
  have hcm : Tendsto (fun n => f (φ n)) atTop (𝓝 g) := by
    simpa [Function.comp_def] using hlim
  have hall :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hcm)
      Set.univ isCompact_univ
  simpa [tendstoUniformlyOn_univ] using hall
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainThetaMomentMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem continuous_intervalDomainThetaDissipationIntegrand
    {uStar theta : ℝ} (htheta : 0 ≤ theta) :
    Continuous (intervalDomainThetaDissipationIntegrand uStar theta) := by
  unfold intervalDomainThetaDissipationIntegrand
  exact (continuous_id.sub continuous_const).mul
    ((Real.continuous_rpow_const htheta).sub continuous_const)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainThetaDissipationIntegrand_nonneg
    {uStar theta z : ℝ}
    (huStar : 0 ≤ uStar) (htheta : 0 ≤ theta) (hz : 0 ≤ z) :
    0 ≤ intervalDomainThetaDissipationIntegrand uStar theta z := by
  exact thetaDissipationIntegrand_nonneg huStar htheta hz
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- For a positive exponent and a positive equilibrium, the theta-dissipation
integrand vanishes only at the equilibrium. -/
theorem intervalDomainThetaDissipationIntegrand_eq_zero_iff
    {uStar theta z : ℝ}
    (huStar : 0 < uStar) (htheta : 0 < theta) (hz : 0 ≤ z) :
    intervalDomainThetaDissipationIntegrand uStar theta z = 0 ↔ z = uStar := by
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with hzu | hpow
    · exact sub_eq_zero.mp hzu
    · have hpow_eq : z ^ theta = uStar ^ theta := sub_eq_zero.mp hpow
      exact le_antisymm
        ((Real.rpow_le_rpow_iff hz huStar.le htheta).mp hpow_eq.le)
        ((Real.rpow_le_rpow_iff huStar.le hz htheta).mp hpow_eq.ge)
  · rintro rfl
    simp [intervalDomainThetaDissipationIntegrand]
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [local instance] Chemotaxis.Paper3.intervalDomainThetaMomentMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {uStar theta K G eps : ℝ}
    (huStar : 0 < uStar) (htheta : 0 < theta)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (heps : 0 < eps) :
    ∃ q > 0, ∀ f : C(intervalDomainPoint, ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, |f x| ≤ K) →
      LipschitzWith ⟨G, hG⟩ f →
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (f x)) < q →
      ∀ x, |f x - uStar| < eps := by
  by_contra hcoercive
  push Not at hcoercive
  let q : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hq_pos : ∀ n, 0 < q n := by
    intro n
    positivity
  let f : ℕ → C(intervalDomainPoint, ℝ) := fun n =>
    Classical.choose (hcoercive (q n) (hq_pos n))
  have hf_spec (n : ℕ) :
      (∀ x, 0 ≤ f n x) ∧
      (∀ x, |f n x| ≤ K) ∧
      LipschitzWith ⟨G, hG⟩ (f n) ∧
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (f n x)) <
        q n ∧
      ∃ x, eps ≤ |f n x - uStar| := by
    simpa [f] using Classical.choose_spec (hcoercive (q n) (hq_pos n))
  obtain ⟨g, phi, hphi, hfg⟩ :=
    intervalDomain_exists_uniform_convergent_subseq_of_lipschitz f
      hK hG (fun n x => (hf_spec n).2.1 x) (fun n => (hf_spec n).2.2.1)
  have hq_zero : Tendsto q atTop (𝓝 0) := by
    simpa [q, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  have hq_subseq_zero : Tendsto (fun n => q (phi n)) atTop (𝓝 0) :=
    hq_zero.comp hphi.tendsto_atTop
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hfg.tendsto_at x)
      (Filter.Eventually.of_forall fun n => (hf_spec (phi n)).1 x)
  have hg_le_K : ∀ x, g x ≤ K := by
    intro x
    exact le_of_tendsto (hfg.tendsto_at x)
      (Filter.Eventually.of_forall fun n =>
        le_trans (le_abs_self (f (phi n) x)) ((hf_spec (phi n)).2.1 x))
  have htheta_uniform : TendstoUniformly
      (fun n x =>
        intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x))
      (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)) atTop := by
    apply UniformContinuousOn.comp_tendstoUniformly
      (s := Set.Icc (0 : ℝ) K)
    · intro n x
      exact ⟨(hf_spec (phi n)).1 x,
        le_trans (le_abs_self (f (phi n) x)) ((hf_spec (phi n)).2.1 x)⟩
    · exact fun x => ⟨hg_nonneg x, hg_le_K x⟩
    · exact isCompact_Icc.uniformContinuousOn_of_continuous
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).continuousOn
    · exact hfg
  have htheta_int : Tendsto
      (fun n => intervalDomain.integral
        (fun x =>
          intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x)))
      atTop
      (𝓝 (intervalDomain.integral
        (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)))) := by
    let F : ℕ → C(intervalDomainPoint, ℝ) := fun n =>
      ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (f (phi n) x),
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp
          (f (phi n)).continuous⟩
    let Fg : C(intervalDomainPoint, ℝ) :=
      ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x),
        (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp g.continuous⟩
    exact intervalDomain_integral_tendsto_of_tendstoUniformly
      (f := F) (g := Fg) (by simpa [F, Fg] using htheta_uniform)
  have htheta_int_nonpos :
      intervalDomain.integral
          (fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x)) ≤ 0 := by
    exact le_of_tendsto_of_tendsto htheta_int hq_subseq_zero
      (Filter.Eventually.of_forall fun n => (hf_spec (phi n)).2.2.2.1.le)
  let Fg : C(intervalDomainPoint, ℝ) :=
    ⟨fun x => intervalDomainThetaDissipationIntegrand uStar theta (g x),
      (continuous_intervalDomainThetaDissipationIntegrand htheta.le).comp g.continuous⟩
  have hFg_nonneg : ∀ x, 0 ≤ Fg x := by
    intro x
    exact intervalDomainThetaDissipationIntegrand_nonneg
      huStar.le htheta.le (hg_nonneg x)
  have hFg_zero : ∀ x, Fg x = 0 := by
    intro x
    apply le_antisymm
    · by_contra hx
      have hxpos : 0 < Fg x := lt_of_not_ge hx
      have hint_pos :=
        intervalDomain_integral_pos_of_continuous_nonneg_of_exists_pos
          Fg hFg_nonneg ⟨x, hxpos⟩
      have : intervalDomain.integral Fg ≤ 0 := by
        exact htheta_int_nonpos
      exact (not_lt_of_ge this) hint_pos
    · exact hFg_nonneg x
  have hg_eq : ∀ x, g x = uStar := by
    intro x
    exact (intervalDomainThetaDissipationIntegrand_eq_zero_iff
      huStar htheta (hg_nonneg x)).mp (by simpa [Fg] using hFg_zero x)
  have huniform := Metric.tendstoUniformly_iff.mp hfg (eps / 2) (by linarith)
  rcases eventually_atTop.1 huniform with ⟨N, hN⟩
  obtain ⟨x, hx⟩ := (hf_spec (phi N)).2.2.2.2
  have hclose := hN N le_rfl x
  rw [Real.dist_eq, hg_eq x] at hclose
  rw [abs_sub_comm] at hclose
  linarith
