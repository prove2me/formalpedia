-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_entropy_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:32:56.550715+00:00
-- url     : https://prove2.me/submissions/80f99f87-c372-41db-89e0-ff3c79aced93

import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_2b.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
import Definitions.hex_4a.hex_81.Def_Chemotaxis_Paper3_IntervalDomainEntropyTimeDerivative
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
/-- Away from `tau = 0`, the Paper3 entropy integrand is continuous. -/
theorem chemotaxisEntropyIntegrand_continuousAt_of_ne
    {m uStar tau : ℝ} (huStar : uStar ≠ 0) (htau : tau ≠ 0) :
    ContinuousAt (chemotaxisEntropyIntegrand m uStar) tau := by
  unfold chemotaxisEntropyIntegrand
  exact continuousAt_const.sub
    ((continuousAt_const.div continuousAt_id htau).rpow_const
      (Or.inl (div_ne_zero huStar htau)))
/-- The Paper3 entropy integrand is locally strongly measurable away from
`tau = 0`. -/
theorem chemotaxisEntropyIntegrand_stronglyMeasurableAtFilter_of_ne
    {m uStar tau : ℝ} (huStar : uStar ≠ 0) (htau : tau ≠ 0) :
    StronglyMeasurableAtFilter
      (chemotaxisEntropyIntegrand m uStar) (𝓝 tau) MeasureTheory.volume := by
  have hcont :
      ContinuousOn (chemotaxisEntropyIntegrand m uStar) ({0}ᶜ : Set ℝ) := by
    intro x hx
    exact (chemotaxisEntropyIntegrand_continuousAt_of_ne
      (m := m) (uStar := uStar) huStar (by simpa using hx)).continuousWithinAt
  exact hcont.stronglyMeasurableAtFilter isOpen_compl_singleton tau (by simpa using htau)
/-- On a positive interval, the Paper3 entropy integrand is interval
integrable. -/
theorem chemotaxisEntropyIntegrand_intervalIntegrable_of_pos
    {m uStar s : ℝ} (huStar : 0 < uStar) (hs : 0 < s) :
    IntervalIntegrable
      (chemotaxisEntropyIntegrand m uStar) MeasureTheory.volume uStar s := by
  refine ContinuousOn.intervalIntegrable ?_
  intro x hx
  have hxne : x ≠ 0 := by
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx
    · exact ne_of_gt (lt_of_lt_of_le huStar hx.1)
    · exact ne_of_gt (lt_of_lt_of_le hs hx.1)
  exact (chemotaxisEntropyIntegrand_continuousAt_of_ne
    (m := m) (uStar := uStar) huStar.ne' hxne).continuousWithinAt
/-- Fundamental theorem of calculus for the Paper3 entropy density.  This is
the one-dimensional derivative of `h_m`; it does not use any PDE input. -/
theorem chemotaxisEntropyDensity_hasDerivAt
    {m uStar s : ℝ} (huStar : 0 < uStar) (hs : 0 < s) :
    HasDerivAt
      (fun r => chemotaxisEntropyDensity m uStar r)
      (chemotaxisEntropyIntegrand m uStar s) s := by
  simpa [chemotaxisEntropyDensity] using
    intervalIntegral.integral_hasDerivAt_right
      (chemotaxisEntropyIntegrand_intervalIntegrable_of_pos
        (m := m) huStar hs)
      (chemotaxisEntropyIntegrand_stronglyMeasurableAtFilter_of_ne
        (m := m) huStar.ne' hs.ne')
      (chemotaxisEntropyIntegrand_continuousAt_of_ne
        (m := m) huStar.ne' hs.ne')
/-- Chain rule for the scalar entropy density along a positive scalar path.
This discharges the pointwise scalar chain-rule part of the entropy estimate;
the spatial integral/time-interchange step remains a separate analytic input. -/
theorem chemotaxisEntropyDensity_comp_hasDerivAt
    {m uStar : ℝ} {y : ℝ → ℝ} {ySlope t : ℝ}
    (huStar : 0 < uStar) (hy_pos : 0 < y t)
    (hy : HasDerivAt y ySlope t) :
    HasDerivAt
      (fun tau => chemotaxisEntropyDensity m uStar (y tau))
      (chemotaxisEntropyIntegrand m uStar (y t) * ySlope) t :=
  (chemotaxisEntropyDensity_hasDerivAt
    (m := m) (uStar := uStar) (s := y t) huStar hy_pos).comp t hy
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
theorem chemotaxisEntropyIntegrand_one
    {uStar s : ℝ} (_hs : 0 < s) :
    chemotaxisEntropyIntegrand 1 uStar s = 1 - uStar / s := by
  norm_num [chemotaxisEntropyIntegrand, Real.rpow_one]
/-- Pointwise scalar chain rule at an interior spatial point. -/
theorem intervalDomainEntropyLiftIntegrand_hasDerivAt_interior
    {p : CM2Params} {T uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomain p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T)
    (huStar : 0 < uStar) :
    HasDerivAt
      (fun r => intervalDomainEntropyLiftIntegrand u uStar r y)
      (intervalDomainEntropyTimeDerivIntegrand u uStar s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  let x : intervalDomain.Point := ⟨y, hyIcc⟩
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r
    simp [intervalDomainLift, hyIcc, x]
  have huDeriv : HasDerivAt (fun r : ℝ => u r x)
      (intervalDomain.timeDeriv u s x) s :=
    Chemotaxis.Paper2.intervalDomain_timeDeriv_isGenuine hsol hy hs
  have huPos : 0 < u s x := hsol.u_pos_prime hs.1 hs.2
  have hchain := chemotaxisEntropyDensity_comp_hasDerivAt
    (m := (1 : ℝ)) huStar huPos huDeriv
  have hfun : (fun r => intervalDomainEntropyLiftIntegrand u uStar r y) =
      fun r => chemotaxisEntropyDensity 1 uStar (u r x) := by
    funext r
    simp [intervalDomainEntropyLiftIntegrand, hlift]
  have htime :
      Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u s y =
        intervalDomain.timeDeriv u s x := by
    unfold Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand
    rw [show (fun r : ℝ => intervalDomainLift (u r) y) =
      fun r => u r x from funext hlift]
    rfl
  rw [hfun]
  simpa [intervalDomainEntropyTimeDerivIntegrand, hlift, htime,
    chemotaxisEntropyIntegrand_one huPos] using hchain
/-- The concrete entropy functional is the interval integral of the lifted
entropy density. -/
theorem intervalDomain_entropyFunctional_eq_lift_integral
    (u : ℝ → intervalDomain.Point → ℝ) (uStar t : ℝ) :
    chemotaxisEntropyFunctional intervalDomain 1 uStar u t =
      ∫ y in (0 : ℝ)..1, intervalDomainEntropyLiftIntegrand u uStar t y := by
  change intervalDomainIntegral
      (fun x => chemotaxisEntropyDensity 1 uStar (u t x)) = _
  unfold intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp [intervalDomainEntropyLiftIntegrand, intervalDomainLift, hy]
/-- Localized Leibniz theorem for the entropy functional. -/
theorem intervalDomain_entropy_hasDerivAt_of_slabContinuous
    {p : CM2Params} {T uStar t delta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomain p T u v)
    (huStar : 0 < uStar) (hdelta : 0 < delta)
    (hball : Metric.ball t delta ⊆ Set.Ioo (0 : ℝ) T)
    (hFmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (intervalDomainEntropyLiftIntegrand u uStar s)
        intervalDomainInteriorMeasure)
    (hFint : IntervalIntegrable
      (intervalDomainEntropyLiftIntegrand u uStar t) volume 0 1)
    (hF'meas : AEStronglyMeasurable
      (intervalDomainEntropyTimeDerivIntegrand u uStar t)
        intervalDomainInteriorMeasure)
    (hslab : ContinuousOn
      (Function.uncurry (intervalDomainEntropyTimeDerivIntegrand u uStar))
      (Set.Icc (t - delta) (t + delta) ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasDerivAt
      (fun s => chemotaxisEntropyFunctional intervalDomain 1 uStar u s)
      (∫ y in (0 : ℝ)..1,
        intervalDomainEntropyTimeDerivIntegrand u uStar t y) t := by
  obtain ⟨bound, hboundInt, hbound⟩ :=
    exists_bound_of_continuousOn_slab hdelta hslab
  have hdiff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t delta,
        HasDerivAt
          (fun r => intervalDomainEntropyLiftIntegrand u uStar r y)
          (intervalDomainEntropyTimeDerivIntegrand u uStar s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall fun y hy s hs =>
      intervalDomainEntropyLiftIntegrand_hasDerivAt_interior
        hsol hy (hball hs) huStar
  have hderiv := intervalIntegral_hasDerivAt_time_of_local
    hdelta hFmeas hFint hF'meas hbound hboundInt hdiff
  have hfun :
      (fun s => chemotaxisEntropyFunctional intervalDomain 1 uStar u s) =
        fun s => ∫ y in (0 : ℝ)..1,
          intervalDomainEntropyLiftIntegrand u uStar s y := by
    funext s
    exact intervalDomain_entropyFunctional_eq_lift_integral u uStar s
  rw [hfun]
  exact hderiv
/-- Exact integral form of the entropy derivative field. -/
theorem intervalDomainEntropyTimeDerivIntegrand_integral_eq
    (u : ℝ → intervalDomain.Point → ℝ) (uStar t : ℝ) :
    (∫ y in (0 : ℝ)..1,
      intervalDomainEntropyTimeDerivIntegrand u uStar t y) =
      intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) := by
  change _ = intervalDomainIntegral (fun x =>
    (1 - uStar / u t x) * intervalDomain.timeDeriv u t x)
  unfold intervalDomainIntegral
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r
    simp [intervalDomainLift, hy]
  unfold intervalDomainEntropyTimeDerivIntegrand
    Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand
  rw [show (fun r : ℝ => intervalDomainLift (u r) y) =
    fun r => u r ⟨y, hy⟩ from funext hlift]
  have hright : intervalDomainLift (fun x =>
      (1 - uStar / u t x) * intervalDomain.timeDeriv u t x) y =
      (1 - uStar / u t ⟨y, hy⟩) *
        intervalDomain.timeDeriv u t ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hright, hlift t]
  rfl
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {T uStar t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomain p T u v)
    (huStar : 0 < uStar) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisEntropyFunctional intervalDomain 1 uStar u s)
      (intervalDomain.integral (fun x =>
        (1 - uStar / u t x) * intervalDomain.timeDeriv u t x)) t := by
  obtain ⟨delta, hdelta, hball, hIcc⟩ :=
    Chemotaxis.Paper2.exists_closedSlab_subset ht
  have htimeJoint : ContinuousOn
      (Function.uncurry (Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.1.1
  have huJoint : ContinuousOn
      (Function.uncurry (fun (s : ℝ) (y : ℝ) => intervalDomainLift (u s) y))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hsol.regularity.2.2.2.2.2.2.1
  have hslabSet :
      Set.Icc (t - delta) (t + delta) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono hIcc (le_refl _)
  have huSlab := huJoint.mono hslabSet
  have htimeSlab := htimeJoint.mono hslabSet
  have huSlabPos : ∀ z ∈
      Set.Icc (t - delta) (t + delta) ×ˢ Set.Icc (0 : ℝ) 1,
      0 < Function.uncurry
        (fun (s : ℝ) (y : ℝ) => intervalDomainLift (u s) y) z := by
    intro z hz
    have hzOpen := hslabSet hz
    have hlift : intervalDomainLift (u z.1) z.2 = u z.1 ⟨z.2, hz.2⟩ := by
      simp [intervalDomainLift, hz.2]
    change 0 < intervalDomainLift (u z.1) z.2
    rw [hlift]
    exact hsol.u_pos_prime hzOpen.1.1 hzOpen.1.2
  have hslab : ContinuousOn
      (Function.uncurry (intervalDomainEntropyTimeDerivIntegrand u uStar))
      (Set.Icc (t - delta) (t + delta) ×ˢ Set.Icc (0 : ℝ) 1) := by
    unfold intervalDomainEntropyTimeDerivIntegrand
    exact (continuousOn_const.sub
      (continuousOn_const.div huSlab
        (fun z hz => ne_of_gt (huSlabPos z hz)))).mul htimeSlab
  have huSlice : ContinuousOn (fun y => intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice huJoint ht
  have huSlicePos : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (u t) y := by
    intro y hy
    simpa [intervalDomainLift, hy] using
      hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht.1 ht.2
  have hdensityContinuous : ContinuousOn
      (fun z => chemotaxisEntropyDensity 1 uStar z) (Set.Ioi (0 : ℝ)) := by
    intro z hz
    exact (chemotaxisEntropyDensity_hasDerivAt huStar hz).continuousAt.continuousWithinAt
  have hFcont : ContinuousOn (intervalDomainEntropyLiftIntegrand u uStar t)
      (Set.Icc (0 : ℝ) 1) := by
    unfold intervalDomainEntropyLiftIntegrand
    exact hdensityContinuous.comp huSlice (fun y hy => huSlicePos y hy)
  have hFint : IntervalIntegrable
      (intervalDomainEntropyLiftIntegrand u uStar t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hFcont
  have hFmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (intervalDomainEntropyLiftIntegrand u uStar s)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have huslice := Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice huJoint hs
    have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        0 < intervalDomainLift (u s) y := by
      intro y hy
      simpa [intervalDomainLift, hy] using
        hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) hs.1 hs.2
    exact ((hdensityContinuous.comp huslice (fun y hy => hpos y hy)).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF'cont : ContinuousOn
      (intervalDomainEntropyTimeDerivIntegrand u uStar t)
      (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice
      (by
        unfold intervalDomainEntropyTimeDerivIntegrand
        exact (continuousOn_const.sub
          (continuousOn_const.div huJoint
            (fun z hz => by
              have hlift : intervalDomainLift (u z.1) z.2 =
                  u z.1 ⟨z.2, hz.2⟩ := by
                simp [intervalDomainLift, hz.2]
              change intervalDomainLift (u z.1) z.2 ≠ 0
              rw [hlift]
              exact ne_of_gt (hsol.u_pos_prime hz.1.1 hz.1.2)))).mul htimeJoint)
      ht
  have hF'meas : AEStronglyMeasurable
      (intervalDomainEntropyTimeDerivIntegrand u uStar t)
      intervalDomainInteriorMeasure :=
    (hF'cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hderiv := intervalDomain_entropy_hasDerivAt_of_slabContinuous
    hsol huStar hdelta hball hFmeas hFint hF'meas hslab
  rw [intervalDomainEntropyTimeDerivIntegrand_integral_eq] at hderiv
  exact hderiv
