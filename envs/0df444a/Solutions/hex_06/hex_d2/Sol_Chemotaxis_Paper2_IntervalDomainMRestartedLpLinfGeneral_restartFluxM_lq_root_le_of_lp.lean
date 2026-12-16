-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.restartFluxM_lq_root_le_of_lp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:01:59.128423+00:00
-- url     : https://prove2.me/submissions/53a4cdef-412a-42c6-bd51-53f3320bf9a4

import Definitions.hex_75.hex_ff.Def_Chemotaxis_Paper2_IntervalConjugateKernelIBP
import Definitions.hex_24.hex_4d.Def_Chemotaxis_Paper2_IntervalDomainMRestartSources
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
import Theorems.hex_7b.hex_29.Thm_Chemotaxis_Paper2_IntervalDomainM_chemical_gradient_abs_le_of_lp

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
lemma restartField_u_pos
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) (r x : ℝ) :
    0 < restartField a h u r x := by
  have hr := restartTimeClamp_mem hh r
  have ht0 : 0 < a + restartTimeClamp h r :=
    add_pos_of_pos_of_nonneg ha hr.1
  have htT : a + restartTimeClamp h r < T :=
    lt_of_le_of_lt
      (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hx := clamp01_mem x
  simpa [restartField, intervalDomainLift, hx] using
    hsol.u_pos_prime ht0 htT (x := (⟨clamp01 x, hx⟩ : intervalDomainPoint))
end Chemotaxis.Paper2.IntervalDomainM
end
end

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation (intervalDomain_integral_rpow_eq_lift_integral) in

theorem solution
    {p : CM2Params} {T a h s P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hQ : 1 < Q) (hmQ : p.m * Q = P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hs : s ∈ Icc (0 : ℝ) h) :
    (∫ y, ‖restartFluxM p a h u v s y‖ ^ Q ∂ intervalMeasure 1) ^ (1 / Q) ≤
      (2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q) := by
  let τ : ℝ := a + s
  let G : ℝ := 2 * p.ν * (C + 1)
  have hQ0 : 0 < Q := lt_trans zero_lt_one hQ
  have hP0 : 0 < P := by
    rw [← hmQ]
    exact mul_pos p.hm hQ0
  have hτ0 : 0 < τ := by
    dsimp [τ]
    exact add_pos_of_pos_of_nonneg ha hs.1
  have hτT : τ < T := by
    dsimp [τ]
    exact lt_of_le_of_lt (by linarith [hs.2]) hahT
  have hpow := hpower τ hτ0 hτT
  have hC : 0 ≤ C := by
    have hnonneg : 0 ≤ intervalDomainM.integral (fun z => (u τ z) ^ P) := by
      change 0 ≤ intervalDomain.integral (fun z => (u τ z) ^ P)
      erw [intervalDomain_integral_rpow_eq_lift_integral]
      exact intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
        Real.rpow_nonneg (solution_lift_pos_Icc hsol ⟨hτ0, hτT⟩ y (by
          simpa [Set.uIcc_of_le zero_le_one] using hy)).le P
    exact hnonneg.trans hpow
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (mul_nonneg (by norm_num) p.hν.le) (by linarith)
  have hpoint : ∀ y ∈ Icc (0 : ℝ) 1,
      |restartFluxM p a h u v s y| ≤ (intervalDomainLift (u τ) y) ^ p.m * G := by
    intro y hy
    have hu_pos : 0 < restartField a h u s y :=
      restartField_u_pos hsol ha hh hahT s y
    have hv_nonneg : 0 ≤ restartField a h v s y :=
      restartField_v_nonneg hsol ha hh hahT s y
    have hden : 1 ≤ (1 + restartField a h v s y) ^ p.β :=
      Real.one_le_rpow (by linarith) p.hβ
    have hgrad : |restartChemGrad p a h u v s y| ≤ G := by
      rw [restartChemGrad_eq_deriv hsol ha hh hahT hs hy]
      simpa [G, τ] using chemical_gradient_abs_le_of_lp
        hsol hτ0 hτT hy hγP hpow
    have hfield : restartField a h u s y = intervalDomainLift (u τ) y :=
      restartField_eq_physical hs hy
    unfold restartFluxM
    rw [abs_div, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le p.m),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) p.β), hfield]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
    have hupow_nonneg : 0 ≤ (intervalDomainLift (u τ) y) ^ p.m :=
      Real.rpow_nonneg (solution_lift_pos_Icc hsol ⟨hτ0, hτT⟩ y hy).le p.m
    exact (mul_le_mul_of_nonneg_left hgrad hupow_nonneg).trans
      (le_mul_of_one_le_right (mul_nonneg hupow_nonneg hG) hden)
  have hflux_cont : Continuous (restartFluxM p a h u v s) :=
    (restartFluxM_continuous hsol ha hh hahT).uncurry_left s
  have hflux_int : Integrable
      (fun y => ‖restartFluxM p a h u v s y‖ ^ Q) (intervalMeasure 1) := by
    exact ((hflux_cont.norm.rpow_const (fun _ =>
              Or.inr (by linarith : 0 ≤ Q))).continuousOn.integrableOn_Icc)
  have huQ_int : Integrable
      (fun y => (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q)
        (intervalMeasure 1) := by
    have hc : ContinuousOn
        (fun y => (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q)
        (Icc (0 : ℝ) 1) :=
      (((Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc
        hsol ⟨hτ0, hτT⟩).rpow_const (fun _ _ => Or.inr p.hm.le)).mul
          continuousOn_const).rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ Q))
    exact hc.integrableOn_Icc
  have hint :
      (∫ y, ‖restartFluxM p a h u v s y‖ ^ Q ∂ intervalMeasure 1) ≤
        ∫ y, (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q
          ∂ intervalMeasure 1 := by
    apply MeasureTheory.integral_mono_ae hflux_int huQ_int
    refine (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun y hy => ?_)
    exact Real.rpow_le_rpow (abs_nonneg _) (by
      simpa [Real.norm_eq_abs] using hpoint y hy) (by linarith : 0 ≤ Q)
  have hsource :
      (∫ y, (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q
          ∂ intervalMeasure 1) =
        G ^ Q * intervalDomainM.integral (fun z => (u τ z) ^ P) := by
    rw [show (fun y => (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q) =
        fun y => G ^ Q * intervalDomainLift (u τ) y ^ P by
      funext y
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · have hu : 0 ≤ intervalDomainLift (u τ) y :=
          (solution_lift_pos_Icc hsol ⟨hτ0, hτT⟩ y hy).le
        rw [Real.mul_rpow (Real.rpow_nonneg hu p.m) hG,
          ← Real.rpow_mul hu, hmQ]
        ring
      · simp [intervalDomainLift, hy,
          Real.zero_rpow hQ0.ne', Real.zero_rpow hP0.ne',
          Real.zero_rpow p.hm.ne'],
      MeasureTheory.integral_const_mul]
    congr 1
    rw [Paper2.IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    change (∫ y in (0 : ℝ)..1, intervalDomainLift (u τ) y ^ P) =
      intervalDomain.integral (fun z => (u τ z) ^ P)
    exact (intervalDomain_integral_rpow_eq_lift_integral).symm
  have htotal :
      (∫ y, ‖restartFluxM p a h u v s y‖ ^ Q ∂ intervalMeasure 1) ≤
        G ^ Q * (C + 1) := by
    calc
      _ ≤ ∫ y, (((intervalDomainLift (u τ) y) ^ p.m) * G) ^ Q
          ∂ intervalMeasure 1 := hint
      _ = G ^ Q * intervalDomainM.integral (fun z => (u τ z) ^ P) := hsource
      _ ≤ G ^ Q * C := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hG Q)
      _ ≤ G ^ Q * (C + 1) := by
        gcongr
        linarith
  have hleft0 : 0 ≤
      ∫ y, ‖restartFluxM p a h u v s y‖ ^ Q ∂ intervalMeasure 1 :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) Q
  have hroot := Real.rpow_le_rpow hleft0 htotal (by positivity : 0 ≤ 1 / Q)
  have hcollapse : (G ^ Q * (C + 1)) ^ (1 / Q) =
      G * (C + 1) ^ (1 / Q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hG Q) (by linarith : 0 ≤ C + 1),
      ← Real.rpow_mul hG]
    have he : Q * (1 / Q) = 1 := by
      field_simp [ne_of_gt (lt_trans zero_lt_one hQ)]
    rw [he, Real.rpow_one]
  rw [hcollapse] at hroot
  simpa [G] using hroot
