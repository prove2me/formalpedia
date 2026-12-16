-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_entropyTimeTerm_eq_lp_split
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:26:57.68248+00:00
-- url     : https://prove2.me/submissions/e5f39f06-5823-4484-aad5-b7b817104961

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_6a.hex_e0.Def_Chemotaxis_Paper2_IntervalDomainMass
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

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
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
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
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- The general-`m` entropy test as a difference of two `L^p` diffusion
tests. -/
theorem chemotaxisEntropyIntegrand_eq_lp_split
    {m uStar U : ℝ} (huStar : 0 < uStar) (hU : 0 < U) :
    chemotaxisEntropyIntegrand m uStar U =
      |U| ^ ((1 : ℝ) - 2) * U -
        uStar ^ (2 * m - 1) * (|U| ^ ((2 - 2 * m) - 2) * U) := by
  rw [abs_of_pos hU]
  unfold chemotaxisEntropyIntegrand
  have h1 : U ^ ((1 : ℝ) - 2) * U = 1 := by
    rw [show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
    exact inv_mul_cancel₀ hU.ne'
  have h2 : U ^ ((2 - 2 * m) - 2) * U = U ^ (1 - 2 * m) := by
    calc
      U ^ ((2 - 2 * m) - 2) * U =
          U ^ ((2 - 2 * m) - 2) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = U ^ (((2 - 2 * m) - 2) + 1) := by rw [← Real.rpow_add hU]
      _ = U ^ (1 - 2 * m) := by
          congr 1
          ring
  have hdiv : (uStar / U) ^ (2 * m - 1) =
      uStar ^ (2 * m - 1) * U ^ (1 - 2 * m) := by
    rw [Real.div_rpow huStar.le hU.le, div_eq_mul_inv, ← Real.rpow_neg hU.le]
    congr 1
    ring_nf
  rw [h1, h2, hdiv]
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem solution
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (huStar : 0 < uStar) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) =
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm 1 u t) -
        uStar ^ (2 * p.m - 1) * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm (2 - 2 * p.m) u t) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let Ut : ℝ → ℝ :=
    Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u t
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hUtJoint : ContinuousOn
      (Function.uncurry
        (Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hreg.2.2.2.2.2.1.1
  have hUtcont : ContinuousOn Ut (Set.Icc (0 : ℝ) 1) := by
    simpa [Ut] using
      Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hUtJoint ht
  have hUpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < U y := by
    intro y hy
    simpa [U, intervalDomainLift, hy] using
      hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht0 htT
  have hUt_eq (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      Ut y = intervalDomain.timeDeriv u t ⟨y, hy⟩ := by
    dsimp [Ut]
    unfold Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand
    have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
      intro r
      simp [intervalDomainLift, hy]
    rw [show (fun r : ℝ => intervalDomainLift (u r) y) =
      fun r => u r ⟨y, hy⟩ from funext hlift]
    rfl
  have htestCont (q : ℝ) : ContinuousOn
      (fun y => U y ^ (q - 2) * U y * Ut y) (Set.Icc (0 : ℝ) 1) :=
    (((hUcont.rpow_const
      (fun y hy => Or.inl (ne_of_gt (hUpos y hy)))).mul hUcont).mul hUtcont)
  have hEcont : ContinuousOn
      (fun y => chemotaxisEntropyIntegrand p.m uStar (U y))
      (Set.Icc (0 : ℝ) 1) := by
    have hInt : ContinuousOn
        (chemotaxisEntropyIntegrand p.m uStar) ({0}ᶜ : Set ℝ) := by
      intro z hz
      exact (chemotaxisEntropyIntegrand_continuousAt_of_ne
        (m := p.m) (uStar := uStar) huStar.ne'
          (by simpa using hz)).continuousWithinAt
    exact ContinuousOn.comp (g := chemotaxisEntropyIntegrand p.m uStar)
      hInt hUcont (fun y hy => ne_of_gt (hUpos y hy))
  have hleftCont : ContinuousOn
      (fun y => chemotaxisEntropyIntegrand p.m uStar (U y) * Ut y)
      (Set.Icc (0 : ℝ) 1) :=
    hEcont.mul hUtcont
  have hleftLiftCont : ContinuousOn
      (intervalDomainLift (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x))
      (Set.Icc (0 : ℝ) 1) := by
    refine hleftCont.congr ?_
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos]
    rw [hUt_eq y hy]
    simp [U, intervalDomainLift, hy]
  have hlpLiftCont (q : ℝ) : ContinuousOn
      (intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t))
      (Set.Icc (0 : ℝ) 1) := by
    refine (htestCont q).congr ?_
    intro y hy
    simp only [intervalDomainLift, hy, dif_pos,
      intervalDomainLpEnergyWeightedTimeTerm]
    rw [hUt_eq y hy]
    have huPos : 0 < u t ⟨y, hy⟩ := by
      simpa [U, intervalDomainLift, hy] using hUpos y hy
    simp [U, intervalDomainLift, hy, abs_of_pos huPos]
  have hleftInt : IntervalIntegrable
      (intervalDomainLift (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hleftLiftCont
  have hOneInt : IntervalIntegrable
      (intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 1 u t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hlpLiftCont 1
  have hSplitInt : IntervalIntegrable
      (intervalDomainLift
        (intervalDomainLpEnergyWeightedTimeTerm (2 - 2 * p.m) u t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hlpLiftCont (2 - 2 * p.m)
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) y) =
    (∫ y in (0 : ℝ)..1,
      intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm 1 u t) y) -
      uStar ^ (2 * p.m - 1) * (∫ y in (0 : ℝ)..1,
        intervalDomainLift
          (intervalDomainLpEnergyWeightedTimeTerm (2 - 2 * p.m) u t) y)
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub hOneInt
    (hSplitInt.const_mul (uStar ^ (2 * p.m - 1)))]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  simp only [intervalDomainLift, hy, dif_pos,
    intervalDomainLpEnergyWeightedTimeTerm]
  have huPos : 0 < u t ⟨y, hy⟩ := by
    simpa [U, intervalDomainLift, hy] using hUpos y hy
  rw [chemotaxisEntropyIntegrand_eq_lp_split huStar huPos]
  ring
