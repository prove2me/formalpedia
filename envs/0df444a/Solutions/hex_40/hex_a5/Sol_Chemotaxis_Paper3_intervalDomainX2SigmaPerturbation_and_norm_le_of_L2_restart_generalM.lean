-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainX2SigmaPerturbation_and_norm_le_of_L2_restart_generalM
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:32:56.893382+00:00
-- url     : https://prove2.me/submissions/6b187796-3b41-4a19-8044-30d84ad82dc1

import Definitions.hex_dd.hex_41.Def_Chemotaxis_PDE_Interval_WeightedCoefficientDuhamel
import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Mathlib
import Theorems.hex_f3.hex_87.Thm_Chemotaxis_Paper3_paper3StrongDuhamelIntegrand_intervalIntegrable_generalM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Full-mode positive-time smoothing in total fractional-power energy. -/
theorem unitIntervalLinearized_fractionalPowerEnergy_le_full
    (p : CM2Params) {uStar vStar gap sigma theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n) :
    (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 (sigma + theta)
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      ((theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t)) ^ 2 *
        (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  let K : ℝ :=
    ((theta /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
      Real.exp (-(gap / 2) * t)) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  have hmajor : Summable fun n : ℕ =>
      K * fractionalPowerEnergyTerm 1 sigma a n := ha.mul_left K
  have hsum : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 (sigma + theta)
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
    apply Summable.of_nonneg_of_le
      (fun n => fractionalPowerEnergyTerm_nonneg 1 (sigma + theta) _ n)
      (fun n => ?_) hmajor
    simpa [K] using
      unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
        p heq hgap htheta ht (a := a) n
  have hle := hsum.tsum_le_tsum
    (fun n => by
      simpa [K] using
        unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
          p heq hgap htheta ht (a := a) n)
    hmajor
  simpa [K, ha.tsum_mul_left] using hle
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Full-mode `L² -> X_2^sigma` smoothing in norm form.  In particular the
zero mode is propagated by the logistic multiplier; no projection occurs. -/
theorem unitIntervalLinearized_fractionalPowerNorm_le_full
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t) * _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Norm a := by
  have ha0 : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 0 a n := by
    simpa [fractionalPowerEnergyTerm, fractionalPowerWeight] using ha
  have henergy := unitIntervalLinearized_fractionalPowerEnergy_le_full
    p heq hgap hsigma ht ha0
  rw [unitInterval_fractionalPowerEnergy_zero_eq_coeffL2Energy] at henergy
  let K := unitIntervalLinearizedStrongSmoothingConstant
      p uStar vStar gap sigma * t ^ (-sigma) *
        Real.exp (-(gap / 2) * t)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (mul_nonneg
        (unitIntervalLinearizedStrongSmoothingConstant_pos
          p hgap.1 hsigma).le
        (Real.rpow_nonneg ht.le _))
      (Real.exp_nonneg _)
  have hfactor :
      (sigma /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma *
          Real.exp (-(gap / 2) * t) = K := by
    rw [unitIntervalLinearized_smoothing_factor_eq p hgap.1 hsigma ht]
  rw [hfactor] at henergy
  have hroot := Real.sqrt_le_sqrt henergy
  have hbase : 0 ≤ _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a := coeffL2Energy_nonneg a
  unfold _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Norm
  calc
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
        Real.sqrt (K ^ 2 * _root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a) := by simpa using hroot
    _ = K * Real.sqrt (_root_.Chemotaxis.PDE.SectorialOperator.coeffL2Energy a) := by
      rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
    _ = _ := rfl
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise strong-space smoothing bound for the exact Duhamel integrand.
At the terminal endpoint the windowed integrand is zero; on the open window
this is the full-mode `L² -> X^sigma` estimate. -/
theorem paper3StrongDuhamelIntegrand_norm_le
    (p : CM2Params) {a t sigma uStar vStar gap s : ℝ}
    (u v : ℝ → intervalDomainPoint → ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hN : ∀ r ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v r n : ℝ) : ℂ)‖ ^ 2)
    (hs : s ∈ Set.Ioc a t) :
    ‖paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s‖ ≤
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
          coeffL2Norm (fun n =>
            ((paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ)) := by
  by_cases hst : s = t
  · subst s
    have hnot : t ∉ Set.Ioo a t := by simp
    have hintegrand : paper3StrongDuhamelIntegrand
        p u v heq hgap hsigma hN t = 0 := by
      ext n
      change paper3StrongDuhamelIntegrand
        p u v heq hgap hsigma hN t n = (0 : ℂ)
      simp [paper3StrongDuhamelIntegrand, weightedCoeffSequence,
        diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
    rw [hintegrand, norm_zero]
    simp only [sub_self]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (unitIntervalLinearizedStrongSmoothingConstant_pos
            p hgap.1 hsigma).le
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _))
        (Real.exp_nonneg _))
      (coeffL2Norm_nonneg _)
  · have hsopen : s ∈ Set.Ioo a t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hsmooth := unitIntervalLinearized_fractionalPowerNorm_le_full
      p heq hgap hsigma (sub_pos.mpr hsopen.2) (hN s hsopen)
    have hsourceEq :
        paper3WindowedNonlinearCoeff p uStar vStar a t u v s =
          fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v s n : ℝ) : ℂ) := by
      funext n
      simp [paper3WindowedNonlinearCoeff, hsopen]
    rw [show ‖paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN s‖ =
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
            (paper3WindowedNonlinearCoeff
              p uStar vStar a t u v s)) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    rw [hsourceEq]
    exact hsmooth
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Coordinate form of the physical restart formula with the endpoint-safe
windowed nonlinear source. -/
theorem intervalDomainPerturbationCosineCoeff_full_restart_windowed_generalM
    {p : CM2Params} {T a t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (n : ℕ) :
    intervalDomainPerturbationCosineCoeff uStar (u t) n =
      diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
          (intervalDomainPerturbationCosineCoeff uStar (u a)) n +
        ∫ s in a..t,
          diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
            (paper3WindowedNonlinearCoeff
              p uStar vStar a t u v s) n := by
  have haT : a < T := lt_of_le_of_lt hat htT
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  have hphiA : IntervalIntegrable
      (fun x => intervalDomainLift (u a) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 a ⟨ha, haT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hphiT : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hmodal := paper3PerturbationCoeffM_full_restart
    (uStar := uStar) (vStar := vStar) hsol ha hat htT n
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hmodal
  push_cast at hcast
  rw [← intervalIntegral.integral_ofReal] at hcast
  have hwindow :
      (∫ s in a..t,
        diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
          (paper3WindowedNonlinearCoeff p uStar vStar a t u v s) n) =
      ∫ s in a..t,
        ((Real.exp ((t - s) *
              unitIntervalLinearizedGrowth p uStar vStar n) *
            paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hst hs
    rw [Set.uIoc_of_le hat] at hs
    have hsopen : s ∈ Set.Ioo a t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    simp [diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hsopen]
  rw [hwindow]
  unfold intervalDomainPerturbationCosineCoeff
  unfold diagonalSemigroupCoeff
  simp only
  rw [← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiT,
    ← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiA]
  simpa [diagonalSemigroupCoeff] using hcast
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T a t sigma uStar vStar gap B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hat : a < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hma0 : Summable fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff uStar (u a) n‖ ^ 2)
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnorm : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B) :
    IntervalDomainX2SigmaPerturbation sigma uStar (u t) ∧
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma * (t - a) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - a)) *
            coeffL2Norm
              (intervalDomainPerturbationCosineCoeff uStar (u a)) +
        B * restartedKernelMassPositive
          (unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma) sigma (gap / 2) := by
  have haLe : a ≤ t := hat.le
  have hgapTime : 0 < t - a := sub_pos.mpr hat
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap.1 hsigma
  have hlinear : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
          (intervalDomainPerturbationCosineCoeff uStar (u a))) n :=
    unitIntervalLinearized_fractionalPower_summable_full
      p heq hgap hsigma hgapTime hma0
  have hint := paper3StrongDuhamelIntegrand_intervalIntegrable_generalM
    hsol ha haLe htT heq hgap hsigma hsigma1 hN hB hNnorm
  have htarget : IntervalDomainX2SigmaPerturbation sigma uStar (u t) :=
    fractionalPowerEnergy_summable_of_mild
      (L := 1) (sigma := sigma) (a := a) (t := t)
      (growth := unitIntervalLinearizedGrowth p uStar vStar)
      (c := fun r => intervalDomainPerturbationCosineCoeff uStar (u r))
      (source := fun r =>
        paper3WindowedNonlinearCoeff p uStar vStar a t u v r)
      hlinear
      (paper3WindowedNonlinearCoeff_X2SigmaSummable
        p u v heq hgap hsigma hN)
      hint
      (intervalDomainPerturbationCosineCoeff_full_restart_windowed_generalM
        hsol ha haLe htT)
  refine ⟨htarget, ?_⟩
  have hmild :
      weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t)) htarget =
        weightedCoeffToLp 1 sigma
            (diagonalSemigroupCoeff
              (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
              (intervalDomainPerturbationCosineCoeff uStar (u a))) hlinear +
          ∫ s in a..t,
            paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s := by
    apply weightedCoeffToLp_mild_eq
      (hsource := paper3WindowedNonlinearCoeff_X2SigmaSummable
        p u v heq hgap hsigma hN)
      (hint := hint)
    exact intervalDomainPerturbationCosineCoeff_full_restart_windowed_generalM
      hsol ha haLe htT
  let linear : CoeffL2 := weightedCoeffToLp 1 sigma
    (diagonalSemigroupCoeff
      (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
      (intervalDomainPerturbationCosineCoeff uStar (u a))) hlinear
  have hlinearNorm : ‖linear‖ ≤
      C * (t - a) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - a)) *
          coeffL2Norm
            (intervalDomainPerturbationCosineCoeff uStar (u a)) := by
    rw [show ‖linear‖ = Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
            (intervalDomainPerturbationCosineCoeff uStar (u a))) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    simpa [C] using unitIntervalLinearized_fractionalPowerNorm_le_full
      p heq hgap hsigma hgapTime hma0
  let major : ℝ → ℝ := fun s =>
    B * restartedSmoothingKernel C sigma (gap / 2) (t - s)
  have hkernel : IntervalIntegrable
      (restartedSmoothingKernel C sigma (gap / 2)) volume 0 (t - a) :=
    restartedSmoothingKernel_intervalIntegrable_positive
      hsigma hsigma1 (by linarith [hgap.1]) hgapTime.le
  have hmajorInt : IntervalIntegrable major volume a t := by
    have hcomp : IntervalIntegrable
        (fun s => restartedSmoothingKernel C sigma (gap / 2) (t - s))
        volume a t := by
      simpa using (hkernel.comp_sub_left t).symm
    simpa [major] using hcomp.const_mul B
  have hintegralMajor :
      ‖∫ s in a..t,
          paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s‖ ≤
        ∫ s in a..t, major s := by
    apply intervalIntegral.norm_integral_le_of_norm_le haLe
      (Filter.Eventually.of_forall fun s hs => ?_) hmajorInt
    by_cases hst : s = t
    · subst s
      have hnot : t ∉ Set.Ioo a t := by simp
      have hintegrand : paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN t = 0 := by
        ext n
        change paper3StrongDuhamelIntegrand
          p u v heq hgap hsigma hN t n = (0 : ℂ)
        simp [paper3StrongDuhamelIntegrand, weightedCoeffSequence,
          diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
      rw [hintegrand, norm_zero]
      have hrzero : 0 ≤ (t - t) ^ (-sigma) :=
        Real.rpow_nonneg (by linarith) _
      exact mul_nonneg hB (by
        dsimp [major, restartedSmoothingKernel]
        exact mul_nonneg
          (mul_nonneg hC.le (add_nonneg zero_le_one
            hrzero))
          (Real.exp_nonneg _))
    have hsopen : s ∈ Set.Ioo a t :=
      ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hsmooth := paper3StrongDuhamelIntegrand_norm_le
      p u v heq hgap hsigma hN hs
    have hfactor : 0 ≤ C * (t - s) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - s)) :=
      mul_nonneg
        (mul_nonneg hC.le
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
        (Real.exp_nonneg _)
    refine hsmooth.trans ?_
    calc
      C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
          coeffL2Norm (fun n =>
            ((paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ)) ≤
        C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) * B := by
          exact mul_le_mul_of_nonneg_left (hNnorm s hsopen) hfactor
      _ ≤ major s := by
        dsimp [major, restartedSmoothingKernel]
        have hrpow : 0 ≤ (t - s) ^ (-sigma) :=
          Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
        have hexp : 0 ≤ Real.exp (-(gap / 2) * (t - s)) :=
          Real.exp_nonneg _
        nlinarith [mul_nonneg hB (mul_nonneg hC.le hexp),
          mul_nonneg (add_nonneg zero_le_one hrpow) hexp]
  have hmajorMass : (∫ s in a..t, major s) ≤
      B * restartedKernelMassPositive C sigma (gap / 2) := by
    have heqInt : (∫ s in a..t, major s) =
        B * (∫ r in (0 : ℝ)..(t - a),
          restartedSmoothingKernel C sigma (gap / 2) r) := by
      dsimp [major]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa only [sub_self] using (intervalIntegral.integral_comp_sub_left
        (f := restartedSmoothingKernel C sigma (gap / 2))
        (a := a) (b := t) t)
    rw [heqInt]
    exact mul_le_mul_of_nonneg_left
      (restartedSmoothingKernel_integral_le_positive
        hC.le hsigma hsigma1 (by linarith [hgap.1]) hgapTime.le) hB
  rw [show intervalDomainX2SigmaDistance sigma uStar (u t) =
      ‖weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) htarget‖ by
    symm
    simpa [intervalDomainX2SigmaDistance] using
      norm_weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) htarget]
  rw [hmild]
  have htri := norm_add_le linear
    (∫ s in a..t,
      paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s)
  change ‖linear + ∫ s in a..t,
      paper3StrongDuhamelIntegrand p u v heq hgap hsigma hN s‖ ≤ _
  exact htri.trans (add_le_add hlinearNorm (hintegralMajor.trans hmajorMass))
