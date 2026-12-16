-- Prove2me | Definitions.hex_14.hex_3c.Def_Chemotaxis_Paper3_IntervalDomainLinearizedSmoothing
-- name    : Chemotaxis_Paper3_IntervalDomainLinearizedSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:08.763507+00:00
-- url     : https://prove2.me/theorems/143ce939-0996-5943-b78f-689dce823374
-- title:
--   Weighted modal smoothing under a spectral gap
-- statement:
--   The scalar estimate assumes $\lambda\ge 0$, $\delta>0$, $B\ge 0$, $g\le-\delta$, and $g\le-(1+\lambda)+B$. For $\theta>0$ and $t>0$, it bounds the weighted multiplier by
--   $$
--   (1+\lambda)^\theta e^{tg}\le\left(\frac{\theta}{e\,[\delta/(2(\delta+B))]t}\right)^\theta e^{-\delta t/2}.
--   $$
--   The modal estimates apply this form to the linearized growth rates at a constant equilibrium on the unit interval with Neumann boundary conditions. If the gap bounds the growth rates only for $n\ne 0$, the estimate is restricted to $n\ne 0$. If the gap bounds the growth rates for every $n\in\mathbb N$, the estimate includes $n=0$.
--
--   The estimates quantify positive-time smoothing and exponential decay in the same multiplier bound, with the range of modes determined by the gap hypothesis.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLinearizedSmoothing.lean, lines 21-187, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_91.hex_1c.Def_Chemotaxis_PDE_Interval_SectorialOperator
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_7d.hex_86.Def_Chemotaxis_Paper3_IntervalDomainSmoothingBound
import Definitions.hex_95.hex_e6.Def_Chemotaxis_Paper3_IntervalDomainUniformSpectralGap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper3.SmoothingBound
noncomputable section
/-- Scalar time-splitting estimate behind stable-semigroup smoothing. -/
theorem stable_growth_weighted_smoothing
    {growth lambda gap B theta t : ℝ}
    (hlambda : 0 ≤ lambda) (hgap : 0 < gap) (hB : 0 ≤ B)
    (hgGap : growth ≤ -gap)
    (hgTail : growth ≤ -(1 + lambda) + B)
    (htheta : 0 < theta) (ht : 0 < t) :
    (1 + lambda) ^ theta * Real.exp (t * growth) ≤
      (theta /
          (Real.exp 1 * ((gap / (2 * (gap + B))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t) := by
  let eta : ℝ := gap / (2 * (gap + B))
  have hgapB : 0 < gap + B := add_pos_of_pos_of_nonneg hgap hB
  have heta : 0 < eta := div_pos hgap (mul_pos two_pos hgapB)
  have heta_le_one : eta ≤ 1 := by
    dsimp [eta]
    rw [div_le_one (mul_pos two_pos hgapB)]
    linarith
  have hone_eta : 0 ≤ 1 - eta := sub_nonneg.mpr heta_le_one
  have hsplit :
      t * growth = (eta * t) * growth + ((1 - eta) * t) * growth := by
    ring
  have hsmooth_part :
      (eta * t) * growth ≤ (eta * t) * (-(1 + lambda) + B) :=
    mul_le_mul_of_nonneg_left hgTail (mul_nonneg heta.le ht.le)
  have hdecay_part :
      ((1 - eta) * t) * growth ≤ ((1 - eta) * t) * (-gap) :=
    mul_le_mul_of_nonneg_left hgGap (mul_nonneg hone_eta ht.le)
  have heta_balance : (1 - eta) * gap - eta * B = gap / 2 := by
    dsimp [eta]
    field_simp [ne_of_gt hgapB]
    ring
  have hexponent :
      t * growth ≤ -((1 + lambda) * (eta * t)) - (gap / 2) * t := by
    rw [hsplit]
    calc
      (eta * t) * growth + ((1 - eta) * t) * growth
          ≤ (eta * t) * (-(1 + lambda) + B) +
              ((1 - eta) * t) * (-gap) := add_le_add hsmooth_part hdecay_part
      _ = -((1 + lambda) * (eta * t)) - (gap / 2) * t := by
        rw [← heta_balance]
        ring
  have hexp :
      Real.exp (t * growth) ≤
        Real.exp (-((1 + lambda) * (eta * t))) *
          Real.exp (-(gap / 2) * t) := by
    calc
      Real.exp (t * growth)
          ≤ Real.exp
              (-((1 + lambda) * (eta * t)) - (gap / 2) * t) :=
        Real.exp_le_exp.mpr hexponent
      _ = Real.exp (-((1 + lambda) * (eta * t))) *
            Real.exp (-(gap / 2) * t) := by
        rw [show -((1 + lambda) * (eta * t)) - (gap / 2) * t =
          -((1 + lambda) * (eta * t)) + (-(gap / 2) * t) by ring,
          Real.exp_add]
  have hweight : 0 ≤ (1 + lambda) ^ theta :=
    Real.rpow_nonneg (by linarith) _
  have hsm :=
    rpow_mul_exp_neg_mul_le (x := 1 + lambda) (p := theta)
      (by linarith) htheta (mul_pos heta ht)
  calc
    (1 + lambda) ^ theta * Real.exp (t * growth)
        ≤ (1 + lambda) ^ theta *
            (Real.exp (-((1 + lambda) * (eta * t))) *
              Real.exp (-(gap / 2) * t)) :=
          mul_le_mul_of_nonneg_left hexp hweight
    _ = ((1 + lambda) ^ theta *
          Real.exp (-((1 + lambda) * (eta * t)))) *
            Real.exp (-(gap / 2) * t) := by ring
    _ ≤ (theta / (Real.exp 1 * (eta * t))) ^ theta *
            Real.exp (-(gap / 2) * t) :=
          mul_le_mul_of_nonneg_right hsm (Real.exp_nonneg _)
    _ = (theta /
          (Real.exp 1 * ((gap / (2 * (gap + B))) * t))) ^ theta *
            Real.exp (-(gap / 2) * t) := by rfl
/-- Per-mode stable smoothing for the concrete Paper3 linearized growth. -/
theorem unitIntervalLinearizedGrowth_weighted_smoothing
    (p : CM2Params) {uStar vStar gap theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {n : ℕ} (hn : n ≠ 0) :
    (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
      (theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t) := by
  let B : ℝ :=
    |p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgGap : unitIntervalLinearizedGrowth p uStar vStar n ≤ -gap :=
    hgap.2 n hn
  have hsigma :=
    sigma_le_neg_lambda_add_abs_chemMultiplier p (uStar := uStar)
      heq.v_nonneg
      (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
  have hgTail :
      unitIntervalLinearizedGrowth p uStar vStar n ≤
        -(1 + unitIntervalNeumannSpectrum.eigenvalue n) + B := by
    change sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n) ≤
      -(1 + unitIntervalNeumannSpectrum.eigenvalue n) + B
    change sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n) ≤
      -unitIntervalNeumannSpectrum.eigenvalue n +
        |p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
          (1 + vStar) ^ p.β| at hsigma
    dsimp [B]
    linarith
  simpa [B] using
    (stable_growth_weighted_smoothing
      (lambda := unitIntervalNeumannSpectrum.eigenvalue n)
      (gap := gap) (B := B) (theta := theta) (t := t)
      (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
      hgap.1 hB hgGap hgTail htheta ht)
/-- Per-mode stable smoothing when the zero mode is also damped. -/
theorem unitIntervalLinearizedGrowth_weighted_smoothing_full
    (p : CM2Params) {uStar vStar gap theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t) (n : ℕ) :
    (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
      (theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t) := by
  let B : ℝ :=
    |p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgGap : unitIntervalLinearizedGrowth p uStar vStar n ≤ -gap :=
    hgap.2 n
  have hsigma :=
    sigma_le_neg_lambda_add_abs_chemMultiplier p (uStar := uStar)
      heq.v_nonneg
      (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
  have hgTail :
      unitIntervalLinearizedGrowth p uStar vStar n ≤
        -(1 + unitIntervalNeumannSpectrum.eigenvalue n) + B := by
    change sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n) ≤
      -(1 + unitIntervalNeumannSpectrum.eigenvalue n) + B
    change sigma p uStar vStar (unitIntervalNeumannSpectrum.eigenvalue n) ≤
      -unitIntervalNeumannSpectrum.eigenvalue n +
        |p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
          (1 + vStar) ^ p.β| at hsigma
    dsimp [B]
    linarith
  simpa [B] using
    (stable_growth_weighted_smoothing
      (lambda := unitIntervalNeumannSpectrum.eigenvalue n)
      (gap := gap) (B := B) (theta := theta) (t := t)
      (unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n)
      hgap.1 hB hgGap hgTail htheta ht)
end
end Chemotaxis.Paper3
end


