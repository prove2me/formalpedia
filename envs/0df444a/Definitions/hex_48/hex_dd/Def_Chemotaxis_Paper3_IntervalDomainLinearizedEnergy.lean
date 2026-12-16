-- Prove2me | Definitions.hex_48.hex_dd.Def_Chemotaxis_Paper3_IntervalDomainLinearizedEnergy
-- name    : Chemotaxis_Paper3_IntervalDomainLinearizedEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:33.203428+00:00
-- url     : https://prove2.me/theorems/48dd3dd1-75c2-5a11-8d2b-160e17d4a7dc
-- title:
--   Fractional energy estimates for the linearized evolution
-- statement:
--   The two Neumann eigenvalue conventions on $[0,1]$ agree and give $\lambda_n=(n\pi)^2$. For an equilibrium $(u_*,v_*)$, let $g_n$ denote its linearized modal growth rate. An auxiliary estimate turns a nonnegative weighted multiplier bounded above by $K$ into a fractional energy summand bound with factor $K^2$ under the modewise evolution
--   $$
--    a_n\longmapsto e^{tg_n}a_n.
--   $$
--   For $\theta>0$ and $t>0$, a gap $g_n\le-\delta$ with $\delta>0$ on every nonzero mode gives smoothing from order $\sigma$ to order $\sigma+\theta$ in each summand when $a_0=0$, and in total energy under the stated summability hypothesis. A gap of the same form on every mode gives the summand estimate without the restriction $a_0=0$. The excerpt does not display the full summability hypothesis or the explicit energy bounds.
--
--   These estimates transfer modal damping to fractional energy bounds, distinguishing the mass-constrained evolution from the evolution in which the mean mode is also damped.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLinearizedEnergy.lean, lines 21-276, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_23.hex_0f.Def_Chemotaxis_PDE_Interval_FractionalPowerSpace
import Definitions.hex_14.hex_3c.Def_Chemotaxis_Paper3_IntervalDomainLinearizedSmoothing
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
/-- The two unit-interval Neumann eigenvalue conventions in the spectral and
fractional-power files agree. -/
theorem neumannEigenvalue_one_eq_unitInterval (n : ℕ) :
    neumannEigenvalue 1 n = unitIntervalNeumannSpectrum.eigenvalue n := by
  simp [neumannEigenvalue, unitIntervalNeumannSpectrum]
  ring
/-- Pointwise weighted-energy smoothing on the mass-constrained subspace. -/
theorem unitIntervalLinearized_fractionalPowerEnergyTerm_le_on_nonzero
    (p : CM2Params) {uStar vStar gap sigma theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {a : ℕ → ℂ} (ha0 : a 0 = 0) (n : ℕ) :
    fractionalPowerEnergyTerm 1 (sigma + theta)
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n ≤
      ((theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t)) ^ 2 *
        fractionalPowerEnergyTerm 1 sigma a n := by
  by_cases hn : n = 0
  · subst n
    simp [fractionalPowerEnergyTerm, fractionalPowerWeight,
      diagonalSemigroupCoeff, ha0]
  · let lambda : ℝ := unitIntervalNeumannSpectrum.eigenvalue n
    let K : ℝ :=
      (theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t)
    have hmode :
        (1 + lambda) ^ theta *
            Real.exp
              (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤ K := by
      simpa [lambda, K] using
        (unitIntervalLinearizedGrowth_weighted_smoothing p heq hgap
          htheta ht hn)
    have hbase : 0 < 1 + lambda := by
      dsimp [lambda]
      linarith
        [unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n]
    have hleft :
        0 ≤ (1 + lambda) ^ theta *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) :=
      mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.exp_nonneg _)
    have hK : 0 ≤ K := hleft.trans hmode
    have hsq :
        ((1 + lambda) ^ theta *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n)) ^ 2 ≤
            K ^ 2 :=
      (sq_le_sq₀ hleft hK).2 hmode
    have hcoeff : 0 ≤ (1 + lambda) ^ (2 * sigma) * ‖a n‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hbase.le _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
    change
      (1 + neumannEigenvalue 1 n) ^ (2 * (sigma + theta)) *
          ‖(Real.exp
              (t * unitIntervalLinearizedGrowth p uStar vStar n) : ℂ) *
            a n‖ ^ 2 ≤
        K ^ 2 *
          ((1 + neumannEigenvalue 1 n) ^ (2 * sigma) * ‖a n‖ ^ 2)
    rw [neumannEigenvalue_one_eq_unitInterval]
    change
      (1 + lambda) ^ (2 * (sigma + theta)) *
          ‖(Real.exp
              (t * unitIntervalLinearizedGrowth p uStar vStar n) : ℂ) *
            a n‖ ^ 2 ≤
        K ^ 2 * ((1 + lambda) ^ (2 * sigma) * ‖a n‖ ^ 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hweight_split :
        (1 + lambda) ^ (2 * (sigma + theta)) =
          (1 + lambda) ^ (2 * sigma) * ((1 + lambda) ^ theta) ^ 2 := by
      rw [show 2 * (sigma + theta) = 2 * sigma + 2 * theta by ring,
        Real.rpow_add hbase]
      congr 1
      rw [show 2 * theta = theta * 2 by ring,
        Real.rpow_mul hbase.le]
      simp [pow_two]
    rw [hweight_split]
    nlinarith
/-- Positive-time smoothing in total fractional-power energy on the
mass-constrained subspace. -/
theorem unitIntervalLinearized_fractionalPowerEnergy_le_on_nonzero
    (p : CM2Params) {uStar vStar gap sigma theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (ha0 : a 0 = 0) :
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
  have hsum :
      Summable fun n : ℕ =>
        fractionalPowerEnergyTerm 1 (sigma + theta)
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
    apply Summable.of_nonneg_of_le
      (fun n => fractionalPowerEnergyTerm_nonneg 1 (sigma + theta) _ n)
      (fun n => ?_) hmajor
    simpa [K] using
      unitIntervalLinearized_fractionalPowerEnergyTerm_le_on_nonzero
        p heq hgap htheta ht ha0 n
  have hle := hsum.tsum_le_tsum
    (fun n => by
      simpa [K] using
        unitIntervalLinearized_fractionalPowerEnergyTerm_le_on_nonzero
          p heq hgap htheta ht ha0 n)
    hmajor
  simpa [K, ha.tsum_mul_left] using hle
/-- Algebraic lift of one weighted modal multiplier estimate to one
fractional-power energy summand. -/
theorem unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
    (p : CM2Params) {uStar vStar sigma theta t K : ℝ}
    {a : ℕ → ℂ} (n : ℕ)
    (hmode :
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤ K)
    (hleft : 0 ≤
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n)) :
    fractionalPowerEnergyTerm 1 (sigma + theta)
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n ≤
      K ^ 2 * fractionalPowerEnergyTerm 1 sigma a n := by
  let lambda : ℝ := unitIntervalNeumannSpectrum.eigenvalue n
  have hbase : 0 < 1 + lambda := by
    dsimp [lambda]
    linarith
      [unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n]
  have hK : 0 ≤ K := hleft.trans hmode
  have hsq :
      ((1 + lambda) ^ theta *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n)) ^ 2 ≤
          K ^ 2 :=
    (sq_le_sq₀ hleft hK).2 hmode
  have hcoeff : 0 ≤ (1 + lambda) ^ (2 * sigma) * ‖a n‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hbase.le _) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
  change
    (1 + neumannEigenvalue 1 n) ^ (2 * (sigma + theta)) *
        ‖(Real.exp
            (t * unitIntervalLinearizedGrowth p uStar vStar n) : ℂ) *
          a n‖ ^ 2 ≤
      K ^ 2 *
        ((1 + neumannEigenvalue 1 n) ^ (2 * sigma) * ‖a n‖ ^ 2)
  rw [neumannEigenvalue_one_eq_unitInterval]
  change
    (1 + lambda) ^ (2 * (sigma + theta)) *
        ‖(Real.exp
            (t * unitIntervalLinearizedGrowth p uStar vStar n) : ℂ) *
          a n‖ ^ 2 ≤
      K ^ 2 * ((1 + lambda) ^ (2 * sigma) * ‖a n‖ ^ 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hweight_split :
      (1 + lambda) ^ (2 * (sigma + theta)) =
        (1 + lambda) ^ (2 * sigma) * ((1 + lambda) ^ theta) ^ 2 := by
    rw [show 2 * (sigma + theta) = 2 * sigma + 2 * theta by ring,
      Real.rpow_add hbase]
    congr 1
    rw [show 2 * theta = theta * 2 by ring,
      Real.rpow_mul hbase.le]
    simp [pow_two]
  rw [hweight_split]
  nlinarith
/-- Full-mode positive-time smoothing for one energy summand. -/
theorem unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
    (p : CM2Params) {uStar vStar gap sigma theta t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (htheta : 0 < theta) (ht : 0 < t)
    {a : ℕ → ℂ} (n : ℕ) :
    fractionalPowerEnergyTerm 1 (sigma + theta)
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n ≤
      ((theta /
          (Real.exp 1 *
            ((gap /
              (2 *
                (gap +
                  (|p.χ₀ * p.ν * p.γ *
                      uStar ^ (p.m + p.γ - 1) /
                    (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
        Real.exp (-(gap / 2) * t)) ^ 2 *
        fractionalPowerEnergyTerm 1 sigma a n := by
  let K : ℝ :=
    (theta /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ theta *
      Real.exp (-(gap / 2) * t)
  have hmode :
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤ K := by
    simpa [K] using
      unitIntervalLinearizedGrowth_weighted_smoothing_full
        p heq hgap htheta ht n
  have hleft : 0 ≤
      (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ theta *
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) :=
    mul_nonneg
      (Real.rpow_nonneg
        (by linarith
          [unitIntervalNeumannSpectrum_hasNeumannSpectrum.eigenvalue_nonneg n]) _)
      (Real.exp_nonneg _)
  simpa [K] using
    unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
      p (sigma := sigma) (theta := theta) (t := t) (K := K) n hmode hleft
end
end Chemotaxis.Paper3
end


