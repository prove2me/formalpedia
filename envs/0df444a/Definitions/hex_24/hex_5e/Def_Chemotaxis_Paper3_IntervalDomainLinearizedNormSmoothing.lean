-- Prove2me | Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
-- name    : Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:08.346046+00:00
-- url     : https://prove2.me/theorems/245e041e-8bbc-5357-aad4-05149970f725
-- title:
--   Strong positive-time smoothing in fractional coefficient norms
-- statement:
--   At order zero the fractional energy is the unweighted squared coefficient energy for a complex sequence. Set $B=|\chi_0\nu\gamma u_*^{m+\gamma-1}/(1+v_*)^\beta|+1$ and $\eta=\delta/(2(\delta+B))$. The bundle defines the smoothing constant $C_\sigma$, records its positivity for $\delta>0$ and $\sigma>0$, and separates its time dependence by
--   $$
--   C_\sigma=\left(\frac{\sigma}{e\eta}\right)^\sigma,\qquad \left(\frac{\sigma}{e\eta t}\right)^\sigma=C_\sigma t^{-\sigma}\qquad(t>0).
--   $$
--   At a constant equilibrium, with $g_n\le-\delta$ for every Neumann mode including zero, a square-summable initial coefficient sequence has summable fractional energy of order $\sigma>0$ after every positive time.
--
--   The summability statement places the evolved sequence in the fractional coefficient space itself. The constant isolates the singular time factor in the full-mode smoothing estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainLinearizedNormSmoothing.lean, lines 13-162, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_48.hex_dd.Def_Chemotaxis_Paper3_IntervalDomainLinearizedEnergy
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
/-- The base fractional energy is exactly the unweighted coefficient energy. -/
theorem unitInterval_fractionalPowerEnergy_zero_eq_coeffL2Energy
    (a : ℕ → ℂ) :
    (∑' n : ℕ, fractionalPowerEnergyTerm 1 0 a n) =
      coeffL2Energy a := by
  unfold coeffL2Energy
  apply tsum_congr
  intro n
  simp [fractionalPowerEnergyTerm, fractionalPowerWeight]
/-- The explicit constant left after separating the singular time power from
the full-mode semigroup estimate. -/
def unitIntervalLinearizedStrongSmoothingConstant
    (p : CM2Params) (uStar vStar gap sigma : ℝ) : ℝ :=
  let B := |p.χ₀ * p.ν * p.γ *
      uStar ^ (p.m + p.γ - 1) / (1 + vStar) ^ p.β| + 1
  (sigma / (Real.exp 1 * (gap / (2 * (gap + B))))) ^ sigma
theorem unitIntervalLinearizedStrongSmoothingConstant_pos
    (p : CM2Params) {uStar vStar gap sigma : ℝ}
    (hgap : 0 < gap) (hsigma : 0 < sigma) :
    0 < unitIntervalLinearizedStrongSmoothingConstant
      p uStar vStar gap sigma := by
  let B := |p.χ₀ * p.ν * p.γ *
      uStar ^ (p.m + p.γ - 1) / (1 + vStar) ^ p.β| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heta : 0 < gap / (2 * (gap + B)) := by positivity
  unfold unitIntervalLinearizedStrongSmoothingConstant
  dsimp only
  exact Real.rpow_pos_of_pos (div_pos hsigma (mul_pos (Real.exp_pos _) heta)) _
theorem unitIntervalLinearized_smoothing_factor_eq
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : 0 < gap) (hsigma : 0 < sigma) (ht : 0 < t) :
    (sigma /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma =
      unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma * t ^ (-sigma) := by
  let B := |p.χ₀ * p.ν * p.γ *
      uStar ^ (p.m + p.γ - 1) / (1 + vStar) ^ p.β| + 1
  let eta := gap / (2 * (gap + B))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hden : 0 < Real.exp 1 * eta := mul_pos (Real.exp_pos _) heta
  have hbase : 0 < sigma / (Real.exp 1 * eta) := div_pos hsigma hden
  unfold unitIntervalLinearizedStrongSmoothingConstant
  dsimp only
  change (sigma / (Real.exp 1 * (eta * t))) ^ sigma =
    (sigma / (Real.exp 1 * eta)) ^ sigma * t ^ (-sigma)
  rw [show Real.exp 1 * (eta * t) = (Real.exp 1 * eta) * t by ring]
  rw [show sigma / ((Real.exp 1 * eta) * t) =
      (sigma / (Real.exp 1 * eta)) * t⁻¹ by field_simp]
  rw [Real.mul_rpow hbase.le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le]
  rw [Real.rpow_neg ht.le]
/-- Full-mode positive-time smoothing produces an actual element of
`X_2^sigma`, not merely a finite-looking `tsum`. -/
theorem unitIntervalLinearized_fractionalPower_summable_full
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (ht : 0 < t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
  have ha0 : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 0 a n := by
    simpa [fractionalPowerEnergyTerm, fractionalPowerWeight] using ha
  let K : ℝ :=
    ((sigma /
        (Real.exp 1 *
          ((gap /
            (2 *
              (gap +
                (|p.χ₀ * p.ν * p.γ *
                    uStar ^ (p.m + p.γ - 1) /
                  (1 + vStar) ^ p.β| + 1)))) * t))) ^ sigma *
      Real.exp (-(gap / 2) * t)) ^ 2
  have hmajor : Summable fun n : ℕ =>
      K * fractionalPowerEnergyTerm 1 0 a n := ha0.mul_left K
  apply Summable.of_nonneg_of_le
    (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
    (fun n => ?_) hmajor
  simpa [K] using
    unitIntervalLinearized_fractionalPowerEnergyTerm_le_full
      p heq hgap hsigma ht (sigma := 0) (theta := sigma) (a := a) n
end
end Chemotaxis.Paper3
end


