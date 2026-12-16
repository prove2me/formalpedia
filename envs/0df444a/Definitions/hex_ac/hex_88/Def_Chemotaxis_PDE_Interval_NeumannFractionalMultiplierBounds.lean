-- Prove2me | Definitions.hex_ac.hex_88.Def_Chemotaxis_PDE_Interval_NeumannFractionalMultiplierBounds
-- name    : Chemotaxis_PDE_Interval_NeumannFractionalMultiplierBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:19.246092+00:00
-- url     : https://prove2.me/theorems/ac88eec1-1ec9-5714-9c69-42eb66d22f00
-- title:
--   Scalar smoothing bounds and fractional Neumann heat multipliers
-- statement:
--   For real $\sigma\ge0$ and $y\ge0$, the scalar estimate is $y^\sigma e^{-y}\le(\sigma/e)^\sigma$. For real $\sigma\ge0$, $\lambda\ge0$, and $t>0$, its rescaled form is
--   $$
--   \lambda^\sigma e^{-\lambda t}\le\left(\frac{\sigma}{e}\right)^\sigma t^{-\sigma}.
--   $$
--   Separately, for real $\omega,\sigma,t$, a complex coefficient sequence $a$, and $n\in\mathbb N$, the fractional heat multiplier associated with $A=-\Delta_N+\omega$ is defined by
--   $$
--   (A^\sigma H_\omega(t)a)_n=\bigl(\lambda_n^{(\omega)}\bigr)^\sigma e^{-t\lambda_n^{(\omega)}}a_n,
--   $$
--   where $\lambda_n^{(\omega)}$ is the shifted Neumann eigenvalue.
--
--   The definition specifies the coefficient of the fractional generator combined with heat evolution. The scalar inequality bounds its multiplier at positive times and nonnegative spectral values.
-- source:
--   Chemotaxis/PDE/Interval/NeumannFractionalMultiplierBounds.lean, lines 35-127, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_b0.Def_Chemotaxis_PDE_Interval_AnalyticSemigroupGen
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.NeumannFractionalMultiplier
open Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.PDE.ResolventEstimate
/-- Base maximization: `y^σ · e^{-y} ≤ (σ / e)^σ` for `0 ≤ y`, `0 ≤ σ`.

The maximum of `y ↦ y^σ e^{-y}` over `y ≥ 0` is attained at `y = σ` with value
`(σ/e)^σ`.  Proved from `Real.log_le_sub_one_of_pos` applied to `y / σ`. -/
theorem rpow_mul_exp_neg_le {σ : ℝ} (hσ : 0 ≤ σ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ σ * Real.exp (-y) ≤ (σ / Real.exp 1) ^ σ := by
  rcases eq_or_lt_of_le hσ with hσ0 | hσpos
  · -- σ = 0: both sides reduce to `e^{-y} ≤ 1`.
    subst hσ0
    simp only [Real.rpow_zero, one_mul]
    exact (Real.exp_le_one_iff).2 (by linarith)
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · -- y = 0: `0 ≤ (σ/e)^σ`.
    have h0 : (0 : ℝ) ^ σ = 0 := Real.zero_rpow (ne_of_gt hσpos)
    rw [← hy0, h0, zero_mul]
    exact Real.rpow_nonneg (div_nonneg hσpos.le (Real.exp_nonneg 1)) σ
  -- Main case: `0 < σ`, `0 < y`.
  have he1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hquot_pos : 0 < y / σ := div_pos hypos hσpos
  -- `log(y/σ) ≤ y/σ - 1`.
  have hlog : Real.log (y / σ) ≤ y / σ - 1 :=
    Real.log_le_sub_one_of_pos hquot_pos
  -- Multiply by `σ > 0`: `σ·log(y/σ) ≤ y - σ`.
  have hmul : σ * Real.log (y / σ) ≤ y - σ := by
    have := mul_le_mul_of_nonneg_left hlog hσpos.le
    have hexpand : σ * (y / σ - 1) = y - σ := by
      field_simp
    linarith [this, hexpand.le, hexpand.ge]
  -- Both sides are `exp` of comparable logs.
  -- LHS log: `log (y^σ · e^{-y}) = σ·log y - y`.
  -- RHS log: `log ((σ/e)^σ) = σ·(log σ - 1)`.
  -- Difference: `σ log(y/σ) - (y - σ) ≤ 0` by `hmul`.
  have hLHS_pos : 0 < y ^ σ * Real.exp (-y) :=
    mul_pos (Real.rpow_pos_of_pos hypos σ) (Real.exp_pos _)
  have hRHS_pos : 0 < (σ / Real.exp 1) ^ σ :=
    Real.rpow_pos_of_pos (div_pos hσpos he1) σ
  rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos]
  apply Real.exp_le_exp.2
  -- Compute the two logs explicitly.
  have hlogL : Real.log (y ^ σ * Real.exp (-y)) = σ * Real.log y - y := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hypos σ))
        (ne_of_gt (Real.exp_pos _)),
      Real.log_rpow hypos, Real.log_exp]
    ring
  have hlogR : Real.log ((σ / Real.exp 1) ^ σ) = σ * (Real.log σ - 1) := by
    rw [Real.log_rpow (div_pos hσpos he1),
      Real.log_div (ne_of_gt hσpos) (ne_of_gt he1), Real.log_exp]
  rw [hlogL, hlogR]
  -- Goal: `σ log y - y ≤ σ(log σ - 1)`, i.e. `σ log(y/σ) ≤ y - σ` = `hmul`.
  have hsplit : Real.log (y / σ) = Real.log y - Real.log σ :=
    Real.log_div (ne_of_gt hypos) (ne_of_gt hσpos)
  rw [hsplit] at hmul
  nlinarith [hmul]
/-- Rescaled fractional multiplier bound:
`λ^σ · e^{-(λ t)} ≤ (σ / e)^σ · t^{-σ}` for `0 ≤ σ`, `0 ≤ λ`, `0 < t`.

This is the scalar smoothing engine for `A^σ e^{-tA}`. The `σ = 1` case
recovers `λ e^{-λt} ≤ 1/t` (`(1/e)^1 < 1`). -/
theorem rpow_mul_exp_neg_mul_le {σ : ℝ} (hσ : 0 ≤ σ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 < t) :
    lam ^ σ * Real.exp (-(lam * t)) ≤ (σ / Real.exp 1) ^ σ * t ^ (-σ) := by
  -- Apply the base bound at `y = lam * t`, then peel off `t^σ`.
  have hbase := rpow_mul_exp_neg_le hσ (mul_nonneg hlam ht.le)
  -- `(lam*t)^σ = lam^σ * t^σ`.
  have hsplit : (lam * t) ^ σ = lam ^ σ * t ^ σ :=
    Real.mul_rpow hlam ht.le
  rw [hsplit, show -(lam * t) = -(lam * t) from rfl] at hbase
  -- Now `lam^σ t^σ · e^{-(lam t)} ≤ (σ/e)^σ`. Divide by `t^σ > 0`.
  have htpos : 0 < t ^ σ := Real.rpow_pos_of_pos ht σ
  have htinv : t ^ (-σ) = (t ^ σ)⁻¹ := by
    rw [Real.rpow_neg ht.le]
  have hineq : lam ^ σ * Real.exp (-(lam * t)) * t ^ σ ≤ (σ / Real.exp 1) ^ σ := by
    calc
      lam ^ σ * Real.exp (-(lam * t)) * t ^ σ
          = lam ^ σ * t ^ σ * Real.exp (-(lam * t)) := by ring
      _ ≤ (σ / Real.exp 1) ^ σ := hbase
  -- Multiply both sides of `hineq` by `(t^σ)⁻¹`.
  have hfinal := mul_le_mul_of_nonneg_right hineq (le_of_lt (inv_pos.2 htpos))
  calc
    lam ^ σ * Real.exp (-(lam * t))
        = lam ^ σ * Real.exp (-(lam * t)) * t ^ σ * (t ^ σ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), mul_one]
    _ ≤ (σ / Real.exp 1) ^ σ * (t ^ σ)⁻¹ := hfinal
    _ = (σ / Real.exp 1) ^ σ * t ^ (-σ) := by rw [htinv]
/-- Fractional-power generator coefficient `A^σ e^{-tA}` for `A = -Δ_N + ω`. -/
def shiftedNeumannFractionalGeneratorHeatCoeff (ω : ℝ) (σ t : ℝ)
    (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((shiftedNeumannEigenvalue ω n : ℝ) ^ σ : ℝ) *
    shiftedNeumannHeatCoeff ω t a n
end Chemotaxis.PDE.NeumannFractionalMultiplier
end
end


