-- Prove2me | Definitions.hex_64.hex_6d.Def_Chemotaxis_Paper2_IntervalHSigmaScale
-- name    : Chemotaxis_Paper2_IntervalHSigmaScale
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:49.998857+00:00
-- url     : https://prove2.me/theorems/646da2e5-8f64-5183-8efc-c188ac3d710a
-- title:
--   Fractional Neumann cosine coefficient scale
-- statement:
--   For $k\in\mathbb N$, let $\lambda_k=(k\pi)^2$ be the Neumann cosine eigenvalue on $[0,1]$. For real $\sigma$ and a real sequence $(a_k)_{k\ge0}$, define membership in the fractional cosine scale by summability of the nonnegative sequence
--   $$
--   \bigl((1+\lambda_k)^\sigma a_k^2\bigr)_{k\ge0}.
--   $$
--   The auxiliary zero-order equivalence states that membership at $\sigma=0$ holds exactly when $\sum_{k\ge0}a_k^2<\infty$.
--
--   The definition gives a coefficient criterion for fractional spatial regularity and identifies its zero-order case with square summability.
-- source:
--   Chemotaxis/Paper2/IntervalHSigmaScale.lean, lines 23-42, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2c.hex_1d.Def_Chemotaxis_PDE_HeatSemigroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
noncomputable section
namespace Chemotaxis.Paper2.HSigmaScale
/-- The Neumann cosine eigenvalue `λ_k = (kπ)²`, reused from `HeatSemigroup`. -/
abbrev lam (k : ℕ) : ℝ := unitIntervalCosineEigenvalue k
/-- Membership in the fractional cosine `H^σ`: the `H^σ` energy series is
summable (i.e. converges). -/
def MemHSigma (σ : ℝ) (a : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (1 + lam k) ^ σ * (a k) ^ 2
/-- `σ ≤ 0`: `H^σ` membership is weaker than `L²` (here we record the simple
fact `MemHSigma 0 a ↔ Summable (a²)`). -/
theorem memHSigma_zero (a : ℕ → ℝ) :
    MemHSigma 0 a ↔ Summable fun k : ℕ => (a k) ^ 2 := by
  unfold MemHSigma
  constructor <;> intro h
  · refine h.congr ?_; intro k; simp [Real.rpow_zero]
  · refine h.congr ?_; intro k; simp [Real.rpow_zero]
end Chemotaxis.Paper2.HSigmaScale
end
end


