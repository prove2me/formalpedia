-- Prove2me | Definitions.hex_95.hex_e6.Def_Chemotaxis_Paper3_IntervalDomainUniformSpectralGap
-- name    : Chemotaxis_Paper3_IntervalDomainUniformSpectralGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:50.869522+00:00
-- url     : https://prove2.me/theorems/95e68537-e5a5-5ab7-826c-0662a9d2ed6e
-- title:
--   Uniform upper bound for the chemotactic spectral multiplier
-- statement:
--   Let $s(\lambda)$ denote the diffusion and chemotaxis multiplier at a mode with eigenvalue $\lambda$. For $v_*\geq0$ and $\lambda\geq0$, the auxiliary identity and bound are
--   $$
--   A=\frac{\chi_0\nu\gamma u_*^{m+\gamma-1}}{(1+v_*)^\beta},\qquad s(\lambda)=-\lambda+A\frac{\lambda}{\mu+\lambda}\leq-\lambda+|A|.
--   $$
--
--   The estimate bounds the chemotactic correction independently of the eigenvalue. It does not by itself assert a spectral gap.
-- source:
--   Chemotaxis/Paper3/IntervalDomainUniformSpectralGap.lean, lines 50-94, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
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
noncomputable section
/-- Rewrite the chemotactic contribution as a bounded scalar coefficient
times `lambda / (mu + lambda)`. -/
 theorem sigma_eq_bounded_multiplier
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hvStar : 0 ≤ vStar) (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN =
      -lambdaN +
        (p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
            (1 + vStar) ^ p.β) *
          (lambdaN / (p.μ + lambdaN)) -
        p.a * p.α := by
  have hvpow : 0 < (1 + vStar) ^ p.β :=
    Real.rpow_pos_of_pos (by linarith) _
  have hmul : 0 < p.μ + lambdaN := by linarith [p.hμ]
  unfold sigma
  field_simp [ne_of_gt hvpow, ne_of_gt hmul]
/-- The non-diffusive part of every nonnegative mode is bounded uniformly in
the eigenvalue. -/
theorem sigma_le_neg_lambda_add_abs_chemMultiplier
    (p : CM2Params) {uStar vStar lambdaN : ℝ}
    (hvStar : 0 ≤ vStar) (hlambda : 0 ≤ lambdaN) :
    sigma p uStar vStar lambdaN ≤
      -lambdaN +
        |p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
          (1 + vStar) ^ p.β| := by
  let A : ℝ :=
    p.χ₀ * p.ν * p.γ * uStar ^ (p.m + p.γ - 1) /
      (1 + vStar) ^ p.β
  let r : ℝ := lambdaN / (p.μ + lambdaN)
  have hden : 0 < p.μ + lambdaN := by linarith [p.hμ]
  have hr0 : 0 ≤ r := div_nonneg hlambda hden.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hden).2 (by linarith [p.hμ])
  have hAr : A * r ≤ |A| := by
    calc
      A * r ≤ |A| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hr0
      _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg A)
      _ = |A| := mul_one _
  rw [sigma_eq_bounded_multiplier p hvStar hlambda]
  change -lambdaN + A * r - p.a * p.α ≤ -lambdaN + |A|
  have hdamp : 0 ≤ p.a * p.α := mul_nonneg p.ha p.hα.le
  linarith
end
end Chemotaxis.Paper3
end


