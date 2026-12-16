-- Prove2me | Definitions.hex_3a.hex_b7.Def_Chemotaxis_Paper1_Proposition12Consequences
-- name    : Chemotaxis_Paper1_Proposition12Consequences
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:36.730656+00:00
-- url     : https://prove2.me/theorems/3ab77e63-7d56-5c0d-b090-2f31b177a594
-- title:
--   Whole-line convergence assertion for positive sensitivity
-- statement:
--   For every admissible chemotaxis parameter set satisfying $0<\chi<\tfrac12$ and $m+\gamma-1\le\alpha$, the proposition asserts that every admissible nonnegative initial profile $u_0$ on $\mathbb R$ with $\inf_{x\in\mathbb R}u_0(x)>0$ admits a global whole-line Cauchy solution $(u,v)$ starting from $u_0$ whose density satisfies
--   $$
--   \lim_{t\to\infty}\sup_{x\in\mathbb R}|u(t,x)-1|=0.
--   $$
--
--   The definition states the positive-sensitivity existence and convergence claim over the combined critical and supercritical range. It does not establish the claim.
-- source:
--   Chemotaxis/Paper1/Proposition12Consequences.lean, lines 22-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
/-- The remaining open content of Proposition 1.2: the positive-sensitivity
convergence branch. -/
def Proposition12PositiveBranch : Prop :=
  ∀ p : CMParams, 0 < p.χ → p.χ < (1 / 2 : ℝ) →
    p.m + p.γ - 1 ≤ p.α →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1
end Chemotaxis.Paper1
end
end


