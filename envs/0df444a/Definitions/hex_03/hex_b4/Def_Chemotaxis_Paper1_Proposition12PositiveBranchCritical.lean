-- Prove2me | Definitions.hex_03.hex_b4.Def_Chemotaxis_Paper1_Proposition12PositiveBranchCritical
-- name    : Chemotaxis_Paper1_Proposition12PositiveBranchCritical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:43.875215+00:00
-- url     : https://prove2.me/theorems/03b47b65-f388-5a3b-8264-e8bb80f5f033
-- title:
--   Whole-line convergence assertion in the positive critical regime
-- statement:
--   The proposition ranges over every admissible chemotaxis parameter set satisfying
--   $$
--   0<\chi<\tfrac12,\qquad \alpha=m+\gamma-1,
--   $$
--   and the stipulated scalar ceiling condition for the whole-line Cauchy problem. For each such parameter set and every admissible nonnegative initial profile $u_0$ on $\mathbb R$ with $\inf_{x\in\mathbb R}u_0(x)>0$, it asserts the existence of a global Cauchy solution $(u,v)$ starting from $u_0$ with $u(t,\cdot)$ converging uniformly on $\mathbb R$ to $1$ as $t\to\infty$.
--
--   The definition isolates the equality case of the positive-sensitivity convergence claim with the additional scalar ceiling hypothesis.
-- source:
--   Chemotaxis/Paper1/Proposition12PositiveBranchCritical.lean, lines 22-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d3.hex_f1.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalBounds
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
noncomputable section
namespace Chemotaxis.Paper1
/-- The `α = m + γ - 1` restriction of `Proposition12PositiveBranch`, with
the canonical scalar ceiling regime stated explicitly. -/
def Proposition12PositiveBranchCritical : Prop :=
  ∀ p : CMParams, 0 < p.χ → p.χ < (1 / 2 : ℝ) →
    p.α = p.m + p.γ - 1 → WholeLineCauchyCeilingRegime p →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1
end Chemotaxis.Paper1
end
end


