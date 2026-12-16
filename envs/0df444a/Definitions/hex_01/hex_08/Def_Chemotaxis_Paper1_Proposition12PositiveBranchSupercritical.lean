-- Prove2me | Definitions.hex_01.hex_08.Def_Chemotaxis_Paper1_Proposition12PositiveBranchSupercritical
-- name    : Chemotaxis_Paper1_Proposition12PositiveBranchSupercritical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:46.480406+00:00
-- url     : https://prove2.me/theorems/0108a8d7-88e7-51dd-a803-396216733801
-- title:
--   Whole-line convergence assertion in the positive supercritical regime
-- statement:
--   The proposition ranges over every admissible chemotaxis parameter set satisfying
--   $$
--   0<\chi<\tfrac12,\qquad m+\gamma-1<\alpha,
--   $$
--   and the stipulated scalar ceiling condition for the whole-line Cauchy problem. For each such parameter set and every admissible nonnegative initial profile $u_0$ on $\mathbb R$ with $\inf_{x\in\mathbb R}u_0(x)>0$, it asserts the existence of a global Cauchy solution $(u,v)$ starting from $u_0$ with $u(t,\cdot)$ converging uniformly on $\mathbb R$ to $1$ as $t\to\infty$.
--
--   The definition isolates the strict supercritical case of the positive-sensitivity convergence claim with the additional scalar ceiling hypothesis.
-- source:
--   Chemotaxis/Paper1/Proposition12PositiveBranchSupercritical.lean, lines 20-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d3.hex_f1.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalBounds
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
noncomputable section
namespace Chemotaxis.Paper1
/-- The `m + γ - 1 < α` restriction of `Proposition12PositiveBranch`, with
the canonical scalar ceiling regime stated explicitly. -/
def Proposition12PositiveBranchSupercritical : Prop :=
  ∀ p : CMParams, 0 < p.χ → p.χ < (1 / 2 : ℝ) →
    p.m + p.γ - 1 < p.α → WholeLineCauchyCeilingRegime p →
    ∀ u₀ : ℝ → ℝ, PaperNonnegativeInitialDatum u₀ → UniformlyPositive u₀ →
      ∃ u v : ℝ → ℝ → ℝ,
        IsGlobalCauchySolutionFrom p u₀ u v ∧
        UniformConvergesToConstant u 1
end Chemotaxis.Paper1
end
end


