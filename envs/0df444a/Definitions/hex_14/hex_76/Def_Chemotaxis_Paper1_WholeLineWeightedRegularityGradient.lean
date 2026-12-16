-- Prove2me | Definitions.hex_14.hex_76.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradient
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGradient
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:25.853825+00:00
-- url     : https://prove2.me/theorems/14767316-e5b3-5ffa-bbe3-0751492ff0c5
-- title:
--   Unweighted Expression for the Weighted Population Gradient
-- statement:
--   For a real weight $\eta$, a population field $u$ on the whole line, and a reference profile $U$ on $\mathbb R$, define the unweighted expression
--   $$
--   R(t,x)=\eta\bigl(u(t,x)-U(x)\bigr)+\partial_xu(t,x)-U'(x).
--   $$
--
--   Multiplication by $e^{\eta x}$ gives the formal first spatial derivative of the exponentially weighted population perturbation $e^{\eta x}(u(t,x)-U(x))$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradient.lean, lines 24-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The unweighted bracket whose exponential conjugate is the formal first
spatial derivative of the population perturbation. -/
def rawPopulationX
    (eta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  eta * (u t x - U x) + (deriv (u t) x - deriv U x)
end Chemotaxis.Paper1
end
end


