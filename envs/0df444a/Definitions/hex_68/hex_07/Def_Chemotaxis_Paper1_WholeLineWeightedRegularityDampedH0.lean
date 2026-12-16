-- Prove2me | Definitions.hex_68.hex_07.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDampedH0
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityDampedH0
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:24:46.373726+00:00
-- url     : https://prove2.me/theorems/68070b8f-0317-50e5-aa45-518884492aa9
-- title:
--   Common kernel coefficient and damped Volterra radius
-- statement:
--   Let $A_0$ and $A_{1/2}$ denote the coefficients of the regular and inverse-square-root parts of the cap-weighted mild kernel for the given PDE parameters, truncation level $M$, weight exponent $\eta$, frame speed $c$, and horizon $T$. Let $G$ be the cap growth bound for $\eta,c,T$, and let $\mathcal K_{+}(A,1/2,\lambda)$ be the positive-time mass of the restarted kernel with coefficient $A$, singularity exponent $1/2$, and damping parameter $\lambda$. The common coefficient and scalar radius are defined by
--   $$
--   A=\max\{A_0,A_{1/2}\},\qquad r=\frac{2GB_0}{1-\mathcal K_{+}(A,1/2,\lambda)}.
--   $$
--
--   The maximum provides one coefficient dominating both kernel coefficients. The radius combines the initial size parameter $B_0$ and the growth bound with the denominator determined by the damped kernel mass in the Volterra ball construction.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDampedH0.lean, lines 24-37, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
import Definitions.hex_7d.hex_e6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMild
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- A common nonnegative coefficient majorizes the regular and singular
parts of the cap kernel. -/
def capMildKernelCommonConstant
    (p : CMParams) (M eta c T : ℝ) : ℝ :=
  max (capMildKernelConstant p M eta c T)
    (capMildKernelInvSqrtConstant p M eta c T)
/-- The explicit scalar radius for the exponentially damped Volterra ball. -/
def capMildDampedBallRadius
    (p : CMParams) (M T eta c B₀ lambda : ℝ) : ℝ :=
  (2 * capMildGrowthBound eta c T * B₀) /
    (1 - Chemotaxis.PDE.restartedKernelMassPositive
      (capMildKernelCommonConstant p M eta c T)
      (1 / 2 : ℝ) lambda)
end Chemotaxis.Paper1
end
end


