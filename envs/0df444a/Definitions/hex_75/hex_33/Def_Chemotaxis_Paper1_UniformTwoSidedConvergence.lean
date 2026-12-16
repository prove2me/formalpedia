-- Prove2me | Definitions.hex_75.hex_33.Def_Chemotaxis_Paper1_UniformTwoSidedConvergence
-- name    : Chemotaxis_Paper1_UniformTwoSidedConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:57.507303+00:00
-- url     : https://prove2.me/theorems/7533f96c-d119-541a-8f4c-61eae3f21cdb
-- title:
--   Uniform eventual lower bounds and exponential floors
-- statement:
--   For $u(t,x)$ on the real line, the uniform eventual lower bound by $L$ means
--   $$
--   \forall\varepsilon>0\ \exists T\in\mathbb R\ \forall t\ge T\ \forall x\in\mathbb R\qquad L-\varepsilon\le u(t,x).
--   $$
--   A separate definition introduces the exponential floor $F(t)=1+(c-1)e^{-\lambda t}$ for real $c,\lambda,t$.
--
--   The eventual bound expresses the lower half of a uniform-in-space convergence condition. The floor specifies a time-dependent comparison profile without asserting that a particular solution lies above it.
-- source:
--   Chemotaxis/Paper1/UniformTwoSidedConvergence.lean, lines 33-126, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniform-in-space eventual lower bound: mirror of `UniformLimsupLe`. -/
def UniformLiminfGe (u : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, L - ε ≤ u t x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
def wholeLineCauchyExpFloor (c lam t : ℝ) : ℝ :=
  1 + (c - 1) * Real.exp (-(lam * t))
end Chemotaxis.Paper1
end
end


