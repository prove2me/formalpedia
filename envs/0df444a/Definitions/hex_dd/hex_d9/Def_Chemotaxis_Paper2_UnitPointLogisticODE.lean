-- Prove2me | Definitions.hex_dd.hex_d9.Def_Chemotaxis_Paper2_UnitPointLogisticODE
-- name    : Chemotaxis_Paper2_UnitPointLogisticODE
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:18.899909+00:00
-- url     : https://prove2.me/theorems/ddd90ec6-0894-558d-bf9d-df7876c7e980
-- title:
--   Bernoulli trajectory for generalized logistic growth
-- statement:
--   The definitions introduce the exponential weight $e^{-\alpha at}$, the denominator $D(t)=b/a+(u_0^{-\alpha}-b/a)e^{-\alpha at}$, the forward formula $F(t)=D(t)^{-1/\alpha}$, and the initial derivative $d_0=u_0(a-bu_0^\alpha)$. For real initial value $u_0$ and time $t$, the extended trajectory and its prescribed derivative are
--   $$
--   U(t)=\begin{cases}F(t)&t\ge0,\\u_0e^{(a-bu_0^\alpha)t}&t<0,\end{cases}\qquad V(t)=\begin{cases}F(t)(a-bF(t)^\alpha)&t\ge0,\\u_0e^{(a-bu_0^\alpha)t}(a-bu_0^\alpha)&t<0.\end{cases}
--   $$
--
--   The forward branch represents the scalar logistic equation $u'=u(a-bu^\alpha)$. The backward exponential extends the trajectory by matching its value and the prescribed derivative $d_0$ at the initial time. The logistic equation is used only on the forward branch.
-- source:
--   Chemotaxis/Paper2/UnitPointLogisticODE.lean, lines 14-48, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2
open Filter Set
open scoped Topology
/-- Exponential weight in the Bernoulli reduction for `u' = u(a - b u^α)`. -/
def bernoulliLogisticWeight (p : CM2Params) (t : ℝ) : ℝ :=
  Real.exp (-(p.α * p.a) * t)
/-- Denominator for the forward-time Bernoulli formula. -/
def bernoulliLogisticDenominator (p : CM2Params) (u₀ t : ℝ) : ℝ :=
  p.b / p.a + (u₀ ^ (-p.α) - p.b / p.a) * bernoulliLogisticWeight p t
/-- Forward-time Bernoulli formula for the scalar logistic ODE. -/
def bernoulliLogisticForward (p : CM2Params) (u₀ t : ℝ) : ℝ :=
  (bernoulliLogisticDenominator p u₀ t) ^ (-1 / p.α)
/-- The derivative prescribed by the logistic vector field at the initial value. -/
def bernoulliLogisticInitialDerivative (p : CM2Params) (u₀ : ℝ) : ℝ :=
  u₀ * (p.a - p.b * u₀ ^ p.α)
/-- A globally differentiable extension of the Bernoulli formula.

For `0 ≤ t` this is the exact Bernoulli solution.  For `t < 0` it uses the
positive exponential arc with the same value and first derivative at `t = 0`;
the Paper 2 unit-point construction only uses the forward-time ODE identity. -/
def bernoulliLogisticSolution (p : CM2Params) (u₀ t : ℝ) : ℝ :=
  if 0 ≤ t then
    bernoulliLogisticForward p u₀ t
  else
    u₀ * Real.exp ((p.a - p.b * u₀ ^ p.α) * t)
/-- Derivative of the globally extended Bernoulli-logistic solution. -/
def bernoulliLogisticSolutionDerivative (p : CM2Params) (u₀ t : ℝ) : ℝ :=
  if 0 ≤ t then
    bernoulliLogisticForward p u₀ t *
      (p.a - p.b * (bernoulliLogisticForward p u₀ t) ^ p.α)
  else
    u₀ * Real.exp ((p.a - p.b * u₀ ^ p.α) * t) *
      (p.a - p.b * u₀ ^ p.α)
end Chemotaxis.Paper2
end
end


