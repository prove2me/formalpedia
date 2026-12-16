-- Prove2me | Definitions.hex_0c.hex_e9.Def_Chemotaxis_Paper1_Theorem12LogDerivative
-- name    : Chemotaxis_Paper1_Theorem12LogDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:23.934071+00:00
-- url     : https://prove2.me/theorems/0ce9ffa5-e4b4-572d-b24f-59285379b44c
-- title:
--   Logarithmic derivative and Riccati coefficients of a travelling wave
-- statement:
--   For a wave of speed $c$ with profiles $U$ and $V$, the logarithmic derivative and the variable linear and zeroth order coefficients are
--   $$
--   \begin{aligned}
--   y(x)&=\frac{U'(x)}{U(x)},\\
--   a(x)&=c-\chi mU(x)^{m-1}V'(x),\\
--   b(x)&=-\chi U(x)^{m-1}\bigl(V(x)-U(x)^\gamma\bigr)+1-U(x)^\alpha.
--   \end{aligned}
--   $$
--   With $M_\chi$ the amplitude cap, the corresponding scalar coefficient bounds and the monotone barrier speed are defined by
--   $$
--   \begin{aligned}
--   A&=c+|\chi|mM_\chi^{m+\gamma-1},\\
--   B&=|\chi|M_\chi^{m+\gamma-1}+M_\chi^\alpha,\\
--   c_{\mathrm{bar}}&=|\chi|mM_\chi^{m+\gamma-1}+1+B.
--   \end{aligned}
--   $$
--
--   The variable coefficients describe the logarithmic Riccati equation, while the scalar bounds furnish a sufficient speed threshold for its vector field to point inward at the endpoints of $[-1,0]$ for a monotone wave.
-- source:
--   Chemotaxis/Paper1/Theorem12LogDerivative.lean, lines 186-264, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The coefficient of the linear Riccati term in Lemma 5.2. -/
def waveRiccatiA (p : CMParams) (c : ℝ) : ℝ :=
  c + |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1)
/-- The uniform zeroth-order Riccati budget in Lemma 5.2. -/
def waveRiccatiB (p : CMParams) : ℝ :=
  |p.χ| * (MChi p) ^ (p.m + p.γ - 1) + (MChi p) ^ p.α
/-- A sufficient speed for the fixed interval `[-1,0]` to be inward
pointing for the logarithmic Riccati equation of a monotone wave. -/
def waveMonotoneBarrierSpeed (p : CMParams) : ℝ :=
  |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) +
    1 + waveRiccatiB p
/-- The logarithmic derivative used in Paper 1 Lemma 5.2. -/
def waveLogDerivative (U : ℝ → ℝ) : ℝ → ℝ := deriv U / U
/-- The variable coefficient multiplying the logarithmic derivative. -/
def waveLogRiccatiA (p : CMParams) (c : ℝ) (U V : ℝ → ℝ) (x : ℝ) : ℝ :=
  c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x
/-- The zeroth-order coefficient in the logarithmic Riccati equation. -/
def waveLogRiccatiB (p : CMParams) (U V : ℝ → ℝ) (x : ℝ) : ℝ :=
  -p.χ * (U x) ^ (p.m - 1) * (V x - (U x) ^ p.γ) +
    (1 - (U x) ^ p.α)
end Chemotaxis.Paper1
end
end


