-- Prove2me | Definitions.hex_a0.hex_1a.Def_Chemotaxis_SlowChemotaxis_UpperBound
-- name    : Chemotaxis_SlowChemotaxis_UpperBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:18.599586+00:00
-- url     : https://prove2.me/theorems/a01aa427-3815-51ba-93a9-869e9795c5aa
-- title:
--   Signal slope and lower-order upper bounds
-- statement:
--   For the one-dimensional system parameters and a real drift level $D$, the signal slope constant $S$ and the lower-order bound $B(D)$ are defined by
--
--   $$S=\nu\,3^\gamma,\qquad B(D)=\chi_0\bigl(mDS+3^mS+\beta\,3^mS^2\bigr)+3a.$$
--
--   The constant $S$ bounds $|v_x|$ when $u\le3$. The quantity $B(D)$ bounds the terms of the density equation other than $u_{xx}$ from above when $u\le3$ and $u^{m-1}u_x\le D$.
-- source:
--   Chemotaxis/SlowChemotaxis/UpperBound.lean, lines 43-54, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2 Filter Topology Set
noncomputable section
namespace Chemotaxis.SlowChemotaxis
/-- The bound for `|v_x|` when `u ≤ 3`. -/
def signalSlope (p : CM2Params) : ℝ := p.ν * 3 ^ p.γ
/-- A bound for the terms of the `u` equation other than `u_xx` when `u ≤ 3`
and `u^(m-1) u_x ≤ D`. -/
def lowerOrderBound (p : CM2Params) (D : ℝ) : ℝ :=
  p.χ₀ * (p.m * D * signalSlope p + 3 ^ p.m * signalSlope p +
    p.β * 3 ^ p.m * signalSlope p ^ 2) + p.a * 3
end Chemotaxis.SlowChemotaxis
end
end


