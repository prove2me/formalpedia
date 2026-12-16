-- Prove2me | Definitions.hex_c1.hex_e2.Def_Chemotaxis_SlowChemotaxis_SmallNearZero
-- name    : Chemotaxis_SlowChemotaxis_SmallNearZero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:38.104938+00:00
-- url     : https://prove2.me/theorems/c1e251d1-c6dd-5922-a6ab-1f6c50f109d7
-- title:
--   Ramp and near-zero barrier growth rate
-- statement:
--   The ramp $R(x)=\max\{0,4x-1\}$ for $x\in\mathbb R$ vanishes on $[0,1/4]$ and equals $1$ at $1/2$. For $j\in\mathbb N$, let $j^-=\max\{j-1,0\}$ denote the natural predecessor, with both indices interpreted as real numbers in the following products. With $B(D)$ denoting the lower-order bound at drift level $D$ for the same parameter choice, the drift bound and growth rate are
--
--   $$D_j=4^{m-1}(16j),\qquad 64j j^-+B(D_j)+1.$$
--
--   The ramp supplies the spatial transition of the barrier. The constant $D_j$ bounds $u^{m-1}Y_x$ at contact for the barrier $Y$, and the second expression prescribes the near-zero growth rate using that drift bound.
-- source:
--   Chemotaxis/SlowChemotaxis/SmallNearZero.lean, lines 53-115, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a0.hex_1a.Def_Chemotaxis_SlowChemotaxis_UpperBound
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
/-- The ramp `(4x - 1)₊`, which is `0` on `[0,1/4]` and `1` at `1/2`. -/
def ramp (x : ℝ) : ℝ := max 0 (4 * x - 1)
/-- The bound for `u^(m-1) Y_x` at a contact point. -/
def driftBound (p : CM2Params) (j : ℕ) : ℝ := 4 ^ (p.m - 1) * (16 * j)
/-- The growth rate of the barrier near `0`. -/
def nearZeroRate (p : CM2Params) (j : ℕ) : ℝ :=
  64 * j * ((j - 1 : ℕ) : ℝ) + lowerOrderBound p (driftBound p j) + 1
end Chemotaxis.SlowChemotaxis
end
end


