-- Prove2me | Definitions.hex_40.hex_01.Def_Chemotaxis_Paper2_IntervalBFormPositiveDatumNegPartCriterion
-- name    : Chemotaxis_Paper2_IntervalBFormPositiveDatumNegPartCriterion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:25.868092+00:00
-- url     : https://prove2.me/theorems/4001af8c-1d87-5f83-af5d-854bc9a30108
-- title:
--   Scalar negative part
-- statement:
--   For every $r\in\mathbb R$, the negative part is defined by
--   $$
--   r_-=\max\{-r,0\}.
--   $$
--   The auxiliary facts are $0\le r_-$, $-r\le r_-$, and $r_-=0$ whenever $r\ge0$. More precisely, $r_-=0$ if and only if $r\ge0$.
--
--   The negative part measures the pointwise failure of nonnegativity, and its vanishing is exactly the scalar criterion for nonnegativity.
-- source:
--   Chemotaxis/Paper2/IntervalBFormPositiveDatumNegPartCriterion.lean, lines 51-71, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Negative part of a scalar. -/
def negativePart (r : ℝ) : ℝ := max (-r) 0
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end

section
open Filter Topology Set
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
lemma negativePart_nonneg (r : ℝ) : 0 ≤ negativePart r := by
  exact le_max_right (-r) 0
lemma le_negativePart_neg (r : ℝ) : -r ≤ negativePart r := by
  exact le_max_left (-r) 0
lemma negativePart_eq_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    negativePart r = 0 := by
  simp [negativePart, hr]
lemma negativePart_eq_zero_iff {r : ℝ} :
    negativePart r = 0 ↔ 0 ≤ r := by
  constructor
  · intro h
    have hle : -r ≤ negativePart r := le_negativePart_neg r
    rw [h] at hle
    linarith
  · exact negativePart_eq_zero_of_nonneg
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


