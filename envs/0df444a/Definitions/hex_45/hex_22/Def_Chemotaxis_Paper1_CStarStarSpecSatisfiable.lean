-- Prove2me | Definitions.hex_45.hex_22.Def_Chemotaxis_Paper1_CStarStarSpecSatisfiable
-- name    : Chemotaxis_Paper1_CStarStarSpecSatisfiable
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:20.838363+00:00
-- url     : https://prove2.me/theorems/4522b241-ae43-5a0f-89b5-ee3baa5869e5
-- title:
--   Explicit threshold family for the chemotaxis parameters
-- statement:
--   For a chemotaxis parameter set with component $\gamma$ and a real chemotaxis coefficient $\chi$, the real-valued threshold family is defined by
--   $$
--   T(\gamma,\chi)=\gamma+\gamma^{-1}+|\chi|^{1/6}.
--   $$
--
--   This family supplies a concrete witness for the threshold specification with a non-strict inequality.
-- source:
--   Chemotaxis/Paper1/CStarStarSpecSatisfiable.lean, lines 25-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
/-- Concrete satisfying threshold family for the (now `≤`) `cStarStar_spec`. -/
noncomputable def cStarStarWitness (p : CMParams) (χ : ℝ) : ℝ :=
  (p.γ + p.γ⁻¹) + |χ| ^ (1 / 6 : ℝ)
end Chemotaxis.Paper1
end


