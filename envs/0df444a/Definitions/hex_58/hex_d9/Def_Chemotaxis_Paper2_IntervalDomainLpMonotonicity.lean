-- Prove2me | Definitions.hex_58.hex_d9.Def_Chemotaxis_Paper2_IntervalDomainLpMonotonicity
-- name    : Chemotaxis_Paper2_IntervalDomainLpMonotonicity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:25.68809+00:00
-- url     : https://prove2.me/theorems/58d973eb-2954-5072-b823-36331f718d5c
-- title:
--   Lebesgue measure on the open unit interval
-- statement:
--   One object is defined and no lemma is stated. The interior measure is the measure on $\mathbb R$ given by Lebesgue measure restricted to the open interval $(0,1)$. For a Lebesgue measurable set $A\subset\mathbb R$ it assigns the value
--   $$
--   \mu_{(0,1)}(A)=\lambda(A\cap(0,1)),
--   $$
--   where $\lambda$ is Lebesgue measure.
--
--   This measure fixes the convention for integrals over the unit interval in terms of which almost-everywhere statements, integrability and measurability on $(0,1)$ are formulated.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLpMonotonicity.lean, lines 24-27, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Filter
open Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- Lebesgue measure restricted to the open interval that carries the
`intervalDomain` interval integral. -/
abbrev intervalDomainInteriorMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
end Chemotaxis.Paper2.IntervalDomainLpMonotonicity
end
end


