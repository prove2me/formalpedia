-- Prove2me | Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
-- name    : SLT_GaussianPoincare_LevyContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:58:22.645752+00:00
-- url     : https://prove2.me/theorems/f666cc66-ecba-5fcf-a09a-b9b2d71e6cc8
-- title:
--   Levy Continuity
-- statement:
--   Definitions and structural lemmas for Levy Continuity, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/LevyContinuity.lean

import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Order.Monotone.Union
import Mathlib.Analysis.Fourier.FourierTransformDeriv
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction Real RCLike
open scoped Topology RealInnerProductSpace ENNReal NNReal Nat
section ForMathlib
variable {α : Type*} [MeasurableSpace α]
end ForMathlib
section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]
end InnerProductSpace
section Tight
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {E : Type*} {mE : MeasurableSpace E} [NormedAddCommGroup E]
section FiniteDimensional
variable [BorelSpace E] {μ : ℕ → Measure E} [∀ i, IsFiniteMeasure (μ i)]
section NormedSpace
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end NormedSpace
section InnerProductSpace
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
end InnerProductSpace
end FiniteDimensional
end Tight


