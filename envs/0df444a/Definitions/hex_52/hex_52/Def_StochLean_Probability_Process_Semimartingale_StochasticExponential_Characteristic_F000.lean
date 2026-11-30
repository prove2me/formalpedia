-- Prove2me | Definitions.hex_52.hex_52.Def_StochLean_Probability_Process_Semimartingale_StochasticExponential_Characteristic_F000
-- name    : StochLean_Probability_Process_Semimartingale_StochasticExponential_Characteristic_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T21:10:17.417015+00:00
-- url     : https://prove2.me/theorems/525275b7-b1f4-50c3-832d-67230aef625d
-- title:
--   StochLean: Probability.Process.Semimartingale.StochasticExponential.Characteristic F000
-- statement:
--   Defines the complex characteristic exponent process of a semimartingale at frequency u with real part half u squared times continuous quadratic variation and imaginary part u times the process, and its complex exponential.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Probability/Process/Semimartingale/StochasticExponential/Characteristic.lean#L28-L35

import Definitions.hex_c7.hex_07.Def_StochLean_Probability_Process_Path_Complex_F000
import Definitions.hex_9f.hex_d3.Def_StochLean_Probability_Process_Semimartingale_QuadraticVariation_ContinuousPart_F000
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Basic

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # The compensated characteristic exponential

The real compensation is positive: its imaginary coefficient has negative
bilinear quadratic variation. This is a function of the existing continuous
real bracket, not a second stochastic integration or bracket construction.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

noncomputable def IsSemimartingale.characteristicExponent
    (hX : IsSemimartingale X F P) (hF : F.IsUsual P) (u : ℝ) : ℝ≥0 → Ω → ℂ :=
  complexProcess (fun t ω ↦ ((1 / 2 : ℝ) * u ^ 2) * hX.continuousQuadraticVariation hF t ω)
    (fun t ω ↦ u * X t ω)
noncomputable def IsSemimartingale.characteristicExponential
    (hX : IsSemimartingale X F P) (hF : F.IsUsual P) (u : ℝ) : ℝ≥0 → Ω → ℂ :=
  fun t ω ↦ Complex.exp (hX.characteristicExponent hF u t ω)
end ProbabilityTheory


