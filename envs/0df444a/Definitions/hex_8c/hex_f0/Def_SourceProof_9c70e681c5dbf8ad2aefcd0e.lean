-- Prove2me | Definitions.hex_8c.hex_f0.Def_SourceProof_9c70e681c5dbf8ad2aefcd0e
-- name    : SourceProof_9c70e681c5dbf8ad2aefcd0e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:57:24.892278+00:00
-- url     : https://prove2.me/theorems/8cf02d67-721f-4e5a-9ad5-471e1109b488
-- title:
--   Source proof: neg
-- statement:
--   This module preserves the source proof of neg in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L144-L148

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section UniformIntegrable

variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace UniformIntegrable
theorem _root_.Prove2MeSourceProof.h_9c70e681c5dbf8ad2aefcd0e [NormedAddCommGroup E] {X : ι → Ω → E} {p : ℝ≥0∞}
    (hX : UniformIntegrable X p μ) :
    UniformIntegrable (-X) p μ := by
  refine ⟨fun i => (hX.1 i).neg, hX.unifIntegrable.neg, ?_⟩
  obtain ⟨C, hC⟩ := hX.2.2
  exact ⟨C, by simp [hC]⟩
end UniformIntegrable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [Countable ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration μ 𝓕]

omit [Countable ι]

variable [FirstCountableTopology ι]

end UniformIntegrable

section Martingale

/-! ### Uniformly integrable martingales -/

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E} {τ : Ω → WithTop ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace ι]

end Martingale

end MeasureTheory


