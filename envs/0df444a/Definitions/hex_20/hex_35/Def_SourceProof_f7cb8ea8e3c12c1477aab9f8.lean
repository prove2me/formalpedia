-- Prove2me | Definitions.hex_20.hex_35.Def_SourceProof_f7cb8ea8e3c12c1477aab9f8
-- name    : SourceProof_f7cb8ea8e3c12c1477aab9f8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:45.935252+00:00
-- url     : https://prove2.me/theorems/20355236-9ff0-4151-9766-2a1f34e80425
-- title:
--   Source proof: e Lp Norm indicator tail eq set Integral norm
-- statement:
--   This module preserves the source proof of e Lp Norm indicator tail eq set Integral norm in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L82-L92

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


theorem _root_.Prove2MeSourceProof.h_f7cb8ea8e3c12c1477aab9f8 [NormedAddCommGroup E] {f : Ω → E}
    (hf : Integrable f μ) (c : ℝ≥0) :
    eLpNorm ({ω | c < ‖f ω‖₊}.indicator f) 1 μ =
      ENNReal.ofReal (∫ ω in {ω | c < ‖f ω‖}, ‖f ω‖ ∂μ) := by
  have hs : NullMeasurableSet {ω | c < ‖f ω‖} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hf.aestronglyMeasurable.norm
  have hs_eq : {ω | c < ‖f ω‖₊} = {ω | c < ‖f ω‖} := by ext; simp [NNReal.coe_lt_coe.symm]
  simp [eLpNorm_one_eq_lintegral_enorm, hs_eq,
    ← ofReal_integral_norm_eq_lintegral_enorm (hf.indicator₀ hs),
    norm_indicator_eq_indicator_norm, integral_indicator₀ hs]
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


