-- Prove2me | solution 1 for MeasureTheory.uniformIntegrable_iff_tendsto_nnReal_iSup_setIntegral_norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:27:15.859218+00:00
-- url     : https://prove2.me/submissions/75e50c27-6407-4da6-b4f4-92c16a601c2f

import Theorems.hex_eb.hex_15.Thm_MeasureTheory_eLpNorm_indicator_tail_eq_setIntegral_norm
import Theorems.hex_a5.hex_2f.Thm_MeasureTheory_uniformIntegrable_iff_tendsto_iSup_eLpNorm_indicator_norm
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

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}


theorem solution [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {X : κ → Ω → E} (hX : ∀ k, AEStronglyMeasurable (X k) μ)
    (hXint : ∀ k, Integrable (X k) μ) :
    UniformIntegrable X 1 μ ↔
      Tendsto (fun c : ℝ≥0 =>
        ⨆ k, ENNReal.ofReal (∫ ω in {ω | c < ‖X k ω‖}, ‖X k ω‖ ∂μ)) atTop (𝓝 0) := by
  rw [uniformIntegrable_iff_tendsto_iSup_eLpNorm_indicator_norm hX]
  apply tendsto_congr'
  filter_upwards with c using iSup_congr
    fun i => eLpNorm_indicator_tail_eq_setIntegral_norm (hXint i) c
