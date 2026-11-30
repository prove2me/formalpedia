-- Prove2me | solution 1 for MeasureTheory.UniformIntegrable.norm
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:41:06.382259+00:00
-- url     : https://prove2.me/submissions/19aec4fb-b788-4b51-8bda-127453a73301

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

theorem solution [NormedAddCommGroup E] {X : ι → Ω → E} {p : ℝ≥0∞}
    (hY : UniformIntegrable X p μ) :
    UniformIntegrable (fun t ω ↦ ‖X t ω‖) p μ := by
  refine ⟨fun i ↦ (hY.1 i).norm, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, H⟩ := hY.2.1 hε
    refine ⟨δ, hδ, fun i s hs hμs ↦ ?_⟩
    have h : s.indicator (fun ω ↦ ‖X i ω‖) = fun ω ↦ ‖s.indicator (X i) ω‖ := by
      funext ω
      exact (norm_indicator_eq_indicator_norm (s := s) (f := X i) (a := ω)).symm
    rw [h, eLpNorm_norm]
    exact H i s hs hμs
  · obtain ⟨C, hC⟩ := hY.2.2
    exact ⟨C, fun i ↦ by rw [eLpNorm_norm]; exact hC i⟩
