-- Prove2me | Definitions.hex_ce.hex_c7.Def_BrownianMotion_StochasticIntegral_ClassD_F005
-- name    : BrownianMotion_StochasticIntegral_ClassD_F005
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:08.836752+00:00
-- url     : https://prove2.me/theorems/cec740a5-7913-56a1-8cee-51a045e1deb8
-- title:
--   BrownianMotion definitions: Class D
-- statement:
--   This module preserves the definitions and supporting declarations in the Class D development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L407-L426

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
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
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

section RightContinuous

variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

variable [NormedSpace ℝ E] [CompleteSpace E]

section Order

variable [PseudoMetrizableSpace ι] [BorelSpace ι] [Lattice E]
  [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [IsFiniteMeasure P]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

end Order

end RightContinuous

section ClassDClassDL

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {τ : Ω → WithTop ι}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] in
private lemma stoppedValue_stoppedProcess_dominated_le (X : ι → Ω → E) (hτ : IsStoppingTime 𝓕 τ)
    (σ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}) :
    ∃ ρ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤},
      ρ.1 ≤ σ.1 ∧
      ∀ᵐ ω ∂P, ‖stoppedValue (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) σ.1 ω‖ ≤
        ‖stoppedValue X ρ.1 ω‖ := by
  let ρ_val := σ.1 ⊓ τ
  have h_ρ_stop : IsStoppingTime 𝓕 ρ_val := IsStoppingTime.min σ.2.1 hτ
  have h_ρ_finite : ∀ ω, ρ_val ω ≠ ⊤ :=
    fun ω ↦ ne_of_lt (lt_of_le_of_lt inf_le_left (lt_top_iff_ne_top.mpr (σ.2.2 ω)))
  refine ⟨⟨ρ_val, h_ρ_stop, h_ρ_finite⟩, fun ω ↦ inf_le_left, ?_⟩
  filter_upwards with ω
  simp only [stoppedValue, stoppedProcess, Set.indicator, Set.mem_ofPred_eq, ρ_val]
  split_ifs with h_bot
  · apply le_of_eq
    congr
    rw [WithTop.untopA_eq_untop, WithTop.coe_untop]
    exact σ.prop.2 ω
  · simp only [norm_zero]; exact norm_nonneg _
end ClassDClassDL

variable {ι β : Type*}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] [NoMaxOrder ι] [BorelSpace ι]
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

end ConditionallyCompleteLinearOrderBot

end ProbabilityTheory


