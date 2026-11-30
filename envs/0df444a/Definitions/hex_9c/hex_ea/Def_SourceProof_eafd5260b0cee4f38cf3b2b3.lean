-- Prove2me | Definitions.hex_9c.hex_ea.Def_SourceProof_eafd5260b0cee4f38cf3b2b3
-- name    : SourceProof_eafd5260b0cee4f38cf3b2b3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:28.541051+00:00
-- url     : https://prove2.me/theorems/9ceac73e-7ac6-4a89-b128-beceeab5060f
-- title:
--   Source proof: measurable i Sup of right Continuous
-- statement:
--   This module preserves the source proof of measurable i Sup of right Continuous in the Doob Lp development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobLp.lean#L334-L364

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_68.hex_6d.Def_SourceProof_85d9c317ed50bb2769c24a3a
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Doob's Lᵖ inequality

-/

@[expose] public section

open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]

section Countable

-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.

variable [Countable ι]

-- TODO: add this to Mathlib
                                                                                   

end Countable

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

theorem _root_.Prove2MeSourceProof.h_eafd5260b0cee4f38cf3b2b3 {β : Type*} {f : ι → Ω → β}
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [CompleteLinearOrder β]
    [OrderTopology β] [SecondCountableTopology β] (hX_cont : ∀ ω, IsRightContinuous (f · ω))
    (hm : ∀ t, Measurable (f t)) :
    Measurable (⨆ i, f i) := by
  refine measurable_of_Ioi fun b => ?_
  simp only [_root_.Prove2MeSourceProof.h_85d9c317ed50bb2769c24a3a]
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense ι
  let S := T ∪ {x | 𝓝[>] x = ⊥}
  suffices h : ⋃ i, f i ⁻¹' Set.Ioi b = ⋃ i ∈ S, f i ⁻¹' Set.Ioi b from by
    rw [h]
    exact MeasurableSet.biUnion (hT_countable.union countable_setOfPred_isolated_right)
      fun t ht => hm t measurableSet_Ioi
  ext x
  refine ⟨fun h => ?_, fun h => Set.iUnion₂_subset_iUnion _ _ h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  by_cases hni : 𝓝[>] i = ⊥
  · have : i ∈ S := by grind
    exact Set.mem_biUnion this hi
  · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
    obtain ⟨j, hj⟩ := hni.1
    have := (hX_cont x i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
    simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
    obtain ⟨u, hu⟩ := this
    have hu2 := hni.2 u
    simp only [CovBy, not_lt, not_and, not_forall, not_le] at hu2
    obtain ⟨v, hiv, hvu⟩ := hu2 hu.1.1
    have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
    have hS : Dense S := hT_dense.mono (by grind)
    obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
    exact Set.mem_biUnion hk.1 (hu.2 hk.2)
-- Remove the nonnegative constraint on `ε`.

end ProbabilityTheory


