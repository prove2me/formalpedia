-- Prove2me | solution 1 for MeasureTheory.isSeparable_iUnion_range_of_stronglyMeasurable_of_isRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:55:55.71525+00:00
-- url     : https://prove2.me/submissions/2e0286c4-8822-47d1-9a6e-c7d448d80a17

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_12.hex_ef.Thm_MeasureTheory_nhdsWithin_inter_Ioi_neBot
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Strong measurability of the path map of a right-continuous process

A process `X : ι → Ω → E` can be seen as a path-valued random variable `Ω → (ι → E)`, where
`ι → E` carries the product topology. We show that if each `X i` is strongly measurable and
every path `X · ω` is right-continuous, then that path map is strongly measurable.

## Main results

* `stronglyMeasurable_path_of_isRightContinuous`: the path map of a right-continuous process
  with strongly measurable marginals is strongly measurable.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_path`: the same statement for a strongly
  adapted process with right-continuous paths.

-/


open Filter Function Set TopologicalSpace
open scoped Topology

open MeasureTheory

section PathApprox

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] [AddCommMonoid E]
  {X : ι → Ω → E} {e : ℕ → E} {s : Finset ι} {n : ℕ}

end PathApprox


theorem solution
    {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [SecondCountableTopology ι]
    [OrderTopology ι] [MeasurableSpace Ω] [TopologicalSpace E] {X : ι → Ω → E}
    (hX : ∀ i, StronglyMeasurable (X i)) (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    IsSeparable (⋃ t, Set.range (X t)) := by
  obtain ⟨d, hd_count, hd_dense⟩ := exists_countable_dense ι
  let D : Set ι := d ∪ {x : ι | 𝓝[>] x = ⊥}
  have hD_count : D.Countable := hd_count.union countable_setOfPred_isolated_right
  have hD_ne i (hi : i ∉ D) : (𝓝[>] i).NeBot := ⟨fun h ↦ hi (Set.mem_union_right _ h)⟩
  obtain ⟨c, hc_count, hc⟩ : IsSeparable (⋃ t : D, Set.range (X t)) := by
    have : Countable D := hD_count.to_subtype
    exact IsSeparable.iUnion fun t ↦ (hX t).isSeparable_range
  refine ⟨c, hc_count, fun x hx ↦ ?_⟩
  simp only [mem_iUnion, mem_range] at hx
  obtain ⟨i, ω, rfl⟩ := hx
  by_cases hi : i ∈ D
  · exact hc (Set.mem_iUnion.2 ⟨⟨i, hi⟩, ⟨ω, rfl⟩⟩)
  · have : (𝓝[d ∩ Ioi i] i).NeBot := nhdsWithin_inter_Ioi_neBot hd_dense (hD_ne i hi)
    have h1 : Tendsto (X · ω) (𝓝[d ∩ Set.Ioi i] i) (𝓝 (X i ω)) :=
      (hX_cont ω i).mono_left (nhdsWithin_mono i Set.inter_subset_right)
    refine isClosed_closure.mem_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using
      hc (Set.mem_iUnion.2 ⟨⟨t, Set.mem_union_left _ ht.1⟩, ⟨ω, rfl⟩⟩)
