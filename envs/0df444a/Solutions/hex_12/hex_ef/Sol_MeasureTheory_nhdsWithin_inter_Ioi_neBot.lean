-- Prove2me | solution 1 for MeasureTheory.nhdsWithin_inter_Ioi_neBot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:45:21.253433+00:00
-- url     : https://prove2.me/submissions/91736f59-b247-4d4e-980c-a2127af17afc

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000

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

theorem solution {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι]
    {d : Set ι} (hd : Dense d) {i : ι} (hi : (𝓝[>] i).NeBot) :
    (𝓝[d ∩ Set.Ioi i] i).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff]
  intro o ho hio
  have h1 : (o ∩ Set.Ioi i).Nonempty := hi.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hio)) self_mem_nhdsWithin)
  obtain ⟨w, hwo, hwd⟩ := hd.inter_open_nonempty _ (ho.inter isOpen_Ioi) h1
  exact ⟨w, hwo.1, hwd, hwo.2⟩
