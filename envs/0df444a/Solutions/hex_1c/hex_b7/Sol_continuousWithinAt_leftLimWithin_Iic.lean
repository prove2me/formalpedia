-- Prove2me | solution 1 for continuousWithinAt_leftLimWithin_Iic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:54.387265+00:00
-- url     : https://prove2.me/submissions/b213f2f0-5694-4475-b38b-11bfd06a93e5

import Theorems.hex_b2.hex_a0.Thm_leftLimWithin_eq_of_eq_bot
import Theorems.hex_03.hex_03.Thm_leftLimWithin_eq_of_not_tendsto
import Theorems.hex_47.hex_18.Thm_mapClusterPt_rightLimWithin
import Theorems.hex_4f.hex_b7.Thm_nhdsWithin_inf_principal
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

theorem solution [TopologicalSpace α] [OrderTopology α] [T3Space β]
    {f : α → β} {s : Set α} {a : α}
    (h : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a))) :
    ContinuousWithinAt (leftLimWithin f s) (Iic a ∩ s) a := by
  have hsub : Iic a ∩ s ⊆ (Iio a ∩ s) ∪ {a} := by
    rintro x ⟨hx1, hx2⟩
    rcases lt_or_eq_of_le hx1 with hlt | heq
    · exact Or.inl ⟨hlt, hx2⟩
    · exact Or.inr heq
  rw [ContinuousWithinAt]
  refine Tendsto.mono_left ?_ (nhdsWithin_mono a hsub)
  rw [nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
  refine ⟨?_, tendsto_pure_nhds _ _⟩
  apply (closed_nhds_basis (leftLimWithin f s a)).tendsto_right_iff.2
  rintro V ⟨V_mem, V_closed⟩
  rcases eq_or_neBot (𝓝[Iio a ∩ s] a) with h' | h'
  · simp [h']
  obtain ⟨b, hb⟩ : (Iio a).Nonempty :=
    (Filter.nonempty_of_mem (show Iio a ∩ s ∈ 𝓝[Iio a ∩ s] a from self_mem_nhdsWithin)).mono
      inter_subset_left
  have hev : ∀ᶠ x in 𝓝[<] a ⊓ 𝓟 s, f x ∈ V := by
    rw [nhdsWithin_inf_principal]; exact h.eventually V_mem
  obtain ⟨u, hua, hu⟩ := (nhdsLT_basis_of_exists_lt ⟨b, hb⟩).eventually_iff.1
    (Filter.eventually_inf_principal.1 hev)
  filter_upwards [nhdsWithin_mono a inter_subset_left (Ioo_mem_nhdsLT hua), self_mem_nhdsWithin]
    with c hc hcs
  rcases eq_or_neBot (𝓝[Iio c ∩ s] c) with h'c | h'c
  · simpa [h'c, leftLimWithin_eq_of_eq_bot] using hu hc hcs.2
  by_cases! h''c : ¬ ∃ y, Tendsto f (𝓝[Iio c ∩ s] c) (𝓝 y)
  · simpa [leftLimWithin_eq_of_not_tendsto _ h''c] using hu hc hcs.2
  apply V_closed.mem_of_tendsto (tendsto_leftLimWithin_of_tendsto h''c)
  rw [← nhdsWithin_inf_principal]
  refine Filter.eventually_inf_principal.2 ?_
  filter_upwards [Ioo_mem_nhdsLT hc.1] with d hd hds
  exact hu ⟨hd.1, hd.2.trans hc.2⟩ hds
/-! ### Behaviour at infinity -/
