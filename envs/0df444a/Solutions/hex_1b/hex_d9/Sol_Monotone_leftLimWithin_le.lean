-- Prove2me | solution 1 for Monotone.leftLimWithin_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:06:38.478164+00:00
-- url     : https://prove2.me/submissions/cf21e71d-15fc-497f-953b-ef18da311613

import Theorems.hex_9b.hex_81.Thm_Monotone_leftLimWithin_eq_sSup
import Theorems.hex_8b.hex_b1.Thm_Monotone_rightLimWithin_eq_sInf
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

section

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

/-! ### Behaviour at infinity -/

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

theorem solution (h : x ≤ y) : leftLimWithin f s x ≤ f y := by
  let : TopologicalSpace α := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  rcases eq_or_neBot (𝓝[Iio x ∩ s] x) with h' | h'
  · simpa [leftLimWithin, h'] using hf h
  rw [leftLimWithin_eq_sSup hf]
  refine csSup_le ?_ ?_
  · simp only [image_nonempty]
    exact ((forall_mem_nonempty_iff_neBot.2 h') _ self_mem_nhdsWithin).mono inter_subset_left
  · simp only [mem_image, mem_Iio, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro z hz
    exact hf (hz.le.trans h)
