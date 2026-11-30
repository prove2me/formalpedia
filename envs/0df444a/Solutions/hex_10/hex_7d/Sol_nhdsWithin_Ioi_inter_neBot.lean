-- Prove2me | solution 1 for nhdsWithin_Ioi_inter_neBot
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:36:56.476652+00:00
-- url     : https://prove2.me/submissions/50d7bf51-04ba-4fef-9b3e-90d235d43b7d

import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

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

set_option autoImplicit false


theorem solution [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [NoMaxOrder α] {s : Set α} (hs : Dense s) (a : α) : (𝓝[Ioi a ∩ s] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  refine _root_.mem_closure_iff.2 ?_
  intro U hU hUa
  have hc : a ∈ closure (Ioi a) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    exact nhdsWithin_Ioi_neBot (le_refl a)
  have hne : (U ∩ Ioi a).Nonempty := _root_.mem_closure_iff.1 hc U hU hUa
  obtain ⟨x, hxU, hxs⟩ := hs.inter_open_nonempty (U ∩ Ioi a) (hU.inter isOpen_Ioi) hne
  exact ⟨x, hxU.1, hxU.2, hxs⟩

