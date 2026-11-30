-- Prove2me | solution 1 for nhdsWithin_Ioi_inter_neBot_of_exists_gt
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:16:45.119953+00:00
-- url     : https://prove2.me/submissions/3af0b102-8f0f-4cc5-ae43-01e82710d1c2

import Mathlib

open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

set_option autoImplicit false


theorem solution
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {s : Set α} (hs : Dense s) {a : α}
    (ha : ∃ b, a < b) :
    (𝓝[Set.Ioi a ∩ s] a).NeBot := by
  obtain ⟨b, hb⟩ := ha
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff]
  intro o ho hao
  have hane : a ∈ closure (Set.Ioi a) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    exact nhdsWithin_Ioi_neBot' ⟨b, hb⟩ le_rfl
  rw [mem_closure_iff] at hane
  have hone : (o ∩ Set.Ioi a).Nonempty := hane o ho hao
  have hd : ((o ∩ Set.Ioi a) ∩ s).Nonempty := hs.inter_open_nonempty _ (ho.inter isOpen_Ioi) hone
  simpa [Set.inter_assoc] using hd

