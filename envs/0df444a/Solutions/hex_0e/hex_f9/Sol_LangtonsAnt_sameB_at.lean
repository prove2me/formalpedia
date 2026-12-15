-- Prove2me | solution 1 for LangtonsAnt.sameB_at
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:26.604713+00:00
-- url     : https://prove2.me/submissions/5bc2f489-4485-42aa-a67b-b6ca966c645d

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

open LangtonsAnt in
theorem solution {B L : Box} (h : sameB B L = true) (ν : Nat → Nat) (z : Cell) :
    z ∈ boxAt B ν ↔ z ∈ boxAt L ν := by
  unfold sameB at h
  rw [Bool.and_eq_true] at h
  unfold boxAt
  constructor
  · intro hz
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨c, of_decide_eq_true ((List.all_eq_true.mp h.1) c hc), e⟩
  · intro hz
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨c, of_decide_eq_true ((List.all_eq_true.mp h.2) c hc), e⟩
