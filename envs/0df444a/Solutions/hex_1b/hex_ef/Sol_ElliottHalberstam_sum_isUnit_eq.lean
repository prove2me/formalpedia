-- Prove2me | solution 1 for ElliottHalberstam.sum_isUnit_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:55:45.355316+00:00
-- url     : https://prove2.me/submissions/ecc879ac-1a28-4079-a74d-2ba3f6896c81

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
variable {q : ℕ} [NeZero q]
theorem solution (g : ZMod q → ℝ) :
    ∑ j : ZMod q with IsUnit j, g j = ∑ b ∈ range q with Nat.Coprime b q, g (b : ZMod q) := by
  symm
  refine sum_bij (fun b _ ↦ (b : ZMod q)) (fun b hb ↦ ?_) (fun b hb b' hb' h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_filter] at hb
    exact mem_filter.2 ⟨mem_univ _, (ZMod.isUnit_iff_coprime b q).2 hb.2⟩
  · rw [mem_filter, mem_range] at hb hb'
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hb.1, ZMod.val_natCast_of_lt hb'.1] at this
  · rw [mem_filter] at hj
    refine ⟨j.val, mem_filter.2 ⟨mem_range.2 (ZMod.val_lt j), ?_⟩, ZMod.natCast_zmod_val j⟩
    exact (ZMod.isUnit_iff_coprime j.val q).1 (by rw [ZMod.natCast_zmod_val]; exact hj.2)
