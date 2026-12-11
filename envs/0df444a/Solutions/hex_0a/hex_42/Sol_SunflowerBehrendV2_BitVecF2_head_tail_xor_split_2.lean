-- Prove2me | solution 2 for SunflowerBehrendV2.BitVecF2.head_tail_xor_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:58:31.97743+00:00
-- url     : https://prove2.me/submissions/e628cb1a-a359-49d0-b798-a80495d0c5e6

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_45.hex_93.Thm_SunflowerBehrendV2_BitVecF2_bxor_eq_zero_iff

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b' : Nat} (h1 h2 : Bool) (t1 t2 : BitVecF2 b') :
    bxor (cons h1 t1) (cons h2 t2) = zero (b' + 1) ↔ (h1 = h2 ∧ t1 = t2) := by
  rw [bxor_eq_zero_iff]
  constructor
  · intro h; injection h with _ hh ht; exact ⟨hh, ht⟩
  · rintro ⟨rfl, rfl⟩; rfl
