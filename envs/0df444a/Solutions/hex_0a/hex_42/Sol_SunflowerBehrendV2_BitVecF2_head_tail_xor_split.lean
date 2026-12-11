-- Prove2me | solution 1 for SunflowerBehrendV2.BitVecF2.head_tail_xor_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:56:21.564676+00:00
-- url     : https://prove2.me/submissions/3a78f2b9-1092-4827-9568-0327b3834afc

import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b' : Nat} (h1 h2 : Bool) (t1 t2 : BitVecF2 b') :
    bxor (cons h1 t1) (cons h2 t2) = zero (b' + 1) ↔ (h1 = h2 ∧ t1 = t2) := by
  have key : ∀ {b : Nat} (u v : BitVecF2 b), bxor u v = zero b ↔ u = v := by
    intro b u v
    induction u with
    | nil => cases v; simp [bxor, zero]
    | cons a u ih =>
      cases v with
      | cons c v =>
        simp only [bxor, zero, BitVecF2.cons.injEq]
        rw [ih v]
        cases a <;> cases c <;> simp
  rw [key]
  simp
