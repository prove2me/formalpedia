-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.ladder_euler_betti
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:21:38.724533+00:00
-- url     : https://prove2.me/submissions/13f1c10a-c12f-406f-b9ba-2da613a9e733

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx Ly : Nat) :
    numLinks Lx Ly + 1 = numVerts Lx Ly + numPlaquettes Lx Ly := by
  unfold numLinks numLinksH numLinksV numVerts numPlaquettes
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_one, Nat.one_mul]
  omega
