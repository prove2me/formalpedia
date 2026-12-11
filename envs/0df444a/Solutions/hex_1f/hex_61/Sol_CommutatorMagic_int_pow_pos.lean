-- Prove2me | solution 1 for CommutatorMagic.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:36:20.633771+00:00
-- url     : https://prove2.me/submissions/da9b017e-0ee5-47a5-833d-11c02aeabba2

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution {x : Int} (hx : x > 0) (n : Nat) : x ^ n > 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx
