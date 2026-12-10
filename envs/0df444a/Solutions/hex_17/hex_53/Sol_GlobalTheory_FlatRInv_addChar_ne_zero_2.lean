-- Prove2me | solution 2 for GlobalTheory.FlatRInv.addChar_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:41:39.697486+00:00
-- url     : https://prove2.me/submissions/07933858-784c-41eb-ade5-7aa8df309322

import Mathlib

theorem solution {A : Type} [AddGroup A] (ψ : AddChar A ℂ) (a : A) : ψ a ≠ 0 := by
  intro h
  have := AddChar.map_add_eq_mul ψ a (-a)
  simp [h] at this
