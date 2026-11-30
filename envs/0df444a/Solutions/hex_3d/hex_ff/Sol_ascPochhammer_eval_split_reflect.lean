-- Prove2me | solution 1 for ascPochhammer_eval_split_reflect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:39.16442+00:00
-- url     : https://prove2.me/submissions/477dbeba-872d-4bfe-95ed-cce483a7e3e0

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities

set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section
theorem _root_.solution {R : Type*} [CommRing R] (c : R) {m n : ℕ} (hmn : m ≤ n) :
    (ascPochhammer R n).eval c =
      (-1 : R) ^ (n - m) * (ascPochhammer R m).eval c *
        (ascPochhammer R (n - m)).eval (1 - c - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp only [Nat.add_sub_cancel_left]
  have hmul := congrArg (Polynomial.eval c) (ascPochhammer_mul R m d)
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast] at hmul
  rw [← hmul]
  have href := ascPochhammer_eval_neg_eq_descPochhammer R (c + m + d - 1) d
  rw [descPochhammer_eval_eq_ascPochhammer] at href
  have harg : -(c + (m : R) + d - 1) = 1 - c - (m + d : ℕ) := by
    rw [Nat.cast_add]
    ring
  have harg' : c + (m : R) + d - 1 - d + 1 = c + m := by ring
  rw [harg, harg'] at href
  rw [href]
  ring_nf
  simp
