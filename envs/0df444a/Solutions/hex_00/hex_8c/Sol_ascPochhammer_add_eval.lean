-- Prove2me | solution 1 for ascPochhammer_add_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:26.028454+00:00
-- url     : https://prove2.me/submissions/b00f81e5-b669-40d8-a16b-41080fe6c94f

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities

set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section
theorem _root_.solution {R : Type*} [CommSemiring R] (p : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval p =
      (ascPochhammer R n).eval p * (ascPochhammer R m).eval (p + n) := by
  simpa using (congrArg (Polynomial.eval p) (ascPochhammer_mul R n m)).symm
