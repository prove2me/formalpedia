-- Prove2me | solution 1 for ascPochhammer_smeval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:27:58.409994+00:00
-- url     : https://prove2.me/submissions/f5e36ffe-a16a-4c63-89ca-ac3569305c55

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Theorems.hex_92.hex_a7.Thm_ascPochhammer_eval_add

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
variable {R : Type*}
theorem _root_.solution [CommSemiring R] (r s : R) (k : ℕ) :
    (ascPochhammer ℕ k).smeval (r + s) =
      ∑ ij ∈ antidiagonal k,
        (k.choose ij.1 : R) *
          ((ascPochhammer ℕ ij.1).smeval r * (ascPochhammer ℕ ij.2).smeval s) := by
  simpa [ascPochhammer_smeval_eq_eval] using ascPochhammer_eval_add r s k
