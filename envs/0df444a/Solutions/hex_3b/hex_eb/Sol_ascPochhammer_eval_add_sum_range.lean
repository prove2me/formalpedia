-- Prove2me | solution 1 for ascPochhammer_eval_add_sum_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:28:13.22538+00:00
-- url     : https://prove2.me/submissions/6b228538-bde9-4983-b0dd-e02954e7eb32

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
    (ascPochhammer R k).eval (r + s) =
      ∑ m ∈ range (k + 1),
        (k.choose m : R) *
          ((ascPochhammer R m).eval r * (ascPochhammer R (k - m)).eval s) := by
  rw [ascPochhammer_eval_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
