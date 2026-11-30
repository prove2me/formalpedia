-- Prove2me | solution 1 for SumsDifferences.MultiScale.sub_add_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.935302+00:00
-- url     : https://prove2.me/submissions/bdc7f4d9-56e2-474b-8a54-057195bdca53

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution (B : Finset G) (h : ℕ) :
    (h • B - h • B) - (h • B - h • B) + (h • B - h • B) - B = (3 * h) • B - (3 * h + 1) • B := by
  rw [sub_eq_add_neg (h • B - h • B) (h • B - h • B), neg_sub, sub_add_sub_comm, ← add_nsmul,
    sub_add_sub_comm, ← add_nsmul, sub_sub, ← succ_nsmul]
  congr 2 <;> ring_nf
end SumsDifferences.MultiScale
