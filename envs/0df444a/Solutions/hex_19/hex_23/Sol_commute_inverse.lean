-- Prove2me | solution 1 for commute_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:20:14.550612+00:00
-- url     : https://prove2.me/submissions/f38bb55a-e048-4ae9-bb37-3b20d7639279

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f8.hex_be.Thm_sub_mul_inverse
public import Theorems.hex_8e.hex_36.Thm_inverse_mul_sub
public import Theorems.hex_0a.hex_e0.Thm_commute_of_inv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]
theorem _root_.solution (hW : IsUnit (1 - W)) : W * Ring.inverse (1 - W) =
    Ring.inverse (1 - W) * W :=
  commute_of_inv (sub_mul_inverse hW) (inverse_mul_sub hW)
