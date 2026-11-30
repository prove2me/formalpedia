-- Prove2me | solution 1 for circPos_mul_fourier_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:47.391943+00:00
-- url     : https://prove2.me/submissions/98eb59a1-2efa-4623-92a8-d76c49754d04

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5b.hex_bb.Thm_circPos_apply
public import Theorems.hex_cb.hex_0c.Thm_circCoeff_mul_fourier

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (g : CircFun) :
    circPos (g * fourier (-1)) = shiftAdj (circPos g) := by
  ext n
  rw [circPos_apply, shiftAdj_apply, circPos_apply, circCoeff_mul_fourier]
  congr 1
