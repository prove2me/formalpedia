-- Prove2me | solution 1 for iic_cap_ioi_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:24:44.671521+00:00
-- url     : https://prove2.me/submissions/64715b49-7855-47c7-8a49-f4a3a68a5ccb

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (y : Real) : (Iic y ∩ Ioi y) = ∅ := by
    have h' : Iic y ∩ Ioi y = Ioc y y := Iic_inter_Ioi
    rw [h']
    simp only [lt_self_iff_false, not_false_eq_true, Ioc_eq_empty]
