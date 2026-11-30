-- Prove2me | solution 1 for not_ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:47.528801+00:00
-- url     : https://prove2.me/submissions/d6f499fd-75cf-4534-b0ee-c2b826ce60d5

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_d7.hex_b8.Thm_ico_not_open

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Ico x y = U) : (U = ∅) := by
  by_cases hxy : (x < y)
  · have h' : ¬ IsOpen (Ico x y)
    apply ico_not_open x y
    exact hxy
    exfalso
    apply h'
    rw [h]
    tauto
  · have h' : Ico x y = ∅
    exact Ico_eq_empty hxy
    rw [h] at h'
    tauto
