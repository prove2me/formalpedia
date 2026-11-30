-- Prove2me | solution 1 for not_ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:04.512748+00:00
-- url     : https://prove2.me/submissions/b55ee632-02bf-4daa-b0b9-06d7a80c8168

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_3e.hex_bf.Thm_ioc_not_open

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (x y : Real) (hu : IsOpen U) (h : Ioc x y = U) : (U = ∅) := by
  by_cases hxy : (x < y)
  · have h' : ¬ IsOpen (Ioc x y)
    apply ioc_not_open x y
    exact hxy
    exfalso
    apply h'
    rw [h]
    tauto
  · have h' : Ioc x y = ∅
    exact Ioc_eq_empty hxy
    rw [h] at h'
    tauto
