-- Prove2me | solution 1 for PretorsionImageClosed.length_pos_of_not_isZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T04:39:38.414254+00:00
-- url     : https://prove2.me/submissions/f1b78be2-d909-4b0a-b175-d54c97e32049

module
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
public import Theorems.hex_c5.hex_9d.Thm_PretorsionImageClosed_length_pos_iff

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasLength C]
namespace PretorsionImageClosed
theorem _root_.solution {X : C} (h : ¬ IsZero X) : 0 < length X := (length_pos_iff X).2 h
end PretorsionImageClosed
