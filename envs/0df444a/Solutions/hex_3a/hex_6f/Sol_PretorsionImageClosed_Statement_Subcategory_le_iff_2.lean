-- Prove2me | solution 2 for PretorsionImageClosed.Statement.Subcategory.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:16.746197+00:00
-- url     : https://prove2.me/submissions/199c5185-8173-4db3-b179-95a54e410dc3

module
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Definitions.hex_f1.hex_61.Def_PretorsionImageClosed_Subcategories_Basic
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement ZeroObject
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
open PretorsionImageClosed.Statement PretorsionImageClosed.Statement.Subcategory
variable (Z : Subcategory C)
theorem solution {Z Z' : Subcategory C} : Z ≤ Z' ↔ ∀ X, Z.prop X → Z'.prop X := by 
  first | exact Iff.rfl | rfl | simp
