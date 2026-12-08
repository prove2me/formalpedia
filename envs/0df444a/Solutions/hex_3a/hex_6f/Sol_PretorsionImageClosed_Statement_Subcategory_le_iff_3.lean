-- Prove2me | solution 3 for PretorsionImageClosed.Statement.Subcategory.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:03:32.095004+00:00
-- url     : https://prove2.me/submissions/39a3c2cd-6ecf-4878-b0d9-371346b3d370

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Z.prop; try unfold Z'.prop; first | tauto | simp_all | grind | aesop)
