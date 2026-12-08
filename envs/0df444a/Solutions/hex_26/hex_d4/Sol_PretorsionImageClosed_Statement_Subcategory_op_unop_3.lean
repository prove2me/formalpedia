-- Prove2me | solution 3 for PretorsionImageClosed.Statement.Subcategory.op_unop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:10.183525+00:00
-- url     : https://prove2.me/submissions/4676781b-a676-4496-a858-374d8bbef198

module
public import Definitions.hex_10.hex_d4.Def_PretorsionImageClosed_Pretorsion_Basic
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Opposite
open PretorsionImageClosed.Statement
variable {C : Type*} [Category C] [Abelian C]
theorem solution (Z : Subcategory Cᵒᵖ) : Z.unop.op = Z := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Z.unop.op; first | rfl | ring | abel | norm_num | simp_all | grind)
