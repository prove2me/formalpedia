-- Prove2me | solution 3 for PretorsionImageClosed.Statement.upperFirst_prop_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:24.391112+00:00
-- url     : https://prove2.me/submissions/286568cf-3cff-4b18-a692-899e2c36fdc8

module
public import Definitions.hex_97.hex_07.Def_PretorsionImageClosed_Pretorsion_Realization
public import Definitions.hex_a2.hex_04.Def_PretorsionImageClosed_Realizations_TheoremA
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits ZeroObject
open PretorsionImageClosed.Statement
open Subcategory
variable {C : Type*} [Category C] [Abelian C] [HasLength C]
variable (Z : Subcategory C) (hZ : Z.IsImageClosed)
theorem solution (X : C) :
    (upperFirst Z hZ).prop X ↔ ∀ (N : C) (f : X ⟶ N), Z.prop N → Z.prop (imageSubobject f : C) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
