-- Prove2me | Definitions.hex_81.hex_fb.Def_Lean4_dTop
-- name    : Lean4_dTop
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:18:20.336598+00:00
-- url     : https://prove2.me/theorems/81fb50d5-6005-53e3-a7ad-e5e7a4c247dc
-- title:
--   d Top
-- statement:
--   Definitions and structural lemmas for d Top, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dTop.lean

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Elementwise
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.id_comp


set_option autoImplicit true
open DirectedMap
open CategoryTheory
universe u
structure dTopCat where
  /-- Underlying type. -/
  carrier : Type u
  /-- Topology and directed structure on the underlying type. -/
  [str : DirectedSpace carrier]
attribute [instance] dTopCat.str
namespace dTopCat
instance : CoeSort dTopCat (Type u) := ⟨dTopCat.carrier⟩
instance : Category dTopCat where
  Hom X Y := DirectedMap X Y
  id X := DirectedMap.id X
  comp f g := DirectedMap.comp g f
  id_comp f := DirectedMap.comp_id f
  comp_id f := DirectedMap.id_comp f
  assoc f g h := (DirectedMap.comp_assoc h g f).symm
instance concreteCategory : ConcreteCategory dTopCat (fun X Y => DirectedMap X Y) where
  hom f := f
  ofHom f := f
instance directedSpaceUnbundled (X : dTopCat) : DirectedSpace X := X.str
instance (X Y : dTopCat) : CoeFun (X ⟶ Y) (fun _ => X → Y) where
  coe f := f
def of (X : Type u) [DirectedSpace X] : dTopCat := ⟨X⟩
instance directedSpace_coe (X : dTopCat) : DirectedSpace X := X.str
@[reducible]
instance directedSpace_forget (X : dTopCat) : DirectedSpace <| (forget dTopCat).obj X := X.str
instance subspace_coe {X : dTopCat} : CoeTC (Set X) dTopCat := ⟨fun s => dTopCat.of s⟩
def DirectedSubtypeHom {X : dTopCat} (Y : Set X) : (dTopCat.of Y) ⟶ X :=
  DirectedSubtypeInclusion (fun s => s ∈ Y)
def DirectedSubsetHom {X : dTopCat} {Y₀ Y₁ : Set X} (h : Y₀ ⊆ Y₁) : (dTopCat.of Y₀) ⟶ Y₁ :=
  DirectedSubsetInclusion h
end dTopCat


