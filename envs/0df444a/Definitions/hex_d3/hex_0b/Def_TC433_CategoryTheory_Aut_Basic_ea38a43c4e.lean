-- Prove2me | Definitions.hex_d3.hex_0b.Def_TC433_CategoryTheory_Aut_Basic_ea38a43c4e
-- name    : TC433_CategoryTheory_Aut_Basic_ea38a43c4e
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T11:37:06.469202+00:00
-- url     : https://prove2.me/theorems/d30b85ac-3856-4454-9cff-d6554b3ed562
-- title:
--   TauCeti: CategoryTheory / Aut / Basic
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.CategoryTheory.Aut.Basic for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/CategoryTheory/Aut/Basic.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism

/-!
# Automorphisms in a category

This file contains general bookkeeping lemmas for automorphisms of objects in a category.

## Main results

* `TauCeti.CategoryTheory.comp_aut_pow_hom_of_comp`: iterating an automorphism that reindexes a
  family of morphisms reindexes that family by the corresponding function iterate.
* `TauCeti.CategoryTheory.autMulEquivOfIso_hom`: the forward component of an automorphism
  transported along an isomorphism.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C} {iota : Type*}

/-- The forward component of an automorphism transported along an isomorphism is the conjugate of
its forward component. `Aut.autMulEquivOfIso` is not equipped with `@[simps]`, so this is the
characterization its consumers use instead of its constructor. -/
@[simp]
theorem autMulEquivOfIso_hom (h : X ≅ Y) (a : Aut X) :
    (Aut.autMulEquivOfIso h a).hom = h.inv ≫ a.hom ≫ h.hom :=
  rfl

/-- Iterating an automorphism which reindexes a family of morphisms reindexes that family by the
corresponding function iterate. -/
theorem comp_aut_pow_hom_of_comp (gamma : Aut X) (F : iota → (Y ⟶ X)) (s : iota → iota)
    (h : ∀ i, F i ≫ gamma.hom = F (s i)) (m : ℕ) (i : iota) :
    F i ≫ (gamma ^ m).hom = F ((s^[m]) i) := by
  induction m generalizing i with
  | zero =>
      rw [pow_zero, Function.iterate_zero_apply]
      -- `Aut`'s identity is definitionally `Iso.refl`; there is no hom-level power-zero lemma.
      change _ ≫ (Iso.refl _).hom = _
      rw [Iso.refl_hom, Category.comp_id]
  | succ m ih =>
      rw [pow_succ]
      -- `Aut` multiplication is reverse categorical composition, exposed here at the hom level.
      change F i ≫ gamma.hom ≫ (gamma ^ m).hom = _
      rw [← Category.assoc, h, ih, Function.iterate_succ_apply]

end TauCeti.CategoryTheory


