-- Prove2me | Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
-- name    : MarshallHall_Grushko
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T07:53:40.788418+00:00
-- url     : https://prove2.me/theorems/6c71a4de-ff73-5f99-b621-ed9096b86dfc
-- title:
--   Grushko
-- statement:
--   Definitions and structural lemmas for Grushko, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
namespace MarshallHall
abbrev BinaryFreeProduct (α β : Type u) := FreeGroup α ∗ FreeGroup β
def factorInclusionLeft {α β : Type u} : FreeGroup α →* BinaryFreeProduct α β :=
  Monoid.Coprod.inl
def factorInclusionRight {α β : Type u} : FreeGroup β →* BinaryFreeProduct α β :=
  Monoid.Coprod.inr
def binaryFreeProductToFree {α β : Type u} :
    BinaryFreeProduct α β →* FreeGroup (α ⊕ β) :=
  Monoid.Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr)
def freeToBinaryFreeProduct {α β : Type u} :
    FreeGroup (α ⊕ β) →* BinaryFreeProduct α β :=
  FreeGroup.lift (fun x => match x with
    | Sum.inl a => factorInclusionLeft (FreeGroup.of a)
    | Sum.inr b => factorInclusionRight (FreeGroup.of b))
@[simp]
theorem binaryFreeProductToFree_left {α β : Type u} (a : α) :
    binaryFreeProductToFree (α := α) (β := β)
      (factorInclusionLeft (FreeGroup.of a)) = FreeGroup.of (Sum.inl a) := by
  simp [binaryFreeProductToFree, factorInclusionLeft]
@[simp]
theorem binaryFreeProductToFree_right {α β : Type u} (b : β) :
    binaryFreeProductToFree (α := α) (β := β)
      (factorInclusionRight (FreeGroup.of b)) = FreeGroup.of (Sum.inr b) := by
  simp [binaryFreeProductToFree, factorInclusionRight]
@[simp]
theorem freeToBinaryFreeProduct_left {α β : Type u} (a : α) :
    freeToBinaryFreeProduct (α := α) (β := β) (FreeGroup.of (Sum.inl a)) =
      factorInclusionLeft (FreeGroup.of a) := by
  simp [freeToBinaryFreeProduct]
@[simp]
theorem freeToBinaryFreeProduct_right {α β : Type u} (b : β) :
    freeToBinaryFreeProduct (α := α) (β := β) (FreeGroup.of (Sum.inr b)) =
      factorInclusionRight (FreeGroup.of b) := by
  simp [freeToBinaryFreeProduct]
theorem binaryFreeProduct_comp_left {α β : Type u} :
    (freeToBinaryFreeProduct (α := α) (β := β)).comp
        (binaryFreeProductToFree (α := α) (β := β)) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · have hmap : (freeToBinaryFreeProduct (α := α) (β := β)).comp
        (FreeGroup.map Sum.inl) = factorInclusionLeft := by
      apply FreeGroup.ext_hom
      intro a
      simp [freeToBinaryFreeProduct]
    simpa only [MonoidHom.comp_assoc, binaryFreeProductToFree,
      Monoid.Coprod.lift_comp_inl, MonoidHom.id_comp, factorInclusionLeft] using hmap
  · have hmap : (freeToBinaryFreeProduct (α := α) (β := β)).comp
        (FreeGroup.map Sum.inr) = factorInclusionRight := by
      apply FreeGroup.ext_hom
      intro b
      simp [freeToBinaryFreeProduct]
    simpa only [MonoidHom.comp_assoc, binaryFreeProductToFree,
      Monoid.Coprod.lift_comp_inr, MonoidHom.id_comp, factorInclusionRight] using hmap
theorem binaryFreeProduct_comp_right {α β : Type u} :
    (binaryFreeProductToFree (α := α) (β := β)).comp
        (freeToBinaryFreeProduct (α := α) (β := β)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro x
  cases x with
  | inl a =>
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [freeToBinaryFreeProduct_left, binaryFreeProductToFree_left]
  | inr b =>
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [freeToBinaryFreeProduct_right, binaryFreeProductToFree_right]
def binaryFreeProductEquiv {α β : Type u} :
    BinaryFreeProduct α β ≃* FreeGroup (α ⊕ β) :=
  MulEquiv.ofBijective (binaryFreeProductToFree (α := α) (β := β)) ⟨
    (fun x y h => by
      have h' := congrArg (fun z => freeToBinaryFreeProduct (α := α) (β := β) z) h
      have hcomp := binaryFreeProduct_comp_left (α := α) (β := β)
      calc
        x = freeToBinaryFreeProduct (α := α) (β := β)
              (binaryFreeProductToFree (α := α) (β := β) x) := by
          have hx := congrArg (fun f : BinaryFreeProduct α β →* BinaryFreeProduct α β => f x) hcomp
          exact hx.symm
        _ = freeToBinaryFreeProduct (α := α) (β := β)
              (binaryFreeProductToFree (α := α) (β := β) y) := h'
        _ = y := by
          have hy := congrArg (fun f : BinaryFreeProduct α β →* BinaryFreeProduct α β => f y) hcomp
          exact hy),
    (fun y => ⟨freeToBinaryFreeProduct (α := α) (β := β) y, by
      have hy := congrArg (fun f : FreeGroup (α ⊕ β) →* FreeGroup (α ⊕ β) => f y)
        (binaryFreeProduct_comp_right (α := α) (β := β))
      exact hy⟩)⟩
def abelianizedValue {α : Type u} (x : FreeGroup α) : FreeAbelianGroup α :=
  Additive.ofMul (Abelianization.of x)
instance binaryFreeProduct_fg {α β : Type u} [Fintype α] [Fintype β] :
    Group.FG (BinaryFreeProduct α β) :=
  Group.fg_iff_monoid_fg.mpr
    (Monoid.fg_of_surjective (binaryFreeProductEquiv (α := α) (β := β)).symm.toMonoidHom
      (binaryFreeProductEquiv (α := α) (β := β)).symm.surjective)
end MarshallHall


