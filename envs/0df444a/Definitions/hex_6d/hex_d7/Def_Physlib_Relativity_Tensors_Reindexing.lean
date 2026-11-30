-- Prove2me | Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
-- name    : Physlib_Relativity_Tensors_Reindexing
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:28.587483+00:00
-- url     : https://prove2.me/theorems/6dd706e6-0f08-5b79-8348-bfb5b5bc338c
-- title:
--   Reindexing tensors
-- statement:
--   Tensor reindexing along permutations of component positions, with the corresponding changes of component indices and bases.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Reindexing.lean#L1-L598

import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Reindexing of tensor components

In this file we give results related to the reindexing of tensors.
If a tensor has indices specified by a list of colors `c : Fin n → C`, then reindexing the
tensor corresponds to a bijection `σ : Fin m → Fin n` such that `c ∘ σ = c1` for some other
list of colors `c1 : Fin m → C`. A reindexing might take a tensor ψⁱⱼ to a tensor ψʲᵢ
by reordering the indices, or it might take a tensor ψⁱⱼᵏ to a tensor ψⁱᵏ.

We are interested in the interaction of reindexing with the following operations on tensors:
- `Fin.append` corresponds to the product of tensors.
- `Fin.succAbove` corresponds to the evaluation of a tensor at a given index.
- `Fin.succSuccAbove` corresponds to the contraction of a tensor at two given indices.

-/

@[expose] public section

open Module

namespace TensorSpecies

variable {C : Type}

namespace Tensor

/-- Given two lists of indices `c : Fin n → C` and `c1 : Fin m → C` a map
  `σ : Fin m → Fin n` satisfies the condition `IsReindexing c c1 σ` if it is:
- A bijection
- Forms a commutative triangle with `c` and `c1`.
-/
def IsReindexing {n m : ℕ} (c : Fin n → C) (c1 : Fin m → C)
    (σ : Fin m → Fin n) : Prop :=
  Function.Bijective σ ∧ ∀ i, c (σ i) = c1 i

namespace IsReindexing

/-!

## Properties of the underlying function

-/

@[simp]
lemma on_id {n : ℕ} {c c1 : Fin n → C} :
    IsReindexing c c1 (id : Fin n → Fin n) ↔ ∀ i, c i = c1 i := by
  simp [IsReindexing]

/-- For a map `σ` satisfying `IsReindexing c c1 σ`, the inverse of that map. -/
def inv {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    (σ : Fin m → Fin n) (h : IsReindexing c c1 σ) : Fin n → Fin m :=
  Fintype.bijInv h.1

/-- For a map `σ : Fin m → Fin n` satisfying `IsReindexing c c1 σ`,
  that map lifted to an equivalence between
  `Fin n` and `Fin m`. -/
def toEquiv {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    {σ : Fin m → Fin n} (h : IsReindexing c c1 σ) :
    Fin n ≃ Fin m where
  toFun := inv σ h
  invFun := σ
  left_inv := Fintype.rightInverse_bijInv h.1
  right_inv := Fintype.leftInverse_bijInv h.1

lemma preserve_color {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    {σ : Fin m → Fin n} (h : IsReindexing c c1 σ) :
    ∀ (x : Fin m), c1 x = (c ∘ σ) x := by
  intro x
  obtain ⟨y, rfl⟩ := h.toEquiv.surjective x
  simp only [Function.comp_apply]
  rw [h.2]

set_option warning.simp.varHead false in
@[simp]
lemma toEquiv_symm_perserve_color {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    {σ : Fin m → Fin n} (h : IsReindexing c c1 σ) (x : Fin m) :
    c (h.toEquiv.symm x) = c1 x := by
  obtain ⟨x, rfl⟩ := h.toEquiv.surjective x
  rw [h.preserve_color]
  rfl

end IsReindexing

end Tensor

end TensorSpecies


