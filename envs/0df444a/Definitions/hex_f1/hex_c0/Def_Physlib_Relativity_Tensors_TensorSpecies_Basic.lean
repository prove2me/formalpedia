-- Prove2me | Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
-- name    : Physlib_Relativity_Tensors_TensorSpecies_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:08.781528+00:00
-- url     : https://prove2.me/theorems/f1c0b8ad-7a48-5d4c-ab05-0fd6cf1f8c19
-- title:
--   Tensor species and their component bases
-- statement:
--   A tensor species fixes the symmetry group, index colors, representations and bases, and the dual-color structure used to contract indices.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/TensorSpecies/Basic.lean#L1-L197

import Lean.Elab.Command
import Lean.Exception
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Tensor species

- A tensor species is a structure including all of the ingredients needed to define a type of
  tensor.
- Examples of tensor species will include real Lorentz tensors, complex Lorentz tensors, and
  Einstein tensors.
- Tensor species are built upon symmetric monoidal categories.

-/

@[expose] public section

open Module

open scoped TensorProduct

/-- The structure `TensorSpecies` contains the necessary structure needed to define
  a system of tensors with index notation. Examples of `TensorSpecies` include real Lorentz tensors,
  complex Lorentz tensors, and ordinary Euclidean tensors. -/
structure TensorSpecies (k : Type) [CommRing k] (C : Type) (G : Type) [Group G]
    (V : C → Type) [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    (basisIdx : C → Type) [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    (rep : (c : C) → Representation k G (V c)) (basis : (c : C) → Basis (basisIdx c) k (V c)) where
  /-- A map from `C` to `C`. An involution. -/
  τ : C → C
  /-- The condition that `τ` is an involution. -/
  τ_involution : Function.Involutive τ
  /-- The contraction of vectors with dual colors. -/
  contr : (c : C) → ((rep c).tprod (rep (τ c))).IntertwiningMap (Representation.trivial k G k)
  /-- The invariant unit tensor for a given color. -/
  unit : (c : C) → ((Representation.trivial k G k)).IntertwiningMap ((rep (τ c)).tprod (rep c))
  /-- Contraction is symmetric with respect to duals. -/
  contr_tmul_symm : ∀ c (x : V c) (y : V (τ c)),
      contr c (x ⊗ₜ[k] y) = contr (τ c) (y ⊗ₜ Equiv.cast (congrArg V (τ_involution c).symm) x)
  /-- The unit is symmetric. -/
  unit_symm : ∀ c, unit c (1 : k) =
      LinearMap.lTensor _ (LinearEquiv.cast (τ_involution c)).toLinearMap
      (TensorProduct.comm k _ _ (unit (τ c) (1 : k)))
  /-- Contraction with unit leaves invariant. -/
  contr_unit : ∀ c (x : V c),
    (TensorProduct.lid k _ <|
    (contr c).toLinearMap.rTensor _ <|
    (TensorProduct.assoc k (V c) (V (τ c)) (V c)).symm <|
    x ⊗ₜ[k] (unit c (1 : k))) = x

noncomputable section

namespace TensorSpecies

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
  {basisIdx : C → Type}

/-!

## Properties of the basis

-/

/-- The casting between `basisIdx c` and `basisIdx c1`. -/
def basisIdxCongr {c c1 : C} (h : c = c1) :
    basisIdx c ≃ basisIdx c1 := Equiv.cast (by simp [h])

@[simp]
lemma basisIdxCongr_rfl (c : C) (i : basisIdx c) :
    basisIdxCongr (Eq.refl c) i = i := rfl

lemma basisIdxCongr_symm {c c1 : C} (h : c = c1) (i : basisIdx c1) :
    (basisIdxCongr h).symm i = basisIdxCongr h.symm i := by
  subst h
  rfl

@[simp]
lemma basisIdxCongr_apply_apply {c c1 c2 : C} (h1 : c = c1) (h2 : c1 = c2) (i : basisIdx c) :
    basisIdxCongr h2 (basisIdxCongr h1 i) = basisIdxCongr (by simp [h1, h2]) i := by
  simp [basisIdxCongr]

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {basis : (c : C) → Basis (basisIdx c) k (V c)}
    (S : TensorSpecies k C G V basisIdx rep basis)

omit [(c : C) → Fintype (basisIdx c)] [(c : C) → DecidableEq (basisIdx c)] in
lemma basis_congr {c c1 : C} (h : c = c1) (i : basisIdx c) :
    basis c i = LinearEquiv.cast (R := k) h.symm (basis c1 (basisIdxCongr h i)) := by
  subst h
  simp [basisIdxCongr]

/-!

## Metric

-/

/-- Instance of a metric on a tensor species. For each color `c` an invariant tensor
  in `V c ⊗ V c`, whose contraction against the metric of the dual color `τ c` is the unit.
  Not every species has one: it requires every color to be self-dual,
  which fails for the fundamental of `SU(N)`, `3 ≤ N`. -/
class WithMetric {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {basis : (c : C) → Basis (basisIdx c) k (V c)}
    (S : TensorSpecies k C G V basisIdx rep basis) where
  /-- The invariant metric tensor for a given color. -/
  metric : (c : C) → ((Representation.trivial k G k)).IntertwiningMap ((rep c).tprod (rep c))
  /-- On contracting metrics we get the unit. -/
  contr_metric : ∀ c,
    (TensorProduct.comm k _ _ <|
      (TensorProduct.lid k _).lTensor _ <|
      ((S.contr c).toLinearMap.rTensor (V (S.τ c))).lTensor (V c) <|
      (TensorProduct.assoc k (V c) (V (S.τ c)) (V (S.τ c))).symm.toLinearMap.lTensor (V c) <|
      TensorProduct.assoc k (V c) (V c) (V (S.τ c) ⊗[k] V (S.τ c)) <|
      (metric c 1) ⊗ₜ[k] (metric (S.τ c) 1)) = S.unit c (1 : k)

/-- The metric of a species with a metric, at the color `c`. -/
abbrev metric [S.WithMetric] (c : C) :
    ((Representation.trivial k G k)).IntertwiningMap ((rep c).tprod (rep c)) :=
  WithMetric.metric (S := S) c

end TensorSpecies

end


