-- Prove2me | Definitions.hex_b5.hex_2f.Def_Physlib_Relativity_Tensors_Tensorial
-- name    : Physlib_Relativity_Tensors_Tensorial
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:21:10.633898+00:00
-- url     : https://prove2.me/theorems/b52f5049-3ed9-5618-8dc1-31c04698f007
-- title:
--   Tensorial types
-- statement:
--   An interface for types that can be converted to tensors of fixed colors, allowing tensor operations on concrete vector spaces.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Tensorial.lean#L1-L413

import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_cc.hex_8a.Def_Physlib_Relativity_Tensors_ComponentIdx_Contraction
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_2f.hex_e6.Def_Physlib_Relativity_Tensors_Contraction_Basis
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Definitions.hex_ea.hex_66.Def_Physlib_Relativity_Tensors_TensorSpecies_DualBasis
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Tactic.Cases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Tensorial class

## i. Overview

We define a class called `Tensorial`.
This class is used to enable the use of index notation on a type `M` via a linear equivalence to a
tensor of a `TensorSpecies`.

We define the class `Tensorial` here, and provide an API around its use.

## ii. Key results

- `Tensorial` : The class used to allow index notation on a type `M`.
- `Tensorial.numIndices` : The number of indices of an element of an `M`
  carrying a tensorial instance.
- `Tensorial.mulAction` : The action of the group `G` on a
  type `M` carrying a tensorial instance.
- `Tensorial.prod` : The product of two tensorial instances is a tensorial instance.

## iii. Table of contents

- A. Defining the tensorial class
  - A.1. Tensors carry a tensorial instance
  - A.2. The number of indices
- B. The action of the group on a module with a tensorial instance
  - B.1. Relation between the action and the equivalence to tensors
  - B.2. Linear properties of the action
  - B.3. The action as a linear map
  - B.4. The SMulCommClass property
- C. Properties of the basis
- D. Products of tensorial instances
  - D.1. The equivalence to tensors on products
  - D.2. The group action on products
  - D.3. The basis on products
- E. Continuous properties
  - E.1. Finite dimensionality
  - E.2. The map to tensors as a continuous linear equivalence
  - E.3. The Lorentz action as a continuous linear equivalence

## iv. References

* None.
-/

@[expose] public section

namespace TensorSpecies

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {b : (c : C) → Module.Basis (basisIdx c) k (V c)}
    {S : TensorSpecies k C G V basisIdx rep b}

attribute [-simp] LinearEquiv.cast_apply

/-!

## A. Defining the tensorial class

We first define the `Tensorial` class.

-/

/-- The tensorial class is used to define a tensor structure on a type `M` through a
  linear equivalence with a module `S.Tensor c` for `S` a tensor species. -/
class Tensorial {n : outParam ℕ}

    {k : outParam Type} [CommRing k] {C : outParam Type} {G : outParam Type} [Group G]
    {V :outParam (C → Type)} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : outParam (C → Type)} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : outParam ((c : C) → Representation k G (V c))}
    {b : outParam ((c : C) → Module.Basis (basisIdx c) k (V c))}
    (S : outParam (TensorSpecies k C G V basisIdx rep b))
    (c :outParam (Fin n → C)) (M : Type)
    [AddCommMonoid M] [Module k M] where
  /-- The equivalence between `M` and `S.Tensor c` in a tensorial instance. -/
  toTensor : M ≃ₗ[k] S.Tensor c

namespace Tensorial

variable {n : ℕ} {c : Fin n → C} {M : Type} [AddCommMonoid M] [Module k M]

/-!

### A.1. Tensors carry a tensorial instance

The module of tensors of a tensor species carries a canonical tensorial instance,
through the equivalence.

-/

noncomputable instance self {n : ℕ} (S : TensorSpecies k C G V basisIdx rep b) (c : Fin n → C) :
    Tensorial S c (S.Tensor c) where
  toTensor := LinearEquiv.refl k (S.Tensor c)

/-!

### A.2. The number of indices

-/

/-!

## B. The action of the group on a module with a tensorial instance

We now define the action of the group `G` on a type `M` carrying a tensorial instance.

-/

noncomputable instance (priority := high) smulAction [Tensorial S c M] : SMul G M where
  smul g m := toTensor.symm (g • toTensor m)

noncomputable instance mulAction [Tensorial S c M] : MulAction G M where
  one_smul m := by
    change toTensor.symm (1 • toTensor m) = _
    simp
  mul_smul g h m := by
    change _ = toTensor.symm (g • toTensor (toTensor.symm (h • toTensor m)))
    simp only [LinearEquiv.apply_symm_apply]
    rw [← mul_smul]
    rfl

/-!

### B.1. Relation between the action and the equivalence to tensors

-/

lemma smul_eq {g : G} {t : M} [Tensorial S c M] :
    g • t = toTensor.symm (g • toTensor t) := by
  rw [Tensorial.toTensor]
  rfl

lemma toTensor_smul {g : G} {t : M} [Tensorial S c M] :
    toTensor (g • t) = g • toTensor t := by
  rw [smul_eq]
  simp

/-!

### B.2. Linear properties of the action

-/

noncomputable instance (priority := high) distribMulAction [Tensorial S c M] :
    DistribMulAction G M where
  smul_add g m m' := by
    apply toTensor.injective
    simp [toTensor_smul, map_add]
  smul_zero g := by
    apply toTensor.injective
    simp only [toTensor_smul, map_zero, Tensor.actionT_zero]

/-!

### B.3. The action as a linear map

-/

/-!

### B.4. The SMulCommClass property

-/

instance [Tensorial S c M] : SMulCommClass k G M where
  smul_comm c g m := by
    apply toTensor.injective
    simp [toTensor_smul]

instance [Tensorial S c M] : SMulCommClass G k M := SMulCommClass.symm _ _ _

/-!

## C. Properties of the basis

We now prove some properties of the basis induced on a `Tensorial` instance.

-/

/-!

## D. Products of tensorial instances

-/

open TensorProduct

noncomputable instance (priority := high) prod [Tensorial S c M] {n2 : ℕ} {c2 : Fin n2 → C}
    {M₂ : Type} [AddCommMonoid M₂] [Module k M₂] [Tensorial S c2 M₂] :
    Tensorial S (Fin.append c c2) (M ⊗[k] M₂) where
  toTensor := (TensorProduct.congr toTensor toTensor).trans
    (Tensor.tensorEquivProd)

/-!

### D.1. The equivalence to tensors on products

-/

/-!

### D.2. The group action on products

-/

/-!

### D.3. The basis on products

-/

attribute [-simp] Matrix.cons_val_zero Matrix.cons_val Fin.succAbove_zero

/-!

## E. Continuous properties

-/

section Continuous

variable {k : Type} [RCLike k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {b : (c : C) → Module.Basis (basisIdx c) k (V c)}
    (S : TensorSpecies k C G V basisIdx rep b) {c : Fin n → C} {M : Type}
    [AddCommGroup M] [Module k M]
    [TopologicalSpace M]

/-!

### E.1. Finite dimensionality

-/

instance [Tensorial S c M] : FiniteDimensional k M := LinearEquiv.finiteDimensional
  (Tensorial.toTensor (M := M)).symm

end Continuous

end Tensorial


