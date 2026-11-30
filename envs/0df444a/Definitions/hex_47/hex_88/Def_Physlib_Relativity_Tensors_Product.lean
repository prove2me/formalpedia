-- Prove2me | Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
-- name    : Physlib_Relativity_Tensors_Product
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:20:17.2884+00:00
-- url     : https://prove2.me/theorems/4788e7d7-8ab8-5d4c-8c6f-d7872ab595ae
-- title:
--   Product of tensors
-- statement:
--   Tensor products across appended color lists, with compatibility between coordinate indices, pure tensors, and the tensor basis.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Product.lean#L1-L713

import Definitions.hex_8e.hex_ea.Def_Physlib_CompatTensor433
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_6d.hex_d7.Def_Physlib_Relativity_Tensors_Reindexing
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Tactic.Cases
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# The product of tensors

## i. Overview

In this module we define the tensor product of
- index components of tensors,
- pure tensors, and
- tensors.
We prove a number of properties about these products, for example,
permutation of the factors, equivariance, and associativity.

## ii. Key results

- `Pure.prodP` : The tensor product of two pure tensors.
- `prodT` : The tensor product of two tensors.

The following results exist for both `prodP` and `prodT` :
- `prodT_swap` : Swapping the order of the product of two tensors.
- `prodT_permT_left` : Permuting the indices of the left tensor commute with the product.
- `prodT_permT_right` : Permuting the indices of the right tensor commute with the product.
- `prodT_equivariant` : The product of two tensors is equivariant.
- `prodT_assoc` : The product of three tensors is associative.
- `prodT_assoc'` : The product of three tensors is associative in the other direction.

## iii. Table of contents

- A. Products of index components
  - A.1. The product of component indices as an equivalence
- B. Products of pure tensors
  - B.1. Indexing pure tensors by `Fin n1 ⊕ Fin n2` rather than `Fin (n1 + n2)`
  - B.2. The product of two pure tensors
  - B.3. The vectors making up product of two pure tensors
  - B.4. The product of two pure basis vectors
  - B.5. The basis components of the product of two pure tensors
  - B.6. Equivariance of the product of two pure tensors
  - B.7. Product with a tensor with no indices on the right
  - B.8. Swapping the order of the product of two pure tensors
  - B.9. Permuting the indices of the left tensor in a product
  - B.10. Permuting the indices of the right tensor in a product
  - B.11. Associativity of the product of three pure tensors in one direction
  - B.12. Associativity of the product of three pure tensors in the other direction
- C. Products of tensors
  - C.1. Indexing tensors by `Fin n1 ⊕ Fin n2` rather than `Fin (n1 + n2)`
  - C.2. The product of two tensors
  - C.3. The product of two pure tensors as a tensor
  - C.4. The product of basis vectors
  - C.5. The product as an equivalence
  - C.6. Rewriting the basis for the product in terms of the tensor product basis
  - C.7. Equivariance of the product of two tensors
  - C.8. The product with the default tensor with no indices on the right
  - C.9. Swapping the order of the product of two tensors
  - C.10. Permuting the indices of the left tensor in a product
  - C.11. Permuting the indices of the right tensor in a product
  - C.12. Associativity of the product of three tensors in one direction
  - C.13. Associativity of the product of three tensors in the other direction

## iv. References

* Tooby-Smith, Formalization of physics index notation in Lean 4, arXiv:2411.07667.
  [ref: tooby_smith_2024_index_notation]
-/

@[expose] public section

namespace TensorSpecies

namespace Tensor

open Module

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {b : (c : C) → Basis (basisIdx c) k (V c)}
    {S : TensorSpecies k C G V basisIdx rep b} {n n' n2 : ℕ} {c : Fin n → C} {c' : Fin n' → C}
    {c2 : Fin n2 → C}

/-!

## B. Products of pure tensors

-/

/-!

### B.1. Indexing pure tensors by `Fin n1 ⊕ Fin n2` rather than `Fin (n1 + n2)`

-/

/-!

### B.2. The product of two pure tensors

-/

/-- Given two pure tensors `p1 : Pure S c` and `p2 : Pure S c`, `prodP p p2` is the tensor
  product of those tensors returning an element in
  `Pure S (Sum.elim c c1 ∘ ⇑finSumFinEquiv.symm)`. -/
def Pure.prodP {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (p1 : Pure S c) (p2 : Pure S c1) : Pure S (Fin.append c c1) :=
  Fin.addCases (fun i => LinearEquiv.cast (R := k) (by simp) (p1 i))
  (fun i => LinearEquiv.cast (R := k) (by simp) (p2 i))

/-!

### B.3. The vectors making up product of two pure tensors

-/

@[simp]
lemma Pure.prodP_apply_castAdd {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (p1 : Pure S c) (p2 : Pure S c1) (i : Fin n1) :
    Pure.prodP p1 p2 (Fin.castAdd n2 i) =
    LinearEquiv.cast (R := k) (by simp) (p1 i) := by
  simp [Pure.prodP]

@[simp]
lemma Pure.prodP_apply_natAdd {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (p1 : Pure S c) (p2 : Pure S c1) (i : Fin n2) :
    Pure.prodP p1 p2 (Fin.natAdd n1 i) =
    LinearEquiv.cast (R := k) (by simp) (p2 i) := by
  simp [Pure.prodP]

/-!

### B.4. The product of two pure basis vectors

-/

lemma Pure.prodP_basisVector {n n1 : ℕ} {c : Fin n → C} {c1 : Fin n1 → C}
    (φ : ComponentIdx c) (φ1 : ComponentIdx (S := S) c1) :
    Pure.prodP (Pure.basisVector c φ) (Pure.basisVector c1 φ1) =
    Pure.basisVector _ (ComponentIdx.prod.symm (φ, φ1)) := by
  ext i
  revert i
  rw [Fin.forall_fin_add]
  simp only [prodP_apply_castAdd, prodP_apply_natAdd]
  constructor
  · intro i
    symm
    simp only [basisVector, ComponentIdx.prod, Equiv.coe_fn_symm_mk, Fin.addCases_left,
      LinearEquiv.cast_apply]
    rw [basis_congr (c1 := (c i)) (by simp)]
    simp
  · intro i
    symm
    simp only [basisVector, ComponentIdx.prod, Equiv.coe_fn_symm_mk, Fin.addCases_right,
      LinearEquiv.cast_apply]
    rw [basis_congr (c1 := (c1 i)) (by simp)]
    simp

/-!

### B.5. The basis components of the product of two pure tensors

-/

lemma Pure.prodP_component {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    (p : Pure S c) (p1 : Pure S c1)
    (φ : ComponentIdx (Fin.append c c1)) :
    (p.prodP p1).component φ = p.component (ComponentIdx.prod φ).1 *
    p1.component (ComponentIdx.prod φ).2 := by
  simp [component]
  rw [← finSumFinEquiv.prod_comp]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fintype.prod_sum_type]
  congr
  · funext x
    simp only [prodP_apply_castAdd, LinearEquiv.cast_apply, ComponentIdx.prod, Equiv.coe_fn_mk]
    generalize_proofs h1 h2 h3
    generalize p x = p'
    generalize c x = c' at *
    subst h3
    rfl
  · funext x
    simp only [prodP_apply_natAdd, LinearEquiv.cast_apply, ComponentIdx.prod, Equiv.coe_fn_mk]
    generalize_proofs h1 h2 h3
    generalize p1 x = p1'
    generalize c1 x = c1' at *
    subst h3
    rfl

/-!

### B.6. Equivariance of the product of two pure tensors

-/

/-!

### B.7. Product with a tensor with no indices on the right

-/

/-!

### B.8. Swapping the order of the product of two pure tensors

-/

/-!

### B.9. Permuting the indices of the left tensor in a product

-/

/-!

### B.10. Permuting the indices of the right tensor in a product

-/

/-!

### B.11. Associativity of the product of three pure tensors in one direction

-/

/-!

### B.12. Associativity of the product of three pure tensors in the other direction

-/

/-!

### B.13. Linearity of the product

-/

attribute [-simp] LinearEquiv.cast_apply

@[simp]
lemma Pure.prodP_update_left {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (p1 : Pure S c) (p2 : Pure S c1) (i : Fin n1) (x : V (c i)) :
    Pure.prodP (Pure.update p1 i x) p2
    = Pure.update (Pure.prodP p1 p2) (Fin.castAdd n2 i)
      (LinearEquiv.cast (R := k) (by simp) x) := by
  ext i
  revert i
  rw [Fin.forall_fin_add]
  simp only [prodP_apply_castAdd, prodP_apply_natAdd]
  constructor
  · intro j
    generalize_proofs h1 h2 h3
    by_cases h : j = i
    · subst h
      simp
    · rw [update_diff _ _ _ _ (by grind), update_diff _ _ _ _ (by simp; grind)]
      simp
  · intro j
    generalize_proofs h1 h2 h3
    rw [update_diff]
    · simp
    · simp [Fin.ext_iff]
      grind

@[simp]
lemma Pure.prodP_update_right {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (p1 : Pure S c) (p2 : Pure S c1) (i : Fin n2) (x : V (c1 i)) :
    Pure.prodP p1 (Pure.update p2 i x)
    = Pure.update (Pure.prodP p1 p2) (Fin.natAdd n1 i)
      (LinearEquiv.cast (R := k) (by simp) x) := by
  ext i
  revert i
  rw [Fin.forall_fin_add]
  simp only [prodP_apply_castAdd, prodP_apply_natAdd]
  constructor
  · intro j
    generalize_proofs h1 h2 h3
    rw [update_diff]
    · simp
    · simp [Fin.ext_iff]
      grind
  · intro j
    generalize_proofs h1 h2 h3
    by_cases h : j = i
    · subst h
      simp
    · rw [update_diff _ _ _ _ (by grind), update_diff _ _ _ _ (by simp; grind)]
      simp

/-!

## C. Products of tensors

-/

/-!

### C.2. The product of two tensors

-/

open TensorProduct

/-- The tensor product of two tensors as a bi-linear map from
  `S.Tensor c` and `S.Tensor c1` to `S.Tensor (Fin.append c c1)`. -/
noncomputable def prodT {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C} :
    S.Tensor c →ₗ[k] S.Tensor c1 →ₗ[k] S.Tensor (Fin.append c c1) := by
  refine PiTensorProduct.lift (MultilinearMap.mk' (fun p1 => PiTensorProduct.lift
    (MultilinearMap.mk' (fun p2 => (Pure.prodP p1 p2).toTensor) ?_ ?_)) ?_ ?_)
  · intro p2 i x y
    repeat rw [← Pure.update_eq_function_update (S := S)]
    simp
  · intro p2 i r p2'
    repeat rw [← Pure.update_eq_function_update (S := S)]
    simp
  · intro p1 i x y
    ext p2
    repeat rw [← Pure.update_eq_function_update (S := S)]
    simp
  · intro p1 i r p1'
    ext p2
    repeat rw [← Pure.update_eq_function_update (S := S)]
    simp

/-!

### C.3. The product of two pure tensors as a tensor

-/

lemma prodT_pure {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (t : Pure S c) (t1 : Pure S c1) :
    (t.toTensor).prodT (t1.toTensor) = (Pure.prodP t t1).toTensor := by
  simp [prodT, Pure.toTensor]

/-!

### C.4. The product of basis vectors

-/

open TensorProduct

lemma prodT_basis {n1 n2} {c : Fin n1 → C} {c1 : Fin n2 → C}
    (b : ComponentIdx c) (b1 : ComponentIdx (S := S) c1) :
    (basis c b).prodT (basis c1 b1) =
    (Pure.basisVector _ (ComponentIdx.prod.symm (b, b1))).toTensor := by
  rw [basis_apply, basis_apply, prodT_pure, Pure.prodP_basisVector]

/-!

### C.5. The product as an equivalence

-/

set_option synthInstance.maxHeartbeats 0 in
/-- The linear equivalence between `S.Tensor c ⊗[k] S.Tensor c1` and
    `S.Tensor (Fin.append c c1)`. -/
noncomputable def tensorEquivProd {n n2 : ℕ} {c : Fin n → C} {c1 : Fin n2 → C} :
    S.Tensor c ⊗[k] S.Tensor c1 ≃ₗ[k] S.Tensor (Fin.append c c1) where
  toLinearMap := TensorProduct.lift prodT
  invFun := (Tensor.basis (Fin.append c c1)).constr k (fun b =>
    (Tensor.basis c) (ComponentIdx.prod b).1 ⊗ₜ[k]
    (Tensor.basis c1) (ComponentIdx.prod b).2)
  left_inv x := by
    let f : S.Tensor (Fin.append c c1) →ₗ[k]
      S.Tensor c ⊗[k] S.Tensor c1 :=
      (Tensor.basis (Fin.append c c1)).constr k (fun b =>
        (Tensor.basis c) (ComponentIdx.prod b).1 ⊗ₜ[k]
        (Tensor.basis c1) (ComponentIdx.prod b).2)
    let P (x : S.Tensor c ⊗[k] S.Tensor c1) := f (TensorProduct.lift prodT x) = x
    change P x
    apply TensorProduct.physlib_inductionOn
    · intro t1 t2
      apply induction_on_basis (t := t1)
      · intro b1
        · apply induction_on_basis (t := t2)
          · intro b2
            dsimp [P]
            rw [prodT_basis]
            simp [f]
          · simp [P]
          · intro r t h
            simp [tmul_smul, P] at *
            rw [h]
          · intro t1 t2 h1 h2
            simp [tmul_add, P] at *
            rw [h1, h2]
      · simp [P]
      · intro r t h
        simp [smul_tmul, P] at *
        rw [h]
      · intro t1 t2 h1 h2
        simp [add_tmul, P] at *
        rw [h1, h2]
    · intro x y h1 h2
      simp [P] at *
      rw [h1, h2]
  right_inv x := by
    simp only [Basis.constr_apply_fintype, Basis.equivFun_apply, AddHom.toFun_eq_coe,
      LinearMap.coe_toAddHom, map_sum, map_smul, lift.tmul]
    conv_rhs => rw [← (basis (Fin.append c c1)).sum_repr x]
    congr
    funext φ
    congr 1
    simp only [prodT_basis, Prod.mk.eta, Equiv.symm_apply_apply]
    exact (basis_apply (Fin.append c c1) φ).symm

/-!

### C.6. Rewriting the basis for the product in terms of the tensor product basis

-/

lemma prodT_basis_repr_apply {n m : ℕ} {c : Fin n → C} {c1 : Fin m → C}
    (t : Tensor S c) (t1 : Tensor S c1)
    (b : ComponentIdx (Fin.append c c1)) :
    (basis (Fin.append c c1)).repr (prodT t t1) b =
    (basis c).repr t (ComponentIdx.prod b).1 *
    (basis c1).repr t1 (ComponentIdx.prod b).2 := by
  apply induction_on_pure (t := t)
  · apply induction_on_pure (t := t1)
    · intro p p1
      simp only [prodT_pure, basis_repr_pure, Pure.prodP_component]
    · intro r t hp p
      simp only [basis_repr_pure, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hp ⊢
      rw [hp]
      ring
    · intro t1 t2 hp1 hp2 p
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, hp1, basis_repr_pure, hp2]
      ring_nf
  · intro r t hp
    simp only [map_smul, LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]
    ring
  · intro t1 t2 hp1 hp2
    simp only [map_add, LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, hp1, hp2]
    ring_nf

end Tensor

end TensorSpecies


