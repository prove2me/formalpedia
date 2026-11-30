-- Prove2me | Definitions.hex_b4.hex_c7.Def_Physlib_Relativity_Tensors_Constructors
-- name    : Physlib_Relativity_Tensors_Constructors
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:21:18.022015+00:00
-- url     : https://prove2.me/theorems/b4c75b4d-0932-45bf-aaf3-0dc03043b5ec
-- title:
--   Tensor constructors
-- statement:
--   Constructors that turn scalars, individual vectors, and vector pairs into tensors, with their compatibility with tensor bases.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Constructors.lean#L1-L608

import Definitions.hex_8e.hex_ea.Def_Physlib_CompatTensor433
import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
import Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
import Definitions.hex_bc.hex_e9.Def_Physlib_Relativity_Tensors_Contraction_SuccSuccAbove
import Definitions.hex_47.hex_88.Def_Physlib_Relativity_Tensors_Product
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

# Constructors of tensors.

There are a number of ways to construct explicit tensors.
-/

@[expose] public section

open Module

namespace TensorSpecies

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {b : (c : C) → Basis (basisIdx c) k (V c)}
    {S : TensorSpecies k C G V basisIdx rep b}

attribute [-simp] LinearEquiv.cast_apply

namespace Tensor

/-!

## Tensors with a single index.

-/

/-- The equivalence between `V c` and `Pure S ![c]`. -/
noncomputable def Pure.fromSingleP {c : C} : V c ≃ₗ[k] Pure S ![c] where
  toFun x := fun | 0 => x
  invFun x := x 0
  map_add' x y := by
    ext i
    fin_cases i
    rfl
  map_smul' r x := by
    ext i
    fin_cases i
    rfl
  left_inv x := by rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl

/-- The equivalence between `V c` and `S.Tensor ![c]`. -/
noncomputable def fromSingleT {c : C} : V c ≃ₗ[k] S.Tensor ![c] :=
  (PiTensorProduct.subsingletonEquiv (s := fun i => V (![c] i)) 0).symm

lemma fromSingleT_symm_pure {c : C} (p : Pure S ![c]) :
    fromSingleT.symm p.toTensor = Pure.fromSingleP.symm p :=
  PiTensorProduct.subsingletonEquiv_apply_tprod 0 p

lemma fromSingleT_eq_pureT {c : C} (x : V c) :
    fromSingleT (S := S) x = Pure.toTensor (fun 0 => x : Pure S ![c]) := by
  change _ = Pure.toTensor (Pure.fromSingleP x)
  apply fromSingleT.symm.injective
  rw [fromSingleT_symm_pure]
  simp

/-!

## Tensors with two indices.

-/

open TensorProduct

/-!

## fromPairT

-/

/-- The construction of a tensor with two indices from the tensor product
  `V c1 ⊗[k] V c2 ` defined
  categorically. -/
noncomputable def fromPairT {c1 c2 : C} :
    V c1 ⊗[k] V c2 →ₗ[k] S.Tensor ![c1, c2] where
  toFun x :=
    permT id (And.intro Function.bijective_id (fun i => by fin_cases i <;> rfl))
    (TensorProduct.lift prodT (TensorProduct.map (fromSingleT (S := S) (c := c1))
      (fromSingleT (S := S) (c := c2)).toLinearMap (x) : S.Tensor ![c1] ⊗[k] S.Tensor ![c2]))
  map_add' x y := by simp
  map_smul' r x := by simp

lemma fromPairT_tmul {c1 c2 : C} (x : V c1)
    (y : V c2) : fromPairT (x ⊗ₜ[k] y) =
    permT id (And.intro Function.bijective_id (fun i => by fin_cases i <;> rfl))
    (prodT (fromSingleT (S := S) x) (fromSingleT y)) := by
  rfl

/-!

### Contraction of fromPairT with fromSingleT

-/

/-!

### Contraction of fromPairT with fromPairT

-/

set_option backward.isDefEq.respectTransparency false in
lemma fromPairT_basis_repr {c c1 : C}
    (x : V c ⊗[k] V c1)
    (φ : ComponentIdx ![c, c1]) :
    (basis ![c, c1]).repr (fromPairT (S := S) x) φ =
    (Basis.tensorProduct (b c) (b c1)).repr x (φ 0, φ 1) := by
  induction x using TensorProduct.physlib_inductionOn with
  | tmul x y =>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Basis.tensorProduct_repr_tmul_apply,
      smul_eq_mul]
    conv_lhs =>
      left
      right
      rw [fromPairT_tmul]
    rw [fromSingleT_eq_pureT, fromSingleT_eq_pureT]
    rw [prodT_pure, permT_pure]
    rw [basis_repr_pure]
    simp [Pure.component]
    rw [mul_comm]
    rfl
  | add x y hx hy => simp_all

/-!

## fromConstPair

-/

/-- A constant two tensor (e.g. metric and unit). -/
noncomputable def fromConstPair {c1 c2 : C}
      (v : (Representation.trivial k G k).IntertwiningMap ((rep c1).tprod (rep c2))) :
    S.Tensor ![c1, c2] := fromPairT (v (1 : k))

end Tensor

end TensorSpecies


