-- Prove2me | Definitions.hex_56.hex_ae.Def_Physlib_Relativity_Tensors_ComponentIdx_Product
-- name    : Physlib_Relativity_Tensors_ComponentIdx_Product
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:37.952141+00:00
-- url     : https://prove2.me/theorems/56ae83c4-2557-5a77-ac37-7c45dcf4399a
-- title:
--   Component indices for tensor products
-- statement:
--   The equivalence between a component index for two appended color lists and a pair of indices for the two original lists.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/ComponentIdx/Product.lean#L1-L109

import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_f1.hex_c0.Def_Physlib_Relativity_Tensors_TensorSpecies_Basic
import Lean.Elab.Command
import Lean.Exception
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Products of component indices

## i. Overview

This file contains the component-index API induced by appending two lists of tensor colors.

The main construction identifies component indices for appended color lists with pairs
of component indices for each side of the append.

## ii. Key results

- `TensorSpecies.Tensor.ComponentIdx.prod` is the equivalence between
  `ComponentIdx (Fin.append c c1)` and `ComponentIdx c × ComponentIdx c1`.

## iii. Table of contents

- A. Product equivalence

## iv. References

* None.
-/

@[expose] public section

namespace TensorSpecies

variable {k C G : Type} [CommRing k] [Group G]
  {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
  {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
  {rep : (c : C) → Representation k G (V c)}
  {b : (c : C) → Module.Basis (basisIdx c) k (V c)}
  {S : TensorSpecies k C G V basisIdx rep b}

namespace Tensor

/-!

## A. Product equivalence

-/

/-- The equivalence between `ComponentIdx (Fin.append c c1)` and
  `ComponentIdx c × ComponentIdx c1` formed by products. -/
def ComponentIdx.prod {n1 n2 : ℕ} {c : Fin n1 → C} {c1 : Fin n2 → C} :
    ComponentIdx (S := S) (Fin.append c c1) ≃
      ComponentIdx (S := S) c × ComponentIdx (S := S) c1 where
  toFun p := (fun i => basisIdxCongr (by simp) (p (Fin.castAdd n2 i)),
    fun i => basisIdxCongr (by simp) (p (Fin.natAdd n1 i)))
  invFun p i := Fin.addCases (motive := fun j => basisIdx (Fin.append c c1 j))
    (fun j => basisIdxCongr (by simp) (p.1 j))
    (fun j => basisIdxCongr (by simp) (p.2 j)) i
  left_inv p := by
    ext1 i
    revert i
    simp [Fin.forall_fin_add]
  right_inv p := by simp

end Tensor

end TensorSpecies


