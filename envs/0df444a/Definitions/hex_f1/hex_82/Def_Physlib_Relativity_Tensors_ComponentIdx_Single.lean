-- Prove2me | Definitions.hex_f1.hex_82.Def_Physlib_Relativity_Tensors_ComponentIdx_Single
-- name    : Physlib_Relativity_Tensors_ComponentIdx_Single
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:19:36.119032+00:00
-- url     : https://prove2.me/theorems/f1829694-42aa-5289-8005-120045cce58f
-- title:
--   Component indices for one-index tensors
-- statement:
--   The canonical equivalence between an index for a one-position tensor and its basis label.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/ComponentIdx/Single.lean#L1-L79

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

# Component indices for one-index tensors

## i. Overview

This file defines the canonical equivalence between component indices for a single
color and the basis indices of that color.

## ii. Key results

- `TensorSpecies.Tensor.ComponentIdx.single` is the equivalence between
  `ComponentIdx ![c]` and `basisIdx c`.
- `TensorSpecies.Tensor.ComponentIdx.single_apply` and
  `TensorSpecies.Tensor.ComponentIdx.single_symm_apply` are simp lemmas for the two
  directions of this equivalence.

## iii. Table of contents

- A. Single-index equivalence

## iv. References

* None.
-/

@[expose] public section

namespace TensorSpecies

variable {k : Type} [CommRing k] {C G : Type} [Group G]
  {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
  {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
  {rep : (c : C) → Representation k G (V c)}
  {b : (c : C) → Module.Basis (basisIdx c) k (V c)}
  {S : TensorSpecies k C G V basisIdx rep b}

namespace Tensor

/-!

## A. Single-index equivalence

-/

/-- The equivalence between component indices for a single color and the basis indices
of that color. -/
def ComponentIdx.single {c : C} :
    ComponentIdx (S := S) ![c] ≃ basisIdx c where
  toFun b := basisIdxCongr (by simp) (b 0)
  invFun b := fun _ => basisIdxCongr (by simp) b
  left_inv b := by
    ext i
    cases Fin.fin_one_eq_zero i
    simp [basisIdxCongr]
    rfl
  right_inv b := by
    simp [basisIdxCongr]
    rfl

end Tensor

end TensorSpecies


