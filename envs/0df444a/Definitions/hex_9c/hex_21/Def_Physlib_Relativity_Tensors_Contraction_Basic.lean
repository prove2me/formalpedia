-- Prove2me | Definitions.hex_9c.hex_21.Def_Physlib_Relativity_Tensors_Contraction_Basic
-- name    : Physlib_Relativity_Tensors_Contraction_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:20:32.71277+00:00
-- url     : https://prove2.me/theorems/9c2168c6-a618-5e2b-bccf-bf5555342880
-- title:
--   Contraction on tensors
-- statement:
--   The linear contraction map on a tensor space, induced by the pairing of two selected color-compatible slots.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/Contraction/Basic.lean#L1-L229

import Definitions.hex_1b.hex_08.Def_Physlib_Relativity_Tensors_Basic
import Definitions.hex_9a.hex_96.Def_Physlib_Relativity_Tensors_ComponentIdx_Basic
import Definitions.hex_26.hex_42.Def_Physlib_Relativity_Tensors_Contraction_Pure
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

# Contractions on tensors

## i. Overview

This file defines tensor contraction for an arbitrary `TensorSpecies`.

The colors of a tensor record the type of each index. A pair of positions can be
contracted when their colors are dual, expressed by a proof
`S.τ (c i) = c j`, where `S.τ` is the color involution in the tensor species.
For a tensor with colors `c : Fin (n + 1 + 1) → C`, contraction at positions
`i` and `j` produces a tensor with two fewer indices and colors
`c ∘ Fin.succSuccAbove i j`.

The construction is first made on pure tensors in
`Physlib.Relativity.Tensors.Contraction.Pure`. There, `Pure.dropPair` removes the
two contracted factors from the remaining pure tensor, `Pure.contrPCoeff`
computes the scalar contraction of the two removed factors using `S.contr`, and
`Pure.contrP` multiplies that scalar by the dropped tensor. This file extends the
operation linearly to arbitrary tensors via `contrT`.

## ii. Key results

- `TensorSpecies.Tensor.contrT` is the linear contraction map on tensors.
- `TensorSpecies.Tensor.contrT_pure` identifies `contrT` on pure tensors with
  `Pure.contrP`.
- `TensorSpecies.Tensor.contrT_equivariant` says contraction commutes with the
  symmetry-group action.
- `TensorSpecies.Tensor.contrT_permT`, `TensorSpecies.Tensor.contrT_symm`, and
  `TensorSpecies.Tensor.contrT_comm` describe the interaction of contraction with
  reindexing, swapping the contracted pair, and performing two contractions.

## iii. Related files

- `Physlib.Relativity.Tensors.Contraction.SuccSuccAbove` contains the finite-index
  maps used to drop two positions.
- `Physlib.Relativity.Tensors.Contraction.Pure` defines `Pure.dropPair`,
  `Pure.contrPCoeff`, `Pure.contrP`, and the multilinear map used to define
  `contrT`.
- `Physlib.Relativity.Tensors.Contraction.Products` proves compatibility between
  contractions and tensor products.

## iv. Table of contents

- A. Tensor contraction

## v. References

There are no known references for the material in this module.

-/

@[expose] public section

namespace TensorSpecies

open Module

variable {k : Type} [CommRing k] {C : Type} {G : Type} [Group G]
    {V : C → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {basisIdx : C → Type} [∀ c, Fintype (basisIdx c)] [∀ c, DecidableEq (basisIdx c)]
    {rep : (c : C) → Representation k G (V c)} {b : (c : C) → Basis (basisIdx c) k (V c)}
    {S : TensorSpecies k C G V basisIdx rep b}

namespace Tensor

open Fin

/-!

## A. Tensor contraction

-/

open _root_.TensorSpecies.Tensor.Pure

lemma contrT_decide {n : ℕ} {c : Fin (n + 1 + 1) → C} {i j : Fin (n + 1 + 1)}
    (hx : S.τ (c i) = c j) (hij : i ≠ j := by decide) :
    i ≠ j ∧ S.τ (c i) = c j := by
  apply And.intro hij hx

/-- For `c : Fin (n + 1 + 1) → C`, `i j : Fin (n + 1 + 1)` with dual color, and a tensor
  `t : Tensor S c`, `contrT i j _ t` is the tensor
  formed by contracting the `i`th index of `t`
  with the `j`th index. -/
noncomputable def contrT (n : ℕ) {c : Fin (n + 1 + 1) → C} (i j : Fin (n + 1 + 1))
      (hij : i ≠ j ∧ S.τ (c i) = c j) :
    Tensor S c →ₗ[k] Tensor S (c ∘ succSuccAbove i j) :=
  PiTensorProduct.lift (Pure.contrPMultilinear i j hij)

@[simp]
lemma contrT_pure {n : ℕ} {c : Fin (n + 1 + 1) → C} (i j : Fin (n + 1 + 1))
    (hij : i ≠ j ∧ S.τ (c i) = c j) (p : Pure S c) :
    contrT n i j hij p.toTensor = p.contrP i j hij := by
  simp only [contrT, Pure.toTensor]
  change _ = Pure.contrPMultilinear i j hij p
  conv_rhs => rw [← PiTensorProduct.lift.tprod]

end Tensor

end TensorSpecies


