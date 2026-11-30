-- Prove2me | Definitions.hex_eb.hex_5f.Def_Physlib_Relativity_Fermions_Dirac_Basic
-- name    : Physlib_Relativity_Fermions_Dirac_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:57.261499+00:00
-- url     : https://prove2.me/theorems/eb5fa059-1151-51cb-b9e3-73c0eb50371b
-- title:
--   Dirac spinors and their matrix coordinates
-- statement:
--   Dirac spinors as a pair of left-handed and dual right-handed Weyl spinors, with the representation and coordinate maps used for the gamma matrices.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Fermions/Dirac/Basic.lean#L1-L177

import Definitions.hex_8a.hex_17.Def_Physlib_Relativity_Fermions_Weyl_DualRightHanded
import Definitions.hex_8a.hex_1b.Def_Physlib_Relativity_Fermions_Weyl_LeftHanded
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Dirac fermions

In this file we define Dirac fermions.
This corresponds to a combination of two Weyl fermions (ψ^α, χ_{dot α})
That is a LeftHandedWeyl and a DualRightHandedWeyl.
The algebra equivalence `Dirac.endEquivMatrix` expresses their endomorphisms
as matrices in the Dirac representation, using an explicit change from the chiral basis.

## References

* arXiv:0812.1594 page 197. [ref: Dreiner:2008tw]
-/

@[expose] public section

namespace Fermion

noncomputable section

open Matrix

open MatrixGroups

open Complex

open TensorProduct

/-- A Dirac fermion, consisting of a left handed Weyl fermion and a dual
  right handed Weyl fermion. -/
structure Dirac where
  /-- The left handed component of the Dirac fermion. -/
  left : LeftHandedWeyl
  /-- The right handed component of the Dirac fermion. -/
  dualRight : DualRightHandedWeyl

namespace Dirac

/-!

## The underlying module structure

We inherit the module structure on dirac fermions
from the module structure on left handed and dual right handed Weyl fermions.

-/

/-- The decomposition of a Dirac fermion into its left handed and
  dual right handed components. -/
def decomposeEquiv : Dirac ≃ LeftHandedWeyl × DualRightHandedWeyl where
  toFun d := (d.left, d.dualRight)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup Dirac := Equiv.addCommGroup decomposeEquiv

instance : Module ℂ Dirac := AddEquiv.module ℂ { decomposeEquiv with map_add' _ _ := rfl }

/-- The linear equivalence between `Dirac` and `LeftHandedWeyl × DualRightHandedWeyl`. -/
def decomposeLinEquiv : Dirac ≃ₗ[ℂ] LeftHandedWeyl × DualRightHandedWeyl where
  toEquiv := decomposeEquiv
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-!

## The chiral basis

-/

open Module

/-- The chiral basis of the Dirac fermions. -/
def chiralBasis : Basis (Fin 4) ℂ Dirac :=
  ((LeftHandedWeyl.basis.prod DualRightHandedWeyl.basis).reindex finSumFinEquiv).map
  decomposeLinEquiv.symm

/-- Dirac endomorphisms as matrices in the Dirac representation. The change of coordinates
from the chiral representation is `S = [1, 1; -1, 1]`, with `2 × 2` blocks, so this map sends
`f` to `S [f] S⁻¹`. The common normalization factor `1 / √2` cancels in conjugation. -/
def endEquivMatrix : Module.End ℂ Dirac ≃ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearEquiv.conjAlgEquiv ℂ
    (Matrix.toLinOfInv chiralBasis chiralBasis
      (M := !![1, 0, 1, 0; 0, 1, 0, 1; -1, 0, 1, 0; 0, -1, 0, 1])
      (M' := (2 : ℂ)⁻¹ • !![1, 0, -1, 0; 0, 1, 0, -1; 1, 0, 1, 0; 0, 1, 0, 1])
      (by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.one_apply])
      (by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.one_apply]))).trans
    (LinearMap.toMatrixAlgEquiv chiralBasis)

end Dirac

end

end Fermion


