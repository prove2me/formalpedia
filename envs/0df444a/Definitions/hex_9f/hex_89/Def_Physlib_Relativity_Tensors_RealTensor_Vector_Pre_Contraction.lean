-- Prove2me | Definitions.hex_9f.hex_89.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
-- name    : Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Contraction
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:27:28.558137+00:00
-- url     : https://prove2.me/theorems/9f892b69-531c-5433-a15b-5fe987a6e5cc
-- title:
--   Contraction of real Lorentz vectors
-- statement:
--   The contraction pairing of real Lorentz vectors and their duals in the representation model.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/Tensors/RealTensor/Vector/Pre/Contraction.lean#L1-L460

import Definitions.hex_67.hex_b6.Def_Physlib_Mathematics_KroneckerDelta_Basic
import Definitions.hex_2d.hex_58.Def_Physlib_Relativity_LorentzGroup_Basic
import Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
import Definitions.hex_63.hex_d7.Def_Physlib_Relativity_PauliMatrices_Basic
import Definitions.hex_10.hex_92.Def_Physlib_Relativity_PauliMatrices_SelfAdjoint
import Definitions.hex_0d.hex_83.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Basic
import Definitions.hex_80.hex_2d.Def_Physlib_Relativity_Tensors_RealTensor_Vector_Pre_Modules
import Lean.Elab.Command
import Lean.Exception
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Contraction of Real Lorentz vectors

-/

@[expose] public section

noncomputable section

open Matrix

open MatrixGroups

open Complex

open TensorProduct

open CategoryTheory.MonoidalCategory

open minkowskiMatrix

namespace Lorentz

variable {d : ℕ}

/-- The bi-linear map corresponding to contraction of a contravariant Lorentz vector with a
  covariant Lorentz vector. -/
def contrModCoModBi (d : ℕ) : ContrMod d →ₗ[ℝ] CoMod d →ₗ[ℝ] ℝ where
  toFun ψ := {
    toFun := fun φ => ψ.toFin1dℝ ⬝ᵥ φ.toFin1dℝ,
    map_add' := by
      intro φ φ'
      simp only [map_add]
      rw [dotProduct_add]
    map_smul' := by
      intro r φ
      simp only [LinearEquiv.map_smul]
      rw [dotProduct_smul]
      rfl}
  map_add' ψ ψ':= by
    refine LinearMap.ext (fun φ => ?_)
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [add_dotProduct]
  map_smul' r ψ := by
    refine LinearMap.ext (fun φ => ?_)
    simp only [LinearEquiv.map_smul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_dotProduct]
    rfl

/-- The bi-linear map corresponding to contraction of a covariant Lorentz vector with a
  contravariant Lorentz vector. -/
def coModContrModBi (d : ℕ) : CoMod d →ₗ[ℝ] ContrMod d →ₗ[ℝ] ℝ where
  toFun φ := {
    toFun := fun ψ => φ.toFin1dℝ ⬝ᵥ ψ.toFin1dℝ,
    map_add' := by
      intro ψ ψ'
      simp only [map_add]
      rw [dotProduct_add]
    map_smul' := by
      intro r ψ
      simp only [LinearEquiv.map_smul]
      rw [dotProduct_smul]
      rfl}
  map_add' φ φ' := by
    refine LinearMap.ext (fun ψ => ?_)
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [add_dotProduct]
  map_smul' r φ := by
    refine LinearMap.ext (fun ψ => ?_)
    simp only [LinearEquiv.map_smul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_dotProduct]
    rfl

/-- The linear map from ContrMod d ⊗ CoMod d to ℝ given by
    summing over components of contravariant Lorentz vector and
    covariant Lorentz vector in the
    standard basis (i.e. the dot product).
    In terms of index notation this is the contraction is ψⁱ φᵢ. -/
def ContrMod.contr : ((ContrMod.rep).tprod (CoMod.rep)).IntertwiningMap
    (Representation.trivial ℝ (LorentzGroup d) ℝ) where
  toLinearMap := TensorProduct.lift (contrModCoModBi d)
  isIntertwining' Λ := by
    ext ψ φ
    simp only [Representation.tprod_apply, AlgebraTensorModule.curry_apply,
      LinearMap.restrictScalars_self, curry_apply, LinearMap.coe_comp, Function.comp_apply,
      map_tmul, lift.tmul, Representation.isTrivial_def, LinearMap.id_comp]
    change (Λ.1 *ᵥ ψ.toFin1dℝ) ⬝ᵥ ((LorentzGroup.transpose Λ⁻¹).1 *ᵥ φ.toFin1dℝ) = _
    rw [dotProduct_mulVec, LorentzGroup.transpose_val,
      vecMul_transpose, Matrix.mulVec_mulVec, LorentzGroup.coe_inv, inv_mul_of_invertible Λ.1]
    simp only [Matrix.one_mulVec]
    rfl

/-- Notation for `ContrMod.contr` acting on a tmul. -/
local notation "⟪" ψ "," φ "⟫ₘ" => ContrMod.contr (ψ ⊗ₜ φ)

lemma ContrMod.contr_tmul (ψ : ContrMod d) (φ : CoMod d) :
    ⟪ψ, φ⟫ₘ = ψ.toFin1dℝ ⬝ᵥ φ.toFin1dℝ := by
  rfl

/-- The linear map from CoMod d ⊗ ContrMod d to ℝ given by
    summing over components of contravariant Lorentz vector and
    covariant Lorentz vector in the
    standard basis (i.e. the dot product).
    In terms of index notation this is the contraction is ψⁱ φᵢ. -/
def CoMod.contr : ((CoMod.rep (d := d)).tprod (ContrMod.rep (d := d))).IntertwiningMap
    (Representation.trivial ℝ (LorentzGroup d) ℝ) where
  toLinearMap := TensorProduct.lift (coModContrModBi d)
  isIntertwining' Λ := by
    ext ψ φ
    change ((LorentzGroup.transpose Λ⁻¹).1 *ᵥ ψ.toFin1dℝ) ⬝ᵥ (Λ.1 *ᵥ φ.toFin1dℝ) = _
    rw [dotProduct_mulVec, LorentzGroup.transpose_val, mulVec_transpose, vecMul_vecMul,
      LorentzGroup.coe_inv, inv_mul_of_invertible Λ.1]
    simp only [vecMul_one]
    rfl

/-- Notation for `CoMod.contr` acting on a tmul. -/
local notation "⟪" φ "," ψ "⟫ₘ" => CoMod.contr (φ ⊗ₜ ψ)

lemma CoMod.contr_tmul (φ : CoMod d) (ψ : ContrMod d) :
    ⟪φ, ψ⟫ₘ = φ.toFin1dℝ ⬝ᵥ ψ.toFin1dℝ := by
  rfl

/-!

## Symmetry relations

-/

lemma ContrMod.contr_tmul_symm (φ : ContrMod d) (ψ : CoMod d) : ⟪φ, ψ⟫ₘ = ⟪ψ, φ⟫ₘ := by
  rw [ContrMod.contr_tmul, CoMod.contr_tmul, dotProduct_comm]

lemma CoMod.contr_tmul_symm (φ : CoMod d) (ψ : ContrMod d) : ⟪φ, ψ⟫ₘ = ⟪ψ, φ⟫ₘ := by
  rw [ContrMod.contr_tmul_symm]

/-!

## Contracting contr vectors with contr vectors etc.

-/

open CategoryTheory.MonoidalCategory

open CategoryTheory

/-- The linear map from ContrMod d ⊗ ContrMod d to ℝ induced by the homomorphism
  `Contr.toCo` and the contraction `ContrMod.contr`. -/
def contrContrContract : ((ContrMod.rep (d := d)).tprod (ContrMod.rep (d := d))).IntertwiningMap
    (Representation.trivial ℝ (LorentzGroup d) ℝ) := ContrMod.contr.comp
  ((Contr.toCo d).lTensor (ContrMod.rep (d := d)))

/-- The linear map from ContrMod d ⊗ ContrMod d to ℝ induced by the homomorphism
  `Contr.toCo` and the contraction `ContrMod.contr`. -/
def contrContrContractField : ContrMod d ⊗[ℝ] ContrMod d →ₗ[ℝ] ℝ :=
  contrContrContract.toLinearMap

/-- Notation for `contrContrContractField` acting on a tmul. -/
local notation "⟪" ψ "," φ "⟫ₘ" => contrContrContractField (ψ ⊗ₜ φ)

/-- The linear map from CoMod d ⊗ CoMod d to ℝ induced by the homomorphism
  `Co.toContr` and the contraction `CoMod.contr`. -/
def coCoContract : ((CoMod.rep (d := d)).tprod (CoMod.rep (d := d))).IntertwiningMap
    (Representation.trivial ℝ (LorentzGroup d) ℝ) := CoMod.contr.comp
    ((Co.toContr d).lTensor (CoMod.rep (d := d)))

/-- Notation for `coCoContract` acting on a tmul. -/
local notation "⟪" ψ "," φ "⟫ₘ" => coCoContract (ψ ⊗ₜ φ)

/-!

## Lemmas related to contraction.

We derive the lemmas in main for `contrContrContractField`.

-/

/-!

## The contraction on the basis

-/

lemma ContrMod.contr_basis {d : ℕ} (i j : Fin 1 ⊕ Fin d) :
    ContrMod.contr (contrBasis d i ⊗ₜ coBasis d j) = if i = j then (1 : ℝ) else 0 := by
  rw [ContrMod.contr_tmul]
  simp only [contrBasis_toFin1dℝ, coBasis_toFin1dℝ, dotProduct_single, mul_one]
  rw [Pi.single_apply]
  congr 1
  simp [eq_comm]

lemma CoMod.contr_basis {d : ℕ} (i j : Fin 1 ⊕ Fin d) :
    CoMod.contr (coBasis d i ⊗ₜ[ℝ] contrBasis d j) = if i = j then (1 : ℝ) else 0 := by
  rw [CoMod.contr_tmul]
  simp only [coBasis_toFin1dℝ, contrBasis_toFin1dℝ, dotProduct_single, mul_one]
  rw [Pi.single_apply]
  congr 1
  simp [eq_comm]

end Lorentz

end


