-- Prove2me | Definitions.hex_af.hex_6f.Def_TC433_Algebra_Lie_Matrix_IntegralCast_4ea81dacca
-- name    : TC433_Algebra_Lie_Matrix_IntegralCast_4ea81dacca
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T11:29:33.996203+00:00
-- url     : https://prove2.me/theorems/af6f82e5-4d49-4fdc-8b78-08dd6477941d
-- title:
--   TauCeti: Algebra / Lie / Matrix / IntegralCast
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.Algebra.Lie.Matrix.IntegralCast for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/Algebra/Lie/Matrix/IntegralCast.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Definitions.hex_9c.hex_05.Def_TC433_LinearAlgebra_CoordinateLattice_836d5b75ea

/-!
# Integral matrices acting on a rational coordinate space

An explicit Chevalley carrier starts from a representation of a Serre presentation by matrices
with integer entries, extends it to the rational Serre algebra, and shows that the integral
coordinate lattice of the rational module is preserved. This file collects the facts that step
needs, stated for an arbitrary index type so that every such carrier shares them.

Entrywise coercion of integer matrices is a homomorphism of Lie rings for the commutator
brackets, so it carries a Serre system over `ℤ` to one over the target ring. A coerced integer
matrix then sends integral coordinate vectors to integral coordinate vectors, which is what
keeps the lattice stable under the resulting action.

## Main declarations

* `TauCeti.matrixIntCastLieHom`: entrywise coercion of integer matrices, as a homomorphism of
  Lie rings.

## Main results

* `TauCeti.matrixIntCastLieHom_apply` and `TauCeti.matrixIntCastLieHom_mul`: the coercion acts
  entrywise and is multiplicative.
* `Matrix.intCastLieHom_mulVec_mem_coordinateLattice`: a coerced integer matrix preserves the
  integral coordinate lattice.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§18 and 26.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Entrywise coercion of integer matrices -/

/-- Entrywise coercion of integer matrices into a ring, as a homomorphism of Lie rings for the
commutator brackets. -/
noncomputable def matrixIntCastLieHom (R : Type*) [Ring R] :
    Matrix n n ℤ →ₗ⁅ℤ⁆ Matrix n n R :=
  ((Int.castRingHom R).mapMatrix.toIntAlgHom).toLieHom

/-- Entrywise coercion of integer matrices acts on entries by the integer cast. -/
@[simp]
theorem matrixIntCastLieHom_apply (R : Type*) [Ring R] (M : Matrix n n ℤ) (a b : n) :
    matrixIntCastLieHom R M a b = (M a b : R) := by
  simp only [matrixIntCastLieHom, AlgHom.toLieHom_apply, RingHom.toIntAlgHom_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]

/-- Entrywise coercion through `matrixIntCastLieHom` is the usual matrix map by integer cast. -/
theorem matrixIntCastLieHom_eq_map (R : Type*) [Ring R] (M : Matrix n n ℤ) :
    matrixIntCastLieHom R M = M.map (Int.cast : ℤ → R) := by
  ext a b
  rw [matrixIntCastLieHom_apply, Matrix.map_apply]

/-- Entrywise coercion of integer matrices is multiplicative, being a ring homomorphism read as
a homomorphism of Lie rings. -/
@[simp]
theorem matrixIntCastLieHom_mul (R : Type*) [Ring R] (M N : Matrix n n ℤ) :
    matrixIntCastLieHom R (M * N) = matrixIntCastLieHom R M * matrixIntCastLieHom R N := by
  ext a b
  simp only [matrixIntCastLieHom_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

end TauCeti

namespace Matrix

open TauCeti

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A coerced integer matrix preserves the integral coordinate lattice**, each coordinate of
the image being an integer combination of the coordinates of the argument. -/
theorem intCastLieHom_mulVec_mem_coordinateLattice (M : Matrix n n ℤ) {v : n → ℚ}
    (hv : v ∈ coordinateLattice n) :
    matrixIntCastLieHom ℚ M *ᵥ v ∈ coordinateLattice n := by
  rw [mem_coordinateLattice_iff] at hv ⊢
  choose z hz using hv
  intro a
  refine ⟨∑ b, M a b * z b, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, hz, Matrix.mulVec, dotProduct,
    matrixIntCastLieHom_apply]

end

variable {m n : Type*} [Fintype m] [Fintype n]

/-- An integral matrix acts on a coordinate-lattice basis vector by its corresponding column. -/
theorem intCast_mulVec_coordinateLatticeBasis_eq_sum (M : Matrix m n ℤ) (s : n) :
    M.map (Int.castRingHom ℚ) *ᵥ
        ((coordinateLatticeBasis n s : coordinateLattice n) : n → ℚ) =
      ∑ r, M r s • ((coordinateLatticeBasis m r : coordinateLattice m) : m → ℚ) := by
  classical
  rw [coe_coordinateLatticeBasis, Pi.basisFun_apply, Matrix.mulVec_single_one]
  ext a
  simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, coe_coordinateLatticeBasis,
    Pi.basisFun_apply, Pi.single_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Ne.symm hba]
  · simp

end Matrix


