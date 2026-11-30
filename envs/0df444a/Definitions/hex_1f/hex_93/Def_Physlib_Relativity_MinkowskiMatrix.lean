-- Prove2me | Definitions.hex_1f.hex_93.Def_Physlib_Relativity_MinkowskiMatrix
-- name    : Physlib_Relativity_MinkowskiMatrix
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:11:21.363485+00:00
-- url     : https://prove2.me/theorems/1f93b566-6cf1-5eea-bb7e-d8e44297b78b
-- title:
--   Minkowski signature matrix
-- statement:
--   The real diagonal matrix with one positive time entry and negative spatial entries, together with its coordinate and matrix identities.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Relativity/MinkowskiMatrix.lean#L1-L362

import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing

/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# The Minkowski matrix

## i. Overview

The aim of this module is to define the Minkowski matrix `η` in `d+1` dimensions, and
prove properties thereof.

The Minkowski matrix is the real matrix of the form `diag(1, -1, -1, -1, ...)`,
It is related to the Minkowski metric on `ℝ^(d+1)`.

Related to the Minkowski matrix is the notion of the dual of a matrix with respect to
the Minkowski metric. This is defined as `η * Λᵀ * η`, where `Λ` is a real matrix.
This will be used to help define the Lorentz group in later files.

## ii. Key results

- `minkowskiMatrix` : The Minkowski matrix in `d+1` dimensions.
- `minkowskiMatrix.dual` : The dual of a matrix with respect to the Minkowski metric,
  defined to be `η * Λᵀ * η`.

## iii. Table of contents

- A. The Minkowski Matrix
  - A.1. Basic equalities
  - A.2. Notation for the Minkowski matrix
  - A.3. Components of the Minkowski matrix
  - A.4. Squaring the Minkowski matrix
  - A.5. Symmetry properties of the Minkowski matrix
  - A.6. Determinant of the Minkowski matrix
  - A.7. Injective properties of multiplying diagonal components
  - A.8. Action of the Minkowski matrix on vectors
- B. The Minkowski dual
  - B.1. The dual on the identity
  - B.2. The dual swaps multiplication
  - B.3. The dual is an involution
  - B.4. The dual commutes with the transpose
  - B.5. The dual preserves the Minkowski matrix
  - B.6. The dual preserves the determinants
  - B.7. Components of the dual

## iv. References

* None.
-/

@[expose] public section

open Matrix

/-!

## A. The Minkowski Matrix

We first define the Minkowski matrix in `d+1` dimensions, and prove some basic properties.

-/

/-- The `d.succ`-dimensional real matrix of the form `diag(1, -1, -1, -1, ...)`. -/
def minkowskiMatrix {d : ℕ} : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 1) (Fin d) ℝ

namespace minkowskiMatrix

variable {d : ℕ}

/-!

### A.1. Basic equalities

We show some basic equalities for the Minkowski matrix.
In particular, we show it can be expressed as a block matrix.

-/

/-- The Minkowski matrix as a diagonal matrix. -/
lemma as_diagonal : @minkowskiMatrix d = diagonal (Sum.elim 1 (-1)) := by
  simp [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal]

/-- The Minkowski matrix as a block matrix. -/
lemma as_block : minkowskiMatrix =
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (-1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [as_diagonal, ← fromBlocks_diagonal, ← diagonal_one]

/-!

### A.2. Notation for the Minkowski matrix

We define the notation `η` for the Minkowski matrix, which can be used when the namespace
`minkowskiMatrix` is opened.

-/

/-- Notation for `minkowskiMatrix`. -/
scoped[minkowskiMatrix] notation "η" => minkowskiMatrix

/-!

### A.3. Components of the Minkowski matrix

We prove some simple properties related to the components of the Minkowski matrix.

-/

/-- The `time-time` component of the Minkowski matrix is `1`. -/
@[simp]
lemma inl_0_inl_0 : @minkowskiMatrix d (Sum.inl 0) (Sum.inl 0) = 1 := by
  rfl

/-- The space diagonal components of the Minkowski matrix are `-1`. -/
@[simp]
lemma inr_i_inr_i (i : Fin d) : @minkowskiMatrix d (Sum.inr i) (Sum.inr i) = -1 := by
  simp [as_diagonal]

/-- The off diagonal elements of the Minkowski matrix are zero. -/
@[simp]
lemma off_diag_zero {μ ν : Fin 1 ⊕ Fin d} (h : μ ≠ ν) : η μ ν = 0 := by
  aesop (add safe forward as_diagonal)

/-!

### A.4. Squaring the Minkowski matrix

we show that the Minkowski matrix is self-inverting, i.e. `η * η = 1`,
as well as other properties related to squaring the Minkowski matrix.

-/

/-- The Minkowski matrix is self-inverting. -/
@[simp]
lemma sq : @minkowskiMatrix d * minkowskiMatrix = 1 := by
  simp [as_block, fromBlocks_multiply]

/-- Multiplying any element on the diagonal of the Minkowski matrix by itself gives `1`. -/
@[simp]
lemma η_apply_mul_η_apply_diag (μ : Fin 1 ⊕ Fin d) : η μ μ * η μ μ = 1 := by
  aesop (add safe forward as_diagonal)

/-!

### A.5. Symmetry properties of the Minkowski matrix

The Minkowski matrix is symmetric, due to it being diagonal.

-/

/-- The Minkowski matrix is symmetric. -/
@[simp]
lemma eq_transpose : minkowskiMatrixᵀ = @minkowskiMatrix d := by
  simp [as_diagonal]

/-!

### A.6. Determinant of the Minkowski matrix

We show the determinant of the Minkowski matrix is equal to `(-1)^d` where
`d` is the number of spatial dimensions.

-/

/-!

### A.7. Injective properties of multiplying diagonal components

If `x` and `y` are reals then since `η μ μ` is non-zero for any `μ`, the equation
`η μ μ * x = η μ μ * y` implies `x = y`. We prove this as a lemma.
This is a useful part of the API but is not used often.

-/

/-!

### A.8. Action of the Minkowski matrix on vectors

We show properties of the action of the Minkowski matrix on vectors.

-/

/-!

## B. The Minkowski dual

Given a real matrix `Λ`, we define the dual of `Λ` with respect to the Minkowski metric
to be `η * Λᵀ * η`.

The ultimate idea is that for the Minkowski inner product
`⟪Λ x, y⟫ = ⟪x, dual Λ y⟫` for all vectors `x` and `y`.

An element `Λ` is in the Lorentz group if and only if `dual Λ = Λ⁻¹`. This will not be
shown in this module.

This notion of a dual is not quite a homomorphism because it reverses the order of multiplication.
-/

variable (Λ Λ' : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)

/-- The dual of a matrix with respect to the Minkowski metric.
  A suitable name for this construction is the Minkowski dual. -/
def dual : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := η * Λᵀ * η

/-!

### B.1. The dual on the identity

We show that the dual of the identity matrix is the identity matrix.

-/

/-- The Minkowski dual of the identity is the identity. -/
@[simp]
lemma dual_id : @dual d 1 = 1 := by
  simpa only [dual, transpose_one, mul_one] using minkowskiMatrix.sq

/-!

### B.2. The dual swaps multiplication

We show that the dual swaps multiplication, i.e. `dual (Λ * Λ') = dual Λ' * dual Λ`.

-/

/-- The Minkowski dual swaps multiplications (acts contravariantly). -/
@[simp]
lemma dual_mul : dual (Λ * Λ') = dual Λ' * dual Λ := by
  simp only [dual, transpose_mul, ← mul_assoc]
  noncomm_ring [minkowskiMatrix.sq]

/-!

### B.3. The dual is an involution

We show that the dual is an involution, i.e. `dual (dual Λ) = Λ`.
-/

/-- The Minkowski dual is involutive (i.e. `dual (dual Λ)) = Λ`). -/
@[simp]
lemma dual_dual : Function.Involutive (@dual d) := by
  intro Λ
  simp only [dual, transpose_mul, eq_transpose, transpose_transpose, ← mul_assoc]
  noncomm_ring [minkowskiMatrix.sq]

end minkowskiMatrix


