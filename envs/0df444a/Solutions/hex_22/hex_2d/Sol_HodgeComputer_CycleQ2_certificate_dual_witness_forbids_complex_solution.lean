-- Prove2me | solution 1 for HodgeComputer.CycleQ2.certificate_dual_witness_forbids_complex_solution
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-15T20:21:30.936449+00:00
-- url     : https://prove2.me/submissions/24329bac-a4e2-450b-8871-9b92e8b19014

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

/-!
# The certificate criterion, proved over the complex numbers

The record `HodgeComputer.CycleQ2.certificate_dual_witness_forbids_rational_solution`
(`438a02b5`, Proved) states the criterion over the rationals: if a row vector `y`
annihilates every column of a rational matrix `A` but not the right-hand side `b`,
then `A u = b` has no rational solution.

Every candidate instance in this cluster, however, is stated over the complex numbers:
the ambient ring of the parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three`
is `ℂ[X_0,…,X_5]`, and the witnesses `(W, Q)` are complex polynomials.  A rational
certificate therefore has to be shown to rule out *complex* solutions before it can be
applied to any of them.

This file supplies exactly that step, and nothing more.

**What is proved.**  For a matrix `A` over `ℂ`, a vector `b` and a vector `y`, if
`y` annihilates every column of `A` and does not annihilate `b`, then `A u = b` has no
complex solution.

**What is deliberately not claimed.**  This record does not produce the separating witness
`y` for any instance, does not compare ranks over `ℤ/p` with ranks over `ℚ`, and does
not refute the parent on its own.  It makes the one inference that the numerical
certificates need explicit and machine-checked: the separating witness that the
certificate records exhibit over `ℚ` separates `b` from the image of `A` over `ℂ`
as well.
-/

/-- A separating dual witness rules out a complex solution of the reduced system. -/
theorem solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : m → ℂ) (y : m → ℂ)
    (hann : Matrix.vecMul y A = 0)
    (hb : dotProduct y b ≠ 0) :
    ¬ ∃ u : n → ℂ, Matrix.mulVec A u = b := by
  rintro ⟨u, hu⟩
  have h1 : dotProduct y (Matrix.mulVec A u) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    rw [hann]
    simp [dotProduct]
  have h2 : dotProduct y (Matrix.mulVec A u) = dotProduct y b := by
    rw [hu]
  rw [h2] at h1
  exact hb h1

/-- Consequence: if the system is consistent over `ℂ`, no dual witness can
separate the right-hand side from the image of the matrix. -/
theorem certificate_dual_witness_absent_when_consistent {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (b : m → ℂ) (y : m → ℂ)
    (hu : ∃ u : n → ℂ, Matrix.mulVec A u = b)
    (hann : Matrix.vecMul y A = 0) :
    dotProduct y b = 0 := by
  obtain ⟨u, hu⟩ := hu
  have h1 : dotProduct y (Matrix.mulVec A u) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    rw [hann]
    simp [dotProduct]
  rw [hu] at h1
  exact h1

#print axioms solution
