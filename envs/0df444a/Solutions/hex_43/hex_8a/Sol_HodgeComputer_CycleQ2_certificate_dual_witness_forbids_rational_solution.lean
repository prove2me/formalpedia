-- Prove2me | solution 1 for HodgeComputer.CycleQ2.certificate_dual_witness_forbids_rational_solution
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T05:36:40.789309+00:00
-- url     : https://prove2.me/submissions/5aa8fed0-7d6c-4e36-8f52-306a917291f5

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial

/-!
# The certificate criterion: a dual witness rules out a rational solution

The parent `HodgeComputer.CycleQ2.normalChart_character_zero_degree_three`
(https://prove2.me/theorems/127a2775-eb46-4bc2-ba17-a4373cc73077) is, for a fixed
denominator `S`, a *linear* problem in the numerators `(W, Q)`.  After clearing
denominators and reducing modulo `F^2` it becomes a rational linear system

    A_S u = b_S

with 2516 columns.  Every certificate record of this collection (the ten stratum
points of `..._all_but_one_impossible_complete`, the fourteen structured instances
of `..._structured_impossible`, and the partial closure
`..._monomials_are_legal_modulo_coprimality`) refutes the parent for a given
denominator by exhibiting, numerically, that `b_S` is not in the image of `A_S`.

This file isolates the *logical step* those certificates rely on, and proves it in
Lean over the rationals:

  **If a row vector `y` annihilates every column of `A` but not `b`, then the system
  `A u = b` has no rational solution.**

Equivalently (the second lemma): if the system *is* consistent over the rationals,
then no such separating `y` can exist.  This is the rational-side inference that
turns a finite-field certificate into a refutation over the rationals.

What is **not** claimed here: the modular step itself.  That `rank_{F_p}[A|b] >
rank_{F_p} A` implies `rank_Q[A|b] > rank_Q A` needs the integral structure of `A`
and `b` and a comparison of ranks over `Z/p` and over the rationals; that comparison
is the numerical content of the certificate records and is not formalised here.
-/

/-- A separating dual witness rules out a rational solution of the reduced system. -/
theorem solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (y : m → ℚ)
    (hann : Matrix.vecMul y A = 0)
    (hb : dotProduct y b ≠ 0) :
    ¬ ∃ u : n → ℚ, Matrix.mulVec A u = b := by
  rintro ⟨u, hu⟩
  have h1 : dotProduct y (Matrix.mulVec A u) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    rw [hann]
    simp [dotProduct]
  have h2 : dotProduct y (Matrix.mulVec A u) = dotProduct y b := by
    rw [hu]
  rw [h2] at h1
  exact hb h1

/-- Consequence: if the system is consistent over the rationals, no dual witness can
separate the right-hand side from the image of the matrix. -/
theorem certificate_dual_witness_absent_when_consistent {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) (y : m → ℚ)
    (hu : ∃ u : n → ℚ, Matrix.mulVec A u = b)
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
