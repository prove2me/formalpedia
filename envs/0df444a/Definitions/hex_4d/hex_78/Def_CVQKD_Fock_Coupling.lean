-- Prove2me | Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
-- name    : CVQKD_Fock_Coupling
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:35.628202+00:00
-- url     : https://prove2.me/theorems/4d787fa2-dc6d-56f4-a753-e3a3bb580edc
-- title:
--   CVQKD definitions for Fock / Coupling
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Coupling` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coupling`, `coupling_add`, `coupling_one`, `coupling_one_adjoint`, `coupling_pderiv_left`, `coupling_pderiv_right`, `coupling_smul`, `coupling_zero`, `pairLaplacian`, `pairLaplacian_apply`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Coupling` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coupling.lean#L13-L67

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open scoped ComplexConjugate BigOperators
open MvPolynomial Matrix
namespace CVQKD.Fock

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The finite pair-creation polynomial on two disjoint banks of physical modes. -/
def coupling (A : Matrix M M ℂ) : MvPolynomial (M ⊕ M) ℂ :=
  ∑ i, ∑ j, A i j • (X (Sum.inl i) * X (Sum.inr j))

omit [DecidableEq M] in
@[simp] theorem coupling_add (A B : Matrix M M ℂ) :
    coupling (A + B) = coupling A + coupling B := by
  simp [coupling, add_smul, Finset.sum_add_distrib]

omit [DecidableEq M] in
@[simp] theorem coupling_smul (a : ℂ) (A : Matrix M M ℂ) :
    coupling (a • A) = a • coupling A := by
  simp [coupling, mul_smul, Finset.smul_sum]

omit [DecidableEq M] in
@[simp] theorem coupling_zero : coupling (0 : Matrix M M ℂ) = 0 := by
  simp [coupling]

@[simp] theorem coupling_one : coupling (1 : Matrix M M ℂ) =
    ∑ i, X (Sum.inl i) * X (Sum.inr i) := by
  simp [coupling, Matrix.one_apply, ite_smul]

/-- A finite differential expression, evaluated only on polynomials. -/
def pairLaplacian : MvPolynomial (M ⊕ M) ℂ →ₗ[ℂ] MvPolynomial (M ⊕ M) ℂ :=
  ∑ i : M, (pderiv (Sum.inr i)).toLinearMap.comp (pderiv (Sum.inl i)).toLinearMap

omit [DecidableEq M] in
@[simp] theorem pairLaplacian_apply (p : MvPolynomial (M ⊕ M) ℂ) :
    pairLaplacian p = ∑ i : M, pderiv (Sum.inr i) (pderiv (Sum.inl i) p) := by
  simp [pairLaplacian]

theorem coupling_pderiv_left (A : Matrix M M ℂ) (i : M) :
    pderiv (Sum.inl i) (coupling A) = ∑ j, A i j • X (Sum.inr j) := by
  simp [coupling, map_sum, pderiv_X, Pi.single_apply, mul_ite,
    Finset.sum_ite_irrel]

theorem coupling_pderiv_right (A : Matrix M M ℂ) (j : M) :
    pderiv (Sum.inr j) (coupling A) = ∑ i, A i j • X (Sum.inl i) := by
  simp [coupling, map_sum, pderiv_X, Pi.single_apply, mul_ite,
    ]

theorem coupling_one_adjoint (p q : MvPolynomial (M ⊕ M) ℂ) :
    inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) * p)) (polynomialVector q) =
      inner ℂ (polynomialVector p) (polynomialVector (pairLaplacian q)) := by
  rw [coupling_one, Finset.sum_mul, map_sum, sum_inner, pairLaplacian_apply,
    map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, polynomialVector_X_adjoint, polynomialVector_X_adjoint]

theorem pairLaplacian_coupling (A : Matrix M M ℂ) :
    pairLaplacian (coupling A) = C (Matrix.trace A) := by
  rw [pairLaplacian_apply]
  simp_rw [coupling_pderiv_left]
  simp [map_sum, pderiv_X, Pi.single_apply, Matrix.trace, Algebra.smul_def]

end CVQKD.Fock


