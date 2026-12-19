-- Prove2me | Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
-- name    : CVQKD_Fock_Gram
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:40.417236+00:00
-- url     : https://prove2.me/theorems/76de8d27-ce43-5d30-8979-bccc81a85bd9
-- title:
--   CVQKD definitions for Fock / Gram
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Gram` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coeff_zero_linearSubstitution`, `coupling_pow_mixed_gram`, `leftSubstitution`, `leftSubstitution_X_inl`, `leftSubstitution_X_inr`, `leftSubstitution_coupling`, `linearSubstitution`, `linearSubstitution_C`, `linearSubstitution_X`, `pderiv_linearSubstitution`, and 2 further auxiliary declarations (12 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Gram` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Gram.lean#L15-L146

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
open MvPolynomial

namespace CVQKD.Fock

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Finite polynomial substitution induced by the one-particle matrix. -/
def linearSubstitution (A : Matrix M M ℂ) :
    MvPolynomial M ℂ →ₐ[ℂ] MvPolynomial M ℂ :=
  aeval (fun i => ∑ j, A j i • X j)

omit [DecidableEq M] in
@[simp] theorem linearSubstitution_X (A : Matrix M M ℂ) (i : M) :
    linearSubstitution A (X i) = ∑ j, A j i • X j := by
  simp [linearSubstitution]

omit [DecidableEq M] in
@[simp] theorem linearSubstitution_C (A : Matrix M M ℂ) (a : ℂ) :
    linearSubstitution A (C a) = C a := by
  simp [linearSubstitution]

omit [DecidableEq M] in
@[simp] theorem coeff_zero_linearSubstitution (A : Matrix M M ℂ)
    (p : MvPolynomial M ℂ) : coeff 0 (linearSubstitution A p) = coeff 0 p := by
  change constantCoeff (linearSubstitution A p) = constantCoeff p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp [smul_eq_C_mul]

theorem pderiv_linearSubstitution (A : Matrix M M ℂ)
    (p : MvPolynomial M ℂ) (i : M) :
    pderiv i (linearSubstitution A p) =
      ∑ j, A i j • linearSubstitution A (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp [pderiv_X, Pi.single_apply, hp, smul_eq_C_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_assoc, apply_ite]
    apply congrArg₂ (· + ·)
    · ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- The adjoint relation for finite occupation-polynomial vectors. This does
not assert boundedness of second quantisation on the full infinite Fock space. -/
theorem polynomialVector_linearSubstitution_adjoint (A : Matrix M M ℂ)
    (p q : MvPolynomial M ℂ) :
    inner ℂ (polynomialVector (linearSubstitution A p)) (polynomialVector q) =
      inner ℂ (polynomialVector p) (polynomialVector (linearSubstitution Aᴴ q)) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    rw [linearSubstitution_C]
    change inner ℂ (polynomialVector (monomial 0 a)) (polynomialVector q) =
      inner ℂ (polynomialVector (monomial 0 a))
        (polynomialVector (linearSubstitution Aᴴ q))
    rw [polynomialVector_monomial_inner,
      polynomialVector_monomial_inner, coeff_zero_linearSubstitution]
  | add p r hp hr => simp only [map_add, inner_add_left, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, linearSubstitution_X, Finset.mul_sum]
    calc
      _ = ∑ j, conj (A j i) *
          inner ℂ (polynomialVector (linearSubstitution A p))
            (polynomialVector (pderiv j q)) := by
        simp only [mul_smul_comm, map_sum, map_smul, sum_inner, inner_smul_left]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm _ (X j), polynomialVector_X_adjoint]
      _ = ∑ j, conj (A j i) * inner ℂ (polynomialVector p)
          (polynomialVector (linearSubstitution Aᴴ (pderiv j q))) := by
        simp only [hp]
      _ = inner ℂ (polynomialVector p)
          (polynomialVector (pderiv i (linearSubstitution Aᴴ q))) := by
        rw [pderiv_linearSubstitution]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right,
          Matrix.conjTranspose_apply]
        rfl
      _ = _ := by rw [mul_comm p, polynomialVector_X_adjoint]

/-- Substitute the left bank of a bipartite polynomial and fix the right bank. -/
def leftSubstitution (A : Matrix M M ℂ) :
    MvPolynomial (M ⊕ M) ℂ →ₐ[ℂ] MvPolynomial (M ⊕ M) ℂ :=
  linearSubstitution (Matrix.fromBlocks A 0 0 1)

@[simp] theorem leftSubstitution_X_inl (A : Matrix M M ℂ) (i : M) :
    leftSubstitution A (X (Sum.inl i)) = ∑ j, A j i • X (Sum.inl j) := by
  simp [leftSubstitution, linearSubstitution_X, Fintype.sum_sum_type]

@[simp] theorem leftSubstitution_X_inr (A : Matrix M M ℂ) (i : M) :
    leftSubstitution A (X (Sum.inr i)) = X (Sum.inr i) := by
  simp [leftSubstitution, linearSubstitution_X, Fintype.sum_sum_type,
    Matrix.one_apply, ite_smul]

theorem polynomialVector_leftSubstitution_adjoint (A : Matrix M M ℂ)
    (p q : MvPolynomial (M ⊕ M) ℂ) :
    inner ℂ (polynomialVector (leftSubstitution A p)) (polynomialVector q) =
      inner ℂ (polynomialVector p) (polynomialVector (leftSubstitution Aᴴ q)) := by
  simpa only [leftSubstitution, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one] using
    polynomialVector_linearSubstitution_adjoint (Matrix.fromBlocks A 0 0 1) p q

theorem leftSubstitution_coupling (A B : Matrix M M ℂ) :
    leftSubstitution A (coupling B) = coupling (A * B) := by
  simp only [coupling, map_sum, map_smul, map_mul, leftSubstitution_X_inl,
    leftSubstitution_X_inr, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
    smul_smul, Matrix.mul_apply, Finset.sum_smul]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (B l j) (A i l)]

/-- Exact mixed Gram reduction for the actual physical occupation inner
product. No invertibility, normalisation or commutativity hypothesis. -/
theorem coupling_pow_mixed_gram (A B : Matrix M M ℂ) (k : ℕ) :
    inner ℂ (polynomialVector (coupling A ^ k)) (polynomialVector (coupling B ^ k)) =
      inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) ^ k))
        (polynomialVector (coupling (Aᴴ * B) ^ k)) := by
  have hA : coupling A ^ k = leftSubstitution A (coupling (1 : Matrix M M ℂ) ^ k) := by
    rw [map_pow, leftSubstitution_coupling, Matrix.mul_one]
  rw [hA, polynomialVector_leftSubstitution_adjoint,
    map_pow (leftSubstitution Aᴴ), leftSubstitution_coupling]

end CVQKD.Fock


