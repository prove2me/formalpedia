-- Prove2me | Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
-- name    : CVQKD_Fock_FiniteCoherent
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:17.629639+00:00
-- url     : https://prove2.me/theorems/4a5ac05d-234d-5886-83ef-425628a2f9ba
-- title:
--   CVQKD definitions for Fock / FiniteCoherent
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.FiniteCoherent` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `PhysicalModes`, `coherentSector`, `coherentSector_literal`, `coherentSector_mixed_gram`, `coherentSector_phase`, `coherentSector_polynomial_homogeneous`, `coherentSector_support_degree`, `coherentSector_vacuum`, `copyMatrix`, `copyMatrix_conjTranspose`, and 10 further auxiliary declarations (20 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.FiniteCoherent` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/FiniteCoherent.lean#L11-L115

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial

namespace CVQKD.Fock

abbrev PhysicalModes (n : ℕ) := (Fin n × Fin 2) ⊕ (Fin n × Fin 2)

/-- The same two-species coupling at each of the n physical sites. -/
def copyMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) A

@[simp] theorem copyMatrix_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    copyMatrix n (A * B) = copyMatrix n A * copyMatrix n B := by
  simpa only [copyMatrix, Matrix.kronecker, Matrix.one_mul] using
    Matrix.mul_kronecker_mul (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B

@[simp] theorem copyMatrix_one (n : ℕ) : copyMatrix n (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  Matrix.one_kronecker_one

@[simp] theorem copyMatrix_conjTranspose (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    copyMatrix n Aᴴ = (copyMatrix n A)ᴴ := by
  simp only [copyMatrix, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

@[simp] theorem copyMatrix_smul (n : ℕ) (a : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    copyMatrix n (a • A) = a • copyMatrix n A :=
  Matrix.kronecker_smul a _ _

@[simp] theorem copyMatrix_sub (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    copyMatrix n (A - B) = copyMatrix n A - copyMatrix n B := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp [copyMatrix, mul_sub]

@[simp] theorem trace_copyMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (copyMatrix n A) = (n : ℂ) * Matrix.trace A := by
  simp [copyMatrix, Matrix.trace_kronecker]

theorem matrixTwo_quadratic (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ^ 2 = Matrix.trace A • A - Matrix.det A • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  apply sub_eq_zero.mp
  convert h using 1
  abel

theorem copyMatrix_quadratic (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    copyMatrix n A ^ 2 = Matrix.trace A • copyMatrix n A -
      Matrix.det A • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
  rw [pow_two, ← copyMatrix_mul, ← pow_two, matrixTwo_quadratic,
    copyMatrix_sub, copyMatrix_smul, copyMatrix_smul, copyMatrix_one]

/-- The literal invariant pair polynomial; the variables are physical modes. -/
def pairPolynomial (n : ℕ) (i j : Fin 2) : MvPolynomial (PhysicalModes n) ℂ :=
  ∑ r : Fin n, X (Sum.inl (r, i)) * X (Sum.inr (r, j))

theorem coupling_copyMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coupling (copyMatrix n A) = ∑ i, ∑ j, A i j • pairPolynomial n i j := by
  simp [coupling, copyMatrix, pairPolynomial,
    Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.smul_sum,
    Finset.sum_add_distrib]

/-- Actual degree-k coherent vector, including its exponential factorial. -/
def coherentSector (n k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Space (PhysicalModes n) :=
  (k.factorial : ℂ)⁻¹ • polynomialVector (coupling (copyMatrix n A) ^ k)

theorem coherentSector_literal (n k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coherentSector n k A = (k.factorial : ℂ)⁻¹ •
      polynomialVector ((∑ i, ∑ j, A i j • pairPolynomial n i j) ^ k) := by
  rw [coherentSector, coupling_copyMatrix]

@[simp] theorem coherentSector_vacuum (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coherentSector n 0 A = occupationKet 0 := by
  simp [coherentSector]

theorem coherentSector_phase (n k : ℕ) (z : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coherentSector n k (z • A) = z ^ k • coherentSector n k A := by
  simp only [coherentSector, copyMatrix_smul, coupling_smul, smul_pow,
    map_smul, smul_smul]
  rw [mul_comm ((k.factorial : ℂ)⁻¹)]

theorem coupling_isHomogeneous {M : Type*} [Fintype M] [DecidableEq M]
    (A : Matrix M M ℂ) : (coupling A).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((MvPolynomial.isHomogeneous_X ℂ _).mul
    (MvPolynomial.isHomogeneous_X ℂ _)).C_mul _

theorem coherentSector_polynomial_homogeneous (n k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (coupling (copyMatrix n A) ^ k).IsHomogeneous (2 * k) :=
  (coupling_isHomogeneous _).pow k

theorem coherentSector_support_degree (n k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (d : Occupation (PhysicalModes n)) (hd : coherentSector n k A d ≠ 0) : d.degree = 2 * k := by
  have hcoeff : coeff d (coupling (copyMatrix n A) ^ k) ≠ 0 := by
    intro h
    apply hd
    simp [coherentSector, polynomialVector_apply, h]
  by_contra hdegree
  exact hcoeff ((coherentSector_polynomial_homogeneous n k A).coeff_eq_zero hdegree)

theorem coherentSector_mixed_gram (n k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    inner ℂ (coherentSector n k A) (coherentSector n k B) =
      inner ℂ (coherentSector n k 1) (coherentSector n k (Aᴴ * B)) := by
  simp only [coherentSector, copyMatrix_one, inner_smul_left, inner_smul_right]
  rw [coupling_pow_mixed_gram, ← copyMatrix_conjTranspose, ← copyMatrix_mul]

end CVQKD.Fock


