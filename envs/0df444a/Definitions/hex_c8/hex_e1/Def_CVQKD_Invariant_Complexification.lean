-- Prove2me | Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
-- name    : CVQKD_Invariant_Complexification
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:07.425494+00:00
-- url     : https://prove2.me/theorems/c8e140f5-50df-54f9-a8e6-43ed5d1749de
-- title:
--   CVQKD definitions for Invariant / Complexification
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.Complexification` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `GeneralLinearModes`, `bankMatrix`, `bankMatrix_mul`, `diagonalUnit`, `glSubstitution`, `glSubstitution_diagonal`, `glSubstitution_mul`, `glSubstitution_unitary` (8 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.Complexification` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Complexification.lean#L11-L50

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

/-- Separate ket matrices for the two physical banks. -/
def bankMatrix (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (PhysicalModes n) (PhysicalModes n) ℂ :=
  Matrix.fromBlocks (Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (Matrix.kronecker B (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem bankMatrix_mul (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    bankMatrix n (A * C) (B * D) = bankMatrix n A B * bankMatrix n C D := by
  simp only [bankMatrix, Matrix.kronecker, Matrix.fromBlocks_multiply, zero_mul,
    mul_zero, zero_add, add_zero, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

abbrev GeneralLinearModes (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

/-- The complexified ket action: g on c and inverse transpose on d. -/
def glSubstitution (n : ℕ) (g : GeneralLinearModes n) :
    MvPolynomial (PhysicalModes n) ℂ →ₐ[ℂ] MvPolynomial (PhysicalModes n) ℂ :=
  linearSubstitution (bankMatrix n g (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ).transpose)

theorem glSubstitution_mul (n : ℕ) (g h : GeneralLinearModes n) :
    glSubstitution n (g * h) = (glSubstitution n g).comp (glSubstitution n h) := by
  simp only [glSubstitution, _root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
    bankMatrix_mul, linearSubstitution_mul]

theorem glSubstitution_unitary (n : ℕ) (U : ModeUnitary n) :
    glSubstitution n (Unitary.toUnits U) = linearSubstitution (passiveMatrix n U) := rfl

def diagonalUnit (n : ℕ) (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) : GeneralLinearModes n where
  val := Matrix.diagonal z
  inv := Matrix.diagonal (fun r => (z r)⁻¹)
  val_inv := by simp [Matrix.diagonal_mul_diagonal, hz]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, hz]

theorem glSubstitution_diagonal (n : ℕ) (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) :
    glSubstitution n (diagonalUnit n z hz) =
      variableScaling (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹)) := by
  ext m : 1
  rcases m with ⟨r,i⟩ | ⟨r,i⟩ <;>
    simp [glSubstitution, diagonalUnit, bankMatrix, linearSubstitution_X,
      variableScaling, Matrix.kronecker, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.one_apply, Matrix.diagonal_apply, ite_smul]

end CVQKD.Invariant


