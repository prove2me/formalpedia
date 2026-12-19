-- Prove2me | Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
-- name    : CVQKD_Invariant_PassiveAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:24.307465+00:00
-- url     : https://prove2.me/theorems/1bee1231-0c29-5358-ab28-bfeaf77fbf68
-- title:
--   CVQKD definitions for Invariant / PassiveAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.PassiveAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `mem_fixedSpace`, `passiveAction_eq_secondQuantization`, `passiveAction_one`, `passiveAction_polynomial`, `passiveAction_vacuum`, `passiveMatrix_mul`, `passiveMatrix_one`, `passiveMatrix_star`, `passiveSubstitution_c`, `passiveSubstitution_d`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.PassiveAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PassiveAction.lean#L9-L102

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution Matrix MvPolynomial

@[simp] theorem passiveMatrix_one (n : ℕ) : passiveMatrix n 1 = 1 := by
  simp [passiveMatrix, Matrix.fromBlocks_one]

theorem passiveMatrix_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    passiveMatrix n (A * B) = passiveMatrix n A * passiveMatrix n B := by
  simp only [passiveMatrix, Matrix.kronecker, Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add,
    add_zero, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  rw [← RingHom.mapMatrix_apply, map_mul]
  rfl

theorem passiveMatrix_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    passiveMatrix n Aᴴ = (passiveMatrix n A)ᴴ := by
  simp only [passiveMatrix, Matrix.kronecker, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

def passiveUnitary (n : ℕ) (U : ModeUnitary n) : Matrix.unitaryGroup (PhysicalModes n) ℂ :=
  ⟨passiveMatrix n U, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (passiveMatrix n U)ᴴ * passiveMatrix n U = 1
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := U.property.1
    rw [← passiveMatrix_star, ← passiveMatrix_mul, hU, passiveMatrix_one]⟩

theorem passiveAction_eq_secondQuantization (n : ℕ) (U : ModeUnitary n) :
    passiveAction n U = secondQuantization (passiveUnitary n U) := rfl

@[simp] theorem passiveAction_polynomial (n : ℕ) (U : ModeUnitary n)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    passiveAction n U (polynomialVector p) =
      polynomialVector (linearSubstitution (passiveMatrix n U) p) :=
  secondQuantization_polynomial (passiveUnitary n U) p

@[simp] theorem passiveAction_one (n : ℕ) :
    passiveAction n 1 = ContinuousLinearMap.id ℂ (PhysicalSpace n) := by
  rw [passiveAction_eq_secondQuantization]
  have h : passiveUnitary n 1 = 1 := Subtype.ext (passiveMatrix_one n)
  rw [h, secondQuantization_one]

@[simp] theorem passiveAction_vacuum (n : ℕ) (U : ModeUnitary n) :
    passiveAction n U (occupationKet 0) = occupationKet 0 := by
  rw [← polynomialVector_one, passiveAction_polynomial, map_one]

@[simp] theorem passiveSubstitution_c (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n) (i : Fin 2) :
    linearSubstitution (passiveMatrix n U) (X (Sum.inl (r,i))) =
      ∑ s, U s r • X (Sum.inl (s,i)) := by
  simp [linearSubstitution_X, passiveMatrix, Matrix.kronecker,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul]

@[simp] theorem passiveSubstitution_d (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n) (j : Fin 2) :
    linearSubstitution (passiveMatrix n U) (X (Sum.inr (r,j))) =
      ∑ s, conj (U s r) • X (Sum.inr (s,j)) := by
  simp [linearSubstitution_X, passiveMatrix, Matrix.kronecker,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.one_apply, ite_smul]

@[simp] theorem mem_fixedSpace (n : ℕ) (x : PhysicalSpace n) :
    x ∈ fixedSpace n ↔ ∀ U : ModeUnitary n, passiveAction n U x = x := by
  simp [fixedSpace, sub_eq_zero]

end CVQKD.Invariant


