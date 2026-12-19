-- Prove2me | Definitions.hex_97.hex_14.Def_CVQKD_Fock_Laplacian
-- name    : CVQKD_Fock_Laplacian
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:37.066169+00:00
-- url     : https://prove2.me/theorems/971436f7-e3e7-51a2-890c-653dfe5c8917
-- title:
--   CVQKD definitions for Fock / Laplacian
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Laplacian` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coupling_gradient_square`, `coupling_one_adjoint_right`, `coupling_sub`, `pairLaplacian_coupling_pow`, `pairLaplacian_coupling_pow_quadratic`, `pairLaplacian_one_pow`, `pderiv_pair_pow` (7 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Laplacian` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Laplacian.lean#L9-L88

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
open scoped ComplexConjugate BigOperators
open MvPolynomial Matrix
namespace CVQKD.Fock
variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The finite contraction of first derivatives is the matrix square coupling. -/
theorem coupling_gradient_square (A : Matrix M M ℂ) :
    (∑ i : M, pderiv (Sum.inl i) (coupling A) * pderiv (Sum.inr i) (coupling A)) =
      coupling (A * A) := by
  simp_rw [coupling_pderiv_left, coupling_pderiv_right]
  simp only [coupling, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  congr 1 <;> ring

omit [Fintype M] [DecidableEq M] in
 theorem pderiv_pair_pow (p : MvPolynomial (M ⊕ M) ℂ) (i : M) (k : ℕ) :
    pderiv (Sum.inr i) (pderiv (Sum.inl i) (p ^ (k + 2))) =
      (((k : ℂ) + 2) * (k + 1)) •
        (p ^ k * (pderiv (Sum.inl i) p * pderiv (Sum.inr i) p)) +
      ((k : ℂ) + 2) • (p ^ (k + 1) * pderiv (Sum.inr i) (pderiv (Sum.inl i) p)) := by
  simp only [pderiv_pow, pderiv_mul, Derivation.map_natCast,
    zero_mul, zero_add, smul_eq_C_mul, map_mul, map_add, map_natCast, map_ofNat, map_one]
  push_cast
  ring

/-- The second derivative calculation is on the actual finite coupling polynomial. -/
theorem pairLaplacian_coupling_pow (A : Matrix M M ℂ) (k : ℕ) :
    pairLaplacian (coupling A ^ (k + 2)) =
      (((k : ℂ) + 2) * (k + 1)) • (coupling A ^ k * coupling (A * A)) +
      (((k : ℂ) + 2) * Matrix.trace A) • (coupling A ^ (k + 1)) := by
  rw [pairLaplacian_apply]
  simp_rw [pderiv_pair_pow]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, coupling_gradient_square,
    ← pairLaplacian_apply, pairLaplacian_coupling]
  congr 1
  simp only [smul_eq_C_mul, map_mul]
  ring

theorem pairLaplacian_one_pow (k : ℕ) :
    pairLaplacian (coupling (1 : Matrix M M ℂ) ^ (k + 1)) =
      (((k : ℂ) + 1) * (Fintype.card M + k)) •
        coupling (1 : Matrix M M ℂ) ^ k := by
  cases k with
  | zero =>
    rw [Nat.zero_add, pow_one, pairLaplacian_coupling, Matrix.trace_one, pow_zero]
    simp [smul_eq_C_mul]
  | succ k =>
    rw [show k + 1 + 1 = k + 2 by omega, pairLaplacian_coupling_pow]
    simp only [one_mul, Matrix.trace_one, smul_eq_C_mul, map_mul, map_add,
      map_natCast, map_ofNat, map_one]
    push_cast
    rw [← pow_succ]
    ring

theorem coupling_one_adjoint_right (p q : MvPolynomial (M ⊕ M) ℂ) :
    inner ℂ (polynomialVector p) (polynomialVector (coupling (1 : Matrix M M ℂ) * q)) =
      inner ℂ (polynomialVector (pairLaplacian p)) (polynomialVector q) := by
  simpa only [inner_conj_symm] using congrArg conj (coupling_one_adjoint q p)

omit [DecidableEq M] in
theorem coupling_sub (A B : Matrix M M ℂ) : coupling (A - B) = coupling A - coupling B := by
  simp [coupling, sub_smul, Finset.sum_sub_distrib]

theorem pairLaplacian_coupling_pow_quadratic (n k : ℕ) (A : Matrix M M ℂ)
    (T D : ℂ) (htrace : Matrix.trace A = n * T)
    (hquad : A * A = T • A - D • 1) :
    pairLaplacian (coupling A ^ (k + 2)) =
      (((k : ℂ) + 2) * (n + k + 1) * T) • coupling A ^ (k + 1) -
      (((k : ℂ) + 2) * (k + 1) * D) •
        (coupling (1 : Matrix M M ℂ) * coupling A ^ k) := by
  rw [pairLaplacian_coupling_pow, hquad, coupling_sub, coupling_smul, coupling_smul, htrace]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, map_natCast, map_ofNat]
  ring

end CVQKD.Fock


