-- Prove2me | Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
-- name    : CVQKD_Fock_FiniteKernel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:41.80695+00:00
-- url     : https://prove2.me/theorems/ced68cf4-f33a-53f4-8def-989c7c529626
-- title:
--   CVQKD definitions for Fock / FiniteKernel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.FiniteKernel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coherentSector_inner_kernelCoeff`, `identityOverlap`, `identityOverlap_one`, `identityOverlap_recurrence`, `identityOverlap_zero`, `normalized_identityOverlap_kernelCoeff` (6 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.FiniteKernel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/FiniteKernel.lean#L12-L87

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_97.hex_14.Def_CVQKD_Fock_Laplacian
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
open scoped ComplexConjugate BigOperators
open MvPolynomial Matrix
namespace CVQKD.Fock
variable {M : Type*} [Fintype M] [DecidableEq M]

 def identityOverlap (A : Matrix M M ℂ) (k : ℕ) : ℂ :=
  inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) ^ k))
    (polynomialVector (coupling A ^ k))

 theorem identityOverlap_zero (A : Matrix M M ℂ) : identityOverlap A 0 = 1 := by
  simp only [identityOverlap, pow_zero, polynomialVector_one, occupationKet_inner, ite_true]

 theorem identityOverlap_one (A : Matrix M M ℂ) :
    identityOverlap A 1 = Matrix.trace A := by
  unfold identityOverlap
  rw [pow_one, pow_one]
  calc
    _ = inner ℂ (polynomialVector (coupling (1 : Matrix M M ℂ) * 1))
        (polynomialVector (coupling A)) := by rw [mul_one]
    _ = _ := by
      rw [coupling_one_adjoint, pairLaplacian_coupling, polynomialVector_one,
        occupationKet_inner_vector, polynomialVector_apply]
      simp

 theorem identityOverlap_recurrence (n k : ℕ) (A : Matrix M M ℂ)
    (T D : ℂ) (htrace : Matrix.trace A = n * T)
    (hquad : A * A = T • A - D • 1) (hcard : Fintype.card M = 2 * n) :
    identityOverlap A (k + 2) =
      (((k : ℂ) + 2) * (n + k + 1) * T) * identityOverlap A (k + 1) -
      (((k : ℂ) + 2) * (k + 1)^2 * (2*n + k) * D) * identityOverlap A k := by
  unfold identityOverlap
  rw [show coupling (1 : Matrix M M ℂ) ^ (k + 2) =
    coupling 1 * coupling 1 ^ (k + 1) by rw [← pow_succ']]
  rw [coupling_one_adjoint,
    pairLaplacian_coupling_pow_quadratic n k A T D htrace hquad,
    map_sub, map_smul, map_smul, inner_sub_right, inner_smul_right, inner_smul_right,
    coupling_one_adjoint_right, pairLaplacian_one_pow,
    map_smul, inner_smul_left, hcard]
  simp only [map_mul, map_add, map_one, map_natCast]
  push_cast
  ring

 theorem normalized_identityOverlap_kernelCoeff (n : ℕ) (A : Matrix M M ℂ)
    (T D : ℂ) (htrace : Matrix.trace A = n * T)
    (hquad : A * A = T • A - D • 1) (hcard : Fintype.card M = 2*n) (k : ℕ) :
    identityOverlap A k / (k.factorial : ℂ)^2 =
      FockKernelSeries.kernelCoeff n T D k := by
  apply FockKernelSeries.eq_kernelCoeff_of_recurrence n T D
    (fun l => identityOverlap A l / (l.factorial : ℂ)^2) ?_ ?_ ?_ k
  · simp [identityOverlap_zero]
  · simpa [identityOverlap_one] using htrace
  · intro l
    rw [identityOverlap_recurrence n l A T D htrace hquad hcard]
    have hf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1 : (l : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
    have hl2 : (l : ℂ)+2 ≠ 0 := by exact_mod_cast (show l+2≠0 by omega)
    have hf1 : ((l+1).factorial : ℂ) = ((l:ℂ)+1) * (l.factorial:ℂ) := by
      simp [Nat.factorial_succ]
    have hf2 : ((l+2).factorial : ℂ) = ((l:ℂ)+2) * ((l:ℂ)+1) * (l.factorial:ℂ) := by
      rw [show l+2=(l+1)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [hf1]
      ring
    rw [hf1, hf2]
    field_simp [hf, hl1, hl2]

/-- Exact finite-sector overlap in the physical occupation-number Hilbert space.
There is no matrix-ball, spectral-choice, or kernel assumption in this identity. -/
theorem coherentSector_inner_kernelCoeff (n k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    inner ℂ (coherentSector n k A) (coherentSector n k B) =
      FockKernelSeries.kernelCoeff n (Matrix.trace (Aᴴ * B)) (Matrix.det (Aᴴ * B)) k := by
  rw [coherentSector_mixed_gram]
  calc
    _ = identityOverlap (copyMatrix n (Aᴴ * B)) k / (k.factorial : ℂ)^2 := by
      simp only [coherentSector, copyMatrix_one, inner_smul_left, inner_smul_right,
        map_inv₀, map_natCast, identityOverlap, div_eq_mul_inv]
      ring
    _ = _ := normalized_identityOverlap_kernelCoeff n (copyMatrix n (Aᴴ * B))
      (Matrix.trace (Aᴴ * B)) (Matrix.det (Aᴴ * B)) (trace_copyMatrix n _)
      (by simpa only [pow_two] using copyMatrix_quadratic n (Aᴴ * B))
      (by simp [Fintype.card_prod, Nat.mul_comm]) k

end CVQKD.Fock


