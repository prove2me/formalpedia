-- Prove2me | Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
-- name    : CVQKD_Fock_Spectrum
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:06.319345+00:00
-- url     : https://prove2.me/theorems/7e815cc3-2acb-5c8b-9de4-1ed9c2d982b0
-- title:
--   CVQKD definitions for Fock / Spectrum
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Spectrum` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual squared singular values of a two-by-two coherent parameter matrix. The open matrix-ball hypothesis is exactly `PosDef (1 - A * Aᴴ)`. No invertibility of A, nonzero singular values, or scalar norm identity is assumed. Specifically, it provides `ParameterMatrix`, `det_conjTranspose_mul_self_singularSquares`, `det_one_sub_self_mul_conjTranspose`, `det_self_mul_conjTranspose_singularSquares`, `normalizingDeterminant`, `normalizingDeterminant_pos`, `singularSquareX`, `singularSquareY`, `singularSquares_mem_Ico`, `squaredSingularValue`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Spectrum` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Spectrum.lean#L14-L109

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Actual squared singular values of a two-by-two coherent parameter matrix.
The open matrix-ball hypothesis is exactly `PosDef (1 - A * Aᴴ)`.
No invertibility of A, nonzero singular values, or scalar norm identity is assumed. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace CVQKD.Fock

abbrev ParameterMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Actual Hermitian eigenvalues of `A A†`; these are squared singular values. -/
def squaredSingularValue (A : ParameterMatrix) (i : Fin 2) : ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i

def singularSquareX (A : ParameterMatrix) : ℝ := squaredSingularValue A 0
def singularSquareY (A : ParameterMatrix) : ℝ := squaredSingularValue A 1

theorem squaredSingularValue_nonneg (A : ParameterMatrix) (i : Fin 2) :
    0 ≤ squaredSingularValue A i :=
  Matrix.eigenvalues_self_mul_conjTranspose_nonneg A i

/-- Strict matrix-ball membership bounds every actual squared singular value by one. -/
theorem squaredSingularValue_lt_one (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (i : Fin 2) :
    squaredSingularValue A i < 1 := by
  let hB := Matrix.isHermitian_mul_conjTranspose_self A
  let v := hB.eigenvectorBasis i
  have hv : (v : Fin 2 → ℂ) ≠ 0 := by
    intro hz
    have hnorm := hB.eigenvectorBasis.orthonormal.1 i
    have hv0 : v = 0 := by exact PiLp.ext (fun j => congrFun hz j)
    simp only [show hB.eigenvectorBasis i = v from rfl, hv0, norm_zero] at hnorm
    norm_num at hnorm
  have hp := hA.re_dotProduct_pos hv
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub] at hp
  have hone : (star (v : Fin 2 → ℂ) ⬝ᵥ (v : Fin 2 → ℂ)).re = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have hvnorm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
    rw [inner_self_eq_norm_sq_to_K, hvnorm]
    norm_num
  change 0 < (star (v : Fin 2 → ℂ) ⬝ᵥ (v : Fin 2 → ℂ)).re -
    (star (v : Fin 2 → ℂ) ⬝ᵥ ((A * A.conjTranspose) *ᵥ (v : Fin 2 → ℂ))).re at hp
  rw [hone] at hp
  change 0 < 1 - RCLike.re (star (hB.eigenvectorBasis i : Fin 2 → ℂ) ⬝ᵥ
    ((A * A.conjTranspose) *ᵥ (hB.eigenvectorBasis i : Fin 2 → ℂ))) at hp
  rw [← hB.eigenvalues_eq i] at hp
  exact sub_pos.mp hp

theorem singularSquares_mem_Ico (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    singularSquareX A ∈ Set.Ico 0 1 ∧ singularSquareY A ∈ Set.Ico 0 1 :=
  ⟨⟨squaredSingularValue_nonneg A 0, squaredSingularValue_lt_one A hA 0⟩,
    ⟨squaredSingularValue_nonneg A 1, squaredSingularValue_lt_one A hA 1⟩⟩

/-- Spectral trace formula with the actual matrix eigenvalues. -/
theorem trace_self_mul_conjTranspose_singularSquares (A : ParameterMatrix) :
    (A * A.conjTranspose).trace = ((singularSquareX A + singularSquareY A : ℝ) : ℂ) := by
  rw [(Matrix.isHermitian_mul_conjTranspose_self A).trace_eq_sum_eigenvalues]
  simp only [Fin.sum_univ_two, singularSquareX, singularSquareY, squaredSingularValue,
    Complex.ofReal_add]
  rfl

/-- Cyclicity supplies the exact trace invariant used in the kernel coefficient series. -/
theorem trace_conjTranspose_mul_self_singularSquares (A : ParameterMatrix) :
    (A.conjTranspose * A).trace = ((singularSquareX A + singularSquareY A : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  exact trace_self_mul_conjTranspose_singularSquares A

/-- Spectral determinant formula, including zero eigenvalues. -/
theorem det_self_mul_conjTranspose_singularSquares (A : ParameterMatrix) :
    (A * A.conjTranspose).det = ((singularSquareX A * singularSquareY A : ℝ) : ℂ) := by
  rw [(Matrix.isHermitian_mul_conjTranspose_self A).det_eq_prod_eigenvalues]
  simp only [Fin.prod_univ_two, singularSquareX, singularSquareY, squaredSingularValue,
    Complex.ofReal_mul]
  rfl

theorem det_conjTranspose_mul_self_singularSquares (A : ParameterMatrix) :
    (A.conjTranspose * A).det = ((singularSquareX A * singularSquareY A : ℝ) : ℂ) := by
  rw [Matrix.det_mul, mul_comm, ← Matrix.det_mul]
  exact det_self_mul_conjTranspose_singularSquares A

 theorem det_one_sub_fin_two (B : ParameterMatrix) :
    (1 - B).det = 1 - B.trace + B.det := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply,
    Matrix.trace, Fin.sum_univ_two]
  norm_num
  ring

/-- The actual matrix-ball determinant is precisely the positive scalar radial factor. -/
theorem det_one_sub_self_mul_conjTranspose (A : ParameterMatrix) :
    (1 - A * A.conjTranspose).det =
      (((1 - singularSquareX A) * (1 - singularSquareY A) : ℝ) : ℂ) := by
  rw [det_one_sub_fin_two, trace_self_mul_conjTranspose_singularSquares,
    det_self_mul_conjTranspose_singularSquares]
  push_cast
  ring

def normalizingDeterminant (A : ParameterMatrix) : ℝ :=
  (1 - singularSquareX A) * (1 - singularSquareY A)

theorem normalizingDeterminant_pos (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : 0 < normalizingDeterminant A :=
  mul_pos (sub_pos.mpr (squaredSingularValue_lt_one A hA 0))
    (sub_pos.mpr (squaredSingularValue_lt_one A hA 1))

end CVQKD.Fock


