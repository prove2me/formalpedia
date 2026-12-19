-- Prove2me | Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
-- name    : CVQKD_Resolution_BallAlgebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.358793+00:00
-- url     : https://prove2.me/theorems/dfac3404-02a0-5c70-b3cc-607f74fd4094
-- title:
--   CVQKD definitions for Resolution / BallAlgebra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.BallAlgebra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `conjTranspose_mem_matrixBall_iff`, `leftDefect`, `leftRoot`, `leftRoot_hermitian`, `leftRoot_isUnit`, `leftRoot_mul_self`, `normalizingDeterminant_conjTranspose`, `rightDefect`, `rightRoot`, `rightRoot_hermitian`, and 2 further auxiliary declarations (12 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.BallAlgebra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/BallAlgebra.lean#L11-L113

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
namespace CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem normalizingDeterminant_conjTranspose (A : ParameterMatrix) :
    normalizingDeterminant A.conjTranspose = normalizingDeterminant A := by
  rw [normalizingDeterminant_eq_re_det, normalizingDeterminant_eq_re_det,
    conjTranspose_conjTranspose, det_one_sub_mul_comm]

theorem conjTranspose_mem_matrixBall_iff (A : ParameterMatrix) :
    A.conjTranspose ∈ matrixBall ↔ A ∈ matrixBall := by
  rw [matrixBall_eq_trace_det]
  simp only [Set.mem_ofPred_eq, conjTranspose_conjTranspose,
    normalizingDeterminant_conjTranspose, trace_sub]
  rw [trace_mul_comm A.conjTranspose A]

def leftDefect (A : ParameterMatrix) : ParameterMatrix := 1 - A * A.conjTranspose
def rightDefect (A : ParameterMatrix) : ParameterMatrix := 1 - A.conjTranspose * A
def leftRoot (A : ParameterMatrix) : ParameterMatrix := CFC.sqrt (leftDefect A)
def rightRoot (A : ParameterMatrix) : ParameterMatrix := CFC.sqrt (rightDefect A)

theorem leftRoot_mul_self (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    leftRoot A * leftRoot A = leftDefect A :=
  CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg

theorem rightRoot_mul_self (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    rightRoot A * rightRoot A = rightDefect A := by
  have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
  have h' : (rightDefect A).PosDef := by simpa [matrixBall, rightDefect] using h
  exact CFC.sqrt_mul_sqrt_self _ h'.posSemidef.nonneg

theorem leftRoot_hermitian (A : ParameterMatrix) : (leftRoot A).IsHermitian :=
  (CFC.sqrt_nonneg (leftDefect A)).posSemidef.isHermitian

theorem rightRoot_hermitian (A : ParameterMatrix) : (rightRoot A).IsHermitian :=
  (CFC.sqrt_nonneg (rightDefect A)).posSemidef.isHermitian

theorem leftRoot_isUnit (A : ParameterMatrix) (hA : A ∈ matrixBall) : IsUnit (leftRoot A) := by
  have h : IsUnit ((leftRoot A).det ^ 2) := by
    rw [pow_two, ← Matrix.det_mul, leftRoot_mul_self A hA]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_pow_iff (by omega)).mp h)

theorem rightRoot_isUnit (A : ParameterMatrix) (hA : A ∈ matrixBall) : IsUnit (rightRoot A) := by
  have h : IsUnit ((rightRoot A).det ^ 2) := by
    rw [pow_two, ← Matrix.det_mul, rightRoot_mul_self A hA]
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    have h := (conjTranspose_mem_matrixBall_iff A).mpr hA
    simpa [matrixBall, rightDefect] using h.isUnit
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((isUnit_pow_iff (by omega)).mp h)

end CVQKD.Resolution


