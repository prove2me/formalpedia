-- Prove2me | Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
-- name    : CVQKD_Resolution_MatrixBallMass
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:14.772961+00:00
-- url     : https://prove2.me/theorems/8525e154-8656-5498-bba7-437c3e899939
-- title:
--   CVQKD definitions for Resolution / MatrixBallMass
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.MatrixBallMass` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact determinant-weight mass on the literal complex 2×2 matrix ball. The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian `1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain bijection are proved below. Ordinary coordinate-volume preservation, actual integrability and Fubini reduce the integral to the checked C² unit-ball masses. No reproducing-kernel or resolution identity is assumed. Specifically, it provides `columnMatrix`, `columnMatrix_mul_conjTranspose`, `columnMatrix_one`, `columnMatrix_zero`, `columnRoot`, `columnRoot_hermitian`, `columnTransform`, `columnTransform_outer`, `column_defect_det`, `column_defect_trace`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.MatrixBallMass` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/MatrixBallMass.lean#L21-L196

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

def columnMatrix (z w : TwoComplex) : ParameterMatrix := fun i => ![z i, w i]

@[simp] theorem columnMatrix_zero (z : TwoComplex) (i : Fin 2) :
    columnMatrix z 0 i 0 = z i := rfl

@[simp] theorem columnMatrix_one (z w : TwoComplex) (i : Fin 2) :
    columnMatrix z w i 1 = w i := rfl

theorem columnMatrix_mul_conjTranspose (z w : TwoComplex) :
    columnMatrix z w * (columnMatrix z w).conjTranspose =
      vecMulVec (fun i => z i) (star (fun i => z i)) +
        vecMulVec (fun i => w i) (star (fun i => w i)) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, columnMatrix, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply]

theorem column_defect_det (z : TwoComplex) :
    (leftDefect (columnMatrix z 0)).det = (1 - ‖z‖ ^ 2 : ℝ) := by
  rw [leftDefect, columnMatrix_mul_conjTranspose]
  rw [Matrix.det_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Matrix.sub_apply, Matrix.vecMulVec_apply]
  ring_nf
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem column_defect_trace (z : TwoComplex) :
    (leftDefect (columnMatrix z 0)).trace.re = 2 - ‖z‖ ^ 2 := by
  rw [leftDefect, columnMatrix_mul_conjTranspose]
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.vecMulVec_apply, EuclideanSpace.norm_sq_eq, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

def columnRoot (z : TwoComplex) : ParameterMatrix := leftRoot (columnMatrix z 0)

def columnTransform (z v : TwoComplex) : TwoComplex := (columnRoot z).toEuclideanLin v

theorem columnRoot_hermitian (z : TwoComplex) : (columnRoot z).IsHermitian :=
  leftRoot_hermitian _

theorem columnTransform_outer (z v : TwoComplex) :
    vecMulVec (fun i => columnTransform z v i) (star (fun i => columnTransform z v i)) =
      columnRoot z * vecMulVec (fun i => v i) (star (fun i => v i)) * columnRoot z := by
  change vecMulVec (columnRoot z *ᵥ v.ofLp) (star (columnRoot z *ᵥ v.ofLp)) = _
  rw [Matrix.star_mulVec, (columnRoot_hermitian z).eq,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

@[fun_prop] theorem continuous_columnMatrix :
    Continuous (fun p : TwoComplex × TwoComplex => columnMatrix p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun p : TwoComplex × TwoComplex => p.1.ofLp i)
    fun_prop
  · change Continuous (fun p : TwoComplex × TwoComplex => p.2.ofLp i)
    fun_prop

def matrixBallWeight (m : ℕ) : ParameterMatrix → ℝ :=
  matrixBall.indicator (fun A => normalizingDeterminant A ^ m)

theorem stronglyMeasurable_matrixBallWeight (m : ℕ) :
    StronglyMeasurable (matrixBallWeight m) :=
  (continuous_normalizingDeterminant.pow m).stronglyMeasurable.indicator measurableSet_matrixBall

end CVQKD.Resolution


