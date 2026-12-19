-- Prove2me | Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
-- name    : CVQKD_TraceClass_TraceNormFinite
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:14.623643+00:00
-- url     : https://prove2.me/theorems/a599b22d-bb07-5e33-b0ad-f314c6fb3d08
-- title:
--   CVQKD definitions for TraceClass / TraceNormFinite
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormFinite` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact agreement between the new Hermitian trace norm and the established unhalved matrix trace norm. The upper bound uses the existing finite spectral positive/negative decomposition; the lower bound tests every positive decomposition of the actual operator. Specifically, it provides `instFiniteDimensionalRealEuclideanSpaceComplex`, `matrixEquiv_matrixOf`, `matrixHermitianEquiv`, `matrixOf`, `matrixOf_hermitian`, `matrixOf_ofMatrix`, `matrixOf_positive`, `matrixOf_trace`, `ofMatrix`, `ofMatrix_matrixOf`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormFinite` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormFinite.lean#L16-L114

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Exact agreement between the new Hermitian trace norm and the established
unhalved matrix trace norm. The upper bound uses the existing finite spectral
positive/negative decomposition; the lower bound tests every positive
decomposition of the actual operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixOf : HermitianTC (EuclideanSpace ℂ I) →ₗ[ℝ] Matrix I I ℂ :=
  (matrixEquiv.symm.toLinearMap.restrictScalars ℝ).comp toTC

@[simp] theorem matrixEquiv_matrixOf (T : HermitianTC (EuclideanSpace ℂ I)) :
    matrixEquiv (matrixOf T) = toTC T := matrixEquiv.apply_symm_apply _

theorem matrixOf_hermitian (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (operator T).toLinearMap)).IsSymmetric
  rw [LinearEquiv.apply_symm_apply]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp (operator_adjoint T)

theorem matrixOf_positive {T : HermitianTC (EuclideanSpace ℂ I)} (hT : Positive T) :
    (matrixOf T).PosSemidef := by
  rw [← matrixEquiv_positive, matrixEquiv_matrixOf]
  exact hT

theorem matrixOf_trace (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).trace.re = realTrace T := by
  change (matrixOf T).trace.re = (trace (toTC T)).re
  rw [← matrixEquiv_matrixOf T, matrixEquiv_trace]

set_option maxHeartbeats 800000 in
def ofMatrix : HermitianMat I ℂ →ₗ[ℝ] HermitianTC (EuclideanSpace ℂ I) where
  toFun M := ofSelfAdjoint (matrixEquiv M.mat)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr M.H).clm_adjoint_eq
  map_add' M N := by
    apply operator_injective
    exact congrArg (fun T : TC (EuclideanSpace ℂ I) => T.val) (matrixEquiv.map_add M.mat N.mat)
  map_smul' c M := by
    apply operator_injective
    exact congrArg (fun T : TC (EuclideanSpace ℂ I) => T.val)
      ((matrixEquiv.toLinearMap.restrictScalars ℝ).map_smul c M.mat)

@[simp] theorem ofMatrix_toTC (M : HermitianMat I ℂ) : toTC (ofMatrix M) = matrixEquiv M.mat := rfl

@[simp] theorem matrixOf_ofMatrix (M : HermitianMat I ℂ) : matrixOf (ofMatrix M) = M.mat :=
  matrixEquiv.symm_apply_apply _

@[simp] theorem ofMatrix_matrixOf (T : HermitianTC (EuclideanSpace ℂ I)) :
    ofMatrix ⟨matrixOf T, matrixOf_hermitian T⟩ = T := by
  apply operator_injective
  change (matrixEquiv (matrixOf T)).val = operator T
  rw [matrixEquiv_matrixOf]
  rfl

theorem ofMatrix_trace (M : HermitianMat I ℂ) : realTrace (ofMatrix M) = M.trace := by
  rw [← matrixOf_trace, matrixOf_ofMatrix, HermitianMat.trace_eq_re_trace]
  rfl

theorem ofMatrix_positive {M : HermitianMat I ℂ} (hM : 0 ≤ M) : Positive (ofMatrix M) := by
  change (matrixEquiv M.mat).val.IsPositive
  rw [matrixEquiv_positive]
  exact HermitianMat.zero_le_iff.mp hM

def matrixHermitianEquiv : HermitianMat I ℂ ≃ₗ[ℝ] HermitianTC (EuclideanSpace ℂ I) where
  toFun := ofMatrix
  invFun T := ⟨matrixOf T, matrixOf_hermitian T⟩
  left_inv M := HermitianMat.ext (matrixOf_ofMatrix M)
  right_inv := ofMatrix_matrixOf
  map_add' := ofMatrix.map_add
  map_smul' := ofMatrix.map_smul

instance : FiniteDimensional ℝ (HermitianTC (EuclideanSpace ℂ I)) :=
  matrixHermitianEquiv.finiteDimensional

end CVQKD.TraceClass.HermitianTC


