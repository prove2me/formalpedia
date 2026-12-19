-- Prove2me | Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
-- name    : CVQKD_TraceClass_MatrixInterface
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:07.396508+00:00
-- url     : https://prove2.me/theorems/4c3be799-d0ae-5a42-b595-e65748f33c33
-- title:
--   CVQKD definitions for TraceClass / MatrixInterface
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.MatrixInterface` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `matrixEquiv`, `matrixEquiv_positive`, `matrixEquiv_trace` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.MatrixInterface` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/MatrixInterface.lean#L11-L42

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Mathlib.Analysis.Matrix.Order

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every finite matrix is an actual trace-class operator in its fixed
orthonormal basis. This is a bijection of the entire operator spaces. -/
def matrixEquiv : Matrix I I ℂ ≃ₗ[ℂ] TC (EuclideanSpace ℂ I) where
  toFun M := ofFinite M.toEuclideanLin.toContinuousLinearMap
  invFun T := Matrix.toEuclideanLin.symm T.val.toLinearMap
  left_inv M := by simp [ofFinite]
  right_inv T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T.val.toLinearMap)) v = T.val v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  map_add' M N := by
    apply Subtype.ext
    ext v i
    simp [ofFinite, map_add]
  map_smul' c M := by
    apply Subtype.ext
    ext v i
    simp [ofFinite, map_smul]

theorem matrixEquiv_trace (M : Matrix I I ℂ) : trace (matrixEquiv M) = M.trace := by
  rw [trace_eq_finite]
  change LinearMap.trace ℂ (EuclideanSpace ℂ I) M.toEuclideanLin = M.trace
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq M _

theorem matrixEquiv_positive (M : Matrix I I ℂ) :
    (matrixEquiv M).val.IsPositive ↔ M.PosSemidef := by
  change M.toEuclideanLin.toContinuousLinearMap.IsPositive ↔ M.PosSemidef
  rw [LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]

end CVQKD.TraceClass


