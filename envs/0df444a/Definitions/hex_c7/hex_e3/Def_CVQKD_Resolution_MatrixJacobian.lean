-- Prove2me | Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
-- name    : CVQKD_Resolution_MatrixJacobian
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.215142+00:00
-- url     : https://prove2.me/theorems/c7e32336-b7e7-560c-9ab0-dbde8996ff11
-- title:
--   CVQKD definitions for Resolution / MatrixJacobian
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.MatrixJacobian` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `matrixSandwich`, `matrixSandwichCLM`, `matrixSandwichCLM_apply`, `matrixSandwich_apply`, `matrixVecEquiv`, `matrixVecEquiv_apply`, `parameterMatrixIsAddHaarMeasure` (7 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.MatrixJacobian` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/MatrixJacobian.lean#L18-L80

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Resolution
open CVQKD.Fock

/-- Ordinary nested-Pi entry volume is additive Haar measure. -/
scoped instance parameterMatrixIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure ParameterMatrix) :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Fin 2 → ℂ)))

/-- The actual matrix left/right multiplication as a complex linear map. -/
def matrixSandwich (L R : ParameterMatrix) : ParameterMatrix →ₗ[ℂ] ParameterMatrix :=
  (mulRightLinearMap (Fin 2) ℂ R).comp (mulLeftLinearMap (Fin 2) ℂ L)

@[simp] theorem matrixSandwich_apply (L R H : ParameterMatrix) :
    matrixSandwich L R H = L * H * R := rfl

/-- Column-stacking of the actual matrix entries, with the standard vec convention. -/
def matrixVecEquiv : ParameterMatrix ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) where
  toFun := Matrix.vec
  invFun f i j := f (j, i)
  left_inv _ := rfl
  right_inv f := by funext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem matrixVecEquiv_apply (H : ParameterMatrix) :
    matrixVecEquiv H = Matrix.vec H := rfl

/-- Finite-dimensional continuity of the actual sandwich map, with the existing
entrywise topology used by the ordinary nested-Pi matrix volume. -/
def matrixSandwichCLM (L R : ParameterMatrix) : ParameterMatrix →L[ℂ] ParameterMatrix :=
  (matrixSandwich L R).toContinuousLinearMap

@[simp] theorem matrixSandwichCLM_apply (L R H : ParameterMatrix) :
    matrixSandwichCLM L R H = L * H * R := rfl

end CVQKD.Resolution


