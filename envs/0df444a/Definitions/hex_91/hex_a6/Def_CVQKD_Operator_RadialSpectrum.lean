-- Prove2me | Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
-- name    : CVQKD_Operator_RadialSpectrum
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:18.892637+00:00
-- url     : https://prove2.me/theorems/91a63093-2723-572c-9bc5-b07799579b68
-- title:
--   CVQKD definitions for Operator / RadialSpectrum
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.RadialSpectrum` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `measurable_radialInvariantLift`, `normSq_det_eq_singularSquares`, `radialInvariantLift`, `trace_scalar_defect_singularSquares` (4 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.RadialSpectrum` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialSpectrum.lean#L11-L89

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

/-- Explicit trace/determinant lift; it orders the two roots, independently of
the existing spectral indexing convention. -/
def radialInvariantLift {E : Type*} (F : ℝ → ℝ → E) (s d : ℝ) : E :=
  F ((s+Real.sqrt (s^2-4*d))/2) ((s-Real.sqrt (s^2-4*d))/2)

theorem measurable_radialInvariantLift
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (radialInvariantLift F)) := by
  unfold radialInvariantLift
  have hg : Measurable (fun p : ℝ × ℝ =>
    ((p.1+Real.sqrt (p.1^2-4*p.2))/2,(p.1-Real.sqrt (p.1^2-4*p.2))/2)) := by fun_prop
  exact hF.comp hg

theorem normSq_det_eq_singularSquares (A : ParameterMatrix) :
    Complex.normSq A.det = singularSquareX A * singularSquareY A := by
  have hd := congrArg Complex.re (det_self_mul_conjTranspose_singularSquares A)
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
  change (A.det * starRingEnd ℂ A.det).re = _ at hd
  rw [Complex.mul_conj, Complex.ofReal_re,
    Complex.ofReal_re] at hd
  exact hd

theorem trace_scalar_defect_singularSquares (η : ℝ) (A : ParameterMatrix) :
    (((η:ℂ) • (1:ParameterMatrix) - A*A.conjTranspose).trace).re =
      (η-singularSquareX A)+(η-singularSquareY A) := by
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_self_mul_conjTranspose_singularSquares]
  simp
  ring

end CVQKD.Operator


