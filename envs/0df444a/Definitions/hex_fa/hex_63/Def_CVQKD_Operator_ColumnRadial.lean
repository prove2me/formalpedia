-- Prove2me | Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
-- name    : CVQKD_Operator_ColumnRadial
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:10.049564+00:00
-- url     : https://prove2.me/theorems/fa63ee51-ebd9-50ea-b075-29582b7dbc97
-- title:
--   CVQKD definitions for Operator / ColumnRadial
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.ColumnRadial` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `columnRotation`, `rotatedColumn`, `square_image_Ioi`, `trace_gram_columnMatrix`, `twoComplex_norm_sq_eq_normSq` (5 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.ColumnRadial` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/ColumnRadial.lean#L44-L158

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

lemma square_image_Ioi : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact sq_pos_of_pos (show 0 < r from hr)
  · intro hx
    exact ⟨Real.sqrt x, Real.sqrt_pos.2 (show 0 < x from hx), Real.sq_sqrt (show 0 ≤ x from le_of_lt hx)⟩

/-- Explicit two-dimensional complex rotation, with determinant one for z≠0. -/
def columnRotation (z : TwoComplex) : ParameterMatrix :=
  ((‖z‖ : ℂ)⁻¹) • !![z 0, -(star (z 1)); z 1, star (z 0)]

def rotatedColumn (z t : TwoComplex) : TwoComplex :=
  (columnRotation z).toEuclideanLin t

lemma twoComplex_norm_sq_eq_normSq (z : TwoComplex) :
    ‖z‖ ^ 2 = Complex.normSq (z 0) + Complex.normSq (z 1) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

lemma trace_gram_columnMatrix (z w : TwoComplex) :
    ((columnMatrix z w).conjTranspose * columnMatrix z w).trace.re = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, columnMatrix,
    Fin.sum_univ_two, twoComplex_norm_sq_eq_normSq, Complex.normSq_apply,
    Complex.mul_re]

end CVQKD.Operator


