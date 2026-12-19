-- Prove2me | Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
-- name    : CVQKD_Resolution_CircularMean
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:01.023428+00:00
-- url     : https://prove2.me/theorems/4e2b5c8a-c847-5daa-9da4-33dadfdc6a0f
-- title:
--   CVQKD definitions for Resolution / CircularMean
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.CircularMean` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `parameterMatrixPhaseEquiv` (1 declaration in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.CircularMean` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CircularMean.lean#L23-L25

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

def parameterMatrixPhaseEquiv (z : ℂ) (hz : ‖z‖ = 1) : ParameterMatrix ≃L[ℂ] ParameterMatrix :=
  (LinearEquiv.smulOfNeZero ℂ ParameterMatrix z
    (by intro h; simp [h] at hz)).toContinuousLinearEquiv

end CVQKD.Resolution


