-- Prove2me | Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
-- name    : CVQKD_Operator_RadialPushforward
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:55.87885+00:00
-- url     : https://prove2.me/theorems/8633f8a7-303c-5cf8-8c6d-dd81e2b3631e
-- title:
--   CVQKD definitions for Operator / RadialPushforward
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.RadialPushforward` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `ae_matrixBall_manuscriptMeasure`, `radialDensity_eq_parameterDensity`, `radialParameterDensity` (3 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.RadialPushforward` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialPushforward.lean#L56-L249

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

def radialParameterDensity (n : ℕ) (x y : ℝ) : ℝ :=
  Gaussian.aN n / Real.pi^4 * ((1-x)*(1-y))⁻¹^4

theorem radialDensity_eq_parameterDensity (n : ℕ) (x y : ℝ) :
    Gaussian.radialDensity n x y =
      (Real.pi^4/2)*(x-y)^2*radialParameterDensity n x y := by
  simp only [Gaussian.radialDensity, radialParameterDensity, div_eq_mul_inv,
    _root_.mul_inv_rev, mul_pow]
  field_simp [Real.pi_ne_zero]

theorem ae_matrixBall_manuscriptMeasure (n : ℕ) :
    ∀ᵐ A ∂manuscriptMeasure n, A ∈ matrixBall := by
  unfold manuscriptMeasure
  exact (ae_restrict_mem measurableSet_matrixBall).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

end CVQKD.Operator


