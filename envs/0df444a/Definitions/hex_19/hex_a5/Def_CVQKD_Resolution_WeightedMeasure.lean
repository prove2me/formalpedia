-- Prove2me | Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
-- name    : CVQKD_Resolution_WeightedMeasure
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:34.654225+00:00
-- url     : https://prove2.me/theorems/19a58b0e-78af-555e-9305-dc07978cba52
-- title:
--   CVQKD definitions for Resolution / WeightedMeasure
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.WeightedMeasure` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_weightedDensity`, `weightedDensity`, `weightedDensity_nonneg`, `weightedMeasure` (4 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.WeightedMeasure` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/WeightedMeasure.lean#L10-L23

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

def weightedDensity (n : ℕ) (A : ParameterMatrix) : ℝ :=
  Gaussian.aN n / Real.pi ^ 4 * normalizingDeterminant A ^ (n - 4)

def weightedMeasure (n : ℕ) : Measure ParameterMatrix :=
  ((volume : Measure ParameterMatrix).restrict matrixBall).withDensity
    (fun A => ENNReal.ofReal (weightedDensity n A))

@[fun_prop] theorem continuous_weightedDensity (n : ℕ) : Continuous (weightedDensity n) :=
  continuous_const.mul (continuous_normalizingDeterminant.pow (n - 4))

theorem weightedDensity_nonneg {n : ℕ} (hn : 4 ≤ n) {A : ParameterMatrix}
    (hA : A ∈ matrixBall) : 0 ≤ weightedDensity n A := by
  exact mul_nonneg (div_nonneg (Gaussian.aN_nonneg hn) (pow_nonneg Real.pi_pos.le _))
    (pow_nonneg (normalizingDeterminant_pos_of_mem hA).le _)

end CVQKD.Resolution


