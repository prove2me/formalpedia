-- Prove2me | Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
-- name    : CVQKD_Discrete_Moment_Thermal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:07.217491+00:00
-- url     : https://prove2.me/theorems/d8d5eb65-796a-5518-b439-10662a6fa52f
-- title:
--   CVQKD definitions for Discrete / Moment / Thermal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Moment.Thermal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `thermalPower`, `thermal_power_sum` (2 declarations in total).
--
--   Mathematically, these definitions belong to the moment-matrix rows, thermal majorants, spectral weights, and marginal moment formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Moment.Thermal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Thermal.lean#L18-L26

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def thermalPower (r z : ℝ) : ℝ := (1-r)^z * (1-r^z)⁻¹

theorem thermal_power_sum {r z : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : 0 < z) :
    HasSum (fun k => thermalWeight r k ^ z) (thermalPower r z) := by
  have hh (k : ℕ) : thermalWeight r k ^ z = (1-r)^z * (r^z)^k := by
    rw [thermalWeight,Real.mul_rpow (by linarith) (pow_nonneg h0 k),
      ← Real.rpow_natCast_mul h0,← Real.rpow_mul_natCast h0,mul_comm (k:ℝ)]
  simp_rw [hh]
  exact (hasSum_geometric_of_lt_one (Real.rpow_nonneg h0 _) (Real.rpow_lt_one h0 h1 hz)).mul_left _

end CVQKD.Discrete


