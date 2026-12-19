-- Prove2me | Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
-- name    : CVQKD_Discrete_Covariance_Warm
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:34:11.430131+00:00
-- url     : https://prove2.me/theorems/310b6c16-0db9-58ff-8931-20ed93c620e2
-- title:
--   CVQKD definitions for Discrete / Covariance / Warm
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Warm` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `scale_thermal`, `warmFirst`, `warmSecond` (3 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Warm` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Warm.lean#L19-L40

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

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

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem scale_thermal {r t : ℝ} (h : 0 ≤ r) (h1 : r < 1) (ht : 0 < t) (k : ℕ) :
    (thermalWeight r k)^t = thermalPower r t * thermalWeight (r^t) k := by
  have hh : 0 < 1-r^t := sub_pos.mpr (Real.rpow_lt_one h h1 ht)
  rw [thermalWeight,Real.mul_rpow (by linarith) (pow_nonneg h k),
    thermalPower,thermalWeight,← Real.rpow_natCast_mul h,← Real.rpow_mul_natCast h,mul_comm (k:ℝ)]
  field_simp

def warmFirst (Λ : ParameterMatrix) (x : ℝ) := unconditionalFirstRatio Λ ^ (1-x)
def warmSecond (Λ : ParameterMatrix) (x : ℝ) := unconditionalSecondRatio Λ ^ (1-x)

end CVQKD.Discrete


