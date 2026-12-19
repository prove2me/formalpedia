-- Prove2me | Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
-- name    : CVQKD_Discrete_Covariance_Window
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:42.420739+00:00
-- url     : https://prove2.me/theorems/7c0ebd51-8828-5287-984a-b09b181a55ac
-- title:
--   CVQKD definitions for Discrete / Covariance / Window
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Window` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `windowCoeff`, `windowCoeff_nonneg` (2 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Window` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Window.lean#L20-L26

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

def windowCoeff (Λ : ParameterMatrix) (x r : ℝ) :=
  (1-conditionalRatio Λ)^x / r * Real.pi⁻¹

include hΛ in
theorem windowCoeff_nonneg (x : ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ windowCoeff Λ x r :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg
    (sub_nonneg.mpr (conditionalRatio_lt_one Λ hΛ).le) _) hr.le) (by positivity)

end CVQKD.Discrete


