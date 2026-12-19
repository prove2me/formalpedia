-- Prove2me | Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
-- name    : CVQKD_Discrete_Covariance_Laplace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:21.198618+00:00
-- url     : https://prove2.me/theorems/43f0a7db-e0c0-54b7-8d7d-731ecd80b418
-- title:
--   CVQKD definitions for Discrete / Covariance / Laplace
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Laplace` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `covarianceMoment`, `covarianceMoment_eq`, `residualPrecision`, `windowDet`, `windowVar` (5 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Laplace` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Laplace.lean#L19-L65

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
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

def residualPrecision (A B : ℝ) (Z : ℂ) := B - ‖Z‖^2 / A

def windowDet (Λ : ParameterMatrix) (x r : ℝ) :=
  windowA Λ x r * windowB Λ x r - ‖windowZ Λ x r‖^2

def windowVar (Λ : ParameterMatrix) (x r : ℝ) :=
  (residualPrecision (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r))⁻¹

def covarianceMoment (Λ : ParameterMatrix) (x r : ℝ) :=
  (1-conditionalRatio Λ)^x / r * (marginalPower 1 Λ (1-x) * warmC Λ x) / windowDet Λ x r

theorem covarianceMoment_eq (Λ : ParameterMatrix) (x r : ℝ) :
    covarianceMoment Λ x r = windowScale Λ x r * Real.pi^2 / windowDet Λ x r := by
  unfold covarianceMoment windowScale windowCoeff
  field_simp [Real.pi_ne_zero]

end CVQKD.Discrete


