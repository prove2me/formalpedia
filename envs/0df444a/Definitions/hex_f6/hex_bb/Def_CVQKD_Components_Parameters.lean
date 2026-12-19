-- Prove2me | Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
-- name    : CVQKD_Components_Parameters
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:14.769485+00:00
-- url     : https://prove2.me/theorems/f6bb1087-1d54-5c55-bd93-0e3307d4c9db
-- title:
--   CVQKD definitions for Components / Parameters
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.Parameters` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal finite scalar expressions from the v0.4 covariance formula. Their interpretation as actual spectral parameters is a separate theorem. Specifically, it provides `correlationAmplitude`, `quantumA`, `quantumB`, `spectralDiscriminant`, `symplecticFirst`, `symplecticSecond`, `thermalRatio` (7 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.Parameters` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/Parameters.lean#L9-L30

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

/-! Literal finite scalar expressions from the v0.4 covariance formula.
Their interpretation as actual spectral parameters is a separate theorem. -/
noncomputable section
namespace CVQKD.Components
open CVQKD.Fock

def quantumA (Λ : ParameterMatrix) : ℝ := 2 * aliceVariance Λ - 1

def quantumB (Λ : ParameterMatrix) : ℝ := 2 * bobVariance Λ - 1

def correlationAmplitude (Λ : ParameterMatrix) : ℝ := 2 * ‖recordedCorrelation Λ‖

def spectralDiscriminant (Λ : ParameterMatrix) : ℝ :=
  Real.sqrt ((quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2)

/-- Unsorted first scalar parameter; this definition does not claim an eigenvalue. -/
def symplecticFirst (Λ : ParameterMatrix) : ℝ :=
  (spectralDiscriminant Λ + quantumA Λ - quantumB Λ) / 2

/-- Unsorted second scalar parameter; pure factors are permitted. -/
def symplecticSecond (Λ : ParameterMatrix) : ℝ :=
  (spectralDiscriminant Λ - quantumA Λ + quantumB Λ) / 2

def thermalRatio (ν : ℝ) : ℝ := (ν - 1) / (ν + 1)

end CVQKD.Components


