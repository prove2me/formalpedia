-- Prove2me | Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
-- name    : CVQKD_Components_ClassicalDefinitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:45.548483+00:00
-- url     : https://prove2.me/theorems/bb89c1da-de8e-509a-8780-2e38fc5c9cd6
-- title:
--   CVQKD definitions for Components / ClassicalDefinitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClassicalDefinitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Explicit scalar expressions for evaluating the actual retained density. None of these definitions asserts an output-distribution identity. Specifically, it provides `alicePrecision`, `bobPrecision`, `classicalDensity`, `evePairGap`, `precisionCorrelation`, `precisionDeterminant`, `schurVariance` (7 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClassicalDefinitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ClassicalDefinitions.lean#L10-L30

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Explicit scalar expressions for evaluating the actual retained density.
None of these definitions asserts an output-distribution identity. -/
noncomputable section
open scoped ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry

def evePairGap (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 1 1‖ ^ 2

def alicePrecision (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 0 1‖ ^ 2 / evePairGap Λ

def bobPrecision (Λ : ParameterMatrix) : ℝ := 1 - ‖Λ 1 0‖ ^ 2 / evePairGap Λ

def precisionCorrelation (Λ : ParameterMatrix) : ℂ :=
  Λ 0 0 + Λ 0 1 * conj (Λ 1 1) * Λ 1 0 / (evePairGap Λ : ℂ)

def precisionDeterminant (Λ : ParameterMatrix) : ℝ :=
  normalizingDeterminant Λ / evePairGap Λ

def schurVariance (Λ : ParameterMatrix) : ℝ :=
  aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ

/-- Gaussian factorization in the exact recorded convention. Its identification
with the trace of componentDensity is a theorem to be proved. -/
def classicalDensity (n : ℕ) (Λ : ParameterMatrix) (z : Records n) : ℝ :=
  gaussianDensity n (bobVariance Λ) z.2 *
    gaussianDensity n (schurVariance Λ)
      (z.1 - (conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)) • z.2)

end CVQKD.Components


