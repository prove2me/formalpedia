-- Prove2me | Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
-- name    : CVQKD_Amplitude_Certificate
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:21:58.887128+00:00
-- url     : https://prove2.me/theorems/549ec042-e840-51d8-823f-9eb9a0274f04
-- title:
--   CVQKD Gaussian definitions for Amplitude / Certificate
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.Certificate` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A specialized aligned-amplitude interface and its actual Gaussian construction. The original density-only certificate is preserved unchanged. Specifically, it provides `AmplitudeCertificates` (1 declaration in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.Certificate` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Certificate.lean#L14-L32

import Definitions.hex_59.hex_0b.Def_CVQKD_Amplitude_ClippingEstimate
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! A specialized aligned-amplitude interface and its actual Gaussian
construction. The original density-only certificate is preserved unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

/-- The interface records the actual phases, not arbitrary square roots of
density matrices. Every analytic field is supplied by the constructor below. -/
structure AmplitudeCertificates (n : ℕ) (η : ℝ) (A : Set (Records n)) (ε b : ℝ) where
  witness : ParameterMatrix → Records n → CanonicalCopy n
  reference : ParameterMatrix → HermitianTC (CanonicalCopy n)
  width : ParameterMatrix → ℝ
  witness_memLp : MemLp (fun p : ParameterMatrix × Records n => witness p.1 p.2) 2
    ((normalizedMeasure n η).prod (recordMeasure n))
  witness_support : ∀ Λ z, z ∉ A → witness Λ z = 0
  reference_measurable : AEStronglyMeasurable reference (normalizedMeasure n η)
  reference_positive : ∀ᵐ Λ ∂normalizedMeasure n η, Positive (reference Λ)
  reference_trace : ∀ᵐ Λ ∂normalizedMeasure n η, realTrace (reference Λ) = 1
  width_measurable : Measurable width
  width_positive : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < width Λ
  component_error : ∀ᵐ Λ ∂normalizedMeasure n η,
    (∫ z, ‖componentAmplitude n A Λ z - witness Λ z‖ ^ 2 ∂recordMeasure n) ≤ ε
  component_domination : ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
    operator (densityIntegral (fun x => rankOneHermitian (witness Λ (x,y))) volume) ≤
      ((2 : ℝ) ^ b * gaussianDensity n (width Λ) y) • operator (reference Λ)

end CVQKD.Amplitude


