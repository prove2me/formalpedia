-- Prove2me | Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
-- name    : CVQKD_VirtualSymmetry_Definitions_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:18.882543+00:00
-- url     : https://prove2.me/theorems/40a81e2e-03b6-5b05-8e37-a3f54e04196e
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / Definitions (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.Definitions` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_VirtualSymmetry_Definitions` with the additional declarations required specifically by the Gaussian-modulation proof. Literal data and endpoint for cutoff-input virtual symmetry. These definitions make no proof claim. Component certificates are the intentional analytic hypotheses; optical covariance, compression and recovery identities are absent from the assumptions and must be proved by the reduction. Specifically, it provides `AcceptanceInvariant`, `deFinettiCoefficient`, `mixedReference` (3 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.Definitions` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/Definitions.lean#L24-L69

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal data and endpoint for cutoff-input virtual symmetry. These
definitions make no proof claim. Component certificates are the intentional
analytic hypotheses; optical covariance, compression and recovery identities
are absent from the assumptions and must be proved by the reduction. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

def deFinettiCoefficient (n K : ℕ) (η : ℝ) : ℝ :=
  normalizingMass n η / (1 - errorBound n K η)

def AcceptanceInvariant (n : ℕ) (A : Set (Records n)) : Prop :=
  ∀ (U : ModeUnitary n) (z : Records n), recordAction n U z ∈ A ↔ z ∈ A

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def mixedReference (n : ℕ) (η : ℝ) (s : ParameterMatrix → ℝ)
    (σ : ParameterMatrix → HermitianTC E) (y : Outcome n) : HermitianTC E :=
  densityIntegral (fun Λ => gaussianDensity n (s Λ) y • σ Λ) (normalizedMeasure n η)

end CVQKD.VirtualSymmetry


