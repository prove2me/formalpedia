-- Prove2me | Definitions.hex_da.hex_94.Def_CVQKD_V035Parallel_Optical_Recovery
-- name    : CVQKD_V035Parallel_Optical_Recovery
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:44.832229+00:00
-- url     : https://prove2.me/theorems/da94634d-f215-53ba-af1c-7b5653ef8d34
-- title:
--   CVQKD Gaussian definitions for V035Parallel / Optical / Recovery
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.V035Parallel.Optical.Recovery` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The v0.35 recovery adapter uses the literal projection V†TV, without a replacement state. Both honest records remain in the transported witness. All recovery maps below are the existing constructed physical channels; Eve is any complete separable complex Hilbert space. Specifically, it provides `FullRecordProperties` (1 declaration in total).
--
--   Mathematically, these definitions belong to the v0.35/v0.36 parallel optical measurement and classical extraction interfaces layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.V035Parallel.Optical.Recovery` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035Parallel/Optical/Recovery.lean#L224-L245

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

/-!
The v0.35 recovery adapter uses the literal projection V†TV, without a
replacement state. Both honest records remain in the transported witness.
All recovery maps below are the existing constructed physical channels;
Eve is any complete separable complex Hilbert space.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace CVQKD.V035Parallel.Optical
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Purification CVQKD.Fock CVQKD.Invariant CVQKD.Heterodyne CVQKD.Operator

variable {H Q E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section SubnormalizedReference
variable {L I : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] [SeparableSpace E]

/-- All output obligations refer to the same complete XYE field. -/
structure FullRecordProperties (n : ℕ) (μ : Measure L) (s : L → ℝ)
    (σPrime : L → HermitianTC E)
    (Ω W : Records n → HermitianTC E) (ε d : ℝ) : Prop where
  witness_integrable : Integrable W (recordMeasure n)
  witness_positive : ∀ᵐ z ∂recordMeasure n, Positive (W z)
  witness_mass : (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1
  error_integrable : Integrable (fun z => ‖Ω z - W z‖) (recordMeasure n)
  error_le : (∫ z, ‖Ω z - W z‖ ∂recordMeasure n) ≤ ε
  component_measurable : AEStronglyMeasurable σPrime μ
  component_subnormalized : ∀ᵐ l ∂μ, Positive (σPrime l) ∧ realTrace (σPrime l) ≤ 1
  reference_fiber_integrable : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    Integrable (fun l => gaussianDensity n (s l) y • σPrime l) μ
  reference_integrable : Integrable
    (fun y => densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ) volume
  reference_positive : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    Positive (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ)
  reference_mass : (∫ y : Outcome n,
    realTrace (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ) ∂volume) ≤ 1
  marginal_le : ∀ᵐ y ∂(volume : Measure (Outcome n)),
    operator (densityIntegral (fun x => W (x,y)) volume) ≤
      d • operator (densityIntegral (fun l => gaussianDensity n (s l) y • σPrime l) μ)

end SubnormalizedReference
end CVQKD.V035Parallel.Optical


