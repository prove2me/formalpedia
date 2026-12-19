-- Prove2me | Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
-- name    : CVQKD_SecondSimplification_ProjectedReduction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:48.23875+00:00
-- url     : https://prove2.me/theorems/18ae7d5e-c415-559a-8082-5dd5769bd154
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / ProjectedReduction
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.ProjectedReduction` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The complete recovered full-record resource with a subnormalised auxiliary reference. Gaussian integrability and finite leakage follow from the proved component mass cap; redundant normalization fields are not assumed. Specifically, it provides `SubnormalResourceConclusion` (1 declaration in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.ProjectedReduction` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedReduction.lean#L19-L35

import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The complete recovered full-record resource with a subnormalised
auxiliary reference. Gaussian integrability and finite leakage follow from the
proved component mass cap; redundant normalization fields are not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude CVQKD.Energy CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E] [Nontrivial E]

/-- The full continuous witness and its actual subnormalised reference. All
fields are constructed below before this proposition is supplied downstream. -/
def SubnormalResourceConclusion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n K : ℕ) (η b d : ℝ) (A : Set (Records n)) (s : ParameterMatrix → ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) : Prop :=
  ∃ (W : Records n → HermitianTC E) (σ : ParameterMatrix → HermitianTC E),
    Integrable W (recordMeasure n) ∧
    (∀ᵐ z ∂recordMeasure n, Positive (W z)) ∧
    (∫ z, realTrace (W z) ∂recordMeasure n) ≤ 1 ∧
    Integrable (fun z => ‖acceptedDensity n A ρ z - W z‖) (recordMeasure n) ∧
    (∫ z, ‖acceptedDensity n A ρ z - W z‖ ∂recordMeasure n) ≤ d ∧
    AEStronglyMeasurable σ (normalizedMeasure n η) ∧
    (∀ᵐ Λ ∂normalizedMeasure n η, Positive (σ Λ) ∧ realTrace (σ Λ) ≤ 1) ∧
    (∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => W (x,y)) volume) ≤
        (deFinettiCoefficient n K η * (2 : ℝ) ^ b) • operator (mixedReference n η s σ y))

end CVQKD.SecondSimplification


