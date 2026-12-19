-- Prove2me | Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
-- name    : CVQKD_SecondSimplification_ProjectedWitness
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:23:24.435463+00:00
-- url     : https://prove2.me/theorems/351e7d68-e592-5404-88fd-c392803fd9b9
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / ProjectedWitness
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.ProjectedWitness` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The globally mass-corrected amplitude witness enters recovery through actual canonical-copy projection. The reference loses exactly the projected mass; it is never completed with a fallback or normalised by parameter. Specifically, it provides `projectedReference`, `projectedReference_measurable`, `projectedReference_subnormal` (3 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.ProjectedWitness` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedWitness.lean#L17-L90

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def projectedReference (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) (Λ : ParameterMatrix) : HermitianTC (ABFinite n K) :=
  copyProjectionCLM n K (cert.reference Λ)

theorem projectedReference_measurable (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) :
    AEStronglyMeasurable (projectedReference n K cert) (normalizedMeasure n η) :=
  (copyProjectionCLM n K).continuous.comp_aestronglyMeasurable cert.reference_measurable

theorem projectedReference_subnormal (n K : ℕ) {η ε b : ℝ} {A : Set (Records n)}
    (cert : AmplitudeCertificates n η A ε b) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      Positive (projectedReference n K cert Λ) ∧ realTrace (projectedReference n K cert Λ) ≤ 1 := by
  filter_upwards [cert.reference_positive, cert.reference_trace] with Λ hp ht
  exact ⟨copyProjectionCLM_positive n K hp, (copyProjectionCLM_trace_le n K hp).trans ht.le⟩

end CVQKD.SecondSimplification


