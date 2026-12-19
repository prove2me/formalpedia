-- Prove2me | Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
-- name    : CVQKD_Heterodyne_Density_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:55.091566+00:00
-- url     : https://prove2.me/theorems/2418a5a4-eb6f-5f6a-a46a-b3ddf73aa108
-- title:
--   CVQKD Gaussian definitions for Heterodyne / Density (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.Density` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Heterodyne_Density` with the additional declarations required specifically by the Gaussian-modulation proof. The literal ordinary heterodyne output density, retaining the entire Eve Hilbert space and both honest continuous records. Acceptance is subnormalized. Specifically, it provides `acceptedDensity_trace_le`, `integral_acceptedDensity_trace_le`, `integral_rawDensity_trace` (3 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.Density` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Heterodyne/Density.lean#L260-L311

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The literal ordinary heterodyne output density, retaining the entire Eve
Hilbert space and both honest continuous records. Acceptance is subnormalized. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable [SeparableSpace E]

/-- The actual heterodyne density has exactly the input trace. -/
theorem integral_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫ z, realTrace (rawDensity n ρ z) ∂volume.prod volume) = realTrace ρ := by
  have h := lintegral_rawDensity_trace n hρ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rawDensity_trace n hρ)
    (Eventually.of_forall (fun z => (rawDensity_positive n hρ z).trace_nonneg))] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg
    (fun z => (rawDensity_positive n hρ z).trace_nonneg)),
    ENNReal.toReal_ofReal hρ.trace_nonneg] using hh

omit [SeparableSpace E] in
theorem acceptedDensity_trace_le (n : ℕ) (A : Set (Outcome n × Outcome n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) :
    realTrace (acceptedDensity n A ρ z) ≤ realTrace (rawDensity n ρ z) := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, le_refl]
  · simpa only [acceptedDensity, Set.indicator_of_notMem hz, map_zero] using
      (rawDensity_positive n hρ z).trace_nonneg

/-- Acceptance can only reduce the original mass, with no normalization step. -/
theorem integral_acceptedDensity_trace_le (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫ z, realTrace (acceptedDensity n A ρ z) ∂volume.prod volume) ≤ realTrace ρ := by
  rw [← integral_rawDensity_trace n hρ]
  exact integral_mono ((traceCLM (H := E)).integrable_comp (integrable_acceptedDensity n hA ρ))
    (integrable_rawDensity_trace n hρ) (acceptedDensity_trace_le n A hρ)

end CVQKD.Heterodyne


