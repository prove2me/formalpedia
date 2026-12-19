-- Prove2me | Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
-- name    : CVQKD_Amplitude_Fields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:05.757599+00:00
-- url     : https://prove2.me/theorems/efb68af3-6bb3-5eb1-b0e0-6a1cf0a75603
-- title:
--   CVQKD Gaussian definitions for Amplitude / Fields
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.Fields` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Hilbert-vector fields, global radial correction and the unhalved rank-one distance. No completeness of a trace-class subtype is used. Specifically, it provides `fieldScale`, `fieldScale_le_one`, `fieldScale_nonneg`, `integrable_rankOne_field`, `radial_norm_le_one` (5 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.Fields` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Fields.lean#L30-L103

import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

theorem radial_norm_le_one (w : H) : ‖(max 1 ‖w‖)⁻¹ • w‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_inv_mul]
  exact (div_le_one hpos).mpr (le_max_right _ _)

def fieldScale (f : X → H) (μ : Measure X) : ℝ :=
  (max 1 (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)))⁻¹

omit [InnerProductSpace ℂ H] in
theorem fieldScale_nonneg (f : X → H) : 0 ≤ fieldScale f μ := by
  unfold fieldScale
  exact inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))

omit [InnerProductSpace ℂ H] in
theorem fieldScale_le_one (f : X → H) : fieldScale f μ ≤ 1 := by
  unfold fieldScale
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

variable [CompleteSpace H]

theorem integrable_rankOne_field {f : X → H} (hf : MemLp f 2 μ) :
    Integrable (fun x => rankOneHermitian (f x)) μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  apply hi.mono' (continuous_rankOneHermitian.comp_aestronglyMeasurable hf.1)
  exact Eventually.of_forall (fun x => by simp only [rankOneHermitian_norm, le_refl])

end CVQKD.Amplitude


