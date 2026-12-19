-- Prove2me | Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
-- name    : CVQKD_Integration_ThresholdFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:19:17.700728+00:00
-- url     : https://prove2.me/theorems/851ba9f4-b36c-5ea3-8f6f-e85e6d1adefa
-- title:
--   CVQKD Gaussian definitions for Integration / ThresholdFields
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Integration.ThresholdFields` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Measurable physical thresholds and the exact original domination exponent. All definitions use total scalar functions; no exceptional covariance is logged. Specifically, it provides `actualLowerThreshold_le_one`, `actual_ratios_measurable`, `measurable_thermalEntropy` (3 declarations in total).
--
--   Mathematically, these definitions belong to the full-record optical/classical witness integration and measurability bridges layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Integration.ThresholdFields` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Integration/ThresholdFields.lean#L33-L71

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_6e.hex_c9.Def_CVQKD_Parallel_ClippingAssembly_Defaults
import Definitions.hex_5a.hex_23.Def_CVQKD_Parallel_Probability_ConfidenceTopology
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable

/-! Measurable physical thresholds and the exact original domination exponent.
All definitions use total scalar functions; no exceptional covariance is logged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
namespace CVQKD.Integration
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

theorem measurable_thermalEntropy : Measurable thermalEntropy := by
  unfold thermalEntropy
  fun_prop

theorem actual_ratios_measurable :
    Measurable unconditionalFirstRatio ∧ Measurable unconditionalSecondRatio ∧
      Measurable conditionalRatio := by
  obtain ⟨ha,hb,hc⟩ := actual_covariance_measurable
  have hA : Measurable quantumA := by unfold quantumA; fun_prop
  have hB : Measurable quantumB := by unfold quantumB; fun_prop
  have hC : Measurable correlationAmplitude := by unfold correlationAmplitude; fun_prop
  have hD : Measurable spectralDiscriminant := by unfold spectralDiscriminant; fun_prop
  constructor
  · unfold unconditionalFirstRatio thermalRatio symplecticFirst; fun_prop
  constructor
  · unfold unconditionalSecondRatio thermalRatio symplecticSecond; fun_prop
  · unfold conditionalRatio schurVariance; fun_prop

theorem actualLowerThreshold_le_one (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ} (ht : 0 < t) :
    actualLowerThreshold n Λ t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hS : 0 ≤ ∑ j, thermalEntropy (actualThermalRatios Λ j) :=
    Finset.sum_nonneg (fun j _ => thermalEntropy_nonneg
      (actualThermalRatios_nonneg Λ hΛ j) (actualThermalRatios_lt_one Λ hΛ j))
  have hnS := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hS
  nlinarith [Real.sqrt_nonneg ((n : ℝ)*t)]

end CVQKD.Integration


