-- Prove2me | Definitions.hex_23.hex_70.Def_CVQKD_V035Parallel_Gaussian_ComponentError
-- name    : CVQKD_V035Parallel_Gaussian_ComponentError
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:19.766733+00:00
-- url     : https://prove2.me/theorems/237073c9-d1e0-5d19-8fde-a202e3c5c32c
-- title:
--   CVQKD Gaussian definitions for V035Parallel / Gaussian / ComponentError
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.V035Parallel.Gaussian.ComponentError` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. # Pointwise v0.35 Gaussian component error This leaf records the two *different* analytic branches behind the maximum in Appendix `proof-02-gaussian`, Lemma `gaussian-component`. For a retained optical parameter, the already proved ordered-filter disturbance is at most `2 exp (-t)`. For an excluded optical parameter, the witness is zero and its squared error is exactly the unnormalised accepted mass under the actual optical record law; the proved quadratic lower tail bounds this mass by `exp (-u)`. All results are pointwise in every admissible original optical parameter. There is no almost-everywhere exceptional parameter set, no assumed Gaussian law, no independence premise and no normalized accepted state. Specifically, it provides `selectedAmplitude_error_ae`, `selectedAmplitude_error_excluded`, `selectedAmplitude_error_excluded_eq_mass`, `selectedAmplitude_error_pointwise`, `selectedAmplitude_error_retained` (5 declarations in total).
--
--   Mathematically, these definitions belong to the v0.35/v0.36 parallel optical measurement and classical extraction interfaces layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.V035Parallel.Gaussian.ComponentError` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035Parallel/Gaussian/ComponentError.lean#L27-L107

import Definitions.hex_59.hex_0b.Def_CVQKD_Amplitude_ClippingEstimate
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_26.hex_14.Def_CVQKD_HolevoScore_Concentration
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_6e.hex_c9.Def_CVQKD_Parallel_ClippingAssembly_Defaults
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_b1.hex_9d.Def_CVQKD_Parallel_Probability_RecordLaw
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_21.hex_af.Def_CVQKD_SecondSimplification_Certificate
import Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef

/-!
# Pointwise v0.35 Gaussian component error

This leaf records the two *different* analytic branches behind the maximum in
Appendix `proof-02-gaussian`, Lemma `gaussian-component`.  For a retained optical
parameter, the already proved ordered-filter disturbance is at most `2 exp (-t)`.
For an excluded optical parameter, the witness is zero and its squared error is
exactly the unnormalised accepted mass under the actual optical record law; the
proved quadratic lower tail bounds this mass by `exp (-u)`.

All results are pointwise in every admissible original optical parameter.  There
is no almost-everywhere exceptional parameter set, no assumed Gaussian law, no
independence premise and no normalized accepted state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.V035Parallel.Gaussian
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Integration CVQKD.Operator CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

/-- The retained branch uses the actual ordered-filter estimate and restriction
of its squared error to the unchanged acceptance event. -/
theorem selectedAmplitude_error_retained
    (M : Score) (n : ℕ) (hn : 0 < n) (t u A B tau : ℝ)
    (ht : 0 < t) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hin : componentParameters Λ ∈ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      2 * Real.exp (-t) := by
  have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t)
      (conditionalThreshold n Λ t) :=
    ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
  obtain ⟨hw, he⟩ := filteredAmplitude_error n hn Λ hΛ ht
  have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
  have h := indicator_sq_error_integral_le (M.measurableSet_acceptance n A B tau) hv₀ hw
  have heq : componentAmplitude n (M.acceptance n A B tau) Λ =
      (M.acceptance n A B tau).indicator (componentAmplitude n Set.univ Λ) := by
    simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
  simp only [CVQKD.HolevoScore.selectedAmplitude, if_pos hin, if_pos hv, heq]
  exact h.trans he

/-- On an excluded component, the squared amplitude error is *exactly* the
actual accepted probability, before any upper bound or normalization. -/
theorem selectedAmplitude_error_excluded_eq_mass
    (M : Score) (n : ℕ) (hn : 0 < n) (t u A B tau : ℝ)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) =
      (actualRecordLaw n Λ).real (M.acceptance n A B tau) := by
  simp only [CVQKD.HolevoScore.selectedAmplitude, if_neg hout, sub_zero]
  rw [actualRecordLaw_real_eq_acceptedTrace n hn Λ hΛ (M.measurableSet_acceptance n A B tau)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← componentAmplitude_density, rankOneHermitian_trace]

/-- The excluded branch is discharged by the actual optical quadratic-score
lower tail.  In particular there is no six-statistic union factor. -/
theorem selectedAmplitude_error_excluded
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) (t u A B tau : ℝ) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (hout : componentParameters Λ ∉ M.region n u tau) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      Real.exp (-u) := by
  have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  rw [selectedAmplitude_error_excluded_eq_mass M n hn t u A B tau Λ hΛ hout]
  exact M.actual_false_acceptance hM hne n hu hun A B tau Λ hΛ hout

/-- The component-error maximum is a genuine case split on the physical
confidence region, combining filtered disturbance and actual exclusion mass.
The statement is pointwise in every original admissible optical parameter. -/
theorem selectedAmplitude_error_pointwise
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) (t u A B tau : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
      CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
      max (2 * Real.exp (-t)) (Real.exp (-u)) := by
  by_cases hin : componentParameters Λ ∈ M.region n u tau
  · have hn : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
    exact (selectedAmplitude_error_retained M n hn t u A B tau ht Λ hΛ hin).trans
      (le_max_left _ _)
  · exact (selectedAmplitude_error_excluded M hM hne n t u A B tau hu hun Λ hΛ hin).trans
      (le_max_right _ _)

/-- The pointwise estimate gives the existing averaged certificate interface,
with the original normalized Gaussian parameter measure and its full support. -/
theorem selectedAmplitude_error_ae
    (M : Score) (hM : M.psd) (hne : 0 < M.mA + M.mB)
    (n : ℕ) {η : ℝ} (hη1 : η < 1) (t u A B tau : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
        CVQKD.HolevoScore.selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤
        CVQKD.HolevoScore.componentError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  exact selectedAmplitude_error_pointwise M hM hne n t u A B tau ht hu hun Λ hΛ

end CVQKD.V035Parallel.Gaussian


