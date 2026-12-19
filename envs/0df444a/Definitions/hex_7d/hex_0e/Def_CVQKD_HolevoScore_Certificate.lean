-- Prove2me | Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
-- name    : CVQKD_HolevoScore_Certificate
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:57.316828+00:00
-- url     : https://prove2.me/theorems/7d0ee18f-75e7-5889-aa34-e408f84270ba
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Certificate
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Certificate` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Complete actual Gaussian amplitude certificate with the original Eve reference, the averaged error, and one-factor conditional threshold. Specifically, it provides `actualCertificates`, `componentError`, `selectedAmplitude`, `selectedAmplitude_domination`, `selectedAmplitude_error`, `selectedAmplitude_memLp_joint` (6 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Certificate` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Certificate.lean#L22-L122

import Definitions.hex_54.hex_9e.Def_CVQKD_Amplitude_Certificate
import Definitions.hex_59.hex_0b.Def_CVQKD_Amplitude_ClippingEstimate
import Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_26.hex_14.Def_CVQKD_HolevoScore_Concentration
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_08.hex_99.Def_CVQKD_Parallel_ClippingAssembly_ActualClipping
import Definitions.hex_6e.hex_c9.Def_CVQKD_Parallel_ClippingAssembly_Defaults
import Definitions.hex_a8.hex_f5.Def_CVQKD_Parallel_Probability_Confidence
import Definitions.hex_5a.hex_23.Def_CVQKD_Parallel_Probability_ConfidenceTopology
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_08.hex_f9.Def_CVQKD_SecondSimplification_AveragedAmplitude
import Definitions.hex_21.hex_af.Def_CVQKD_SecondSimplification_Certificate
import Definitions.hex_a6.hex_27.Def_CVQKD_SecondSimplification_GaussianIntegration
import Definitions.hex_40.hex_ef.Def_CVQKD_SecondSimplification_Reference
import Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable

/-! Complete actual Gaussian amplitude certificate with the original Eve
reference, the averaged error, and one-factor conditional threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.HolevoScore
open CVQKD.SecondSimplification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

variable (M : Score)

def componentError (t u : ℝ) : ℝ := max (2 * Real.exp (-t)) (Real.exp (-u))

def selectedAmplitude (n : ℕ) (t u : ℝ) (A B tau : ℝ)
    (Λ : ParameterMatrix) (z : Records n) : CanonicalCopy n :=
  if componentParameters Λ ∈ M.region n u tau then
    if clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) then
      (M.acceptance n A B tau).indicator (filteredAmplitude n t Λ) z
    else 0
  else 0

theorem selectedAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t u : ℝ) (A B tau : ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => selectedAmplitude M n t u A B tau p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  have hv : MeasurableSet {p : ParameterMatrix × Records n |
      clippingAdmissible p.1 (actualLowerThreshold n p.1 t) (conditionalThreshold n p.1 t)} :=
    (clippingAdmissible_measurable (lowerThreshold_measurable n t)
      (conditionalThreshold_measurable n t)).preimage measurable_fst
  have hc : MeasurableSet {p : ParameterMatrix × Records n |
      componentParameters p.1 ∈ M.region n u tau} :=
    ((M.measurableSet_region n u tau).preimage measurable_componentParameters).preimage measurable_fst
  exact (((filteredAmplitude_memLp_joint n hn hη0 hη1 t).indicator
    ((M.measurableSet_acceptance n A B tau).preimage measurable_snd)).indicator hv).indicator hc

theorem selectedAmplitude_error (hM : M.psd) (hne : 0 < M.mA+M.mB) (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u : ℝ) (ht : 0 < t) (hu : 0 < u) (hun : u < (n : ℝ) / 2)
    (A B tau : ℝ) :
    ∀ᵐ Λ ∂normalizedMeasure n η,
      (∫ z, ‖componentAmplitude n (M.acceptance n A B tau) Λ z -
        selectedAmplitude M n t u A B tau Λ z‖ ^ 2 ∂recordMeasure n) ≤ componentError t u := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  by_cases hconf : componentParameters Λ ∈ M.region n u tau
  · have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
      ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
    obtain ⟨hw, he⟩ := filteredAmplitude_error n (by omega) Λ hΛ ht
    have hv₀ := acceptedAmplitude_memLp n MeasurableSet.univ (componentVector n Λ)
    have h := indicator_sq_error_integral_le (M.measurableSet_acceptance n A B tau) hv₀ hw
    have heq : componentAmplitude n (M.acceptance n A B tau) Λ =
        (M.acceptance n A B tau).indicator (componentAmplitude n Set.univ Λ) := by
      simp only [componentAmplitude, acceptedAmplitude, Set.indicator_univ]
    simp only [selectedAmplitude, if_pos hconf, if_pos hv, heq]
    exact (h.trans he).trans (le_max_left _ _)
  · have he := M.actual_accepted_trace_bound hM hne n hu hun A B tau Λ hΛ hconf
    simp only [selectedAmplitude, if_neg hconf, sub_zero]
    have heq (z : Records n) : ‖componentAmplitude n (M.acceptance n A B tau) Λ z‖ ^ 2 =
        realTrace (componentDensity n (M.acceptance n A B tau) Λ z) := by
      rw [← componentAmplitude_density, rankOneHermitian_trace]
    simp only [heq]
    exact he.trans (le_max_right _ _)

theorem selectedAmplitude_domination (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1)
    (t u chiBar : ℝ) (ht : 0 < t) (A B tau : ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ M.region n u tau → componentCovarianceHolevoBits Λ ≤ chiBar) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => rankOneHermitian (selectedAmplitude M n t u A B tau Λ (x,y))) volume) ≤
        ((2 : ℝ) ^ exponent n chiBar t * gaussianDensity n (bobVariance Λ) y) •
          operator (eveMarginal n Λ) := by
  filter_upwards [ae_parameter_posDef n hη1] with Λ hΛ
  apply Eventually.of_forall
  intro y
  have hv : clippingAdmissible Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) :=
    ⟨hΛ, Real.exp_pos _, actualLowerThreshold_le_one n Λ hΛ ht, Real.exp_pos _⟩
  have hg := gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  have href : 0 ≤ operator (eveMarginal n Λ) :=
    (nonneg_iff_isPositive _).mpr (eveMarginal_positive n (by omega) Λ hΛ)
  by_cases hconf : componentParameters Λ ∈ M.region n u tau
  · simp only [selectedAmplitude, if_pos hconf, if_pos hv, filteredAmplitude_accepted_density]
    have hd := actual_filtered_marginal_domination n (by omega) (M.measurableSet_acceptance n A B tau)
      Λ hΛ (show 0 < actualLowerThreshold n Λ t from Real.exp_pos _)
      (show 0 < conditionalThreshold n Λ t from Real.exp_pos _) y
    exact hd.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (threshold_ratio_le n Λ hΛ chiBar t (hchi Λ hΛ hconf)) hg) href)
  · simp only [selectedAmplitude, if_neg hconf, rankOne_zero, densityIntegral_zero, map_zero]
    exact smul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hg) href

def actualCertificates (hM : M.psd) (hne : 0 < M.mA+M.mB) (n : ℕ) (hn : 4 ≤ n) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (t u chiBar : ℝ) (ht : 0 < t)
    (hu : 0 < u) (hun : u < (n : ℝ) / 2) (A B tau : ℝ)
    (hchi : ∀ Λ : ParameterMatrix, (1 - Λ * Λ.conjTranspose).PosDef →
      componentParameters Λ ∈ M.region n u tau → componentCovarianceHolevoBits Λ ≤ chiBar) :
    AmplitudeCertificates n η (M.acceptance n A B tau)
      (componentError t u) (exponent n chiBar t) where
  witness := selectedAmplitude M n t u A B tau
  reference := eveMarginal n
  width := bobVariance
  witness_memLp := selectedAmplitude_memLp_joint M n hn hη0 hη1 t u A B tau
  witness_support := by
    intro Λ z hz
    unfold selectedAmplitude
    split_ifs <;> simp only [Set.indicator_of_notMem hz]
  reference_measurable := eveMarginal_measurable_bochner n hn hη0 hη1
  reference_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_positive n (by omega) Λ hΛ
  reference_trace := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    eveMarginal_trace n (by omega) Λ hΛ
  width_measurable := actual_covariance_measurable.2.1
  width_positive := (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
    lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  component_error := selectedAmplitude_error M hM hne n hn hη1 t u ht hu hun A B tau
  component_domination := selectedAmplitude_domination M n hn hη1 t u chiBar ht A B tau hchi

end CVQKD.HolevoScore


