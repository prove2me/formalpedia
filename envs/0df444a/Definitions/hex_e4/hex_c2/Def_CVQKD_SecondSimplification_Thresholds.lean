-- Prove2me | Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
-- name    : CVQKD_SecondSimplification_Thresholds
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:12.298354+00:00
-- url     : https://prove2.me/theorems/e4c29f64-0e5d-5089-a50f-04fc47be5c1f
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / Thresholds
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.Thresholds` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. New names for the actual one-factor conditional threshold, exponent and disjoint-branch error. All v0.11 quantities remain unchanged. Specifically, it provides `conditionalThreshold`, `conditionalThreshold_measurable`, `conditional_filterLoss_le`, `conditional_large_weight_sum`, `exponent`, `threshold_ratio_eq`, `threshold_ratio_le`, `upperClipFilter_eq_one`, `upper_filterLoss_zero`, `weighted_conditional_loss_le` (10 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.Thresholds` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/Thresholds.lean#L15-L159

import Definitions.hex_b8.hex_73.Def_CVQKD_Amplitude_ReductionSharp
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_75.hex_89.Def_CVQKD_Components_ActualClippingLosses
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_b5.hex_cf.Def_CVQKD_Components_MarginalFields_GaussExt
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_75.hex_18.Def_CVQKD_Integration_ClippingLossBridge
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
import Definitions.hex_1c.hex_e8.Def_CVQKD_Parallel_ClippingAssembly_CFCFields
import Definitions.hex_77.hex_5d.Def_CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_08.hex_d5.Def_CVQKD_Parallel_Probability_ThermalClippingWeights
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_4a.hex_b6.Def_CVQKD_Parallel_Probability_ThermalProduct
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! New names for the actual one-factor conditional threshold, exponent and
disjoint-branch error.  All v0.11 quantities remain unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory Filter
namespace CVQKD.SecondSimplification
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Integration CVQKD.Amplitude CVQKD.Operator

def conditionalThreshold (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) : ℝ :=
  Real.exp (-n * thermalEntropy (conditionalRatio Λ) + Real.sqrt (2*n*t))

def exponent (n : ℕ) (chiBar t : ℝ) : ℝ :=
  n * chiBar + ((2 + Real.sqrt 2) * Real.sqrt (n*t) + t) / Real.log 2

section ThresholdBoundary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The upper filter is exactly the identity when beta is at least one on
a normalized positive state.  This covers the large-threshold boundary. -/
theorem upperClipFilter_eq_one {β : ℝ} (hβ : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    upperClipFilter β ρ = 1 := by
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hband := positiveContraction_spectrum (normalized_operator_mem_Icc hρ ht).1
    (normalized_operator_mem_Icc hρ ht).2
  change cfc (upperClipScalar β) (operator ρ) = 1
  calc
    _ = cfc (fun _ : ℝ => 1) (operator ρ) :=
      cfc_congr fun x hx => upperClipScalar_eq_one hb ((hband hx).2.trans hβ)
    _ = 1 := cfc_const_one (R := ℝ) (operator ρ) hρ.isSelfAdjoint

theorem upper_filterLoss_zero {β : ℝ} (hβ : 1 ≤ β)
    {ρ : HermitianTC H} (hρ : Positive ρ) (ht : realTrace ρ = 1) :
    filterLoss (upperClipFilter β ρ) ρ = 0 := by
  rw [upperClipFilter_eq_one hβ hρ ht]
  have hid : sandwichMap (1 : H →L[ℂ] H) ρ = ρ := by
    apply operator_injective
    change (1 : H →L[ℂ] H) ∘L operator ρ ∘L (1 : H →L[ℂ] H).adjoint = operator ρ
    rw [ContinuousLinearMap.adjoint_one]
    rfl
  rw [filterLoss, hid, sub_self]

end ThresholdBoundary

/-- Direct specialization to Fin n, with exactly one thermal factor per
copy.  The scalar theorem includes pure factors and zero spectral weights. -/
theorem conditional_large_weight_sum (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∑' k, if conditionalThreshold n Λ t < finiteConditionalWeight n Λ k
      then finiteConditionalWeight n Λ k else 0) ≤ Real.exp (-t) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r : Fin n → ℝ := fun _ => conditionalRatio Λ
  have h := thermal_large_weight_sum r (fun _ => conditionalRatio_nonneg Λ hΛ)
    (fun _ => conditionalRatio_lt_one Λ hΛ) ht
  have he : thermalProductEntropy r = n * thermalEntropy (conditionalRatio Λ) := by
    simp [thermalProductEntropy, r]
  rw [he, Fintype.card_fin] at h
  simpa only [conditionalThreshold, neg_mul, r, thermalRawProductWeight, finiteConditionalWeight] using h

/-- Actual conditional CFC loss, at the one-factor threshold, for every
unaccepted Bob record and every admissible parameter. -/
theorem conditional_filterLoss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n)
    {t : ℝ} (ht : 0 < t) :
    filterLoss (upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y))
      (bobConditional n Λ y) ≤ Real.exp (-t) := by
  by_cases hb : 1 ≤ conditionalThreshold n Λ t
  · rw [upper_filterLoss_zero hb (bobConditional_positive n hn Λ hΛ y)
      (bobConditional_trace n hn Λ hΛ y)]
    exact (Real.exp_pos _).le
  have hs := thermalRawProduct_event_summable (fun _ : Fin n => conditionalRatio Λ)
    (fun _ => conditionalRatio_nonneg Λ hΛ) (fun _ => conditionalRatio_lt_one Λ hΛ)
    (fun w => conditionalThreshold n Λ t < w)
  exact (upper_filterLoss_le_tail (bobConditional_positive n hn Λ hΛ y)
    (finiteConditionalWeight n Λ) (finiteConditionalWeight_nonneg n Λ hΛ)
    (bobConditional_clippingLosses n hn Λ hΛ y) (Real.exp_pos _) hs).trans
      (conditional_large_weight_sum n hn Λ hΛ ht)

theorem conditionalThreshold_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun Λ => conditionalThreshold n Λ t) := by
  have hSc := measurable_thermalEntropy.comp actual_ratios_measurable.2.2
  unfold conditionalThreshold
  fun_prop

/-- Weighted integrability precedes the scalar integration bound.  In
particular no normalized conditional state is integrated against bare volume. -/
theorem weighted_conditional_loss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∫ y, gaussianDensity n (bobVariance Λ) y *
      filterLoss (upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y))
        (bobConditional n Λ y)) ≤ Real.exp (-t) := by
  have hb : 0 < conditionalThreshold n Λ t := Real.exp_pos _
  have hs : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hG : AEStronglyMeasurable (fun y => upperClipFilter (conditionalThreshold n Λ t)
      (bobConditional n Λ y)) volume :=
    clipping_G_measurable aestronglyMeasurable_const
      (bobConditional_aestronglyMeasurable n hn Λ hΛ) (Eventually.of_forall fun _ => hb)
      (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
      (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))
  have hGn (y : Outcome n) : ‖upperClipFilter (conditionalThreshold n Λ t)
      (bobConditional n Λ y)‖ ≤ 1 :=
    positiveContraction_norm_le _ (clipping_G_contraction hb _).1 (clipping_G_contraction hb _).2
  have hi := weightedConditionalLoss_integrable n hn Λ hΛ hG hGn
  calc
    _ ≤ ∫ y, gaussianDensity n (bobVariance Λ) y * Real.exp (-t) := by
      apply integral_mono hi ((integrable_gaussianDensity n hs).mul_const _)
      intro y
      exact mul_le_mul_of_nonneg_left (conditional_filterLoss_le n hn Λ hΛ y ht)
        (gaussianDensity_nonneg n hs y)
    _ = Real.exp (-t) := by rw [integral_mul_const, integral_gaussianDensity n hs, one_mul]

/-- Exact threshold ratio, retaining the actual optical entropy identity. -/
theorem threshold_ratio_eq (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (t : ℝ) :
    conditionalThreshold n Λ t / actualLowerThreshold n Λ t =
      (2 : ℝ) ^ exponent n (componentCovarianceHolevoBits Λ) t := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := component_thermalEntropy_difference_schur Λ hΛ
  have hS : (∑ j, thermalEntropy (actualThermalRatios Λ j)) -
      thermalEntropy (conditionalRatio Λ) = componentCovarianceHolevoBits Λ * Real.log 2 := by
    apply (div_eq_iff hln.ne').mp
    simpa only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero,
      Matrix.cons_val_one, unconditionalFirstRatio, unconditionalSecondRatio, conditionalRatio] using hd
  rw [conditionalThreshold, actualLowerThreshold, ← Real.exp_sub,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.log 2 * exponent n (componentCovarianceHolevoBits Λ) t =
      n * componentCovarianceHolevoBits Λ * Real.log 2 +
        (2 + Real.sqrt 2) * Real.sqrt (n*t) + t := by
    unfold exponent
    field_simp
    ring
  rw [he, show 2 * (n : ℝ) * t = 2 * (n*t) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  nlinarith

theorem threshold_ratio_le (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (chiBar t : ℝ)
    (hchi : componentCovarianceHolevoBits Λ ≤ chiBar) :
    conditionalThreshold n Λ t / actualLowerThreshold n Λ t ≤ (2 : ℝ) ^ exponent n chiBar t := by
  rw [threshold_ratio_eq n Λ hΛ t]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold exponent
  linarith [mul_le_mul_of_nonneg_left hchi (Nat.cast_nonneg (α := ℝ) n)]

end CVQKD.SecondSimplification


