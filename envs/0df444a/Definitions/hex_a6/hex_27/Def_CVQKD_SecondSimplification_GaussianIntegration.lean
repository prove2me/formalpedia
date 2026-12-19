-- Prove2me | Definitions.hex_a6.hex_27.Def_CVQKD_SecondSimplification_GaussianIntegration
-- name    : CVQKD_SecondSimplification_GaussianIntegration
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:20:29.046673+00:00
-- url     : https://prove2.me/theorems/a627c863-c8ef-5025-aa18-597db6f44dbd
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / GaussianIntegration
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.GaussianIntegration` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The actual Gaussian marginals use ordinary trace-norm parameter integration. This adopts the integral route, retaining the already established aligned vector field and locally continuous CFC, rather than introducing a second regularity framework based on normalized conditional vectors. Specifically, it provides `bobConditional_measurable_bochner`, `bobConditional_measurable_joint_bochner`, `bobDensity_integrable_bochner`, `bobDensity_integrable_joint_bochner`, `conditionalFilter_measurable_bochner`, `conditionalFilter_measurable_joint_bochner`, `eveMarginal_measurable_bochner`, `lowerAmplitudeFilter_measurable_bochner`, `lowerThreshold_measurable` (9 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.GaussianIntegration` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/GaussianIntegration.lean#L18-L114

import Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_1c.hex_e8.Def_CVQKD_Parallel_ClippingAssembly_CFCFields
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

/-! The actual Gaussian marginals use ordinary trace-norm parameter
integration. This adopts the integral route, retaining the already established
aligned vector field and locally continuous CFC, rather than introducing a
second regularity framework based on normalized conditional vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

/-- Even before imposing physical normalization, Fubini supplies the actual
Bob-density integrability. No separate scalar Gaussian normalization is needed. -/
theorem bobDensity_integrable_bochner (n : ℕ) (Λ : ParameterMatrix) :
    Integrable (bobDensity n Λ) volume := by
  apply densityIntegral_integrable_right
    (f := fun z : Outcome n × Outcome n => componentDensity n Set.univ Λ (z.2,z.1))
  · exact (componentDensity_integrable_records n MeasurableSet.univ Λ).swap
  · exact Eventually.of_forall fun z => componentDensity_positive n Set.univ Λ (z.2,z.1)

theorem bobConditional_measurable_bochner (n : ℕ) (Λ : ParameterMatrix) :
    AEStronglyMeasurable (bobConditional n Λ) volume := by
  have hp : Measurable (gaussianDensity n (bobVariance Λ)) :=
    (measurable_gaussianDensity n).comp (measurable_const.prodMk measurable_id)
  exact hp.inv.aestronglyMeasurable.smul (bobDensity_integrable_bochner n Λ).aestronglyMeasurable

/-- Reassociate the parameter/Alice/Bob product once, then integrate Alice
in the complete trace-norm space. The density is the literal existing field. -/
theorem bobDensity_integrable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let ν := normalizedMeasure n η
  let := normalizedMeasure_probability n hn hη0 hη1
  have he := ((MeasurePreserving.id ν).prod
    (measurePreserving_swap (μ := (volume : Measure (Outcome n)))
      (ν := (volume : Measure (Outcome n))))).comp
      (measurePreserving_prodAssoc ν (volume : Measure (Outcome n)) volume)
  apply densityIntegral_integrable_right
    (f := fun p : (ParameterMatrix × Outcome n) × Outcome n =>
      componentDensity n Set.univ p.1.1 (p.2,p.1.2))
  · exact he.integrable_comp_of_integrable
      (componentDensity_integrable_joint n hn hη0 hη1 MeasurableSet.univ)
  · exact Eventually.of_forall fun p => componentDensity_positive n Set.univ p.1.1 (p.2,p.1.2)

theorem bobConditional_measurable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobConditional n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  have hm := (bobDensity_integrable_joint_bochner n hn hη0 hη1).aestronglyMeasurable
  have hp : Measurable (fun p : ParameterMatrix × Outcome n => gaussianDensity n (bobVariance p.1) p.2) :=
    (measurable_gaussianDensity n).comp ((actual_covariance_measurable.2.1.comp measurable_fst).prodMk measurable_snd)
  exact hp.inv.aestronglyMeasurable.smul hm

theorem eveMarginal_measurable_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η) := by
  apply densityIntegral_measurable_right
    (bobDensity_integrable_joint_bochner n hn hη0 hη1).aestronglyMeasurable
  · exact Eventually.of_forall (bobDensity_integrable_bochner n)
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
      Eventually.of_forall (bobDensity_positive n (by omega) Λ hΛ)

/-- The original lower threshold is measurable by its own two-factor formula;
this does not pull in the older padded conditional threshold as a pair field. -/
theorem lowerThreshold_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun Λ => actualLowerThreshold n Λ t) := by
  have h1 := actual_ratios_measurable.1
  have h2 := actual_ratios_measurable.2.1
  have hS : Measurable (fun Λ => ∑ j, thermalEntropy (actualThermalRatios Λ j)) := by
    simp only [Fin.sum_univ_two, actualThermalRatios, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (measurable_thermalEntropy.comp h1).add (measurable_thermalEntropy.comp h2)
  unfold actualLowerThreshold
  fun_prop

theorem lowerAmplitudeFilter_measurable_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (lowerAmplitudeFilter n t) (normalizedMeasure n η) :=
  clipping_F_measurable (lowerThreshold_measurable n t).aestronglyMeasurable
    (eveMarginal_measurable_bochner n hn hη0 hη1)
    (Eventually.of_forall fun _ => Real.exp_pos _)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_positive n (by omega) Λ hΛ)
    ((ae_parameter_posDef n hη1).mono fun Λ hΛ => eveMarginal_trace n (by omega) Λ hΛ)

theorem conditionalFilter_measurable_bochner (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {β : ℝ} (hβ : 0 < β) :
    AEStronglyMeasurable (fun y => upperClipFilter β (bobConditional n Λ y)) volume :=
  clipping_G_measurable aestronglyMeasurable_const (bobConditional_measurable_bochner n Λ)
    (Eventually.of_forall fun _ => hβ)
    (Eventually.of_forall (bobConditional_positive n hn Λ hΛ))
    (Eventually.of_forall (bobConditional_trace n hn Λ hΛ))

theorem conditionalFilter_measurable_joint_bochner (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {β : ParameterMatrix → ℝ}
    (hb : AEStronglyMeasurable β (normalizedMeasure n η))
    (hb0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < β Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      upperClipFilter (β p.1) (bobConditional n p.1 p.2))
      ((normalizedMeasure n η).prod volume) := by
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂(normalizedMeasure n η).prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  exact clipping_G_measurable hb.comp_fst
    (bobConditional_measurable_joint_bochner n hn hη0 hη1)
    (quasiMeasurePreserving_fst.ae hb0)
    (hΛ.mono fun p hp => bobConditional_positive n (by omega) p.1 hp p.2)
    (hΛ.mono fun p hp => bobConditional_trace n (by omega) p.1 hp p.2)

end CVQKD.SecondSimplification


