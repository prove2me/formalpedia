-- Prove2me | Definitions.hex_21.hex_af.Def_CVQKD_SecondSimplification_Certificate
-- name    : CVQKD_SecondSimplification_Certificate
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:46.218043+00:00
-- url     : https://prove2.me/theorems/21af0ad2-2148-52d5-bb9e-5d6f5de5eb16
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / Certificate
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.Certificate` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Complete actual Gaussian amplitude certificate with the original Eve reference, the averaged error, and one-factor conditional threshold. Specifically, it provides `filteredAmplitude`, `filteredAmplitude_accepted_density`, `filteredAmplitude_error`, `filteredAmplitude_memLp_joint`, `upperFilter`, `upperFilter_measurable_joint` (6 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.Certificate` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/Certificate.lean#L18-L112

import Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
import Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
import Definitions.hex_47.hex_8c.Def_CVQKD_Components_ClippingFunctions
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_08.hex_99.Def_CVQKD_Parallel_ClippingAssembly_ActualClipping
import Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
import Definitions.hex_77.hex_5d.Def_CVQKD_Parallel_ClippingAssembly_ClippingAlgebra
import Definitions.hex_8a.hex_c7.Def_CVQKD_Parallel_ClippingAssembly_JointFields
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_08.hex_f9.Def_CVQKD_SecondSimplification_AveragedAmplitude
import Definitions.hex_a6.hex_27.Def_CVQKD_SecondSimplification_GaussianIntegration
import Definitions.hex_40.hex_ef.Def_CVQKD_SecondSimplification_Reference
import Definitions.hex_e4.hex_c2.Def_CVQKD_SecondSimplification_Thresholds
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

/-! Complete actual Gaussian amplitude certificate with the original Eve
reference, the averaged error, and one-factor conditional threshold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Amplitude CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability ContinuousLinearMap

def upperFilter (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (y : Outcome n) :
    CanonicalCopy n →L[ℂ] CanonicalCopy n :=
  upperClipFilter (conditionalThreshold n Λ t) (bobConditional n Λ y)

def filteredAmplitude (n : ℕ) (t : ℝ) (Λ : ParameterMatrix) (z : Records n) :
    CanonicalCopy n :=
  lowerAmplitudeFilter n t Λ (upperFilter n t Λ z.2 (componentAmplitude n Set.univ Λ z))

theorem upperFilter_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => upperFilter n t p.1 p.2)
      ((normalizedMeasure n η).prod volume) :=
  conditionalFilter_measurable_joint_bochner n hn hη0 hη1
    (conditionalThreshold_measurable n t).aestronglyMeasurable
    (Eventually.of_forall (fun _ => Real.exp_pos _))

/-- Joint square integrability follows from the literal aligned vector field
and two bounded contractions, without constructing a reference or normalizer. -/
theorem filteredAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (t : ℝ) :
    MemLp (fun p : ParameterMatrix × Records n => filteredAmplitude n t p.1 p.2) 2
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hv := componentAmplitude_memLp_joint n hn hη0 hη1 (A := Set.univ) MeasurableSet.univ
  have hG : AEStronglyMeasurable
      (fun p : ParameterMatrix × Records n => upperFilter n t p.1 p.2.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) :=
    bobField_lift_measurable (upperFilter_measurable_joint n hn hη0 hη1 t)
  have hvG := memLp_apply_contraction hG hv (Eventually.of_forall fun p =>
    positiveContraction_norm_le _
      (clipping_G_contraction (show 0 < conditionalThreshold n p.1 t from Real.exp_pos _) _).1
      (clipping_G_contraction (show 0 < conditionalThreshold n p.1 t from Real.exp_pos _) _).2)
  exact memLp_apply_contraction (lowerAmplitudeFilter_measurable_bochner n hn hη0 hη1 t).comp_fst hvG
    (Eventually.of_forall fun p => positiveContraction_norm_le _
      (clipping_F_contraction (actualLowerThreshold n p.1 t) _).1
      (clipping_F_contraction (actualLowerThreshold n p.1 t) _).2)

/-- Literal accepted density identity; both honest records and the actual
aligned amplitude phases are preserved. -/
theorem filteredAmplitude_accepted_density (n : ℕ) (t : ℝ) (A : Set (Records n))
    (Λ : ParameterMatrix) (z : Records n) :
    rankOneHermitian (A.indicator (filteredAmplitude n t Λ) z) =
      continuousClippingWitness n A Λ (actualLowerThreshold n Λ t) (conditionalThreshold n Λ t) z := by
  rw [rankOne_indicator]
  change A.indicator (fun x => rankOneHermitian (filteredAmplitude n t Λ x)) z =
    A.indicator (fullWitness n Λ (lowerAmplitudeFilter n t Λ) (upperFilter n t Λ)) z
  refine congrFun (Set.indicator_congr (fun z _ => ?_)) z
  rw [show fullWitness n Λ (lowerAmplitudeFilter n t Λ) (upperFilter n t Λ) z =
      sandwichMap (lowerAmplitudeFilter n t Λ)
        (sandwichMap (upperFilter n t Λ z.2) (componentDensity n Set.univ Λ z)) from rfl,
    ← componentAmplitude_density, sandwichMap_rankOneHermitian, sandwichMap_rankOneHermitian]
  rfl

/-- The actual Gaussian filtered component has total squared-amplitude error
at most 2 exp(-t).  Commutation comes from its literal CFC definition. -/
theorem filteredAmplitude_error (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ} (ht : 0 < t) :
    MemLp (filteredAmplitude n t Λ) 2 (recordMeasure n) ∧
    (∫ z, ‖componentAmplitude n Set.univ Λ z - filteredAmplitude n t Λ z‖ ^ 2
      ∂recordMeasure n) ≤ 2 * Real.exp (-t) := by
  have hb : 0 < conditionalThreshold n Λ t := Real.exp_pos _
  have hF := clipping_F_contraction (actualLowerThreshold n Λ t) (operator (eveMarginal n Λ))
  have hG := fun y => clipping_G_contraction hb (operator (bobConditional n Λ y))
  have hGR (y : Outcome n) : Commute (upperFilter n t Λ y) (operator (bobConditional n Λ y)) :=
    (Commute.refl (operator (bobConditional n Λ y))).cfc_real _
  have h := actual_full_amplitude_error n hn Λ hΛ (lowerAmplitudeFilter n t Λ) hF.1 hF.2
    (conditionalFilter_measurable_bochner n hn Λ hΛ hb)
    (fun y => (hG y).1) (fun y => (hG y).2) hGR
    (fun y => (clipping_G_caps hb (bobConditional_positive n hn Λ hΛ y)).1)
    (actual_eve_lower_filterLoss_le n hn Λ hΛ ht)
    (weighted_conditional_loss_le n hn Λ hΛ ht)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  ring

end CVQKD.SecondSimplification


