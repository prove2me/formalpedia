-- Prove2me | Definitions.hex_b1.hex_9d.Def_CVQKD_Parallel_Probability_RecordLaw
-- name    : CVQKD_Parallel_Probability_RecordLaw
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:35.564972+00:00
-- url     : https://prove2.me/theorems/b19da756-b9cf-52f3-b364-96f57c90ced0
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / RecordLaw
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.RecordLaw` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The probability law is defined by tracing the original unaccepted component against the original record measure. Its Gaussian density is a proved identity. Specifically, it provides `actualRecordLaw`, `actualRecordLaw_eq_classical`, `actualRecordLaw_probability`, `actualRecordLaw_real_eq_acceptedTrace`, `continuous_classicalDensity_records`, `integrable_actualRecordLaw_iff`, `integral_actualRecordLaw` (7 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.RecordLaw` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/RecordLaw.lean#L14-L96

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_4e.hex_0b.Def_CVQKD_Components_ClassicalGaussian_GaussExt
import Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3c.hex_17.Def_CVQKD_Components_RetainedDensity_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The probability law is defined by tracing the original unaccepted component
against the original record measure. Its Gaussian density is a proved identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- The actual record law, before acceptance and without renormalization. -/
def actualRecordLaw (n : ℕ) (Λ : ParameterMatrix) : Measure (Records n) :=
  (recordMeasure n).withDensity
    (fun z => ENNReal.ofReal (realTrace (componentDensity n Set.univ Λ z)))

/-- Gaussian density identification follows from the original optical trace theorem. -/
theorem actualRecordLaw_eq_classical (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    actualRecordLaw n Λ = (recordMeasure n).withDensity
      (fun z => ENNReal.ofReal (classicalDensity n Λ z)) := by
  unfold actualRecordLaw
  simp_rw [componentDensity_trace_eq_classicalDensity n hn Λ hΛ]

theorem continuous_classicalDensity_records (n : ℕ) (Λ : ParameterMatrix) :
    Continuous (classicalDensity n Λ) := by
  unfold classicalDensity gaussianDensity
  fun_prop

/-- Normalization of the actual law under only the original component premise. -/
theorem actualRecordLaw_probability (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : IsProbabilityMeasure (actualRecordLaw n Λ) := by
  have hi : Integrable (classicalDensity n Λ) (recordMeasure n) := by
    have h := traceCLM.integrable_comp
      (componentDensity_integrable_records n MeasurableSet.univ Λ)
    change Integrable (fun z => realTrace (componentDensity n Set.univ Λ z)) (recordMeasure n) at h
    simpa only [componentDensity_trace_eq_classicalDensity n hn Λ hΛ] using h
  have hnorm : (∫ z, classicalDensity n Λ z ∂recordMeasure n) = 1 := by
    simpa only [componentDensity_trace_eq_classicalDensity n hn Λ hΛ] using
      componentDensity_univ_integral_trace n hn Λ hΛ
  constructor
  rw [actualRecordLaw_eq_classical n hn Λ hΛ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun z => (classicalDensity_positive n Λ hΛ z).le)),
    hnorm, ENNReal.ofReal_one]

/-- The exact change between law integrability and the original trace-density integral. -/
theorem integrable_actualRecordLaw_iff (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℝ) :
    Integrable f (actualRecordLaw n Λ) ↔
      Integrable (fun z => f z * classicalDensity n Λ z) (recordMeasure n) := by
  rw [actualRecordLaw_eq_classical n hn Λ hΛ]
  have h := integrable_withDensity_iff_integrable_smul'
    (continuous_classicalDensity_records n Λ).measurable.ennreal_ofReal
    (ae_of_all (recordMeasure n) (fun z => ENNReal.ofReal_lt_top)) (g := f)
  simpa only [ENNReal.toReal_ofReal (classicalDensity_positive n Λ hΛ _).le,
    smul_eq_mul, mul_comm] using h

/-- Integrating against the actual law retains the literal original record measure. -/
theorem integral_actualRecordLaw (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (f : Records n → ℝ) :
    (∫ z, f z ∂actualRecordLaw n Λ) =
      ∫ z, f z * classicalDensity n Λ z ∂recordMeasure n := by
  rw [actualRecordLaw_eq_classical n hn Λ hΛ]
  have h := integral_withDensity_eq_integral_toReal_smul
    (continuous_classicalDensity_records n Λ).measurable.ennreal_ofReal
    (ae_of_all (recordMeasure n) (fun z => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal (classicalDensity_positive n Λ hΛ _).le,
    smul_eq_mul, mul_comm] using h

/-- Actual passing probability is exactly the trace mass of the original accepted
component density. The accepted state is not normalized. -/
theorem actualRecordLaw_real_eq_acceptedTrace (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {A : Set (Records n)} (hA : MeasurableSet A) :
    (actualRecordLaw n Λ).real A =
      ∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n := by
  classical
  calc
    _ = ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂actualRecordLaw n Λ := by
      rw [integral_indicator hA]
      simp
    _ = ∫ z, A.indicator (fun _ => (1 : ℝ)) z * classicalDensity n Λ z
        ∂recordMeasure n := integral_actualRecordLaw n hn Λ hΛ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      have h := componentDensity_trace_eq_classicalDensity n hn Λ hΛ z
      by_cases hz : z ∈ A
      · simpa only [Set.indicator_of_mem hz, one_mul, componentDensity, acceptedDensity,
          Set.indicator_of_mem hz, Set.indicator_univ] using h.symm
      · simp only [zero_mul, componentDensity, acceptedDensity,
          Set.indicator_of_notMem hz, map_zero]

end CVQKD.Parallel.Probability


