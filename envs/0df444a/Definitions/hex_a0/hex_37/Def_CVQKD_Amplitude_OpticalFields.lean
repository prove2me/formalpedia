-- Prove2me | Definitions.hex_a0.hex_37.Def_CVQKD_Amplitude_OpticalFields
-- name    : CVQKD_Amplitude_OpticalFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:02.707628+00:00
-- url     : https://prove2.me/theorems/a0376e32-d2d6-58ca-90f5-e27a0b86fb71
-- title:
--   CVQKD Gaussian definitions for Amplitude / OpticalFields
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.OpticalFields` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Literal phase-aligned heterodyne amplitudes with ordinary-volume normalisation. Vector measurability is established before density identities are used to obtain square integrability. Specifically, it provides `acceptedAmplitude`, `acceptedAmplitude_density`, `acceptedAmplitude_mass_le`, `acceptedAmplitude_measurable_joint`, `acceptedAmplitude_memLp`, `componentAmplitude`, `componentAmplitude_density`, `componentAmplitude_measurable_joint`, `componentAmplitude_memLp_joint`, `continuous_heterodyneAmplitude`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.OpticalFields` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/OpticalFields.lean#L17-L119

import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_3c.hex_17.Def_CVQKD_Components_RetainedDensity_GaussExt
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

/-! Literal phase-aligned heterodyne amplitudes with ordinary-volume
normalisation. Vector measurability is established before density identities
are used to obtain square integrability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Components CVQKD.Resolution
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [MeasurableSpace X] {μ : Measure X}

theorem rankOne_smul_real (r : ℝ) (v : E) :
    rankOneHermitian (r • v) = r ^ 2 • rankOneHermitian v := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), rankOneHermitian_smul_complex]
  change ‖(r : ℂ)‖ ^ 2 • rankOneHermitian v = _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

def heterodyneAmplitude (n : ℕ) (ψ : EveSpace (Occupation (ABModes n)) E)
    (z : Records n) : E :=
  ((Real.pi ^ n)⁻¹ : ℝ) • eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ

def acceptedAmplitude (n : ℕ) (A : Set (Records n))
    (ψ : EveSpace (Occupation (ABModes n)) E) : Records n → E :=
  A.indicator (heterodyneAmplitude n ψ)

theorem heterodyneAmplitude_density (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) (z : Records n) :
    rankOneHermitian (heterodyneAmplitude n ψ z) = rawDensity n (rankOneHermitian ψ) z := by
  rw [heterodyneAmplitude, rankOne_smul_real, rawDensity, sandwichMap_rankOneHermitian]
  congr 1
  rw [← inv_pow, ← pow_mul, Nat.mul_comm n 2, inv_pow]

theorem acceptedAmplitude_density (n : ℕ) (A : Set (Records n))
    (ψ : EveSpace (Occupation (ABModes n)) E) (z : Records n) :
    rankOneHermitian (acceptedAmplitude n A ψ z) = acceptedDensity n A (rankOneHermitian ψ) z := by
  by_cases hz : z ∈ A
  · simp only [acceptedAmplitude, acceptedDensity, Set.indicator_of_mem hz,
      heterodyneAmplitude_density]
  · simp only [acceptedAmplitude, acceptedDensity, Set.indicator_of_notMem hz]
    apply norm_eq_zero.mp
    rw [rankOneHermitian_norm]
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem continuous_heterodyneAmplitude (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) : Continuous (heterodyneAmplitude n ψ) :=
  ((continuous_opticalBra_apply ψ).comp (continuous_recordAmplitude n)).const_smul _

theorem acceptedAmplitude_measurable_joint (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) {ψ : X → EveSpace (Occupation (ABModes n)) E}
    (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (fun p : X × Records n => acceptedAmplitude n A (ψ p.1) p.2)
      (μ.prod (recordMeasure n)) := by
  have hc : Continuous (fun p : EveSpace (Occupation (ABModes n)) E × Records n =>
      heterodyneAmplitude n p.1 p.2) :=
    (((continuous_opticalBra.comp (continuous_recordAmplitude n)).comp continuous_snd).clm_apply
      continuous_fst).const_smul _
  have hz : AEStronglyMeasurable (fun z : Records n => z) (recordMeasure n) :=
    continuous_id.aestronglyMeasurable
  have hm := hc.comp_aestronglyMeasurable (hψ.comp_fst.prodMk hz.comp_snd)
  convert hm.indicator (hA.preimage measurable_snd) using 1
  funext p
  by_cases hz : p.2 ∈ A
  · simp only [acceptedAmplitude, Set.indicator_of_mem hz,
      Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' A from hz)]
  · simp only [acceptedAmplitude, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' A from hz)]

theorem acceptedAmplitude_memLp [SeparableSpace E] (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    MemLp (acceptedAmplitude n A ψ) 2 (recordMeasure n) := by
  have hm : AEStronglyMeasurable (acceptedAmplitude n A ψ) (recordMeasure n) :=
    (continuous_heterodyneAmplitude n ψ).aestronglyMeasurable.indicator hA
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := traceCLM.integrable_comp (integrable_acceptedDensity n hA (rankOneHermitian ψ))
  change Integrable (fun z => realTrace (acceptedDensity n A (rankOneHermitian ψ) z))
    (recordMeasure n) at hi
  simpa only [← acceptedAmplitude_density, rankOneHermitian_trace] using hi

theorem acceptedAmplitude_mass_le [SeparableSpace E] (n : ℕ) {A : Set (Records n)} (hA : MeasurableSet A)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    (∫ z, ‖acceptedAmplitude n A ψ z‖ ^ 2 ∂recordMeasure n) ≤ ‖ψ‖ ^ 2 := by
  simpa only [← acceptedAmplitude_density, rankOneHermitian_trace, recordMeasure] using
    integral_acceptedDensity_trace_le n hA (rankOneHermitian_positive ψ)

def componentAmplitude (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix) :
    Records n → CanonicalCopy n := acceptedAmplitude n A (componentVector n Λ)

theorem componentAmplitude_density (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (z : Records n) : rankOneHermitian (componentAmplitude n A Λ z) = componentDensity n A Λ z := by
  rw [componentAmplitude, acceptedAmplitude_density, ← componentInput_eq_rankOne]
  rfl

theorem componentAmplitude_measurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2)
      ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) := by
  apply acceptedAmplitude_measurable_joint n hA
  exact (physicalEveEquiv n).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_fullCoherent n hn hη1)

theorem componentAmplitude_memLp_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    MemLp (fun p : ParameterMatrix × Records n => componentAmplitude n A p.1 p.2) 2
      ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (componentAmplitude_measurable_joint n hn hη1 hA)).mpr
  have hi := traceCLM.integrable_comp (componentDensity_integrable_joint n hn hη0 hη1 hA)
  change Integrable (fun p : ParameterMatrix × Records n => realTrace (componentDensity n A p.1 p.2))
    ((CVQKD.Operator.normalizedMeasure n η).prod (recordMeasure n)) at hi
  simpa only [← componentAmplitude_density, rankOneHermitian_trace] using hi

end CVQKD.Amplitude


