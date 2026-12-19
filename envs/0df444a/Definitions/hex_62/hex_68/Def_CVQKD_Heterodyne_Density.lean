-- Prove2me | Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
-- name    : CVQKD_Heterodyne_Density
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:59.515276+00:00
-- url     : https://prove2.me/theorems/6268dbd5-693d-5911-9949-15dec67326cb
-- title:
--   CVQKD definitions for Heterodyne / Density
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.Density` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal ordinary heterodyne output density, retaining the entire Eve Hilbert space and both honest continuous records. Acceptance is subnormalized. Specifically, it provides `acceptedDensity`, `acceptedDensity_positive`, `acceptedDensity_sub`, `continuous_rawDensity`, `integrable_acceptedDensity`, `integrable_rawDensity`, `integrable_rawDensity_of_positive`, `integrable_rawDensity_trace`, `lintegral_rawDensity_trace`, `rawDensity`, and 7 further auxiliary declarations (17 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.Density` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Density.lean#L19-L292

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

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

/-- Ordinary-volume heterodyne density, with the literal retained optical bra. -/
def rawDensity (n : ℕ) (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (z : Outcome n × Outcome n) : HermitianTC E :=
  ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
    sandwichMap (eveBra (opticalCoherent (recordAmplitude n z.1 z.2))) ρ

/-- Acceptance keeps its probability mass; the accepted operator is not renormalized. -/
def acceptedDensity (n : ℕ) (A : Set (Outcome n × Outcome n))
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Outcome n × Outcome n → HermitianTC E := A.indicator (rawDensity n ρ)

/-- At a fixed record the density is a bounded positive real linear map. -/
def rawDensityCLM (n : ℕ) (z : Outcome n × Outcome n) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) →L[ℝ] HermitianTC E :=
  ((Real.pi ^ (2 * n))⁻¹ : ℝ) •
    sandwichCLM (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))

@[simp] theorem rawDensityCLM_apply (n : ℕ) (z : Outcome n × Outcome n)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    rawDensityCLM n z ρ = rawDensity n ρ z := rfl

@[simp] theorem rawDensity_add (n : ℕ)
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (ρ + σ) z = rawDensity n ρ z + rawDensity n σ z :=
  (rawDensityCLM n z).map_add ρ σ

@[simp] theorem rawDensity_sub (n : ℕ)
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (ρ - σ) z = rawDensity n ρ z - rawDensity n σ z :=
  (rawDensityCLM n z).map_sub ρ σ

@[simp] theorem rawDensity_smul (n : ℕ) (c : ℝ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    rawDensity n (c • ρ) z = c • rawDensity n ρ z :=
  (rawDensityCLM n z).map_smul c ρ

@[simp] theorem acceptedDensity_sub (n : ℕ) (A : Set (Outcome n × Outcome n))
    (ρ σ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Outcome n × Outcome n) :
    acceptedDensity n A (ρ - σ) z = acceptedDensity n A ρ z - acceptedDensity n A σ z := by
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz, rawDensity_sub]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, sub_self]

theorem rawDensity_positive (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) : Positive (rawDensity n ρ z) :=
  (sandwichMap_positive _ hρ).smul (by positivity)

theorem acceptedDensity_positive (n : ℕ) (A : Set (Outcome n × Outcome n))
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ)
    (z : Outcome n × Outcome n) : Positive (acceptedDensity n A ρ z) := by
  by_cases hz : z ∈ A
  · simpa only [acceptedDensity, Set.indicator_of_mem hz] using rawDensity_positive n hρ z
  · simpa only [acceptedDensity, Set.indicator_of_notMem hz] using positive_zero (H := E)

/-- Continuity is in the genuine Hermitian trace norm on the retained output. -/
theorem continuous_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Continuous (rawDensity n ρ) :=
  ((continuous_sandwichMap ρ).comp
    (continuous_opticalBra.comp (continuous_recordAmplitude n))).const_smul
      ((Real.pi ^ (2 * n))⁻¹ : ℝ)

theorem stronglyMeasurable_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    StronglyMeasurable (rawDensity n ρ) := (continuous_rawDensity n ρ).stronglyMeasurable

variable [SeparableSpace E]

/-- Full retained-state normalization, proved by square-root columns and scalar
Tonelli. No operator-valued integral of coherent projectors is used. -/
theorem lintegral_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    (∫⁻ z : Outcome n × Outcome n, ENNReal.ofReal (realTrace (rawDensity n ρ z))
      ∂volume.prod volume) = ENNReal.ofReal (realTrace ρ) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ)
    (E := EveSpace (Occupation (ABModes n)) E)
  let v : κ → EveSpace (Occupation (ABModes n)) E := fun i => CFC.sqrt (operator ρ) (b i)
  let s : Set κ := Function.support (fun i => ‖v i‖ ^ 2)
  have hs : s.Countable := (positive_hasSum_sqrt_columns b hρ).summable.countable_support
  let : Countable s := hs.to_subtype
  have hzero {i : κ} (hi : i ∉ s) : v i = 0 := by
    have hh : ‖v i‖ ^ 2 = 0 := by simpa only [s, Function.mem_support, not_not] using hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  have hcolumns : HasSum (fun i : s => ‖v i‖ ^ 2) (realTrace ρ) :=
    (hasSum_subtype_iff_of_support_subset (by exact Set.Subset.rfl)).mpr
      (positive_hasSum_sqrt_columns b hρ)
  have hfield (z : Outcome n × Outcome n) :
      HasSum (fun i : s => (Real.pi ^ (2 * n))⁻¹ *
          ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2)
        (realTrace (rawDensity n ρ z)) := by
    have hh := positive_hasSum_sandwich_trace b hρ
      (eveBra (opticalCoherent (recordAmplitude n z.1 z.2)))
    have hsupport : Function.support (fun i : κ =>
        ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2) ⊆ s := by
      intro i hi
      by_contra his
      have hv := hzero his
      exact hi (by simp [hv])
    have hh' := (hasSum_subtype_iff_of_support_subset hsupport).mpr hh
    simpa only [rawDensity, map_smul, smul_eq_mul, Function.comp_apply] using
      hh'.mul_left ((Real.pi ^ (2 * n))⁻¹)
  have hpoint (z : Outcome n × Outcome n) :
      ENNReal.ofReal (realTrace (rawDensity n ρ z)) = ∑' i : s,
        ENNReal.ofReal ((Real.pi ^ (2 * n))⁻¹ *
          ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) (v i)‖ ^ 2) := by
    rw [← (hfield z).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (hfield z).summable]
  simp_rw [hpoint]
  rw [lintegral_tsum (fun i => ?_)]
  · calc
      _ = ∑' i : s, ENNReal.ofReal (‖v i‖ ^ 2) := by
        apply tsum_congr
        intro i
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_recorded_opticalBra_norm_sq n (v i)).const_mul _)
          (Eventually.of_forall (fun _ => by positivity)), integral_const_mul,
          integral_recorded_opticalBra_norm_sq, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
      _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        hcolumns.summable, hcolumns.tsum_eq]
  · exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (((continuous_opticalBra_apply (v i)).comp (continuous_recordAmplitude n)).norm.pow 2))).measurable.aemeasurable

theorem integrable_rawDensity_trace (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    Integrable (fun z => realTrace (rawDensity n ρ z)) (volume.prod volume) := by
  refine ⟨((traceCLM (H := E)).continuous.comp
    (continuous_rawDensity n ρ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ((rawDensity_positive n hρ _).trace_nonneg)]
  rw [lintegral_rawDensity_trace n hρ]
  exact ENNReal.ofReal_lt_top

theorem integrable_rawDensity_of_positive (n : ℕ)
    {ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hρ : Positive ρ) :
    Integrable (rawDensity n ρ) (volume.prod volume) := by
  apply (integrable_rawDensity_trace n hρ).mono'
    (stronglyMeasurable_rawDensity n ρ).aestronglyMeasurable
  exact Eventually.of_forall (fun z => (rawDensity_positive n hρ z).traceNorm_eq.le)

/-- Trace-norm integrability also holds for every Hermitian input difference. -/
theorem integrable_rawDensity (n : ℕ)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (rawDensity n ρ) (volume.prod volume) := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := positive_decomposition ρ
  have h := (integrable_rawDensity_of_positive n hP).sub
    (integrable_rawDensity_of_positive n hQ)
  exact h.congr (Eventually.of_forall (fun z => (rawDensity_sub n P Q z).symm))

theorem integrable_acceptedDensity (n : ℕ)
    {A : Set (Outcome n × Outcome n)} (hA : MeasurableSet A)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E)) :
    Integrable (acceptedDensity n A ρ) (volume.prod volume) :=
  (integrable_rawDensity n ρ).indicator hA

end CVQKD.Heterodyne


