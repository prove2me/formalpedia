-- Prove2me | Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
-- name    : CVQKD_Heterodyne_RetainedResolution
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:20.815222+00:00
-- url     : https://prove2.me/theorems/7b30cc88-a775-51f4-8d77-2a1eed67400c
-- title:
--   CVQKD definitions for Heterodyne / RetainedResolution
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.RetainedResolution` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Weak heterodyne normalization with an arbitrary separable retained Hilbert space. Tonelli is applied only to scalar nonnegative coordinate energies. Specifically, it provides `continuous_opticalBra`, `continuous_opticalBra_apply`, `continuous_recordAmplitude`, `integrable_opticalBra_norm_sq`, `integrable_opticalBra_norm_sq_volume`, `integrable_recorded_opticalBra_norm_sq`, `integral_opticalBra_norm_sq`, `integral_opticalBra_norm_sq_volume`, `integral_recorded_opticalBra_norm_sq`, `lintegral_opticalBra_norm_sq` (10 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.RetainedResolution` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/RetainedResolution.lean#L17-L110

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Weak heterodyne normalization with an arbitrary separable retained Hilbert
space. Tonelli is applied only to scalar nonnegative coordinate energies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification

variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Continuous dependence of the actual retained optical bra on the amplitude. -/
theorem continuous_opticalBra :
    Continuous (fun α : Amplitudes M => eveBra (E := E) (opticalCoherent α)) :=
  continuous_eveBra.comp continuous_opticalCoherent

theorem continuous_opticalBra_apply (ψ : EveSpace (Occupation M) E) :
    Continuous (fun α : Amplitudes M => eveBra (opticalCoherent α) ψ) :=
  continuous_opticalBra.clm_apply continuous_const

variable [SeparableSpace E]

/-- Exact retained-register POVM normalization, in nonnegative Tonelli form. -/
theorem lintegral_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    (∫⁻ α, ENNReal.ofReal (‖eveBra (opticalCoherent α) ψ‖ ^ 2) ∂opticalMeasure M) =
      ENNReal.ofReal (‖ψ‖ ^ 2) := by
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := E)
  let : Countable κ := hilbertBasis_countable b
  calc
    _ = ∫⁻ α, ∑' k, ENNReal.ofReal
        (‖opticalAmplitude (eveCoordinate (b k) ψ) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_congr
      intro α
      rw [hilbertBasis_norm_sq_ofReal b]
      simp only [inner_eveBra, opticalAmplitude]
    _ = ∑' k, ∫⁻ α, ENNReal.ofReal
        (‖opticalAmplitude (eveCoordinate (b k) ψ) α‖ ^ 2) ∂opticalMeasure M := by
      apply lintegral_tsum
      intro k
      exact (ENNReal.continuous_ofReal.comp
        ((continuous_opticalAmplitude (eveCoordinate (b k) ψ)).norm.pow 2)).measurable.aemeasurable
    _ = ∑' k, ENNReal.ofReal (‖eveCoordinate (b k) ψ‖ ^ 2) := by
      simp only [lintegral_opticalAmplitude_norm_sq]
    _ = _ := eveCoordinate_tsum_norm_sq b ψ

/-- The actual retained optical field has integrable squared Hilbert norm. -/
theorem integrable_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α => ‖eveBra (opticalCoherent α) ψ‖ ^ 2) (opticalMeasure M) := by
  refine ⟨((continuous_opticalBra_apply ψ).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, lintegral_opticalBra_norm_sq]
  exact ENNReal.ofReal_lt_top

/-- Normalization of the actual ideal heterodyne POVM with unrestricted separable Eve. -/
theorem integral_opticalBra_norm_sq (ψ : EveSpace (Occupation M) E) :
    (∫ α, ‖eveBra (opticalCoherent α) ψ‖ ^ 2 ∂opticalMeasure M) = ‖ψ‖ ^ 2 := by
  have h := lintegral_opticalBra_norm_sq ψ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_opticalBra_norm_sq ψ)
    (Eventually.of_forall (fun _ => sq_nonneg _))] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal (sq_nonneg _)] using hh

/-- The same retained-register identity in ordinary unscaled real/imaginary volume. -/
theorem integral_opticalBra_norm_sq_volume (ψ : EveSpace (Occupation M) E) :
    (∫ α : Amplitudes M, ‖eveBra (opticalCoherent α) ψ‖ ^ 2) =
      Real.pi ^ Fintype.card M * ‖ψ‖ ^ 2 := by
  have h := integral_opticalBra_norm_sq ψ
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at h
  calc
    _ = Real.pi ^ Fintype.card M *
        ((Real.pi ^ Fintype.card M)⁻¹ * ∫ α, ‖eveBra (opticalCoherent α) ψ‖ ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
    _ = _ := by rw [h]

theorem integrable_opticalBra_norm_sq_volume (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α : Amplitudes M => ‖eveBra (opticalCoherent α) ψ‖ ^ 2) volume :=
  (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (integrable_opticalBra_norm_sq ψ)

/-- The literal honest-record packing is continuous, including Bob's conjugation. -/
theorem continuous_recordAmplitude (n : ℕ) :
    Continuous (fun z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n =>
      recordAmplitude n z.1 z.2) :=
  (recordAmplitudeIsometry n).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

/-- Ordinary-volume integrability of the actual retained-Eve field in both honest records. -/
theorem integrable_recorded_opticalBra_norm_sq (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    Integrable (fun z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n =>
      ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ‖ ^ 2) (volume.prod volume) :=
  (recordAmplitude_measurePreserving n).integrable_comp_of_integrable
    (integrable_opticalBra_norm_sq_volume ψ)

/-- Exact recorded full-Eve Parseval identity, with factor π^(2n) in ordinary volume. -/
theorem integral_recorded_opticalBra_norm_sq (n : ℕ)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    (∫ z : VirtualSymmetry.Outcome n × VirtualSymmetry.Outcome n,
      ‖eveBra (opticalCoherent (recordAmplitude n z.1 z.2)) ψ‖ ^ 2 ∂volume.prod volume) =
        Real.pi ^ (2 * n) * ‖ψ‖ ^ 2 := by
  rw [(recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖eveBra (opticalCoherent α) ψ‖ ^ 2), integral_opticalBra_norm_sq_volume]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]

end CVQKD.Heterodyne


