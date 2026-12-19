-- Prove2me | Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
-- name    : CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:43.931348+00:00
-- url     : https://prove2.me/theorems/a8bbeb02-8c9c-569e-9b3a-bb44d1d94564
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / CanonicalComparisonBase (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.CanonicalComparisonBase` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase` with the additional declarations required specifically by the Gaussian-modulation proof. Full coherent-mixture and retained-measurement interfaces used by the canonical Gaussian comparison. The coherent family is never projected. Specifically, it provides `ae_norm_fullCoherent`, `aestronglyMeasurable_fullCoherent`, `componentDensity_integrable_joint`, `componentDensity_mass_le`, `componentInput_trace`, `physicalToEve_trace` (6 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.CanonicalComparisonBase` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/CanonicalComparisonBase.lean#L43-L206

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c9.hex_53.Thm_CVQKD_Operator_ae_norm_normalizedCoherent
import Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
import Theorems.hex_e3.hex_c0.Thm_CVQKD_VirtualSymmetry_componentDensity_aestronglyMeasurable_joint
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

/-! Full coherent-mixture and retained-measurement interfaces used by the
canonical Gaussian comparison. The coherent family is never projected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal Classical
open MeasureTheory TopologicalSpace Filter

namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne

theorem physicalToEve_trace (n : ℕ) (T : HermitianTC (PhysicalSpace n)) :
    realTrace (physicalToEve n T) = realTrace T := by
  exact congrArg Complex.re
    (trace_isometry (physicalEveEquiv n).toLinearIsometry (toTC T))

theorem componentInput_trace (n : ℕ) (Λ : ParameterMatrix) :
    realTrace (componentInput n Λ) = ‖normalizedCoherent n Λ‖ ^ 2 := by
  rw [componentInput, physicalToEve_trace, rankOneHermitian_trace]

theorem ae_norm_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, ‖normalizedCoherent n Λ‖ = 1 :=
  Measure.ae_smul_measure (ae_norm_normalizedCoherent n (by omega) hη1)
    ((ENNReal.ofReal (normalizingMass n η))⁻¹)

theorem aestronglyMeasurable_fullCoherent (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη1 : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (normalizedMeasure n η) :=
  (aestronglyMeasurable_normalizedCoherent n (by omega) hη1).smul_measure _

theorem componentDensity_mass_le (n : ℕ) {A : Set (Records n)}
    (hA : MeasurableSet A) (Λ : ParameterMatrix) :
    (∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n) ≤
      ‖normalizedCoherent n Λ‖ ^ 2 := by
  simpa only [componentDensity, componentInput_trace, recordMeasure] using
    integral_acceptedDensity_trace_le n hA (componentInput_positive n Λ)

/-- Joint trace-norm integrability follows from actual component normalization
and accepted mass bounds on the probability parameter domain. -/
theorem componentDensity_integrable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {A : Set (Records n)} (hA : MeasurableSet A) :
    Integrable (fun p : ParameterMatrix × Records n => componentDensity n A p.1 p.2)
      ((normalizedMeasure n η).prod (recordMeasure n)) := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hm := componentDensity_aestronglyMeasurable_joint n hn hη0 hη1 hA
  apply (integrable_prod_iff hm).mpr
  refine ⟨Eventually.of_forall (componentDensity_integrable_records n hA), ?_⟩
  apply (integrable_const (1 : ℝ)).mono' hm.norm.integral_prod_right'
  filter_upwards [ae_norm_fullCoherent n hn hη1] with Λ hΛ
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  calc
    _ = ∫ z, realTrace (componentDensity n A Λ z) ∂recordMeasure n := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => (componentDensity_positive n A Λ z).traceNorm_eq)
    _ ≤ ‖normalizedCoherent n Λ‖ ^ 2 := componentDensity_mass_le n hA Λ
    _ = 1 := by rw [hΛ, one_pow]

end CVQKD.VirtualSymmetry


