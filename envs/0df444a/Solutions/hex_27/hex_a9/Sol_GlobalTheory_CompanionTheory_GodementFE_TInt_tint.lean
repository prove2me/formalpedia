-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.TInt.tint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:37.539093+00:00
-- url     : https://prove2.me/submissions/d83feada-ec64-45c0-86c0-6ade0cb4f792

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Theorems.hex_82.hex_cf.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_dd_le_rpow
import Theorems.hex_e6.hex_9b.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_dd_inv
import Theorems.hex_30.hex_1f.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_integrable_comp_mulRight
import Theorems.hex_26.hex_f1.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_integral_comp_mulRight
import Theorems.hex_e6.hex_a2.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_dd
import Theorems.hex_49.hex_72.Thm_GlobalTheory_CompanionTheory_GodementFE_dd_pos
import Theorems.hex_33.hex_ac.Thm_GlobalTheory_CompanionTheory_GodementFE_wt_vol
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.TInt
namespace GlobalTheory.CompanionTheory.GodementFE.TInt
theorem _root_.solution : ∀ e : ℝ, 0 < e → e < 2 → ∃ c : ℝ, 0 ≤ c ∧ ∀ A D : ℂ, A ≠ 0 → D ≠ 0 →
    Integrable (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) ∧
    ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤ c * (‖A‖ / ‖D‖) ^ (-e) := by
  intro e he0 he2
  have hH : Integrable fun z : ℂ => ‖z‖ ^ (-e) * dd z := by
    have h := wt_vol (1 - e / 2) (by linarith) (by linarith)
    have e1 : 2 * (1 - e / 2) - 2 = -e := by ring
    rwa [e1] at h
  refine ⟨∫ z : ℂ, ‖z‖ ^ (-e) * dd z,
    integral_nonneg fun z => mul_nonneg (by positivity) (dd_pos z).le, fun A D hA hD => ?_⟩
  have hAp : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hDp : 0 < ‖D‖ := norm_pos_iff.2 hD
  set K : ℝ := (‖A‖ / ‖D‖) ^ (-e) * ‖D‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hHD := integrable_comp_mulRight _ hH D hD
  have hdm := continuous_dd.measurable
  have hmeas : AEStronglyMeasurable
      (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) volume := by
    have h1 : Measurable fun t : ℂ => dd (t * A) := hdm.comp (by fun_prop)
    have h2 : Measurable fun t : ℂ => dd (t * D)⁻¹ := hdm.comp (by fun_prop)
    have h3 : Measurable fun t : ℂ => (‖t‖ ^ 2)⁻¹ := by fun_prop
    exact (h3.mul (h1.mul h2)).aestronglyMeasurable
  have hb : ∀ t : ℂ, t ≠ 0 → (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤
      K * (‖t * D‖ ^ (-e) * dd (t * D)) := by
    intro t ht
    have htp : 0 < ‖t‖ := norm_pos_iff.2 ht
    have hy : t * D ≠ 0 := mul_ne_zero ht hD
    have hx : t * A ≠ 0 := mul_ne_zero ht hA
    have h1 := dd_le_rpow e he0.le he2.le (t * A) hx
    have e1 : ‖t * A‖ = (‖A‖ / ‖D‖) * ‖t * D‖ := by
      rw [norm_mul, norm_mul]
      field_simp
    rw [e1, Real.mul_rpow (by positivity) (norm_nonneg _)] at h1
    have e2 : (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) = ‖D‖ ^ 2 * dd (t * D) * dd (t * A) := by
      rw [dd_inv _ hy, norm_mul]
      field_simp
    rw [e2, hK]
    have hp : 0 ≤ ‖D‖ ^ 2 * dd (t * D) := mul_nonneg (by positivity) (dd_pos _).le
    calc ‖D‖ ^ 2 * dd (t * D) * dd (t * A)
        ≤ ‖D‖ ^ 2 * dd (t * D) * ((‖A‖ / ‖D‖) ^ (-e) * ‖t * D‖ ^ (-e)) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring
  have hae : ∀ᵐ t : ℂ, t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))
  have hint : Integrable (fun t : ℂ => (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹)) := by
    refine (hHD.const_mul K).mono' hmeas ?_
    filter_upwards [hae] with t ht
    have hnn : 0 ≤ (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) :=
      mul_nonneg (by positivity) (mul_nonneg (dd_pos _).le (dd_pos _).le)
    rw [Real.norm_of_nonneg hnn]
    exact hb t ht
  refine ⟨hint, ?_⟩
  have h1 : ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * (dd (t * A) * dd (t * D)⁻¹) ≤
      ∫ t : ℂ, K * (‖t * D‖ ^ (-e) * dd (t * D)) := by
    refine integral_mono_ae hint (hHD.const_mul K) ?_
    filter_upwards [hae] with t ht
    exact hb t ht
  have h2 : ∫ t : ℂ, K * (‖t * D‖ ^ (-e) * dd (t * D)) =
      K * ((‖D‖ ^ 2)⁻¹ * ∫ z : ℂ, ‖z‖ ^ (-e) * dd z) := by
    rw [integral_const_mul,
      integral_comp_mulRight (fun z : ℂ => ‖z‖ ^ (-e) * dd z) D hD]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hK]
  field_simp
end GlobalTheory.CompanionTheory.GodementFE.TInt
