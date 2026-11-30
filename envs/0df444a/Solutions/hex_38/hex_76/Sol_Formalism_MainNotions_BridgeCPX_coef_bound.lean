-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.coef_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:56.896345+00:00
-- url     : https://prove2.me/submissions/1e77ab55-fc34-489b-982a-37b38d0d731e

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_5f.hex_44.Thm_Formalism_MainNotions_BridgeCPX_test_integrable
import Theorems.hex_ef.hex_55.Thm_Formalism_MainNotions_BridgeCPX_rep_mul
import Theorems.hex_7b.hex_c1.Thm_Formalism_MainNotions_BridgeCPX_rep_inner_left
import Theorems.hex_17.hex_3f.Thm_P2M_Formalism_MainNotions_BridgeCPX_hs_nonneg__11158be40ea7
import Theorems.hex_c0.hex_79.Thm_Formalism_MainNotions_BridgeCPX_test_hs_bound
import Theorems.hex_ed.hex_8e.Thm_Formalism_MainNotions_BridgeCPX_hs_inv
import Theorems.hex_6c.hex_e6.Thm_Formalism_MainNotions_BridgeCPX_hs_zero_iff
import Theorems.hex_ef.hex_42.Thm_Formalism_MainNotions_BridgeCPX_inv_natPow_rpow_neg_half_even_eq_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_79.Thm_Formalism_REAL_frobenius_mul_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H)
    {A C0 : ℝ} (hA : 0 ≤ A) (hC0 : 0 ≤ C0)
    (hdec : ∀ g : UJ ε, ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ C0 * Real.sqrt (hs (umat g)) ^ (-A))
    {Φ Φ' : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) (hΦ' : IsTest Φ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : UJ ε, ‖⟪vec ε σ w Φ', σ (umat g) (vec ε σ w Φ)⟫_ℂ‖ ≤ C * Real.sqrt (hs (umat g)) ^ (-A) := by
  obtain ⟨R, hR1, hR⟩ := test_hs_bound hΦ
  obtain ⟨R', hR1', hR'⟩ := test_hs_bound hΦ'
  set I := ∫ y : UJ ε, ‖Φ (umat y)‖ ∂(muG ε) with hI
  set I' := ∫ y : UJ ε, ‖Φ' (umat y)‖ ∂(muG ε) with hI'
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hI0' : 0 ≤ I' := integral_nonneg fun _ => norm_nonneg _
  set K := C0 * Real.sqrt (R * R') ^ A with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨I * (I' * K), by positivity, fun g => ?_⟩
  set N := Real.sqrt (hs (umat g)) ^ (-A) with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg (Real.sqrt_nonneg _) _

  have hpt : ∀ a b : UJ ε, Φ (umat a) ≠ 0 → Φ' (umat b) ≠ 0 →
      ‖⟪σ (umat b) w, σ (umat g) (σ (umat a) w)⟫_ℂ‖ ≤ K * N := by
    intro a b ha hb
    rw [rep_inner_left hσ, ← rep_mul hσ, ← rep_mul hσ]
    refine le_trans (hdec _) ?_
    have eK : K * N = C0 * (Real.sqrt (R * R') ^ A * N) := by rw [hK]; ring
    rw [eK]
    apply mul_le_mul_of_nonneg_left ?_ hC0

    have e1 : umat g = umat b * umat (b⁻¹ * g * a) * umat a⁻¹ := by
      show umat g = umat (b * (b⁻¹ * g * a) * a⁻¹)
      congr 2
      group
    have e2 : hs (umat g) ≤ (R * R') * hs (umat (b⁻¹ * g * a)) := by
      rw [e1]
      refine le_trans (frobenius_mul_le _ _) ?_
      rw [hs_inv]
      have := frobenius_mul_le (umat b) (umat (b⁻¹ * g * a))
      have h1 := hR _ ha
      have h2 := hR' _ hb
      have h0 := hs_nonneg' (umat (b⁻¹ * g * a))
      have h3 := hs_nonneg' (umat a)
      have h4 := hs_nonneg' (umat b)
      calc hs (umat b * umat (b⁻¹ * g * a)) * hs (umat a)
          ≤ (hs (umat b) * hs (umat (b⁻¹ * g * a))) * hs (umat a) := mul_le_mul_of_nonneg_right this h3
        _ ≤ (R' * hs (umat (b⁻¹ * g * a))) * R := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h0) h1 h3 (by positivity)
        _ = _ := by ring
    exact inv_natPow_rpow_neg_half_even_eq_pow hA (by nlinarith) (hs_nonneg' _) (hs_zero_iff _ _) (hs_nonneg' _) (hs_zero_iff _ _) e2

  have hin : ∀ u : H, (∀ b : UJ ε, Φ' (umat b) ≠ 0 → ‖⟪σ (umat b) w, u⟫_ℂ‖ ≤ K * N) →
      ‖⟪vec ε σ w Φ', u⟫_ℂ‖ ≤ I' * (K * N) := by
    intro u hu
    rw [← norm_inner_symm, vec, ← integral_inner (vec_integrable hσ w hΦ')]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    rw [hI', ← integral_mul_const]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((test_integrable hΦ').norm.mul_const _)
    refine Eventually.of_forall fun b => ?_
    show ‖⟪u, Φ' (umat b) • σ (umat b) w⟫_ℂ‖ ≤ ‖Φ' (umat b)‖ * (K * N)
    rw [inner_smul_right, norm_mul]
    by_cases hb : Φ' (umat b) = 0
    · simp [hb]
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [norm_inner_symm]
      exact hu b hb
  have e3 : ⟪vec ε σ w Φ', σ (umat g) (vec ε σ w Φ)⟫_ℂ =
      ∫ a : UJ ε, ⟪vec ε σ w Φ', σ (umat g) (Φ (umat a) • σ (umat a) w)⟫_ℂ ∂(muG ε) := by
    have := ContinuousLinearMap.integral_comp_comm ((innerSL ℂ (vec ε σ w Φ')).comp (σ (umat g)))
      (vec_integrable hσ w hΦ)
    exact this.symm
  rw [e3]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  rw [mul_assoc, hI, ← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((test_integrable hΦ).norm.mul_const _)
  refine Eventually.of_forall fun a => ?_
  show ‖⟪vec ε σ w Φ', σ (umat g) (Φ (umat a) • σ (umat a) w)⟫_ℂ‖ ≤ ‖Φ (umat a)‖ * (I' * K * N)
  rw [map_smul, inner_smul_right, norm_mul]
  by_cases ha : Φ (umat a) = 0
  · simp [ha]
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_assoc]
    exact hin _ fun b hb => hpt a b ha hb
end Formalism.MainNotions.BridgeCPX
