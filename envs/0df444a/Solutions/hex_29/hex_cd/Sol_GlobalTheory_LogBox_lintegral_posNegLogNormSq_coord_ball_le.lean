-- Prove2me | solution 1 for GlobalTheory.LogBox.lintegral_posNegLogNormSq_coord_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:48.110728+00:00
-- url     : https://prove2.me/submissions/914252e8-7c6c-46d3-ae42-96dc5496763a

import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_b3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7a.hex_73.Thm_GlobalTheory_LogDisc_integrableOn_and_setIntegral_posNegLogNormSq_ball_le
import Theorems.hex_ef.hex_dc.Thm_GlobalTheory_RestrMeas_lintegral_fintype_prod_eq_prod
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_f4.hex_8b.Thm_GlobalTheory_volume_preserving_ofLp_complex
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory
open GlobalTheory GlobalTheory.LogBox
namespace GlobalTheory.LogBox
theorem _root_.solution :
    ∀ {d : ℕ} (a : ReciprocityTheory.L2DbarEstimates.V d) (r : ℝ) (i : Fin d), 0 < r → r ≤ 1 →
      ∫⁻ w in Metric.ball a r, ENNReal.ofReal (max 0 (-Real.log (‖w i‖ ^ 2))) ≤
        ENNReal.ofReal ((Real.pi * r ^ 2) ^ d * (1 - 2 * Real.log (r ^ 2))) := by
  intro d a r i hr hr1
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := i.pos; omega⟩
  set φ : ℂ → ENNReal := fun x => ENNReal.ofReal (max 0 (-Real.log (‖x‖ ^ 2))) with hφ
  have hφm : Measurable φ := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact measurable_const.max (Real.measurable_log.comp (by fun_prop)).neg
  set T : Set (Fin (k + 1) → ℂ) := Set.univ.pi fun j => Metric.ball (a j) r with hTdef
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun j => measurableSet_ball
  have hsub : Metric.ball a r ⊆ WithLp.ofLp ⁻¹' T := by
    intro w hw j _
    simp only [Metric.mem_ball] at hw ⊢
    exact lt_of_le_of_lt (PiLp.dist_apply_le w a j) hw
  have step1 : ∫⁻ w in Metric.ball a r, φ (w i) ≤
      ∫⁻ w in WithLp.ofLp ⁻¹' T, (fun x : Fin (k + 1) → ℂ => φ (x i)) (WithLp.ofLp w) :=
    lintegral_mono_set hsub
  have step2 : ∫⁻ w in WithLp.ofLp ⁻¹' T, (fun x : Fin (k + 1) → ℂ => φ (x i)) (WithLp.ofLp w) =
      ∫⁻ x in T, φ (x i) :=
    (GlobalTheory.volume_preserving_ofLp_complex (Fin (k + 1))).setLIntegral_comp_preimage hT
      (hφm.comp (measurable_pi_apply i))
  have step3 : ∫⁻ x in T, φ (x i) =
      ∏ j, ∫⁻ y in Metric.ball (a j) r, (fun (j : Fin (k + 1)) (y : ℂ) => if j = i then φ y else 1) j y := by
    rw [hTdef, volume_pi, Measure.restrict_pi_pi,
      ← GlobalTheory.RestrMeas.lintegral_fintype_prod_eq_prod (μ := fun j => (volume : Measure ℂ).restrict (Metric.ball (a j) r))
        (f := fun (j : Fin (k + 1)) (y : ℂ) => if j = i then φ y else 1)]
    · congr 1
      ext x
      simp
    · intro j
      by_cases h : j = i
      · simp only [h, if_true]; exact hφm.aemeasurable
      · simp only [h, if_false]; exact aemeasurable_const
  have hvol : ∀ j, volume (Metric.ball (a j) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro j
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have step4 : (∏ j, ∫⁻ y in Metric.ball (a j) r,
      (fun (j : Fin (k + 1)) (y : ℂ) => if j = i then φ y else 1) j y) =
      (∫⁻ y in Metric.ball (a i) r, φ y) * ENNReal.ofReal (Real.pi * r ^ 2) ^ k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (Real.pi * r ^ 2)), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      · simp
      · intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp only [hji, if_false, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, one_mul, hvol]
  obtain ⟨hint, hbd⟩ := GlobalTheory.LogDisc.integrableOn_and_setIntegral_posNegLogNormSq_ball_le (a i) r hr hr1
  have step5 : ∫⁻ y in Metric.ball (a i) r, φ y =
      ENNReal.ofReal (∫ x in Metric.ball (a i) r, max 0 (-Real.log (‖x‖ ^ 2))) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => le_max_left _ _)).symm
  calc ∫⁻ w in Metric.ball a r, ENNReal.ofReal (max 0 (-Real.log (‖w i‖ ^ 2)))
      = ∫⁻ w in Metric.ball a r, φ (w i) := rfl
    _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ = _ := step4
    _ ≤ ENNReal.ofReal (Real.pi * r ^ 2 * (1 - 2 * Real.log (r ^ 2))) * ENNReal.ofReal (Real.pi * r ^ 2) ^ k := by
        rw [step5]
        gcongr
    _ = ENNReal.ofReal ((Real.pi * r ^ 2) ^ (k + 1) * (1 - 2 * Real.log (r ^ 2))) := by
        have hlog : 0 ≤ 1 - 2 * Real.log (r ^ 2) := by
          have : Real.log (r ^ 2) ≤ 0 := Real.log_nonpos (by positivity) (by nlinarith)
          linarith
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
end GlobalTheory.LogBox
