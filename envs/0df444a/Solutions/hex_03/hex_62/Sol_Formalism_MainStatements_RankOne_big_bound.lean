-- Prove2me | solution 1 for Formalism.MainStatements.RankOne.big_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:47.265689+00:00
-- url     : https://prove2.me/submissions/62d53cec-554d-44be-b4da-58433f0a1ff4

import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Definitions.hex_27.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SLemOm
import Definitions.hex_bd.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnipotentRadicalContracting
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ad.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_FlipOneTwo
import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Theorems.hex_f0.hex_af.Thm_Formalism_MainStatements_RankOne_rpow_neg_le
import Theorems.hex_7b.hex_e2.Thm_Formalism_MainStatements_RankOne_exists_pos
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_29.hex_f8.Thm_Formalism_FourierDecayAlt_P_B2x1_exists_pos
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_2e.hex_86.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uh_inv
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_21.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_inv
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_ea.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_one
import Theorems.hex_43.hex_68.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_Nm_exists_pos
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_87.hex_b0.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mem_UWb
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_50.hex_76.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Asm_uw_bound
import Theorems.hex_1b.hex_10.Thm_Formalism_FourierDecayAlt_P_bruhat_big_cell_factorization
import Theorems.hex_b2.hex_59.Thm_Formalism_FourierDecayAlt_P_gN_nonneg_bessel_integrability
import Theorems.hex_30.hex_f0.Thm_Formalism_FourierDecayAlt_P_norm_inverse_bound
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_d0.hex_0e.Thm_Formalism_LogVandermondeBounds_StandardLattice_pair_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bb.hex_d0.Thm_Formalism_MainNotions_S_Lem_orbRStabBig
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_85.hex_b0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_et_equiv
import Theorems.hex_73.hex_7c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_pair_bound
import Theorems.hex_15.hex_b4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_uh_isUnit
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_1a.hex_5f.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_one
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_56.hex_bb.Thm_P2M_PI_MirrorSection__uh_inv_11c75eae1df9
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ce.hex_88.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_uw_conj_N
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_9b.hex_06.Thm_PI_WBL_Cv_uh_inv
import Theorems.hex_d4.hex_f9.Thm_PI_WBL_Cv_uh_mul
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] PI.QnWCellW.cN_val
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainStatements Formalism.MainStatements.RankOne
variable {k r : ℕ}
set_option maxHeartbeats 800000
namespace Formalism.MainStatements.RankOne
theorem _root_.solution (hk : 1 ≤ k) (L : LocBessel k r) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hc : ∀ a, c a ≠ 0) (hμ : μᴴ * Hb k * μ = Hb k) (b : ℝ) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : PairSp k r, Good L x →
      Pv.AmpDD.pairMaj (bigCell k r c μ) b x ≤
        K * (B.gN (Matrix.of x.1.2 * Matrix.of x.1.1) ^ (-(b / (2 * (5 * (r + 1) ^ 2 : ℕ)))) *
          B.gN (Matrix.of x.2.2 * Matrix.of x.2.1) ^ (-(b / (2 * (5 * (r + 1) ^ 2 : ℕ))))) := by
  obtain ⟨μ₁, hμ₁, hpos, hmono⟩ := exists_pos hk L c hc
  have hstd : C2.Std k r L.z L.z' := ⟨hk, L.hz, L.hz'⟩
  have hNI := P.norm_inverse_bound k r
  set γ₁ := bigCell k r c μ₁ with hγ₁
  set γ := bigCell k r c μ with hγ
  have hγU : γ ∈ UH (Hpk k r) := bigCellMem k r c μ hc hμ
  set T : ℝ := B.gN (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) with hT
  have hT1 : 1 ≤ T := (hNI.2 1 WeylGroupFacts.uh_one).2
  obtain ⟨ρh, hρh⟩ := et_equiv L hstd hpos hmono T
  have hR : RStab k r γ₁ = {1} := Lem.orbRStabBig k r c μ₁ hc hμ₁
  have hET : ∀ n : Mt k r, Matrix.of n ∈ Nset k r → n ∈ ET (k := k) (r := r) L.z L.z' γ₁ T := by
    intro n hn
    obtain ⟨h1, h2⟩ := hρh n hn
    have h11 : (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ RStab k r γ₁ := by rw [hR]; rfl
    have h3 := (h2 (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) h11).2 (by
      rw [hR] at h1
      have h1' : ρh n = 1 := h1
      refine ⟨?_, ?_⟩
      · show (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * ρh n ∈ RStab k r γ₁
        rw [h1', Matrix.one_mul]; exact h11
      · show B.gN ((1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * ρh n) ≤ T
        rw [h1', Matrix.one_mul])
    have e : (fun i j => (Matrix.of (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * Matrix.of n) i j : Mt k r) = n := by
      funext i j
      show ((1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) * Matrix.of n) i j = n i j
      rw [Matrix.one_mul]; rfl
    rwa [e] at h3
  obtain ⟨K, hK, hbd⟩ := pair_bound L hstd hpos hmono T hT1 b hb
  have m0 := P.TwoByOneBlock.emb_mem_UWb (r := r) hμ
  have m1 := P.TwoByOneBlock.emb_mem_UWb (r := r) hμ₁
  have w0 : B2.embWb k r μ ∈ UWset k r 0 := ⟨m0.1, m0.2, by simp⟩
  have w1 : B2.embWb k r μ₁ ∈ UWset k r 0 := ⟨m1.1, m1.2, by simp⟩
  have hW := P.weyl_subgroup_closed k r 0
  set ρ := (B2.embWb k r μ₁)⁻¹ * B2.embWb k r μ with hρ
  have hρW : ρ ∈ UWset k r 0 := hW.mul_mem _ (hW.inv_mem _ w1) _ w0
  have hρU : ρ ∈ UH (Hpk k r) := hρW.1
  have hρu := uh_isUnit hρU
  have hfac : γ = γ₁ * ρ := by
    rw [hγ, hγ₁, (P.bruhat_big_cell_factorization k r c μ).1, (P.bruhat_big_cell_factorization k r c μ₁).1, hρ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (B2.embWb k r μ₁), Matrix.mul_nonsing_inv _ (uh_isUnit w1.1), Matrix.one_mul]
  obtain ⟨cW, hcW1, hcW⟩ := P.WeakDominationMajorants.Asm.uw_bound L.z' L.hz'.1 L.hz'.2
  set Γ := B.gN ρ with hΓ
  have hΓ1 : 1 ≤ Γ := (hNI.2 ρ hρU).2
  have hΓ0 : 0 < Γ := lt_of_lt_of_le one_pos hΓ1
  have hc0 : 0 < cW := lt_of_lt_of_le one_pos hcW1
  have hA0 : 0 < cW * Γ := mul_pos hc0 hΓ0
  have hB0 : 0 < Γ * Γ * cW := mul_pos (mul_pos hΓ0 hΓ0) hc0
  set β : ℝ := b / (2 * (5 * (r + 1) ^ 2 : ℕ)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨(cW * Γ) ^ b * K * (Γ * Γ * cW) ^ β,
    mul_pos (mul_pos (Real.rpow_pos_of_pos hA0 _) hK) (Real.rpow_pos_of_pos hB0 _), fun x hx => ?_⟩
  obtain ⟨hn, hn', hh, hh'⟩ := hx
  set n := Matrix.of x.1.2
  set h := Matrix.of x.1.1
  set n' := Matrix.of x.2.2
  set h' := Matrix.of x.2.1
  set m := ρ * n' * ρ⁻¹ with hm
  have hmN : m ∈ Nset k r := PI.QuotSetU.UnitaryGroupMassFormula.SW.uw_conj_N hρW hn'
  have h1W : (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UWset k r L.z' := (P.weyl_subgroup_closed k r L.z').one_mem
  have hb1 := hbd (x.1, ((1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), m)) ⟨hn, hmN, hh, h1W⟩ (hET _ hn)
  have hb2 : B.gN (h⁻¹ * n⁻¹ * γ₁ * m * 1) ^ (-b) ≤ K * (B.gN (n * h) ^ (-β) * B.gN (m * 1) ^ (-β)) := hb1
  rw [Matrix.mul_one, Matrix.mul_one] at hb2
  have hMU : h⁻¹ * n⁻¹ * γ * n' * h' ∈ UH (Hpk k r) :=
    WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_inv hh.1) (WeylGroupFacts.uh_inv hn.1)) hγU) hn'.1) hh'.1
  have hM1U : h⁻¹ * n⁻¹ * γ₁ * m ∈ UH (Hpk k r) :=
    WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul (WeylGroupFacts.uh_inv hh.1) (WeylGroupFacts.uh_inv hn.1)) hpos.1) hmN.1
  have e1 : h⁻¹ * n⁻¹ * γ₁ * m = h⁻¹ * n⁻¹ * γ * n' * h' * (h'⁻¹ * ρ⁻¹) := by
    rw [hfac, hm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc h' h'⁻¹, Matrix.mul_nonsing_inv _ (uh_isUnit hh'.1), Matrix.one_mul]
  have e2 : n' * h' = ρ⁻¹ * m * ρ * h' := by
    rw [hm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ρ⁻¹ ρ h', Matrix.nonsing_inv_mul _ hρu, Matrix.one_mul, ← Matrix.mul_assoc ρ⁻¹ ρ,
      Matrix.nonsing_inv_mul _ hρu, Matrix.one_mul]
  have g0 : ∀ y : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, 0 ≤ B.gN y := fun y => P.gN_nonneg_bessel_integrability y
  have hh'c : B.gN h' ≤ cW := hcW h' hh'
  have i1 : B.gN (h⁻¹ * n⁻¹ * γ₁ * m) ≤ (cW * Γ) * B.gN (h⁻¹ * n⁻¹ * γ * n' * h') := by
    rw [e1]
    refine (hNI.1 _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((hNI.1 _ _).trans ?_) (g0 _)
    rw [(hNI.2 _ hh'.1).1, (hNI.2 _ hρU).1]
    exact mul_le_mul_of_nonneg_right hh'c (g0 _)
  have i2 : B.gN (n' * h') ≤ (Γ * Γ * cW) * B.gN m := by
    rw [e2]
    have j1 : B.gN (ρ⁻¹ * m) ≤ Γ * B.gN m := by
      have := hNI.1 ρ⁻¹ m
      rwa [(hNI.2 _ hρU).1] at this
    have j2 : B.gN (ρ⁻¹ * m * ρ) ≤ Γ * B.gN m * Γ := (hNI.1 _ _).trans (mul_le_mul_of_nonneg_right j1 (g0 _))
    calc _ ≤ B.gN (ρ⁻¹ * m * ρ) * B.gN h' := hNI.1 _ _
      _ ≤ Γ * B.gN m * Γ * cW := mul_le_mul j2 hh'c (g0 _) (mul_nonneg (mul_nonneg hΓ0.le (g0 m)) hΓ0.le)
      _ = _ := by ring
  have p1 := rpow_neg_le (lt_of_lt_of_le one_pos (hNI.2 _ hMU).2) (lt_of_lt_of_le one_pos (hNI.2 _ hM1U).2)
    hA0 hb i1
  have p2 := rpow_neg_le (lt_of_lt_of_le one_pos (hNI.2 _ hmN.1).2)
    (lt_of_lt_of_le one_pos (hNI.2 _ (WeylGroupFacts.uh_mul hn'.1 hh'.1)).2) hB0 hβ0 i2
  show B.gN (h⁻¹ * n⁻¹ * γ * n' * h') ^ (-b) ≤ _
  have q0 : 0 ≤ B.gN (n * h) ^ (-β) := Real.rpow_nonneg (g0 _) _
  calc _ ≤ (cW * Γ) ^ b * (K * (B.gN (n * h) ^ (-β) * B.gN m ^ (-β))) :=
        p1.trans (mul_le_mul_of_nonneg_left hb2 (Real.rpow_nonneg hA0.le _))
    _ ≤ (cW * Γ) ^ b * (K * (B.gN (n * h) ^ (-β) * ((Γ * Γ * cW) ^ β * B.gN (n' * h') ^ (-β)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p2 q0) hK.le)
          (Real.rpow_nonneg hA0.le _)
    _ = _ := by ring
end Formalism.MainStatements.RankOne
