-- Prove2me | solution 1 for GlobalTheory.ValSchur.avg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:28:19.783031+00:00
-- url     : https://prove2.me/submissions/2e21fa22-d71c-401a-becc-2f3e04667874

import Mathlib
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpace
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitOfUnitary
import Theorems.hex_93.hex_50.Thm_GlobalTheory_ValSchur_tr_inv_tr
import Theorems.hex_e1.hex_85.Thm_GlobalTheory_ValSchur_unit_of_unitary
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_ValSchur_IsFock_eq
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_ValSchur_IsFock_swap
import Theorems.hex_db.hex_e6.Thm_GlobalTheory_ValSchur_IsFock_pos
import Theorems.hex_3a.hex_03.Thm_GlobalTheory_ValSchur_continuous_val
import Theorems.hex_a4.hex_20.Thm_GlobalTheory_ValSchur_exists_val_ne
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_92.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_mul
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_79.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mul
import Theorems.hex_3d.hex_e1.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_star_def
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_c0.hex_46.Thm_Formalism_L2_SG_Pf_valuation_character_irreducible
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_1c.hex_d3.Thm_GlobalTheory_Core_Rk_Top_Model_valC_ne_bot
import Theorems.hex_b5.hex_80.Thm_GlobalTheory_riesz_and_eigenvector_of_sesq_on_fun_space
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_sesq_rules_of_combination
import Theorems.hex_29.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
noncomputable section
open Formalism.BasicNotions Formalism.L2.Forms Matrix MeasureTheory MvPolynomial
open Formalism.REAL (fockF)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ValSchur
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {lam : ι → DomWeight n} {ip ip' : (Frames G → ℂ) → (Frames G → ℂ) → ℂ}
namespace GlobalTheory.ValSchur
theorem _root_.solution (hG : ∀ τ, (G τ).PosDef) (lam : ι → DomWeight n) {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure]
    (m : K → ι → Matrix (Fin n) (Fin n) ℂ) (hm : ∀ k τ, IsUnit (m k τ).det) (hc : ∀ τ, Continuous fun k => m k τ)
    (hmul : ∀ a b τ, m (a * b) τ = m a τ * m b τ)
    (hs : ∀ g : ι → Matrix (Fin n) (Fin n) ℂ, (∀ τ, (g τ)ᴴ * G τ * g τ = G τ) → ∃ k, ∀ τ, m k τ = g τ) (y : Frames G) :
    ∃ c : ℝ, 0 < c ∧ ∀ ip, IsFock G lam ip → IsSesq ip → ∀ f ∈ ValC G lam, ∀ g ∈ ValC G lam,
      ∫ k, g (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y)) ∂ν = (c : ℂ) * ip f g := by
  by_cases hex : ∃ ip, IsFock G lam ip ∧ IsSesq ip
  swap
  · exact ⟨1, one_pos, fun ip h1 h2 => absurd ⟨ip, h1, h2⟩ hex⟩
  obtain ⟨ip, hF, hS⟩ := hex
  set Φ : (Frames G → ℂ) → (Frames G → ℂ) → ℂ := fun f g =>
    ∫ k, g (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y)) ∂ν with hΦ
  have hcont : ∀ f ∈ ValC G lam, ∀ g ∈ ValC G lam,
      Continuous fun k => g (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y)) := fun f hf g hg =>
    (continuous_val hm hc y hg).mul (continuous_val hm hc y hf).star
  have hint : ∀ f ∈ ValC G lam, ∀ g ∈ ValC G lam,
      Integrable (fun k => g (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y))) ν := fun f hf g hg =>
    integrableOn_univ.1 ((hcont f hf g hg).continuousOn.integrableOn_compact isCompact_univ)
  have Φl : ∀ (a : ℂ) (f f' g : Frames G → ℂ), f ∈ ValC G lam → f' ∈ ValC G lam → g ∈ ValC G lam →
      Φ (a • f + f') g = star a * Φ f g + Φ f' g := fun a f f' g hf hf' hg => by
    simp only [hΦ]
    rw [← integral_const_mul, ← integral_add ((hint f hf g hg).const_mul _) (hint f' hf' g hg)]
    congr 1; funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
    ring
  have Φr : ∀ (a : ℂ) (f g g' : Frames G → ℂ), f ∈ ValC G lam → g ∈ ValC G lam → g' ∈ ValC G lam →
      Φ f (a • g + g') = a * Φ f g + Φ f g' := fun a f g g' hf hg hg' => by
    simp only [hΦ]
    rw [← integral_const_mul, ← integral_add ((hint f hf g hg).const_mul _) (hint f hf g' hg')]
    congr 1; funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Φtr : ∀ (g : ι → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ τ, IsUnit (g τ).det), (∀ τ, (g τ)ᴴ * G τ * g τ = G τ) →
      ∀ f f', Φ (fun z => f (Frames.tr g hg z)) (fun z => f' (Frames.tr g hg z)) = Φ f f' := fun g hg hu f f' => by
    obtain ⟨k0, hk0⟩ := hs g hu
    have e : ∀ k, Frames.tr g hg (Frames.tr (m k) (hm k) y) = Frames.tr (m (k0 * k)) (hm _) y := fun k =>
      Subtype.ext (funext fun τ => by
        show g τ * (m k τ * y.1 τ) = m (k0 * k) τ * y.1 τ
        rw [hmul, hk0, Matrix.mul_assoc])
    simp only [hΦ, e]
    exact integral_mul_left_eq_self (fun k => f' (Frames.tr (m k) (hm k) y) * star (f (Frames.tr (m k) (hm k) y))) k0
  obtain ⟨c, e, he, he0, hce⟩ := (GlobalTheory.riesz_and_eigenvector_of_sesq_on_fun_space (Frames G) (ValC G lam) inferInstance ip Φ
    (fun a f f' g _ _ _ => hS.1 a f f' g) (fun a f g g' _ _ _ => hS.2 a f g g') (fun f g hf hg => hF.swap hG hf hg)
    (fun f hf h0 => by obtain ⟨r, hr, er⟩ := hF.pos hG hf h0; rw [er]; exact hr) Φl Φr).2
    (GlobalTheory.Core.Rk.Top.Model.valC_ne_bot G lam)
  obtain ⟨-, -, ia, is⟩ := GlobalTheory.sesq_rules_of_combination (ValC G lam) ip (fun a f f' g _ _ _ => hS.1 a f f' g)
    (fun a f g g' _ _ _ => hS.2 a f g g')
  obtain ⟨-, -, pa, ps⟩ := GlobalTheory.sesq_rules_of_combination (ValC G lam) Φ Φl Φr
  let W : Submodule ℂ (Frames G → ℂ) :=
    { carrier := {g | g ∈ ValC G lam ∧ ∀ f ∈ ValC G lam, Φ f g = c * ip f g}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun f hf => by
        rw [pa f a b hf ha.1 hb.1, ia f a b hf ha.1 hb.1, ha.2 f hf, hb.2 f hf, mul_add]⟩
      zero_mem' := ⟨zero_mem _, fun f hf => by
        have h1 := ps 0 f 0 hf (zero_mem _)
        have h2 := is 0 f 0 hf (zero_mem _)
        rw [zero_smul, zero_mul] at h1 h2
        rw [h1, h2, mul_zero]⟩
      smul_mem' := fun a b hb => ⟨Submodule.smul_mem _ _ hb.1, fun f hf => by
        rw [ps a f b hf hb.1, is a f b hf hb.1, hb.2 f hf]; ring⟩ }
  have hW : W = ValC G lam := by
    refine Formalism.L2.SG.Pf.valuation_character_irreducible ι n G (fun τ => Or.inl (hG τ)) lam W (fun g hg => hg.1) ?_ ?_
    · exact (Submodule.ne_bot_iff _).2 ⟨e, ⟨he, hce⟩, he0⟩
    · intro g hu F hFW
      have hg := unit_of_unitary hG hu
      refine ⟨fun z => F (Frames.tr g hg z), ⟨tr_mem lam g hg hFW.1, fun f hf => ?_⟩, fun z z' hz => ?_⟩
      · have hf' := tr_mem lam _ (isUnit_inv hg) hf
        have ef : f = fun z => (fun z => f (Frames.tr (fun τ => (g τ)⁻¹) (isUnit_inv hg) z)) (Frames.tr g hg z) :=
          funext fun z => by simp only [tr_inv_tr]
        have a1 := Φtr g hg hu (fun z => f (Frames.tr (fun τ => (g τ)⁻¹) (isUnit_inv hg) z)) F
        have a2 := hF.tr hG hg hu hf' hFW.1
        rw [← ef] at a1 a2
        exact a1.trans ((hFW.2 _ hf').trans (congrArg (c * ·) a2.symm))
      · exact congrArg F (Subtype.ext (funext fun τ => (hz τ).symm))
  have hall : ∀ f ∈ ValC G lam, ∀ g ∈ ValC G lam, Φ f g = c * ip f g := fun f hf g hg =>
    (show g ∈ W from hW ▸ hg).2 f hf
  obtain ⟨f0, hf0, hy⟩ := exists_val_ne lam y
  obtain ⟨r, hr, er⟩ := hF.pos hG hf0 (fun h => hy (by rw [h]; rfl))
  have h1 : ∀ τ, m 1 τ = 1 := fun τ => by
    have := hmul 1 1 τ
    rw [mul_one] at this
    calc m 1 τ = (m 1 τ)⁻¹ * (m 1 τ * m 1 τ) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hm 1 τ), Matrix.one_mul]
      _ = 1 := by rw [← this, Matrix.nonsing_inv_mul _ (hm 1 τ)]
  have hcn : Continuous fun k => Complex.normSq (f0 (Frames.tr (m k) (hm k) y)) :=
    Complex.continuous_normSq.comp (continuous_val hm hc y hf0)
  have hpos : 0 < ∫ k, Complex.normSq (f0 (Frames.tr (m k) (hm k) y)) ∂ν := by
    refine hcn.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun k => Complex.normSq_nonneg _) (x := 1) ?_
    have e1 : Frames.tr (m 1) (hm 1) y = y := Subtype.ext (funext fun τ => by
      show m 1 τ * y.1 τ = y.1 τ
      rw [h1, Matrix.one_mul])
    rw [e1]
    exact (Complex.normSq_pos.2 hy).ne'
  have hΦ0 : Φ f0 f0 = ((∫ k, Complex.normSq (f0 (Frames.tr (m k) (hm k) y)) ∂ν : ℝ) : ℂ) := by
    simp only [hΦ, Complex.star_def, Complex.mul_conj]
    exact integral_ofReal
  have hc0 := hall f0 hf0 f0 hf0
  rw [hΦ0, er] at hc0
  refine ⟨(∫ k, Complex.normSq (f0 (Frames.tr (m k) (hm k) y)) ∂ν) / r, div_pos hpos hr, fun ip' hF' _ f hf g hg => ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Complex.ofReal_div, hc0, mul_div_cancel_right₀ _ hr', hF'.eq hG hF hf hg]
  exact hall f hf g hg
end GlobalTheory.ValSchur
