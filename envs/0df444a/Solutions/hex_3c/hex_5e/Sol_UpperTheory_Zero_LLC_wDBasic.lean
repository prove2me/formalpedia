-- Prove2me | solution 1 for UpperTheory.Zero.LLC.wDBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:05:28.543638+00:00
-- url     : https://prove2.me/submissions/81a12d7e-11d1-49a5-8600-91df96df35b7

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDualTamePart
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Definitions.hex_61.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_WDBasic
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1b.hex_e5.Thm_Formalism_L2_NR_charpoly_inv_of_eq
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_bb.hex_8a.Thm_GlobalTheory_RowTie_EigTwist_roots_charpoly_smul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6b.hex_d7.Thm_GlobalTheory_WeilDeligne_LabDual_charpoly_dualMap
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_WeilDeligne_exists_eq_zpow_mul
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
namespace UpperTheory.Zero.LLC.WDB
section LinAlg
variable {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
private theorem irr_iff (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ S : Submodule ℂ V, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  constructor
  · intro hρ
    refine ⟨?_, fun S hS => ?_⟩
    · obtain ⟨x, y, hxy⟩ := hρ.toNontrivial.exists_pair_ne
      by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      exact hxy (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases hρ.eq_bot_or_eq_top ⟨S, fun g v hv => hS g v hv⟩ with h | h
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · rintro ⟨hV, H⟩
    have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := fun h =>
      bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)
    refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := fun S => ?_ }
    rcases H S.toSubmodule (fun g v hv => S.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
private theorem irr_of_equiv {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (hρ : ρ.IsIrreducible) : ρ'.IsIrreducible := by
  obtain ⟨hV, H⟩ := (irr_iff ρ).1 hρ
  refine (irr_iff ρ').2 ⟨e.injective.nontrivial, fun S hS => ?_⟩
  have hinv : ∀ g, ∀ v ∈ S.comap (e : V →ₗ[ℂ] V'), ρ g v ∈ S.comap (e : V →ₗ[ℂ] V') := by
    intro g v hv
    have hv' : e v ∈ S := hv
    show e (ρ g v) ∈ S
    rw [he]
    exact hS g _ hv'
  rcases H _ hinv with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have : e.symm v ∈ S.comap (e : V →ₗ[ℂ] V') := by simpa using hv
    rw [h, Submodule.mem_bot] at this
    simpa using this
  · right
    rw [eq_top_iff]
    intro v _
    have : e.symm v ∈ S.comap (e : V →ₗ[ℂ] V') := by rw [h]; trivial
    simpa using this
private theorem irr_dual [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  obtain ⟨hV, H⟩ := (irr_iff ρ).1 hρ
  refine (irr_iff ρ.dual).2 ⟨inferInstance, fun S hS => ?_⟩
  have hT := H S.dualCoannihilator (fun g v hv => ?_)
  · rcases hT with h | h
    · right
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
      rw [h] at this
      rw [← this]
      simp
    · left
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
      rw [h] at this
      rw [← this]
      simp
  · rw [Submodule.mem_dualCoannihilator] at hv ⊢
    intro f hf
    have := hv _ (hS g⁻¹ f hf)
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this
private theorem prod_roots [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    f.charpoly.roots.prod = LinearMap.det f := by
  rw [← LinearMap.charpoly_toMatrix f (Module.finBasis ℂ V), ← Matrix.det_eq_prod_roots_charpoly,
    LinearMap.det_toMatrix]
private theorem charpoly_inv_prod {n : ℕ} (f g : Module.End ℂ (Fin n → ℂ)) (hfg : f * g = 1)
    (s : Multiset ℂ) (hs : f.charpoly = (s.map fun μ => X - C μ).prod) :
    g.charpoly = (s.map fun μ => X - C μ⁻¹).prod := by
  have e : ∀ k : Module.End ℂ (Fin n → ℂ), (LinearMap.toMatrix' k).charpoly = k.charpoly := fun k => by
    rw [← LinearMap.toMatrix_eq_toMatrix', LinearMap.charpoly_toMatrix]
  have hM : LinearMap.toMatrix' f * LinearMap.toMatrix' g = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : f ∘ₗ g = LinearMap.id := hfg
    rw [this, LinearMap.toMatrix'_id]
  have h1 := Formalism.L2.NR.charpoly_inv_of_eq (LinearMap.toMatrix' f) (IsUnit.of_mul_eq_one _ hM) s
    (by rw [← hs]; exact e f)
  rw [Matrix.inv_eq_right_inv hM] at h1
  rw [← h1]
  exact (e g).symm
end LinAlg
section WDFacts
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
private theorem isIrrWD_mk (a : WDRep h V) (ha : a.ρ.IsIrreducible) : IsIrrWD (WD.mk a) := by
  obtain ⟨e, he, -⟩ := WD.iso_std a
  exact ⟨(WD.std a).1, (WD.std a).2, WD.sound (WD.iso_std a).symm, irr_of_equiv e he ha⟩
private theorem isTameWD_mk (a : WDRep h V)
    (ha : ∀ σ : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) → a.ρ σ = 1) : IsTameWD (WD.mk a) :=
  ⟨(WD.std a).1, (WD.std a).2, WD.sound (WD.iso_std a).symm,
    fun σ hσ => (WD.iso_std a).ρ_eq_one (ha σ hσ)⟩
private theorem monodromy_zero_of_irreducible (a : WDRep h V) (ha : a.ρ.IsIrreducible) : a.N = 0 := by
  obtain ⟨hV, H⟩ := (irr_iff a.ρ).1 ha
  have hq : ((normV w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot
  have hinv : ∀ σ, ∀ v ∈ LinearMap.ker a.N, a.ρ σ v ∈ LinearMap.ker a.N := by
    intro σ v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := a.comm_apply σ v
    rw [hv, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (zpow_ne_zero _ hq)
  rcases H _ hinv with h0 | h0
  · exfalso
    have hu : IsUnit a.N := (LinearMap.isUnit_iff_ker_eq_bot _).2 h0
    obtain ⟨k, hk⟩ := a.nilpotent
    have := hu.pow k
    rw [hk] at this
    exact not_isUnit_zero this
  · exact LinearMap.ker_eq_top.mp h0
private theorem irr_twist (b : WDRep h V) (ξ : Weil h →* ℂˣ) (hξ : IsSmooth ξ)
    (hb : b.ρ.IsIrreducible) : (b.twist ξ hξ).ρ.IsIrreducible := by
  obtain ⟨hV, H⟩ := (irr_iff b.ρ).1 hb
  refine (irr_iff _).2 ⟨hV, fun S hS => H S fun σ v hv => ?_⟩
  have h1 := S.smul_mem ((ξ σ : ℂ)⁻¹) (hS σ v hv)
  simpa [smul_smul] using h1
end WDFacts
end UpperTheory.Zero.LLC.WDB
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory.Zero.LLC.WDB
namespace UpperTheory.Zero.LLC
theorem _root_.solution :
    UpperTheory.Zero.LLC.WDBasic := by
  intro E Ω _ _ _ _ _ A w h V
  obtain ⟨n, a, rfl⟩ := V.exists_rep
  have hcoe : ∀ (t : Ine (F := E) A) (x : WD h), x.inePol (t : G E Ω) = x.charPol (ineIncl h t) :=
    fun t x => WD.inePol_of_mem_Ine x t.2
  refine ⟨?_, ?_, ⟨frob h, deg_frob⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Units.map (LinearMap.det : Module.End ℂ (Fin n → ℂ) →* ℂ)).comp a.ρ.toHomUnits, fun σ => ?_⟩
    rw [WD.eig_mk, prod_roots]
    rfl
  · intro φ δ δ' hφ h1 h2
    refine MonoidHom.ext fun σ => ?_
    obtain ⟨τ, hτ⟩ := exists_eq_zpow_mul hφ σ
    rw [hτ, map_mul, map_mul, map_zpow, map_zpow, h1, h2]
  · rintro ⟨m, b, hb, hirr⟩
    rw [← hb]
    obtain ⟨hV, -⟩ := (irr_iff b.ρ).1 hirr
    refine ⟨(WD.monodromyZero_ofWeilDeligneRepClass_iff b).2 (monodromy_zero_of_irreducible b hirr), ?_, ?_⟩
    · rw [WD.lpDim_mk]
      exact Module.finrank_pos
    · rw [WD.lpDual_mk]
      exact isIrrWD_mk _ (irr_dual hirr)
  · rintro ⟨m, b, hb, hw⟩
    rw [← hb, WD.lpDual_mk]
    refine isTameWD_mk _ fun σ hσ => ?_
    have h1 : b.ρ σ⁻¹ = 1 := by
      rw [← one_mul (b.ρ σ⁻¹), ← hw σ hσ, ← map_mul, mul_inv_cancel, map_one, hw σ hσ]
    rw [WDRep.dual_ρ, h1]
    ext
    simp
  · rw [WD.lpDual_mk, WD.lpDim_mk, WD.lpDim_mk, Subspace.dual_finrank_eq]
  · intro σ
    rw [WD.lpDual_mk, WD.eig_mk, WD.eig_mk, WDRep.dual_ρ, GlobalTheory.WeilDeligne.LabDual.charpoly_dualMap,
      prod_roots, prod_roots]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  · intro t m hm
    rw [hcoe, WD.charPol_mk] at hm
    have hm' : (a.ρ (ineIncl h t)).charpoly = ((m.map fun z : ℂˣ => (z : ℂ)).map fun z => X - C z).prod := by
      have hb : (do let x ← m; pure (x : ℂ) : Multiset ℂ) = m.map fun z : ℂˣ => (z : ℂ) :=
        Multiset.bind_singleton _ _
      rw [hm, hb]
    refine ⟨?_, ?_, fun ξ hξ => ?_⟩
    · rw [WD.eig_mk, hm', roots_multiset_prod_X_sub_C]
      exact (map_multiset_prod (Units.coeHom ℂ) m).symm
    · rw [hcoe, WD.lpDual_mk, WD.charPol_mk, WDRep.dual_ρ, GlobalTheory.WeilDeligne.LabDual.charpoly_dualMap,
        charpoly_inv_prod (a.ρ (ineIncl h t)) (a.ρ (ineIncl h t)⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]) _ hm',
        Multiset.map_map]
      simp
    · rw [hcoe, WD.lpTwist_mk, WD.charPol_mk, WDRep.twist_ρ]
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
        GlobalTheory.RowTie.EigTwist.roots_charpoly_smul, hm', roots_multiset_prod_X_sub_C,
        Multiset.map_map, Multiset.map_map]
      simp
  · intro ξ hξ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · rintro ⟨m, b, hb, hirr⟩
      rw [← hb, WD.lpTwist_mk]
      exact isIrrWD_mk _ (irr_twist b ξ hξ hirr)
    · intro σ
      rw [WD.lpTwist_mk, WD.eig_mk, WD.eig_mk, WDRep.twist_ρ, prod_roots, prod_roots, LinearMap.det_smul,
        WD.lpDim_mk, mul_comm]
    · intro ξ' hξ' h''
      rw [WD.lpTwist_mk, WD.lpTwist_mk, WD.lpTwist_mk]
      refine WD.sound ⟨.refl _ _, fun σ v => ?_, fun v => rfl⟩
      simp [smul_smul, mul_comm]
    · rintro rfl
      rw [WD.lpTwist_mk]
      exact WD.sound ⟨.refl _ _, fun σ v => by simp, fun v => rfl⟩
    · intro hξ'
      rw [WD.lpTwist_mk, WD.lpDual_mk, WD.lpDual_mk, WD.lpTwist_mk]
      refine WD.sound ⟨.refl _ _, fun σ f => ?_, fun f => rfl⟩
      ext v
      simp
    · rintro hw ⟨m, b, hb, hb1⟩
      rw [← hb, WD.lpTwist_mk]
      refine isTameWD_mk _ fun σ hσ => ?_
      simp [hw σ hσ, hb1 σ hσ]
    · rintro hpos ⟨m, b, hb, hb1⟩ ⟨m', c, hc, hc1⟩ σ hσ
      rw [← hb, WD.lpTwist_mk] at hc
      rw [← hb, WD.lpDim_mk] at hpos
      have h1 := (WD.mk_eq_mk.mp hc).ρ_eq_one (hc1 σ hσ)
      rw [WDRep.twist_ρ, hb1 σ hσ] at h1
      have hV : Nontrivial (Fin m → ℂ) := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin m → ℂ)
      have h2 : ((ξ σ : ℂ) - 1) • v = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        simpa using LinearMap.congr_fun h1 v
      exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv))
end UpperTheory.Zero.LLC
