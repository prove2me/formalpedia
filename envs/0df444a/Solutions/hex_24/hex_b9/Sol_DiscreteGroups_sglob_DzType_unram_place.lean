-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.unram_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:08:49.439833+00:00
-- url     : https://prove2.me/submissions/ea74bf00-012e-4edd-a8a1-4cfe31a6321f

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAe
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Theorems.hex_26.hex_fb.Thm_DiscreteGroups_sglob_DzType_natCast_mem_of_normV
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
set_option linter.deprecated false
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {E L Ω : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Field Ω] [Algebra E L]
    [Algebra E Ω] [Algebra L Ω] [IsScalarTower E L Ω] [IsAlgClosure E Ω] [IsAlgClosure L Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (v : HeightOneSpectrum (𝓞 L))
    (hv : IsPlaceOver A v) (hL : IsLocalExt L h)
    (hI : ∀ σ ∈ Ine (F := E) A, ∀ x : L, (σ : G E Ω) (algebraMap L Ω x) = algebraMap L Ω x)
    (hgw : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2) (hN : normV w = g) :
    ((g : ℕ) : 𝓞 L) ∈ v.asIdeal ∧ ((g : ℕ) : 𝓞 L) ∉ v.asIdeal ^ 2 ∧ normV v = g ^ Module.finrank E L := by
  classical
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : w.asIdeal.IsMaximal := w.isMaximal

  have hvw : ∀ x : 𝓞 E, x ∈ w.asIdeal ↔ algebraMap (𝓞 E) (𝓞 L) x ∈ v.asIdeal := fun x => by
    rw [← h x, ← hv (algebraMap (𝓞 E) (𝓞 L) x)]
    have e1 : algebraMap L Ω ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L) = algebraMap E Ω (x : E) :=
      (IsScalarTower.algebraMap_apply E L Ω (x : E)).symm
    rw [e1]
  have : v.asIdeal.LiesOver w.asIdeal := ⟨Ideal.ext fun x => (hvw x).trans Iff.rfl⟩
  have hgmem : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal := natCast_mem_of_normV w g 1 Nat.one_pos (by rw [hN, pow_one])
  have hgv : ((g : ℕ) : 𝓞 L) ∈ v.asIdeal := by
    have := (hvw _).1 hgmem
    rwa [map_natCast] at this

  set f := w.asIdeal.inertiaDeg' v.asIdeal with hf_def
  have hnorm : normV v = normV w ^ f := by
    have hn : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)), normV u = Ideal.absNorm u.asIdeal :=
      fun u => by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [hn, hn]
    exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver v.asIdeal w.asIdeal w.isPrime w.ne_bot
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with hf | hf
    · have := one_lt_normV v
      rw [hnorm, hf, pow_zero] at this
      exact absurd this (lt_irrefl 1)
    · exact hf

  let S : Subgroup (Weil h) :=
    { carrier := {τ | ∀ x : L, (τ : G E Ω) (algebraMap L Ω x) = algebraMap L Ω x}
      mul_mem' := fun {a b} ha hb x => by
        show ((a * b : Weil h) : G E Ω) (algebraMap L Ω x) = _
        rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hb x, ha x]
      one_mem' := fun x => rfl
      inv_mem' := fun {a} ha x => by
        show ((a⁻¹ : Weil h) : G E Ω) (algebraMap L Ω x) = _
        rw [Subgroup.coe_inv]
        conv_lhs => rw [← ha x]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  have hS : ∀ τ : Weil h, τ ∈ S ↔ ∀ x : L, (τ : G E Ω) (algebraMap L Ω x) = algebraMap L Ω x := fun _ => Iff.rfl
  have hIS : ∀ τ : Weil h, deg τ = 0 → τ ∈ S := fun τ hτ x => hI _ (deg_eq_zero_iff.1 hτ) x

  obtain ⟨φ, hφ⟩ := ReciprocityTheory.Gal.exists_isFrob hv
  have hφA : ActsAs A (normV w) (AlgEquiv.restrictScalars E φ) f 0 := by
    refine ⟨?_, fun x hx => ?_⟩
    · show AlgEquiv.restrictScalars E φ • A = A
      have hd : φ • A = A := hφ.1
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      conv_rhs => rw [← hd]
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      exact Iff.rfl
    · have := hφ.2 x hx
      rw [hnorm] at this
      simpa using this
  let φW : Weil h := ⟨_, ⟨f, 0, hφA⟩⟩
  have hφdeg : deg φW = f := by rw [deg_eq hφA]; simp
  have hφS : φW ∈ S := fun x => φ.commutes x

  let Φ : Weil h → (L →ₐ[E] Ω) := fun τ => ((τ : G E Ω) : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E L Ω)
  have hΦS : ∀ τ s : Weil h, s ∈ S → Φ (τ * s) = Φ τ := fun τ s hs => AlgHom.ext fun x => by
    show ((τ * s : Weil h) : G E Ω) (algebraMap L Ω x) = (τ : G E Ω) (algebraMap L Ω x)
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hs x]
  have hΦsurj : ∀ ψ : L →ₐ[E] Ω, ∃ τ : Weil h, Φ τ = ψ := fun ψ => by
    let σ : G E Ω := AlgEquiv.ofBijective (ψ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
    obtain ⟨τ, hτ⟩ := hL σ
    refine ⟨τ, AlgHom.ext fun x => ?_⟩
    show (τ : G E Ω) (algebraMap L Ω x) = ψ x
    rw [hτ x]
    show ψ.liftNormal Ω (algebraMap L Ω x) = ψ x
    rw [AlgHom.liftNormal_commutes]
    rfl

  let φ₀ := frob h
  have hφ₀f : φ₀ ^ (f : ℤ) ∈ S := by
    have hk : deg (φW⁻¹ * φ₀ ^ (f : ℤ)) = 0 := by
      rw [deg_mul, deg_inv, deg_zpow, hφdeg, deg_frob]; ring
    have := S.mul_mem hφS (hIS _ hk)
    rwa [mul_inv_cancel_left] at this
  have hcover : ∀ ψ : L →ₐ[E] Ω, ∃ j : Fin f, Φ (φ₀ ^ (j : ℕ)) = ψ := fun ψ => by
    obtain ⟨τ, rfl⟩ := hΦsurj ψ
    obtain ⟨ι, hι⟩ := exists_eq_zpow_mul (deg_frob (h := h)) τ
    have hfz : (0 : ℤ) < f := by exact_mod_cast hf0
    set d := deg τ
    have hd : d = d % f + f * (d / f) := by have := Int.emod_def d f; linarith
    have hj0 : 0 ≤ d % f := Int.emod_nonneg d hfz.ne'
    have hjf : d % f < f := Int.emod_lt_of_pos d hfz
    refine ⟨⟨(d % f).toNat, by omega⟩, ?_⟩
    show Φ (φ₀ ^ (d % f).toNat) = Φ τ
    have hs : (φ₀ ^ (f : ℤ)) ^ (d / f) * ineIncl h ι ∈ S :=
      S.mul_mem (S.zpow_mem hφ₀f _) (hIS _ (deg_ineIncl ι))
    have e1 : φ₀ ^ d = φ₀ ^ ((d % f).toNat : ℕ) * (φ₀ ^ (f : ℤ)) ^ (d / f) := by
      conv_lhs => rw [hd]
      rw [zpow_add, zpow_mul, ← zpow_natCast, Int.toNat_of_nonneg hj0]
    have e : τ = φ₀ ^ ((d % f).toNat : ℕ) * ((φ₀ ^ (f : ℤ)) ^ (d / f) * ineIncl h ι) := by
      rw [← mul_assoc, ← e1]
      exact hι
    have key : Φ τ = Φ (φ₀ ^ ((d % f).toNat : ℕ)) := by
      rw [e]
      exact hΦS _ _ hs
    exact key.symm
  have hcard : Module.finrank E L ≤ f := by
    have h1 := Fintype.card_le_of_surjective (fun j : Fin f => Φ (φ₀ ^ (j : ℕ))) hcover
    rw [AlgHom.card] at h1
    simpa using h1

  have hw0 : w.asIdeal ≠ ⊥ := w.ne_bot
  have hmem : v.asIdeal ∈ IsDedekindDomain.primesOverFinset w.asIdeal (𝓞 L) :=
    (IsDedekindDomain.mem_primesOverFinset_iff hw0 _).2 ⟨v.isPrime, inferInstance⟩
  have hsum := Ideal.sum_ramification_inertia (𝓞 L) E L hw0
  have hle : Ideal.ramificationIdx' w.asIdeal v.asIdeal * f ≤ Module.finrank E L := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P => Ideal.ramificationIdx' w.asIdeal P * Ideal.inertiaDeg' w.asIdeal P)
      (fun _ _ => Nat.zero_le _) hmem
  have he0 : Ideal.ramificationIdx' w.asIdeal v.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver v.asIdeal hw0
  have hfn : f = Module.finrank E L := by
    have : f ≤ Ideal.ramificationIdx' w.asIdeal v.asIdeal * f := Nat.le_mul_of_pos_left f (Nat.pos_of_ne_zero he0)
    omega
  have he1 : Ideal.ramificationIdx' w.asIdeal v.asIdeal = 1 := by
    rw [hfn] at hle
    have hn0 : 0 < Module.finrank E L := Module.finrank_pos
    have : Ideal.ramificationIdx' w.asIdeal v.asIdeal ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      have := Nat.mul_le_mul_right (Module.finrank E L) hc
      omega
    omega
  refine ⟨hgv, fun hg2 => ?_, by rw [hnorm, hN, hfn]⟩

  obtain ⟨J, hJ⟩ : w.asIdeal ∣ Ideal.span {((g : ℕ) : 𝓞 E)} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hgmem)
  have hJw : ¬ J ≤ w.asIdeal := fun hJle => hgw (by
    have : Ideal.span {((g : ℕ) : 𝓞 E)} ≤ w.asIdeal ^ 2 := by
      rw [hJ, pow_two]; exact Ideal.mul_mono_right hJle
    exact this (Ideal.mem_span_singleton_self _))
  have hmapJ : ¬ v.asIdeal ∣ Ideal.map (algebraMap (𝓞 E) (𝓞 L)) J := fun hd => hJw (by
    intro y hy
    have := Ideal.dvd_iff_le.1 hd (Ideal.mem_map_of_mem _ hy)
    exact (hvw y).2 this)
  have hdiv : v.asIdeal ^ 2 ∣ Ideal.map (algebraMap (𝓞 E) (𝓞 L)) w.asIdeal *
      Ideal.map (algebraMap (𝓞 E) (𝓞 L)) J := by
    rw [← Ideal.map_mul, ← hJ, Ideal.map_span, Set.image_singleton, map_natCast]
    exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hg2)
  have hprime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have hw2 := Ideal.dvd_iff_le.1 (hprime.pow_dvd_of_dvd_mul_right 2 hmapJ hdiv)

  by_cases hb : ∀ k : ℕ, Ideal.map (algebraMap (𝓞 E) (𝓞 L)) w.asIdeal ≤ v.asIdeal ^ k
  · have := Ideal.ramificationIdx'_eq_zero (p := w.asIdeal) (P := v.asIdeal) fun k => ⟨k + 1, hb (k + 1), by omega⟩
    omega
  · obtain ⟨k0, hk0⟩ := not_forall.1 hb
    have hbdd : BddAbove {k | Ideal.map (algebraMap (𝓞 E) (𝓞 L)) w.asIdeal ≤ v.asIdeal ^ k} := by
      refine ⟨k0, fun k hk => ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hk0 (hk.trans (Ideal.pow_le_pow_right hlt.le))
    have h2 : 2 ≤ Ideal.ramificationIdx' w.asIdeal v.asIdeal := le_csSup hbdd hw2
    omega
end DiscreteGroups.sglob.DzType
