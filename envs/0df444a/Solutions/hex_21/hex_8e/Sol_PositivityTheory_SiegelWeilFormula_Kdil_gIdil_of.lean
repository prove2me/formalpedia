-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.gIdil_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:06.576487+00:00
-- url     : https://prove2.me/submissions/94ef58b6-1891-44e4-a7b1-474fcf094490

import Definitions.hex_d1.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
import Definitions.hex_8c.hex_57.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Assembly
import Theorems.hex_e9.hex_27.Thm_P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_mul_const__ccf8b839917b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
set_option maxHeartbeats 400000
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution (hT : TAll) (hAux : AuxiliaryPrimeFunction) (hLE : LocOpEx) (hTP : ThetaPt) (hFP : FPSw) (hMC : MatCount)
    (hSD : SplitDom) (hTB : ThetaBdd) (hLF : LocFamG) (hBD : BigDense) (hHM : HolMean)
    (hDC : DerCont) (hSO : StripOK) : GIdil := by
  intro F E _ _ _ _ _ σ d R w Ψ hΨ φ hφ g X a ha
  unfold TAll at hT
  have hTA : ThetaAuto := hT.2.2.2.2
  obtain ⟨hμ0, hμT, hTA'⟩ := hTA F E σ d
  haveI : IsTopologicalGroup d.G := (hAux F E σ d).2.2.1
  haveI : Countable (Matrix (Fin d.m) (Fin d.n) E) := hMC E d.m d.n
  obtain ⟨L, hL⟩ := hLE F E σ d R w
  obtain ⟨y₀, Ψ', hsplit, hgauss⟩ := hSD F E σ d R w L hL Ψ hΨ g
  obtain ⟨Gf, hGt, hGd, hGc, hGb, hGr⟩ := hLF F E σ d R w L hL X a ha
  obtain ⟨hUo, hUt, hUb⟩ := hSO d.n X
  set ν : Measure (UA σ d.A.J) := ((d.μ.restrict d.D) Set.univ)⁻¹ • d.μ.restrict d.D with hν
  have hνu : ν Set.univ = 1 := by
    rw [hν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ0 hμT
  haveI : IsFiniteMeasure ν := ⟨by rw [hνu]; exact ENNReal.one_lt_top⟩
  let Mt : UA σ d.A.J → Matrix (Fin d.m) (Fin d.n) E → Mx F E d.m d.n := fun h k => mat h⁻¹ * incM F k
  let Fk : GR d.n → ℂ → UA σ d.A.J → Matrix (Fin d.m) (Fin d.n) E → ℂ :=
    fun p z h k => Gf (y₀ * p) z (R.loc w (Mt h k)) * Ψ' (Mt h k)
  have hsum : ∀ (P : PX d.m d.n) (y : GR d.n) (h : UA σ d.A.J),
      thetaSum F ((d.om (g * R.ι w y)) ((d.S h) (φ P))) =
        ∑' k, L (y₀ * y) (fP P) (R.loc w (Mt h k)) * Ψ' (Mt h k) := by
    intro P y h
    rw [hTP F E σ d (φ P) (hφ P).1 (g * R.ι w y) h,
      hsplit (φ P) (hφ P).1 (fP P) (hFP d.m d.n P) (hφ P).2 y]
    rfl
  have hid : ∀ (p : GR d.n) (t : ℝ) (h : UA σ d.A.J),
      ∑' k, Fk p t h k = thetaSum F ((d.om (g * R.ι w (p * a t))) ((d.S h) (φ 1))) := by
    intro p t h
    rw [hsum 1 (p * a t) h]
    refine tsum_congr fun k => ?_
    show Gf (y₀ * p) (t : ℂ) (R.loc w (Mt h k)) * Ψ' (Mt h k) = _
    rw [hGt, mul_assoc y₀ p (a t)]
  have hshift : Continuous fun q : GR d.n × ℂ => (y₀ * q.1, q.2) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hdiff : ∀ p h k, DifferentiableOn ℂ (fun z => Fk p z h k) (strip X) :=
    fun p h k => (hGd (y₀ * p) _).mul_const _
  have hcont : ∀ h k, ContinuousOn (fun q : GR d.n × ℂ => Fk q.1 q.2 h k) (Set.univ ×ˢ strip X) := by
    intro h k
    have hmap : Set.MapsTo (fun q : GR d.n × ℂ => (y₀ * q.1, q.2)) (Set.univ ×ˢ strip X)
        (Set.univ ×ˢ strip X) := fun q hq => ⟨Set.mem_univ _, hq.2⟩
    exact ((hGc (R.loc w (Mt h k))).comp hshift.continuousOn hmap).mul continuousOn_const
  have hmeas : ∀ (p : GR d.n) (t : ℝ), (t : ℂ) ∈ strip X →
      AEStronglyMeasurable (fun h => ∑' k, Fk p t h k) ν := by
    intro p t _
    have hI := (hTA' (φ 1) (hφ 1).1).1 (g * R.ι w (p * a t))
    have he : (fun h => ∑' k, Fk p t h k) =
        fun h => thetaSum F ((d.om (g * R.ι w (p * a t))) ((d.S h) (φ 1))) :=
      funext fun h => hid p t h
    rw [he]
    exact hI.aestronglyMeasurable.smul_measure _
  have hdom : ∀ q ∈ Set.univ ×ˢ strip X, ∃ N ∈ 𝓝 q,
      ∃ (M : UA σ d.A.J → Matrix (Fin d.m) (Fin d.n) E → ℝ) (b : UA σ d.A.J → ℝ),
        (∀ h, Summable (M h)) ∧ Integrable b ν ∧ (∀ h, ∑' k, M h k ≤ b h) ∧
          ∀ q' ∈ N, q'.2 ∈ strip X → ∀ h k, ‖Fk q'.1 q'.2 h k‖ ≤ M h k := by
    intro q hq
    obtain ⟨N, hN, C, δ, hδ, hb⟩ := hGb (y₀ * q.1, q.2) ⟨Set.mem_univ _, hq.2⟩
    obtain ⟨K, hK⟩ := hTB F E σ d _ (hgauss δ hδ)
    refine ⟨(fun q : GR d.n × ℂ => (y₀ * q.1, q.2)) ⁻¹' N, hshift.continuousAt.preimage_mem_nhds hN,
      fun h k => max C 0 * ‖R.tens w (fun u => ((Real.exp (-δ * sq u) : ℝ) : ℂ)) Ψ' (Mt h k)‖,
      fun _ => max C 0 * K, fun h => (hK h).1.mul_left _, integrable_const _, fun h => ?_, ?_⟩
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hK h).2 (le_max_right _ _)
    · intro q' hq' hq'U h k
      have hb' := hb (y₀ * q'.1, q'.2) hq' hq'U (R.loc w (Mt h k))
      show ‖Gf (y₀ * q'.1) q'.2 (R.loc w (Mt h k)) * Ψ' (Mt h k)‖ ≤
        max C 0 * ‖((Real.exp (-δ * sq (R.loc w (Mt h k))) : ℝ) : ℂ) * Ψ' (Mt h k)‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hb'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (norm_nonneg _)
  obtain ⟨hHc, hHd, hHr⟩ := hHM (GR d.n) (UA σ d.A.J) (Matrix (Fin d.m) (Fin d.n) E) ν (strip X)
    hUo hUb Fk hdiff hcont hmeas hdom
  have h0 : (0 : ℂ) ∈ strip X := by simpa using hUt 0
  refine ⟨strip X, fun y z => ∫ h, ∑' k, Fk y z h k ∂ν, hUo, hUt, hHc,
    fun y => ⟨hHd y, fun t => ?_, fun r => ?_⟩⟩
  · show ∫ h, ∑' k, Fk y t h k ∂ν = ∫ h, thetaSum F ((d.om (g * R.ι w (y * a t))) ((d.S h) (φ 1))) ∂ν
    exact integral_congr_ae (ae_of_all _ fun h => hid y t h)
  · have hDC' : ContinuousOn
        (fun q : GR d.n × ℂ => iteratedDeriv r (fun z => ∫ h, ∑' k, Fk q.1 z h k ∂ν) q.2)
        (Set.univ ×ˢ strip X) :=
      hDC (GR d.n) (strip X) hUo (fun y z => ∫ h, ∑' k, Fk y z h k ∂ν) hHc hHd r
    have hcL : Continuous fun y : GR d.n => iteratedDeriv r (fun z => ∫ h, ∑' k, Fk y z h k ∂ν) 0 :=
      hDC'.comp_continuous (f := fun y : GR d.n => (y, (0 : ℂ)))
        (continuous_id.prodMk continuous_const) (fun y => ⟨Set.mem_univ _, h0⟩)
    have hcR : Continuous fun y : GR d.n => d.I (φ ((dil (2 * Real.pi) X ^ r) 1)) (g * R.ι w y) :=
      (hTA' _ (hφ _).1).2.1.comp (continuous_const.mul (R.cont w))
    have hdense : Dense {y : GR d.n | (Matrix.toBlocks₂₂ (mR (y₀ * y))).det ≠ 0} :=
      (hBD d.n).preimage (isOpenMap_mul_left y₀)
    have heq := Continuous.ext_on hdense hcL hcR (fun y hy => by
      show iteratedDeriv r (fun z => ∫ h, ∑' k, Fk y z h k ∂ν) 0 =
        ∫ h, thetaSum F ((d.om (g * R.ι w y)) ((d.S h) (φ ((dil (2 * Real.pi) X ^ r) 1)))) ∂ν
      rw [hHr y 0 h0 r]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      show ∑' k, iteratedDeriv r (fun z => Fk y z h k) 0 =
        thetaSum F ((d.om (g * R.ι w y)) ((d.S h) (φ ((dil (2 * Real.pi) X ^ r) 1))))
      rw [hsum _ y h]
      refine tsum_congr fun k => ?_
      show iteratedDeriv r (fun z => Gf (y₀ * y) z (R.loc w (Mt h k)) * Ψ' (Mt h k)) 0 = _
      rw [iteratedDeriv_mul_const' (fun z => Gf (y₀ * y) z (R.loc w (Mt h k))) (Ψ' (Mt h k)) r]
      show iteratedDeriv r (fun z => Gf (y₀ * y) z (R.loc w (Mt h k))) 0 * Ψ' (Mt h k) = _
      rw [hGr (y₀ * y) hy r])
    exact congrFun heq y
end PositivityTheory.SiegelWeilFormula.Kdil
