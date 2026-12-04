-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDisc.bessel_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:17.640636+00:00
-- url     : https://prove2.me/submissions/1b470383-30ce-4115-a656-48bd697a8e32

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_74.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteInterCompact
import Definitions.hex_fc.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniform
import Theorems.hex_60.hex_0f.Thm_GlobalTheory_CompanionTheory_FinDisc_memLp_two_of_lintegral_ne_top
import Theorems.hex_4a.hex_89.Thm_GlobalTheory_CompanionTheory_FinDisc_ofReal_integral_sq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_15.hex_3a.Thm_GlobalTheory_CompanionTheory_ReproBessel_finite_inter_compact
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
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
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
namespace GlobalTheory.CompanionTheory.FinDisc
private theorem orth_sum_lemma {X : Type*} [MeasurableSpace X] {ν : Measure X} {n : ℕ}
    (ψ : Fin n → X → ℂ) (hm : ∀ i, AEStronglyMeasurable (ψ i) ν)
    (h1 : ∀ i, ∫⁻ x, ‖ψ i x‖ₑ ^ 2 ∂ν = 1)
    (h0 : ∀ i j, i ≠ j → ∫ x, ψ i x * (starRingEnd ℂ) (ψ j x) ∂ν = 0) (c : Fin n → ℂ) :
    ∫⁻ x, ‖∑ i, c i * ψ i x‖ₑ ^ 2 ∂ν = ∑ i, ‖c i‖ₑ ^ 2 := by
  have hL : ∀ i, MemLp (ψ i) 2 ν := fun i =>
    memLp_two_of_lintegral_ne_top (hm i) (by rw [h1 i]; exact ENNReal.one_ne_top)
  have hg : MemLp (fun x => ∑ i, c i * ψ i x) 2 ν := by
    have := memLp_finsetSum' (μ := ν) (p := 2) Finset.univ (fun i _ => (hL i).const_mul (c i))
    convert this using 1
    ext x
    simp [Finset.sum_apply]
  have hint : ∀ i j, Integrable (fun x => ψ i x * (starRingEnd ℂ) (ψ j x)) ν := fun i j =>
    (hL i).integrable_mul (hL j).star
  have hdiag : ∀ i, ∫ x, ψ i x * (starRingEnd ℂ) (ψ i x) ∂ν = 1 := by
    intro i
    have h := ofReal_integral_sq (hL i)
    rw [h1 i, ENNReal.ofReal_eq_one] at h
    simp_rw [Complex.mul_conj']
    rw [show (fun x => ((‖ψ i x‖ : ℂ)) ^ 2) = fun x => (((‖ψ i x‖ ^ 2 : ℝ)) : ℂ) by
      ext x; push_cast; rfl]
    rw [integral_complex_ofReal, h]
    simp
  rw [← ofReal_integral_sq hg]
  have key : ((∫ x, ‖∑ i, c i * ψ i x‖ ^ 2 ∂ν : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have e1 : ∀ x, (((‖∑ i, c i * ψ i x‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i, ∑ j, (c i * (starRingEnd ℂ) (c j)) * (ψ i x * (starRingEnd ℂ) (ψ j x)) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul]
      ring
    simp_rw [e1]
    have e2 : ∀ i, ∫ x, ∑ j, (c i * (starRingEnd ℂ) (c j)) * (ψ i x * (starRingEnd ℂ) (ψ j x)) ∂ν
        = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [integral_finsetSum _ (fun j _ => (hint i j).const_mul _)]
      simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [h0 i j (Ne.symm hji), mul_zero])
        (fun h => absurd (Finset.mem_univ i) h), hdiag i, mul_one, Complex.mul_conj']
      push_cast
      rfl
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint i j).const_mul _)),
      Finset.sum_congr rfl (fun i _ => e2 i)]
    push_cast
    rfl
  have key' : (∫ x, ‖∑ i, c i * ψ i x‖ ^ 2 ∂ν) = ∑ i, ‖c i‖ ^ 2 := by exact_mod_cast key
  rw [key', ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
private theorem lintegral_mul_sq_le_lemma_2 {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w h : X → ENNReal} (hw : AEMeasurable w ν) (hh : AEMeasurable h ν) :
    (∫⁻ x, w x * h x ∂ν) ^ 2 ≤ (∫⁻ x, w x ∂ν) * ∫⁻ x, w x * h x ^ 2 ∂ν := by
  have e0 : ∀ y : ENNReal, y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
    intro y
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e0' : ∀ y : ENNReal, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by rw [sq, e0]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (hw.pow_const (1 / 2 : ℝ)) ((hw.pow_const (1 / 2 : ℝ)).mul hh)
  have e1 : ∀ x, w x ^ (1 / 2 : ℝ) * (w x ^ (1 / 2 : ℝ) * h x) = w x * h x := by
    intro x
    rw [← mul_assoc, e0]
  have e2 : ∀ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w x := by
    intro x
    rw [ENNReal.rpow_two, e0']
  have e3 : ∀ x, (w x ^ (1 / 2 : ℝ) * h x) ^ (2 : ℝ) = w x * h x ^ 2 := by
    intro x
    rw [ENNReal.rpow_two, mul_pow, e0']
  simp only [Pi.mul_apply, e1, e2, e3] at hcs
  calc (∫⁻ x, w x * h x ∂ν) ^ 2
      ≤ ((∫⁻ x, w x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, w x * h x ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs 2
    _ = (∫⁻ x, w x ∂ν) * ∫⁻ x, w x * h x ^ 2 ∂ν := by rw [mul_pow, e0', e0']
private theorem tsum_le_count_lemma_3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] {K : Set G} (hK : IsCompact K) :
    ∃ m : ENNReal, m ≠ ⊤ ∧ ∀ (f : G → ENNReal) (M : ENNReal) (z : G), (∀ y, f y ≤ M) →
      (∀ y, f y ≠ 0 → y ∈ K) → ∑' γ : Γ, f ((γ : G) * z) ≤ M * m := by
  have hD : IsCompact ((fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)) :=
    (hK.prod hK).image (continuous_fst.mul continuous_snd.inv)
  have hfin := GlobalTheory.CompanionTheory.ReproBessel.finite_inter_compact Γ hD
  have hSf : {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset (fun η hη => ⟨η.2, hη⟩)
  refine ⟨hSf.toFinset.card, ENNReal.natCast_ne_top _, ?_⟩
  intro f M z hM hK'
  by_cases h : ∃ γ0 : Γ, f ((γ0 : G) * z) ≠ 0
  · obtain ⟨γ0, hγ0⟩ := h
    have hb : ∀ γ : Γ, f ((γ : G) * z) ≤
        {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)}.indicator (fun _ => M)
          (γ * γ0⁻¹) := by
      intro γ
      by_cases hγ : f ((γ : G) * z) = 0
      · rw [hγ]
        positivity
      · have hmem : γ * γ0⁻¹ ∈ {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)} := by
          have e : ((γ * γ0⁻¹ : Γ) : G) = ((γ : G) * z) * ((γ0 : G) * z)⁻¹ := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
          exact ⟨((γ : G) * z, (γ0 : G) * z), ⟨hK' _ hγ, hK' _ hγ0⟩, e.symm⟩
        rw [Set.indicator_of_mem hmem]
        exact hM _
    calc ∑' γ : Γ, f ((γ : G) * z)
        ≤ ∑' γ : Γ, {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)}.indicator
            (fun _ => M) (γ * γ0⁻¹) :=
          ENNReal.tsum_le_tsum hb
      _ = ∑' η : Γ, {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)}.indicator
            (fun _ => M) η :=
          (Equiv.mulRight γ0⁻¹).tsum_eq
            (fun η => {η : Γ | (η : G) ∈ (fun p : G × G => p.1 * p.2⁻¹) '' (K ×ˢ K)}.indicator
              (fun _ => M) η)
      _ = ∑ η ∈ hSf.toFinset, M := by
          rw [tsum_eq_sum (s := hSf.toFinset) (fun η hη =>
            Set.indicator_of_notMem (fun h => hη ((Set.Finite.mem_toFinset hSf).2 h)) _)]
          refine Finset.sum_congr rfl fun η hη => ?_
          rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset hSf).1 hη)]
      _ = M * hSf.toFinset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · simp only [not_exists, not_not] at h
    simp [h]
end GlobalTheory.CompanionTheory.FinDisc
end
end

set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc
namespace GlobalTheory.CompanionTheory.FinDisc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (GA E N)] [BorelSpace (GA E N)]
  (μ : Measure (GA E N)) [μ.IsHaarMeasure] (δ : ℝ) (α : GA E N → ℂ) (F Ω : Set (GA E N)),
  Continuous α → HasCompactSupport α → 0 < δ → IsFundamentalDomain (latticeGL E N) F μ → IsCompact Ω →
  ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ (n : ℕ) (ψ : Fin n → GA E N → ℂ), (∀ i, Continuous (ψ i)) →
    (∀ i, ∀ γ ∈ latticeGL E N, ∀ x, ψ i (γ * x) = ψ i x) →
    (∀ i, ∃ s : ℂ, δ ≤ ‖s‖ ∧ ∀ x, ∫ y, α y * ψ i (x * y) ∂μ = s * ψ i x) →
    (∀ i, (∫⁻ x in F, ‖ψ i x‖ₑ ^ 2 ∂μ) = 1) →
    (∀ i j, i ≠ j → ∫ x in F, ψ i x * (starRingEnd ℂ) (ψ j x) ∂μ = 0) →
    ∑ i, ∫⁻ x in Ω, ‖ψ i x‖ₑ ^ 2 ∂μ ≤ B := by
  intro E _ _ _ N _ _ μ _ δ α F Ω hαc hαs hδ hF hΩ
  haveI : DiscreteTopology (latticeGL E N) := GlobalTheory.CuspRep.CuspidalL2GL.discreteTopology_latticeGL
  haveI := GlobalTheory.CuspRep.CuspidalL2GL.secondCountableTopology_GA E N
  haveI := GlobalTheory.CuspRep.CuspidalL2GL.t2Space_GA E N
  haveI := GlobalTheory.CuspRep.CuspidalL2GL.locallyCompactSpace_GA E N
  haveI : Countable (latticeGL E N) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨Mr, hMr⟩ := hαc.bounded_above_of_compact_support hαs
  set M : ENNReal := ENNReal.ofReal Mr with hMdef
  have hαM : ∀ y, ‖α y‖ₑ ≤ M := fun y => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hMr y)
  set A : ENNReal := ∫⁻ y, ‖α y‖ₑ ∂μ with hAdef
  have hA : A ≠ ⊤ := (hαc.integrable_of_hasCompactSupport hαs).hasFiniteIntegral.ne
  obtain ⟨m, hm, hcount⟩ := tsum_le_count_lemma_3 (latticeGL E N) ((hΩ.prod hαs.isCompact).image (continuous_fst.mul continuous_snd) :
      IsCompact ((fun p : GA E N × GA E N => p.1 * p.2) '' (Ω ×ˢ tsupport α)))
  have hpt : ∀ (n : ℕ) (ψ : Fin n → GA E N → ℂ), (∀ i, Continuous (ψ i)) →
      (∀ i, ∀ γ ∈ latticeGL E N, ∀ x, ψ i (γ * x) = ψ i x) →
      (∀ i, (∫⁻ x in F, ‖ψ i x‖ₑ ^ 2 ∂μ) = 1) →
      (∀ i j, i ≠ j → ∫ x in F, ψ i x * (starRingEnd ℂ) (ψ j x) ∂μ = 0) →
      ∀ (v : Fin n → ℂ) (x : GA E N), x ∈ Ω → (∀ i, ∫ y, α y * ψ i (x * y) ∂μ = v i) →
      ∑ i, ‖v i‖ₑ ^ 2 ≤ A * (M * m) := by
    intro n ψ hc hinv h1 h0 v x hx hv
    set c : Fin n → ℂ := fun i => (starRingEnd ℂ) (v i) with hcdef
    set g : GA E N → ℂ := fun z => ∑ i, c i * ψ i z with hg
    have hgc : Continuous g := continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
    have hginv : ∀ γ ∈ latticeGL E N, ∀ z, g (γ * z) = g z := by
      intro γ hγ z
      simp only [hg, hinv _ γ hγ]
    set T : ENNReal := ∑ i, ‖v i‖ₑ ^ 2 with hT
    have hTtop : T ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top enorm_ne_top
    have hstep1 : T ≤ ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ∂μ := by
      have hint : ∀ i, Integrable (fun y => α y * ψ i (x * y)) μ := fun i =>
        (hαc.mul ((hc i).comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          hαs.mul_right
      have e : ∫ y, α y * g (x * y) ∂μ = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        have e' : ∀ y, α y * g (x * y) = ∑ i, c i * (α y * ψ i (x * y)) := by
          intro y
          simp only [hg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp_rw [e']
        rw [integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
        simp_rw [integral_const_mul, hv]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcdef, mul_comm]
        exact Complex.mul_conj' (v i)
      have eT : T = ‖((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), hT]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      calc T = ‖∫ y, α y * g (x * y) ∂μ‖ₑ := by rw [e, eT]
        _ ≤ ∫⁻ y, ‖α y * g (x * y)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ∂μ := by simp_rw [enorm_mul]
    have hstep2 : (∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ∂μ) ^ 2 ≤ A * ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ^ 2 ∂μ :=
      lintegral_mul_sq_le_lemma_2 (w := fun y => ‖α y‖ₑ) (h := fun y => ‖g (x * y)‖ₑ)
        hαc.measurable.enorm.aemeasurable
        (hgc.comp (continuous_const.mul continuous_id)).measurable.enorm.aemeasurable
    have horth : ∫⁻ z in F, ‖g z‖ₑ ^ 2 ∂μ = T := by
      rw [orth_sum_lemma ψ (fun i => (hc i).aestronglyMeasurable) h1 h0 c, hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hcdef, ← ofReal_norm, Complex.norm_conj]
    have hstep3 : ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ^ 2 ∂μ ≤ (M * m) * T := by
      have e1 : ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ^ 2 ∂μ = ∫⁻ z, ‖α (x⁻¹ * z)‖ₑ * ‖g z‖ₑ ^ 2 ∂μ := by
        rw [← lintegral_mul_left_eq_self (fun z => ‖α (x⁻¹ * z)‖ₑ * ‖g z‖ₑ ^ 2) x]
        simp only [inv_mul_cancel_left]
      rw [e1, hF.lintegral_eq_tsum'']
      have e2 : ∀ γ : latticeGL E N, ∫⁻ z in F, ‖α (x⁻¹ * (γ • z))‖ₑ * ‖g (γ • z)‖ₑ ^ 2 ∂μ
          = ∫⁻ z in F, ‖α (x⁻¹ * ((γ : GA E N) * z))‖ₑ * ‖g z‖ₑ ^ 2 ∂μ := by
        intro γ
        refine lintegral_congr fun z => ?_
        rw [Subgroup.smul_def, smul_eq_mul, hginv _ γ.2]
      rw [tsum_congr e2, ← lintegral_tsum]
      · calc ∫⁻ z in F, ∑' γ : latticeGL E N, ‖α (x⁻¹ * ((γ : GA E N) * z))‖ₑ * ‖g z‖ₑ ^ 2 ∂μ
            = ∫⁻ z in F, (∑' γ : latticeGL E N, ‖α (x⁻¹ * ((γ : GA E N) * z))‖ₑ) * ‖g z‖ₑ ^ 2 ∂μ := by
              simp_rw [ENNReal.tsum_mul_right]
          _ ≤ ∫⁻ z in F, (M * m) * ‖g z‖ₑ ^ 2 ∂μ := by
              refine lintegral_mono fun z => ?_
              gcongr
              refine hcount (fun y => ‖α (x⁻¹ * y)‖ₑ) M z (fun y => hαM _) (fun y hy => ?_)
              have h1 : α (x⁻¹ * y) ≠ 0 := fun h => hy (by simp [h])
              have h2 : x⁻¹ * y ∈ tsupport α := subset_tsupport _ h1
              exact ⟨(x, x⁻¹ * y), ⟨hx, h2⟩, mul_inv_cancel_left x y⟩
          _ = (M * m) * ∫⁻ z in F, ‖g z‖ₑ ^ 2 ∂μ :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
          _ = (M * m) * T := by rw [horth]
      · intro γ
        exact ((hαc.comp (continuous_const.mul (continuous_const.mul continuous_id))).measurable.enorm.mul
          (hgc.measurable.enorm.pow_const 2)).aemeasurable
    by_cases hT0 : T = 0
    · rw [hT0]
      positivity
    have hsq : T * T ≤ (A * (M * m)) * T := by
      calc T * T = T ^ 2 := (sq T).symm
        _ ≤ (∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ∂μ) ^ 2 := pow_le_pow_left₀ (by positivity) hstep1 2
        _ ≤ A * ∫⁻ y, ‖α y‖ₑ * ‖g (x * y)‖ₑ ^ 2 ∂μ := hstep2
        _ ≤ A * ((M * m) * T) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (A * (M * m)) * T := by ring
    exact (ENNReal.mul_le_mul_iff_left hT0 hTtop).1 hsq
  refine ⟨μ Ω * ((ENNReal.ofReal δ⁻¹) ^ 2 * (A * (M * m))), ?_, ?_⟩
  · exact ENNReal.mul_ne_top hΩ.measure_lt_top.ne (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top hA
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)))
  intro n ψ hc hinv heig h1 h0
  choose s hs hseig using heig
  have hpx : ∀ x ∈ Ω, ∑ i, ‖ψ i x‖ₑ ^ 2 ≤ (ENNReal.ofReal δ⁻¹) ^ 2 * (A * (M * m)) := by
    intro x hx
    have hb := hpt n ψ hc hinv h1 h0 (fun i => s i * ψ i x) x hx (fun i => hseig i x)
    calc ∑ i, ‖ψ i x‖ₑ ^ 2 ≤ ∑ i, (ENNReal.ofReal δ⁻¹) ^ 2 * ‖s i * ψ i x‖ₑ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul]
          apply ENNReal.ofReal_le_ofReal
          have hs' := hs i
          calc ‖ψ i x‖ = δ⁻¹ * (δ * ‖ψ i x‖) := by
                rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
            _ ≤ δ⁻¹ * (‖s i‖ * ‖ψ i x‖) := by gcongr
      _ = (ENNReal.ofReal δ⁻¹) ^ 2 * ∑ i, ‖s i * ψ i x‖ₑ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  calc ∑ i, ∫⁻ x in Ω, ‖ψ i x‖ₑ ^ 2 ∂μ = ∫⁻ x in Ω, ∑ i, ‖ψ i x‖ₑ ^ 2 ∂μ :=
        (lintegral_finsetSum _ fun i _ => (hc i).measurable.enorm.pow_const 2).symm
    _ ≤ ∫⁻ x in Ω, (ENNReal.ofReal δ⁻¹) ^ 2 * (A * (M * m)) ∂μ := setLIntegral_mono' hΩ.measurableSet hpx
    _ = _ := by rw [setLIntegral_const, mul_comm]
end GlobalTheory.CompanionTheory.FinDisc
