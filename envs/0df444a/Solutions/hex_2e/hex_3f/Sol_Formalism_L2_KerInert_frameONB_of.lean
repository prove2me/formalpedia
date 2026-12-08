-- Prove2me | solution 1 for Formalism.L2.KerInert.frameONB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:09.11696+00:00
-- url     : https://prove2.me/submissions/b027c9bb-cdd7-4a3b-8335-e4e6465e24cd

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_bd.hex_0f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMIsom
import Theorems.hex_0b.hex_3c.Thm_Formalism_L2_KerInert_MMIsom_iota_lamC
import Theorems.hex_b1.hex_29.Thm_Formalism_L2_KerInert_MMIsom_cl_mul
import Theorems.hex_9c.hex_5e.Thm_Formalism_L2_KerInert_MMIsom_cl_sum
import Theorems.hex_d8.hex_b6.Thm_Formalism_L2_KerInert_MMIsom_norm_sum_le_one
import Theorems.hex_f5.hex_a6.Thm_Formalism_L2_KerInert_MMIsom_norm_natCast_cp
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a6.hex_37.Thm_Formalism_InvariantFactorPaths_G7_CSym_sum_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a1.hex_49.Thm_Formalism_L2_KerInert_AlgP_embT_mem_Qbar
import Theorems.hex_42.hex_49.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_lamC_K
import Theorems.hex_72.hex_47.Thm_Formalism_L2_KerInert_JetIntegrality_test_vector_mem_schwartz_bruhat
import Theorems.hex_f1.hex_30.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauE_apply
import Theorems.hex_26.hex_94.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_unitary_mat
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_cd.hex_99.Thm_Formalism_L2_Th1_E_Ser_norm_sum_le_one
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ea.hex_c8.Thm_Formalism_MainNotions_Ext_test_vector_mem_schwartz_bruhat
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open scoped BigOperators Matrix
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat pow4 imgLat relIdx StdData Th alphaQ kernel4 tens4 blk4 IsIsom)
open MMIsom
namespace Formalism.L2.KerInert
theorem _root_.solution (hLB : LocBasisMM) (hRC : RatCoord) (hFC : FixConj) : FrameONB := by
  intro D cc δ B hcc hδ p _ h5 hj lam ι hι g₁ hiso hidx hidx2 σ hσ γ B' hF σp hσp
  obtain ⟨b, hb, hG, hE⟩ := hLB D p h5 hj lam
  obtain ⟨c, hc, hcint, hcG⟩ := hRC D cc δ B hcc hδ p h5 hj g₁ hiso hidx hidx2 b hb
  set e := Fintype.equivFin D.what₂.Tau with he
  set tE : D.host.E →+* ℂ_[p] := ThetaInverseLemmas.tauE D lam with htE
  have htE' : ∀ x, tE x = TaylorLogMetric.lamC lam (D.host.φ₀ x) := ThetaInverseLemmas.tauE_apply D lam
  set Sr : Set ℂ_[p] := Set.range fun x : D.host.K => TaylorLogMetric.lamC lam (D.host.φ₀ (x : D.host.E)) with hSr
  have hSr_add : ∀ a ∈ Sr, ∀ b ∈ Sr, a + b ∈ Sr := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    show TaylorLogMetric.lamC lam (D.host.φ₀ ((x + y : D.host.K) : D.host.E)) =
      TaylorLogMetric.lamC lam (D.host.φ₀ (x : D.host.E)) + TaylorLogMetric.lamC lam (D.host.φ₀ (y : D.host.E))
    rw [← htE', ← htE', ← htE', IntermediateField.coe_add, map_add]
  have hSr_mul : ∀ a ∈ Sr, ∀ b ∈ Sr, a * b ∈ Sr := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨x * y, ?_⟩
    show TaylorLogMetric.lamC lam (D.host.φ₀ ((x * y : D.host.K) : D.host.E)) =
      TaylorLogMetric.lamC lam (D.host.φ₀ (x : D.host.E)) * TaylorLogMetric.lamC lam (D.host.φ₀ (y : D.host.E))
    rw [← htE', ← htE', ← htE', IntermediateField.coe_mul, map_mul]
  have hSr0 : (0 : ℂ_[p]) ∈ Sr := ⟨0, by
    show TaylorLogMetric.lamC lam (D.host.φ₀ ((0 : D.host.K) : D.host.E)) = _
    rw [← htE', IntermediateField.coe_zero, map_zero]⟩

  set Cm : Matrix (Fin 4 × Fin (Fintype.card D.what₂.Tau)) (Fin 4 × D.what₂.Tau) ℂ_[p] :=
    fun x w => tE ((c w x.1 x.2 : D.host.K) : D.host.E) with hCm
  set Bb : D.what₂.Tau → Fin (Fintype.card D.what₂.Tau) → ℂ_[p] :=
    fun τ m => TaylorLogMetric.lamC lam (TaylorLogMetric.embT D τ (b m 0 0)) with hBb
  set G : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) ℂ_[p] :=
    Matrix.of fun m n => TaylorLogMetric.lamC lam (D.host.φ₀ ((TaylorLogMetric.hYY D (b m) (b n) : D.host.K) : D.host.E)) with hGdef
  set gc : Matrix (Fin 4 × D.what₂.Tau) (Fin 4 × D.what₂.Tau) ℂ_[p] := fun x w => ((γ x w : MaximalUnramifiedExtension p) : ℂ_[p]) with hgc
  set sc : Matrix (Fin 4 × D.what₂.Tau) (Fin 4 × D.what₂.Tau) ℂ_[p] :=
    fun x w => ((σ (γ x w) : MaximalUnramifiedExtension p) : ℂ_[p]) with hsc

  have hU := hF.1
  have hσσ : ∀ x w, σ (σ (γ x w)) = γ x w := fun x w => (hU.1 x w).2
  have hM : (γ.map σ)ᵀ * γ = 1 := by
    refine Matrix.ext fun a b' => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hU.2 a b'
  have hM' : γ * (γ.map σ)ᵀ = 1 := mul_eq_one_comm.1 hM
  have hA1 : gc * scᵀ = 1 := by
    ext x y
    have h := congrFun (congrFun hM' x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have h2 := congrArg (MaximalUnramifiedExtension p).subtype h
    rw [map_sum] at h2
    simp only [map_mul, apply_ite (MaximalUnramifiedExtension p).subtype, map_one, map_zero] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h2
  have hA2 : sc * gcᵀ = 1 := by
    ext x y
    have h := congrFun (congrFun hM' x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have h2 := congrArg (fun z => (MaximalUnramifiedExtension p).subtype (σ z)) h
    simp only [map_sum, map_mul, apply_ite σ, apply_ite (MaximalUnramifiedExtension p).subtype, map_one, map_zero,
      Matrix.transpose_apply, Matrix.map_apply, hσσ] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h2

  have hfix : ∀ x w, σp (sc x w) = gc x w := by
    intro x w
    have := (hFC D p h5 hj lam ι hι σ hσ (σ (γ x w)) (by rw [hσσ])).2 σp hσp
    rw [hσσ] at this
    exact this
  have hfix' : ∀ x w, σp (gc x w) = sc x w := fun x w => (hFC D p h5 hj lam ι hι σ hσ (γ x w) (hσσ x w)).2 σp hσp
  have hscl : ∀ x w, sc x w ∈ closure Sr := fun x w =>
    (hFC D p h5 hj lam ι hι σ hσ (σ (γ x w)) (by rw [hσσ])).1
  have hscn : ∀ x w, ‖sc x w‖ ≤ 1 := by
    intro x w
    rw [← hfix' x w, hσp.2]
    exact (hU.1 x w).1
  have hσC : ∀ x w, σp (Cm x w) = tE (D.host.conj ((c w x.1 x.2 : D.host.K) : D.host.E)) := by
    intro x w
    show σp (tE _) = _
    rw [htE', htE']
    exact hσp.1 (c w x.1 x.2)

  have hfr : ∀ i' τ w, ∑ j, B' τ j * gc (i', j) w = ∑ m, Bb τ m * Cm (i', m) w := by
    intro i' τ w
    rw [hF.2 i' τ w, hc w i' τ, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, iota_lamC lam ι hι (JetIntegrality.test_vector_mem_schwartz_bruhat (D := D) _),
      iota_lamC lam ι hι (AlgP.embT_mem_Qbar (D := D) τ _), ← htE', mul_comm]

  have hcross : ∀ (x : Fin 4 × D.what₂.Tau) (i' : Fin 4) (τ : D.what₂.Tau),
      ∑ m, Bb τ m * (Cm * scᵀ) (i', m) x = if i' = x.1 then B' τ x.2 else 0 := by
    intro x i' τ
    have e1 : ∑ m, Bb τ m * (Cm * scᵀ) (i', m) x = ∑ w, (∑ m, Bb τ m * Cm (i', m) w) * sc x w := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun m _ => by ring
    rw [e1]
    simp only [← hfr, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ w, B' τ j * gc (i', j) w * sc x w = B' τ j * (gc * scᵀ) (i', j) x := by
      intro j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
    simp only [e2, hA1, Matrix.one_apply, Prod.ext_iff, mul_ite, mul_one, mul_zero]
    by_cases h : i' = x.1
    · simp [h]
    · simp [h]
  set Q : Matrix (Fin (Fintype.card D.what₂.Tau)) D.what₂.Tau ℂ_[p] := fun m τ' => (Cm * scᵀ) (0, m) (0, τ') with hQ
  have hBQ : ∀ τ τ', ∑ m, Bb τ m * Q m τ' = B' τ τ' := by
    intro τ τ'
    have := hcross (0, τ') 0 τ
    simpa using this
  have hblk : ∀ (i' : Fin 4) (m : Fin (Fintype.card D.what₂.Tau)) (x : Fin 4 × D.what₂.Tau),
      (Cm * scᵀ) (i', m) x = if i' = x.1 then Q m x.2 else 0 := by
    intro i' m x
    let v : D.what₂.Tau → ℂ_[p] := fun τ'' => (Cm * scᵀ) (i', e τ'') x - (if i' = x.1 then Q (e τ'') x.2 else 0)
    have hv : (Matrix.of fun (τ τ'' : D.what₂.Tau) => TaylorLogMetric.lamC lam (TaylorLogMetric.embT D τ (b (e τ'') 0 0))) *ᵥ v = 0 := by
      funext τ
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, v, mul_sub]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ τ'', TaylorLogMetric.lamC lam (TaylorLogMetric.embT D τ (b (e τ'') 0 0)) * (Cm * scᵀ) (i', e τ'') x =
          ∑ m, Bb τ m * (Cm * scᵀ) (i', m) x :=
        e.sum_comp (fun m => Bb τ m * (Cm * scᵀ) (i', m) x)
      have h2 : ∑ τ'', TaylorLogMetric.lamC lam (TaylorLogMetric.embT D τ (b (e τ'') 0 0)) * (if i' = x.1 then Q (e τ'') x.2 else 0) =
          if i' = x.1 then B' τ x.2 else 0 := by
        have h3 : ∑ τ'', TaylorLogMetric.lamC lam (TaylorLogMetric.embT D τ (b (e τ'') 0 0)) * (if i' = x.1 then Q (e τ'') x.2 else 0) =
            ∑ m, Bb τ m * (if i' = x.1 then Q m x.2 else 0) :=
          e.sum_comp (fun m => Bb τ m * (if i' = x.1 then Q m x.2 else 0))
        rw [h3]
        by_cases h : i' = x.1
        · simp only [h, if_true]
          exact hBQ τ x.2
        · simp [h]
      rw [h1, h2, hcross x i' τ, sub_self]
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hE hv
    have := congrFun h0 (e.symm m)
    simp only [v, Pi.zero_apply, Equiv.apply_symm_apply, sub_eq_zero] at this
    exact this

  have hΓ : ∑ i' : Fin 4, (Matrix.of fun m w => Cm (i', m) w)ᵀ * G * (Matrix.of fun m w => Cm (i', m) w).map σp = 1 := by
    refine Matrix.ext fun w w' => ?_
    rw [Matrix.sum_apply, Matrix.one_apply]
    have h := congrArg tE (hcG w w')
    simp only [map_sum, map_mul, apply_ite tE, map_one, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hσC (i', n) w', hGdef, Matrix.of_apply, ← htE']
  have hP : ∀ i' : Fin 4, (Matrix.of fun m w => Cm (i', m) w) * scᵀ =
      Matrix.of fun m (x : Fin 4 × D.what₂.Tau) => if i' = x.1 then Q m x.2 else 0 := by
    intro i'
    refine Matrix.ext fun m x => ?_
    rw [Matrix.of_apply, ← hblk i' m x]
    rfl
  have hsσ : sc.map σp = gc := Matrix.ext fun x w => hfix x w
  have hmain : sc * gcᵀ = ∑ i' : Fin 4,
      (Matrix.of fun m (x : Fin 4 × D.what₂.Tau) => if i' = x.1 then Q m x.2 else 0)ᵀ * G *
        (Matrix.of fun m (x : Fin 4 × D.what₂.Tau) => if i' = x.1 then Q m x.2 else 0).map σp := by
    calc sc * gcᵀ = sc * (∑ i' : Fin 4, (Matrix.of fun m w => Cm (i', m) w)ᵀ * G *
          (Matrix.of fun m w => Cm (i', m) w).map σp) * gcᵀ := by rw [hΓ, Matrix.mul_one]
      _ = ∑ i' : Fin 4, (sc * (Matrix.of fun m w => Cm (i', m) w)ᵀ) * G *
          ((Matrix.of fun m w => Cm (i', m) w).map σp * gcᵀ) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [← hP i', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.map_mul, Matrix.transpose_map, hsσ]
        try simp only [Matrix.mul_assoc]
  have hUA : ∀ τ τ'', ∑ m, ∑ n, Q m τ * G m n * σp (Q n τ'') = if τ = τ'' then 1 else 0 := by
    intro τ τ''
    have h := congrFun (congrFun (hmain.symm.trans hA2) (0, τ)) (0, τ'')
    rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single (0 : Fin 4)] at h
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, if_true,
        Prod.mk.injEq, true_and] at h
      rw [← h, Finset.sum_comm]
      try simp only [Finset.sum_mul]
    · intro i' _ hi'
      have hne : ¬ i' = ((0 : Fin 4), τ).1 := hi'
      have hne' : ¬ i' = ((0 : Fin 4), τ'').1 := hi'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, hne, hne', if_false,
        map_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    · intro h0
      exact absurd (Finset.mem_univ _) h0

  set A : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) ℂ_[p] :=
    fun i m => Q m (e.symm i) with hA
  have hAu : ∀ i j, ∑ m, ∑ n, A i m * TaylorLogMetric.lamC lam (D.host.φ₀ ((TaylorLogMetric.hYY D (b m) (b n) : D.host.K) : D.host.E)) *
      σp (A j n) = if i = j then 1 else 0 := by
    intro i j
    have := hUA (e.symm i) (e.symm j)
    rw [e.symm.injective.eq_iff] at this
    convert this <;> rfl
  have hCmn : ∀ x w, ‖Cm x w‖ ≤ 1 := by
    intro x w
    obtain ⟨s, hs, hint⟩ := hcint w x.1 x.2
    have h1 : ‖tE (((s : D.host.K) * c w x.1 x.2 : D.host.K) : D.host.E)‖ ≤ 1 := by
      rw [htE']
      exact JetIntegrality.isPadicIntegral_lamC_K (D := D) lam ⟨_, hint⟩
    rw [IntermediateField.coe_mul, map_mul, show (((s : D.host.K) : D.host.E)) = (s : D.host.E) from by simp, map_natCast, norm_mul,
      norm_natCast_cp ι s hs, one_mul] at h1
    exact h1
  have hCcl : ∀ x w, Cm x w ∈ closure Sr := fun x w => subset_closure ⟨c w x.1 x.2, (htE' _).symm⟩
  refine ⟨b, A, hb, fun i j => ⟨?_, ?_⟩, ?_, hAu, ?_⟩
  · show ‖(Cm * scᵀ) (0, j) (0, e.symm i)‖ ≤ 1
    rw [Matrix.mul_apply]
    refine norm_sum_le_one _ _ fun w _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hCmn _ _) (norm_nonneg _) (hscn _ _)
  · show (Cm * scᵀ) (0, j) (0, e.symm i) ∈ closure Sr
    rw [Matrix.mul_apply]
    exact cl_sum _ hSr0 hSr_add _ fun w _ => cl_mul hSr_mul (hCcl _ _) (hscl _ _)
  · have hm := ThetaInverseLemmas.unitary_mat σp A G hAu
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    have hσd : (A.map σp).det = σp A.det := (RingHom.map_det σp A).symm
    rw [hσd] at hd
    have hn := congrArg norm hd
    rw [norm_mul, norm_mul, hσp.2, hG, mul_one, norm_one] at hn
    have h0 : 0 ≤ ‖A.det‖ := norm_nonneg _
    nlinarith [hn]
  · rintro i ⟨τ, a, a'⟩
    have ha : a = 0 := Subsingleton.elim _ _
    have ha' : a' = 0 := Subsingleton.elim _ _
    subst ha ha'
    show B' τ (e.symm i) = _
    rw [← hBQ τ (e.symm i)]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
end Formalism.L2.KerInert
