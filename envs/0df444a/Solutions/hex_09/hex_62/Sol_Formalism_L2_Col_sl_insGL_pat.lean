-- Prove2me | solution 1 for Formalism.L2.Col.sl_insGL_pat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:40:18.736181+00:00
-- url     : https://prove2.me/submissions/5f468259-8b9c-482d-a933-4d808c0f6880

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_c2.hex_5f.Thm_Formalism_L2_Col_sl_mem_HJsym_iff
import Theorems.hex_38.hex_cf.Thm_Formalism_L2_Col_sl_allow_iff
import Theorems.hex_7f.hex_c9.Thm_Formalism_L2_Col_sl_insEquiv_symm_val
import Theorems.hex_b2.hex_47.Thm_Formalism_L2_Col_sl_ocbM
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a9.hex_8c.Thm_Formalism_L2_Col_insGL_val
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]
namespace Formalism.L2.Col
theorem _root_.solution {N c k j t rS r N' : ℕ} (hk : k ≤ N) (hN' : N' = N + c) (h : r ≤ N') (hr : r = k + j + c)
    (hNd : N = k + j + j * t) (hc : c + j = 2 * rS + 1) (ht : 0 < t) (M : GL (Fin N) κ) :
    insGL κ N c k N' hk hN' M ∈ HJsym κ N' k r t j rS h ↔ ocbXPat k rS j t M := by
  rw [sl_mem_HJsym_iff h (by omega) ht (by subst hN' hr hNd; omega)]
  have hv : ∀ P : Fin N', ∀ p : Fin N, insEquiv N c k N' hk hN' P = Sum.inl p →
      P.val = if p.val < k then p.val else p.val + c := by
    intro P p hP
    rw [← sl_insEquiv_symm_val hk hN' p, ← hP, Equiv.symm_apply_apply]
  have hq : ∀ P : Fin N', ∀ q : Fin c, insEquiv N c k N' hk hN' P = Sum.inr q → P.val = k + q.val := by
    intro P q hP
    have := congrArg Fin.val ((Equiv.symm_apply_eq _).mpr hP.symm)
    rw [← this]
    rfl
  constructor
  · rintro ⟨hd, ho⟩
    refine ⟨fun p hp => ?_, fun p p' hp hp' hne hnz => ?_⟩
    · have hpN : p < N := by omega
      have := hd ((insEquiv N c k N' hk hN').symm (Sum.inl ⟨p, hpN⟩))
        (by rw [sl_insEquiv_symm_val]; dsimp only; split_ifs <;> omega)
      rw [insGL_val, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₁] at this
      rw [sl_ocbM M ⟨p, hpN⟩ ⟨p, hpN⟩]
      exact this
    · have hne' : (insEquiv N c k N' hk hN').symm (Sum.inl ⟨p, hp⟩) ≠ (insEquiv N c k N' hk hN').symm (Sum.inl ⟨p', hp'⟩) :=
        fun e => hne (congrArg Fin.val (Sum.inl_injective ((insEquiv N c k N' hk hN').symm.injective e)))
      have := ho _ _ hne' (by
        rw [insGL_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.fromBlocks_apply₁₁]
        rw [sl_ocbM M ⟨p, hp⟩ ⟨p', hp'⟩] at hnz
        exact hnz)
      rw [sl_insEquiv_symm_val, sl_insEquiv_symm_val, hr] at this
      exact (sl_allow_iff hc hne).mp this
  · rintro ⟨hd, ho⟩
    refine ⟨fun P hP => ?_, fun P P' hne hnz => ?_⟩
    · rw [insGL_val]
      rcases hP1 : insEquiv N c k N' hk hN' P with p | q
      · rw [Matrix.fromBlocks_apply₁₁]
        have e := hv P p hP1
        have := hd p.val (by split_ifs at e <;> omega)
        rw [sl_ocbM] at this
        exact this
      · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
    · rw [insGL_val] at hnz
      rcases hP1 : insEquiv N c k N' hk hN' P with p | q <;> rcases hP2 : insEquiv N c k N' hk hN' P' with p' | q' <;>
        rw [hP1, hP2] at hnz
      · rw [Matrix.fromBlocks_apply₁₁] at hnz
        have hpp : p.val ≠ p'.val := fun e => hne (by
          have : p = p' := Fin.ext e
          rw [← (insEquiv N c k N' hk hN').symm_apply_apply P, ← (insEquiv N c k N' hk hN').symm_apply_apply P', hP1, hP2, this])
        have := ho p.val p'.val p.2 p'.2 hpp (by rw [sl_ocbM]; exact hnz)
        rw [hv P p hP1, hv P' p' hP2, hr]
        exact (sl_allow_iff hc hpp).mpr this
      · rw [Matrix.fromBlocks_apply₁₂] at hnz
        exact absurd rfl hnz
      · rw [Matrix.fromBlocks_apply₂₁] at hnz
        exact absurd rfl hnz
      · rw [Matrix.fromBlocks_apply₂₂] at hnz
        have hqq : q ≠ q' := fun e => hne (by
          rw [← (insEquiv N c k N' hk hN').symm_apply_apply P, ← (insEquiv N c k N' hk hN').symm_apply_apply P', hP1, hP2, e])
        exact absurd (Matrix.one_apply_ne hqq) hnz
end Formalism.L2.Col
