-- Prove2me | solution 2 for PositivityTheory.RL.Frame.frame_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:09.7937+00:00
-- url     : https://prove2.me/submissions/9b84eed4-fa8c-47e2-a079-e38e7191ad72

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Theorems.hex_90.hex_9a.Thm_PositivityTheory_RL_Frame_inertia_le
import Theorems.hex_f7.hex_37.Thm_PositivityTheory_RL_Frame_sg_sq
import Theorems.hex_35.hex_1f.Thm_PositivityTheory_RL_Frame_card_pos
import Theorems.hex_ff.hex_45.Thm_PositivityTheory_RL_Frame_card_neg
import Theorems.hex_d5.hex_36.Thm_PositivityTheory_RL_Frame_diag_ex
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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame
namespace PositivityTheory.RL.Frame
theorem _root_.solution {n r s : ℕ} (hn : r + s = n) (M φ : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ)
    (hB : Bᴴ * M * B = Matrix.diagonal (fun a => (sg r s a : ℂ))) (hφ : φ * φ = 1) (hiso : φᴴ * M * φ = M)
    (hpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ (φᴴ * M) *ᵥ x).re) :
    ∃ C : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ, Cᴴ * M * C = Matrix.diagonal (fun a => (sg r s a : ℂ)) ∧
      (∃ C' : Matrix (Fin r ⊕ Fin s) (Fin n) ℂ, C * C' = 1) ∧ φ * C = C * Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
  classical
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card (Fin n) := by simp [hn]
  have hinv : ∀ C : Matrix (Fin n) (Fin r ⊕ Fin s) ℂ, Cᴴ * M * C = Matrix.diagonal (fun a => (sg r s a : ℂ)) →
      ∃ C' : Matrix (Fin r ⊕ Fin s) (Fin n) ℂ, C * C' = 1 := by
    intro C hC
    refine ⟨Matrix.diagonal (fun a => (sg r s a : ℂ)) * Cᴴ * M, ?_⟩
    rw [← Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard]
    calc _ = Matrix.diagonal (fun a => (sg r s a : ℂ)) * (Cᴴ * M * C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC, sg_sq]
  obtain ⟨B', hB'⟩ := hinv B hB
  have hMe : M = B'ᴴ * Matrix.diagonal (fun a => (sg r s a : ℂ)) * B' := by
    rw [← hB]
    calc M = (B * B')ᴴ * M * (B * B') := by rw [hB', Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hM : M.IsHermitian := by
    rw [hMe]
    refine Matrix.isHermitian_conjTranspose_mul_mul _ ?_
    rw [Matrix.isHermitian_diagonal_iff]
    intro a
    simp [IsSelfAdjoint]
  have hN : φᴴ * M = M * φ := by
    calc φᴴ * M = φᴴ * M * (φ * φ) := by rw [hφ, Matrix.mul_one]
      _ = M * φ := by rw [← Matrix.mul_assoc, hiso]
  have hNH : (M * φ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM.eq, hN]
  have hPD : (M * φ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hNH fun x hx => ?_
    have h1 := hpos x hx
    rw [hN] at h1
    rw [Complex.pos_iff]
    refine ⟨h1, ?_⟩
    have h2 := hNH.im_star_dotProduct_mulVec_self x
    simpa using h2.symm
  obtain ⟨C, d, hd, hC, hφC⟩ := diag_ex M φ hM hφ hPD
  have hG : (B' * C)ᴴ * Matrix.diagonal (fun a => (sg r s a : ℂ)) * (B' * C) = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← hC, Matrix.conjTranspose_mul]
    conv_rhs => rw [hMe]
    simp only [Matrix.mul_assoc]
  have hp : Fintype.card {i // 0 < d i} ≤ r := (inertia_le d _ _ hG).trans (card_pos r s)
  have hG' : (B' * C)ᴴ * Matrix.diagonal (fun a => ((-sg r s a : ℝ) : ℂ)) * (B' * C) =
      Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ)) := by
    have e1 : Matrix.diagonal (fun a => ((-sg r s a : ℝ) : ℂ)) = -Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
      rw [Matrix.diagonal_neg]; simp
    have e2 : Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ)) = -Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [Matrix.diagonal_neg]; simp
    rw [e1, e2, Matrix.mul_neg, Matrix.neg_mul, hG]
  have hq0 : Fintype.card {i // 0 < -d i} ≤ s := (inertia_le (fun i => -d i) (fun a => -sg r s a) _ hG').trans (card_neg r s)
  have hq : Fintype.card {i // ¬ 0 < d i} ≤ s := by
    refine le_trans (le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_))) hq0
    rcases hd i with h | h <;> simp [h]
  have hsum : Fintype.card {i // 0 < d i} + Fintype.card {i // ¬ 0 < d i} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl fun i => 0 < d i), Fintype.card_fin]
  have hp' : Fintype.card (Fin r) = Fintype.card {i // 0 < d i} := by rw [Fintype.card_fin]; omega
  have hq' : Fintype.card (Fin s) = Fintype.card {i // ¬ 0 < d i} := by rw [Fintype.card_fin]; omega
  let e : Fin r ⊕ Fin s ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivOfCardEq hp') (Fintype.equivOfCardEq hq')).trans (Equiv.sumCompl fun i => 0 < d i)
  have he : ∀ a, d (e a) = sg r s a := by
    rintro (a | a)
    · have h1 : 0 < d (e (.inl a)) := (Fintype.equivOfCardEq hp' a).2
      rcases hd (e (.inl a)) with h | h
      · simpa [sg] using h
      · rw [h] at h1; linarith
    · have h1 : ¬ 0 < d (e (.inr a)) := (Fintype.equivOfCardEq hq' a).2
      rcases hd (e (.inr a)) with h | h
      · rw [h] at h1; simp at h1
      · simpa [sg] using h
  have hde : (Matrix.diagonal (fun i => (d i : ℂ))).submatrix e e = Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext a
    simp [he]
  have hC2 : (C.submatrix id e)ᴴ * M * C.submatrix id e = Matrix.diagonal (fun a => (sg r s a : ℂ)) := by
    rw [← hde, ← hC]
    ext a b
    simp [Matrix.mul_apply]
  refine ⟨C.submatrix id e, hC2, hinv _ hC2, ?_⟩
  ext i a
  have h1 := congrFun (congrFun hφC i) (e a)
  rw [Matrix.mul_diagonal] at h1 ⊢
  rw [← he]
  exact h1
end PositivityTheory.RL.Frame
