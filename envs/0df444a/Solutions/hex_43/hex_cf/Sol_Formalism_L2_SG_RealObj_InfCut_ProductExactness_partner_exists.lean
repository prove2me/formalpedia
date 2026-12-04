-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.partner_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:21:29.112442+00:00
-- url     : https://prove2.me/submissions/55612bf2-dbf1-4fcd-b9a1-3f5f78afa3a9

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
import Theorems.hex_45.hex_b2.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_fsum_r
import Theorems.hex_ea.hex_c0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_dual_exists
import Theorems.hex_73.hex_e0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_fsum_l
import Theorems.hex_17.hex_ac.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_not_mem_span_of_orth
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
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
import Theorems.hex_61.hex_4f.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_l
import Theorems.hex_5c.hex_96.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_r
import Theorems.hex_85.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_cj
import Theorems.hex_c4.hex_9c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_zero_of_cj
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (he : LinearIndependent ℂ e)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hzz : hJ ε z z ≠ 0) :
    ∃ p : Fin r → Fin n → ℂ, (∀ a b, hJ ε (e a) (p b) = if a = b then 1 else 0) ∧
      (∀ a b, hJ ε (p a) (p b) = 0) ∧ ∀ b, hJ ε z (p b) = 0 := by
  classical
  have hz : z ∉ Submodule.span ℂ (Set.range e) := not_mem_span_of_orth ε e z hez hzz
  have hV : LinearIndependent ℂ (Fin.snoc e z : Fin (r + 1) → Fin n → ℂ) :=
    linearIndependent_fin_snoc.2 ⟨he, hz⟩
  obtain ⟨q, hq⟩ := dual_exists ε (Fin.snoc e z : Fin (r + 1) → Fin n → ℂ) hV
  have hEq : ∀ a b, hJ ε (e a) (q (Fin.castSucc b)) = if a = b then 1 else 0 := by
    intro a b
    have h := hq (Fin.castSucc a) (Fin.castSucc b)
    rw [Fin.snoc_castSucc] at h
    rw [h]
    simp [Fin.castSucc_inj]
  have hZq : ∀ b, hJ ε z (q (Fin.castSucc b)) = 0 := by
    intro b
    have h := hq (Fin.last r) (Fin.castSucc b)
    rw [Fin.snoc_last] at h
    rw [h, if_neg (Fin.castSucc_lt_last b).ne']
  have hqE : ∀ a d, hJ ε (q (Fin.castSucc a)) (e d) = if d = a then 1 else 0 := by
    intro a d
    rw [hJ_cj ε (q (Fin.castSucc a)) (e d), hEq]
    split_ifs <;> simp
  have hEz : ∀ c, hJ ε z (e c) = 0 := fun c => hJ_zero_of_cj ε (hez c)
  have hA : ∀ a b, hJ ε (q (Fin.castSucc a))
      (∑ d, (-(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc d)) (q (Fin.castSucc b))) • e d) =
      -(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc a)) (q (Fin.castSucc b)) := by
    intro a b
    rw [hJ_fsum_r]
    simp only [hqE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hB : ∀ a b, hJ ε (∑ c, (-(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc c)) (q (Fin.castSucc a))) • e c)
      (q (Fin.castSucc b)) = -(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc a)) (q (Fin.castSucc b)) := by
    intro a b
    rw [hJ_fsum_l]
    simp only [hEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [map_mul, hJ_cj ε (q (Fin.castSucc a)) (q (Fin.castSucc b))]
    have hc2 : conj (-(1 / 2 : ℂ)) = -(1 / 2) := by
      rw [map_neg, map_div₀, map_one, map_ofNat]
    rw [hc2]
  have hC : ∀ a b, hJ ε (∑ c, (-(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc c)) (q (Fin.castSucc a))) • e c)
      (∑ d, (-(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc d)) (q (Fin.castSucc b))) • e d) = 0 := by
    intro a b
    rw [hJ_fsum_l]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hJ_fsum_r]
    simp [hee]
  refine ⟨fun b => q (Fin.castSucc b) +
      ∑ c, (-(1 / 2 : ℂ) * hJ ε (q (Fin.castSucc c)) (q (Fin.castSucc b))) • e c, ?_, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [hJ_add_r, hJ_fsum_r, hEq]
    simp [hee]
  · intro a b
    dsimp only
    rw [hJ_add_l, hJ_add_r, hJ_add_r, hA, hB, hC]
    ring
  · intro b
    dsimp only
    rw [hJ_add_r, hJ_fsum_r, hZq]
    simp [hEz]
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
