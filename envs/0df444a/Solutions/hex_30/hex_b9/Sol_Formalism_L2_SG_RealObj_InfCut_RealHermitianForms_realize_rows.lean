-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.realize_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:10:45.808482+00:00
-- url     : https://prove2.me/submissions/a42ebe91-9ec0-494e-9d45-ba96164c635b

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
import Theorems.hex_23.hex_98.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_hJ_conj_sym
import Theorems.hex_69.hex_a8.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_hJ_sum_r
import Theorems.hex_40.hex_ea.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_uMat_mul
import Theorems.hex_11.hex_27.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_eichL_apply
import Theorems.hex_de.hex_0b.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_exists_eich
import Theorems.hex_f1.hex_d3.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_exists_dual
import Theorems.hex_06.hex_c9.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_fam_cs
import Theorems.hex_5c.hex_6a.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_hJ_e_fam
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (hli : LinearIndependent ℂ (fam e z))
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hez : ∀ a, hJ ε (e a) z = 0)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hX : ∀ i j : Fin (r + 1), j ≤ i → X i j = 0) :
    ∀ m, m ≤ r → ∃ s : Formalism.REAL.UJ ε, ∀ b, uMat s *ᵥ fam e z b =
      fam e z b + ∑ a, (if a.1 < m then X a b else 0) • fam e z a := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨1, fun b => ?_⟩
    simp [uMat]
  | succ m ih =>
    intro hm
    obtain ⟨s, hs⟩ := ih (by omega)
    have hmr : m < r := by omega
    let c : Fin r := ⟨m, hmr⟩
    let row : Fin (r + 1) := Fin.castSucc c
    have hrowv : row.1 = m := rfl
    obtain ⟨w, hw⟩ := exists_dual ε (fam e z) hli (fun b => X row b)
    have huu : hJ ε (e c) (e c) = 0 := hee c c
    have huw : hJ ε (e c) w = 0 := by
      rw [hJ_conj_sym, ← fam_cs e z c, hw]
      show conj (X row row) = 0
      rw [hX row row le_rfl, map_zero]
    obtain ⟨t, ht⟩ := exists_eich ε (e c) w huu huw
    refine ⟨t * s, fun b => ?_⟩
    rw [uMat_mul, ← mulVec_mulVec, hs b, ht, eichL_apply]
    have hv0 : hJ ε (e c) (fam e z b + ∑ a, (if a.1 < m then X a b else 0) • fam e z a) = 0 := by
      rw [hJ_add_r, hJ_sum_r, hJ_e_fam ε e z hee hez]
      simp [hJ_e_fam ε e z hee hez]
    have hv1 : hJ ε w (fam e z b + ∑ a, (if a.1 < m then X a b else 0) • fam e z a) = X row b := by
      rw [hJ_add_r, hJ_sum_r, hw]
      have : ∀ a : Fin (r + 1), (if a.1 < m then X a b else 0) * hJ ε w (fam e z a) = 0 := by
        intro a
        split_ifs with ha
        · have hle : a ≤ row := by
            rw [Fin.le_def, hrowv]; exact ha.le
          rw [hw, hX row a hle, mul_zero]
        · rw [zero_mul]
      simp only [this, Finset.sum_const_zero, add_zero]
    rw [hv0, hv1]
    have hsplit : ∀ a : Fin (r + 1), (if a.1 < m + 1 then X a b else 0) =
        (if a.1 < m then X a b else 0) + (if a = row then X a b else 0) := by
      intro a
      by_cases h1 : a.1 < m
      · have hne : a ≠ row := by
          intro h; rw [h, hrowv] at h1; exact lt_irrefl _ h1
        rw [if_pos (by omega), if_pos h1, if_neg hne, add_zero]
      · by_cases h2 : a.1 = m
        · have heq : a = row := Fin.ext (by rw [h2, hrowv])
          rw [if_pos (by omega), if_neg h1, if_pos heq, zero_add]
        · have hne : a ≠ row := by
            intro h; rw [h, hrowv] at h2; exact h2 rfl
          rw [if_neg (by omega), if_neg h1, if_neg hne, add_zero]
    have hsum : ∑ a, (if a.1 < m + 1 then X a b else 0) • fam e z a =
        ∑ a, (if a.1 < m then X a b else 0) • fam e z a + X row b • e c := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [hsplit a, add_smul]), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single row (fun a _ ha => by rw [if_neg ha, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
        if_pos rfl, fam_cs]
    rw [hsum, mul_zero, zero_smul, zero_smul, sub_zero, add_zero]
    abel
end Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
