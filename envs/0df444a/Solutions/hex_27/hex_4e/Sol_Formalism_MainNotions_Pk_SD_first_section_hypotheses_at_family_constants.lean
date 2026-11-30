-- Prove2me | solution 1 for Formalism.MainNotions.Pk.SD.first_section_hypotheses_at_family_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:07.052944+00:00
-- url     : https://prove2.me/submissions/ddc63145-9cdd-484e-8c5d-1b4d2cc9519d

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_46.hex_39.Def_Formalism_SharpRestriction_SmoothDesignExistence_FirstSectionHypothesesAtFamilyConstants
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_82.hex_15.Thm_Formalism_MainNotions_S_sCl_le_CCount
import Theorems.hex_a7.hex_27.Thm_Formalism_MainNotions_S_sCl_le_Cgap
import Theorems.hex_c3.hex_5a.Thm_Formalism_MainNotions_S_sCl_pos
import Theorems.hex_41.hex_65.Thm_Formalism_MainNotions_S_standing_hypotheses_of_bounds
import Theorems.hex_8b.hex_84.Thm_Formalism_MainNotions_S_tuWin_of
import Theorems.hex_65.hex_cf.Thm_P2M_Formalism_MainNotions_S_eps_pos__91bbda0ead34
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Pk.SD
open Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.MainNotions.Pk.SD
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hR : S.ResidualStandingConditions Fm) :
    OwnEv Fm fun C' Cl x i => StandingHypotheses (Fm.D x i) (Fm.L x i) C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu := by
  have t1 := @Formalism.MainNotions.S.standing_hypotheses_of_bounds
  have t2 := @Formalism.MainNotions.S.eps_pos'
  have t3 := @Formalism.MainNotions.S.sCl_le_CCount
  have t4 := @Formalism.MainNotions.S.sCl_pos
  have t5 := @Formalism.MainNotions.S.sCl_le_Cgap
  obtain ⟨h8, hTu, hRE⟩ := hR
  obtain ⟨x0, hx0⟩ := hRE
  obtain ⟨x2, hx2⟩ := hTu
  have hε := t2 Fm
  have hs : 0 < eps / 100 := by positivity
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hs).eventually_ge_atTop (max (2 * sCl Fm) (max 2 (500 / eps))))
  refine ⟨max (max x0 x2) (max x3 (Fm.x1 + 1)), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_right x3 (Fm.x1 + 1)) (le_max_right (max x0 x2) (max x3 (Fm.x1 + 1)))
    linarith
  have hxa : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hXX : XX (Fm.L x i) = x ^ (eps / 100) := by
    unfold XX szTh
    rw [Fm.L_x x i hx1, Fm.L_eps]
  have hB := hx3 x hxc
  have hxr := hx0 x hxa i
  have htu := hx2 x hxb i
  have key := t1 (Fm.L x i) (Fm.params x hx1 i) (Fm.sizes x hx1 i) (sCl Fm) (1 / 2) Fm.CTu (t4 Fm)
  have hK := Fm.params_K x hx1 i
  have eCkLow : (Fm.params x hx1 i).CkLow = Fm.CkLow := by
    first
      | (unfold FamP.CkLow; rw [← hK]; rfl)
      | simp [FamP.CkLow, ← hK, parConsts]
  have eCCount : (Fm.params x hx1 i).CCount = Fm.CCount := by
    first
      | (unfold FamP.CCount; rw [← hK]; rfl)
      | simp [FamP.CCount, ← hK, parConsts]
  have eCgap : (Fm.params x hx1 i).Cgap = Fm.Cgap := by
    first
      | (unfold FamP.Cgap; rw [← hK]; rfl)
      | simp [FamP.Cgap, ← hK, parConsts]
  have eCYL : (Fm.params x hx1 i).CYL = Fm.CYL := by
    first
      | (unfold FamP.CYL; rw [← hK]; rfl)
      | simp [FamP.CYL, ← hK, parConsts]
  show StandingHypotheses (Fm.D x i) (Fm.L x i) (sC' Fm) (sCl Fm) (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu
  unfold sC'
  rw [← eCkLow, ← eCYL]
  refine key (eCCount ▸ t3 Fm) (eCgap ▸ t5 Fm) ?_ ?_ ?_ ?_ hxr.1
    (Formalism.MainNotions.S.tuWin_of (Fm.L x i) Fm.CTu htu.1 htu.2)
  · rw [hXX]
    exact le_trans (le_max_left _ _) hB
  · rw [hXX]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  · rw [hXX]
    have h5 : 5 / szTh (Fm.L x i) = 500 / eps := by
      unfold szTh
      rw [Fm.L_eps, div_div_eq_mul_div]
      norm_num
    rw [h5]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  · rw [Fm.CGam_eq, eCkLow]; exact h8
end Formalism.MainNotions.Pk.SD
