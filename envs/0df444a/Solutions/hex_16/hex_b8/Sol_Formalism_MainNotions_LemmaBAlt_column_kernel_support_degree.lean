-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.column_kernel_support_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:51:53.223111+00:00
-- url     : https://prove2.me/submissions/bc5f00e3-8f22-410e-bccc-a00b72ae6627

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_e8.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_support_degree_wedge
import Theorems.hex_a6.hex_c9.Thm_Formalism_MainNotions_LemmaBAlt_support_degree_contraction
import Theorems.hex_56.hex_b5.Thm_Formalism_MainNotions_LemmaBAlt_column_height_horizontal_strip
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_15.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_column_height_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (R : Type*) [CommRing R] {N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (Pa : PPath n N LL B)
    (c : ℤ) (j : ℕ) (hj : j < N + 1) : SupportDegree (columnDegree (Pa.mu ⟨j, hj⟩) c) (Kcol R Pa.mu c j) := by
  induction j with
  | zero =>
    have h0 : Pa.mu ⟨0, hj⟩ = 0 := Pa.zero
    have hd : columnDegree (Pa.mu ⟨0, hj⟩) c = 0 := by
      rw [h0]; unfold columnDegree colH
      by_cases hc : 1 ≤ c
      · rw [if_pos hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _; simp only [Pi.zero_apply]; omega
      · rw [if_neg hc, Finset.filter_true_of_mem (fun m _ => by simp only [Pi.zero_apply]; omega)]
        simp
    rw [hd]
    intro J hJ
    simp only [Kcol, extOne]
    rw [if_neg (fun h => hJ (by rw [h]; rfl))]
  | succ j ih =>
    have h : j < N := by omega
    have ih' := ih (by omega)
    have hst := Pa.step ⟨j, h⟩
    have hnP := colH_le (Pa.mu ⟨j, by omega⟩) c
    have hnN := colH_le (Pa.mu ⟨j + 1, hj⟩) c
    simp only [Kcol, dif_pos h]
    unfold colStep
    unfold columnDegree at ih' ⊢
    by_cases hv : LL.vec ⟨j, h⟩ = true
    · rw [if_pos hv] at hst
      have hle : colH (Pa.mu ⟨j, by omega⟩) c ≤ colH (Pa.mu ⟨j + 1, hj⟩) c := column_height_mono hst.1 c
      have hle2 : colH (Pa.mu ⟨j + 1, hj⟩) c ≤ colH (Pa.mu ⟨j, by omega⟩) c + 1 :=
        column_height_horizontal_strip (Pa.dom _) (Pa.dom _) hst c
      by_cases hlt : colH (Pa.mu ⟨j, by omega⟩) c < colH (Pa.mu ⟨j + 1, hj⟩) c
      · have e : colH (Pa.mu ⟨j + 1, hj⟩) c = colH (Pa.mu ⟨j, by omega⟩) c + 1 := by omega
        rw [if_pos hlt]
        by_cases hc : 1 ≤ c
        · rw [if_pos hc] at ih' ⊢
          rw [if_pos hc, e]
          exact support_degree_wedge _ ih'
        · rw [if_neg hc] at ih' ⊢
          rw [if_neg hc]
          refine support_degree_contraction _ ?_
          have e2 : n - colH (Pa.mu ⟨j + 1, hj⟩) c + 1 = n - colH (Pa.mu ⟨j, by omega⟩) c := by omega
          rw [e2]; exact ih'
      · have e : colH (Pa.mu ⟨j + 1, hj⟩) c = colH (Pa.mu ⟨j, by omega⟩) c := by omega
        have hnl' : ¬ colH (Pa.mu ⟨j + 1, hj⟩) c < colH (Pa.mu ⟨j, by omega⟩) c := by omega
        rw [if_neg hlt, if_neg hnl', e]
        exact ih'
    · rw [if_neg hv] at hst
      have hle : colH (Pa.mu ⟨j + 1, hj⟩) c ≤ colH (Pa.mu ⟨j, by omega⟩) c := column_height_mono hst.1 c
      have hle2 : colH (Pa.mu ⟨j, by omega⟩) c ≤ colH (Pa.mu ⟨j + 1, hj⟩) c + 1 :=
        column_height_horizontal_strip (Pa.dom _) (Pa.dom _) hst c
      have hnl : ¬ colH (Pa.mu ⟨j, by omega⟩) c < colH (Pa.mu ⟨j + 1, hj⟩) c := by omega
      rw [if_neg hnl]
      by_cases hlt : colH (Pa.mu ⟨j + 1, hj⟩) c < colH (Pa.mu ⟨j, by omega⟩) c
      · have e : colH (Pa.mu ⟨j, by omega⟩) c = colH (Pa.mu ⟨j + 1, hj⟩) c + 1 := by omega
        rw [if_pos hlt]
        by_cases hc : 1 ≤ c
        · rw [if_pos hc] at ih' ⊢
          rw [if_pos hc]
          rw [e] at ih'
          exact support_degree_contraction _ ih'
        · rw [if_neg hc] at ih' ⊢
          rw [if_neg hc]
          have e2 : n - colH (Pa.mu ⟨j + 1, hj⟩) c = n - colH (Pa.mu ⟨j, by omega⟩) c + 1 := by omega
          rw [e2]
          exact support_degree_wedge _ ih'
      · have e : colH (Pa.mu ⟨j + 1, hj⟩) c = colH (Pa.mu ⟨j, by omega⟩) c := by omega
        rw [if_neg hlt, e]
        exact ih'
end Formalism.MainNotions.LemmaBAlt
