-- Prove2me | solution 1 for GlobalTheory.JumpSets.jumpSetFinal_of_realPlaceFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:40.301246+00:00
-- url     : https://prove2.me/submissions/6379d1f3-5999-473d-bfe5-9d448517f248

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_82.hex_d8.Thm_GlobalTheory_JumpSets_jd_inj
import Theorems.hex_ed.hex_01.Thm_GlobalTheory_JumpSets_jd_card_lt
import Theorems.hex_e8.hex_5f.Thm_GlobalTheory_JumpSets_jd_card_ge
import Theorems.hex_82.hex_f9.Thm_GlobalTheory_JumpSets_jd_ncard
import Theorems.hex_48.hex_6f.Thm_GlobalTheory_JumpSets_jd_ncard_union
import Theorems.hex_30.hex_df.Thm_GlobalTheory_JumpSets_cloudJumpSet_true
import Theorems.hex_8f.hex_ed.Thm_GlobalTheory_JumpSets_jd_cloudT_f
import Theorems.hex_71.hex_e3.Thm_GlobalTheory_JumpSets_lowJumpSet_true
import Theorems.hex_8b.hex_f6.Thm_GlobalTheory_JumpSets_jd_lowT_f
import Theorems.hex_2a.hex_e5.Thm_GlobalTheory_JumpSets_jumpUnion_true
import Theorems.hex_a0.hex_df.Thm_GlobalTheory_JumpSets_jd_JW_f
import Theorems.hex_d9.hex_90.Thm_GlobalTheory_JumpSets_one_le_jump_parameter
import Theorems.hex_1a.hex_ec.Thm_GlobalTheory_JumpSets_jumpCount_t_add_one_lt_size
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_JumpSets_jd_lneg
import Theorems.hex_18.hex_10.Thm_GlobalTheory_JumpSets_jd_lpos
import Theorems.hex_21.hex_91.Thm_GlobalTheory_JumpSets_jd_cl
import Theorems.hex_06.hex_a5.Thm_GlobalTheory_JumpSets_jd_cl_low
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} (h : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ρ, JFacts L j ρ) : DualCloudSizes L := by
  intro j hj1 hjm ρ
  have F := h j hj1 hjm ρ
  have ht := one_le_jump_parameter F
  have hs := jumpCount_t_add_one_lt_size F
  have htR : (1 : ℝ) ≤ D.R.t := by exact_mod_cast F.t_pos
  have hc : c0 D = ((D.R.t : ℚ) - 1) / 2 := rfl
  have iL4 : Function.Injective
      (fun a : Fin D.R.m => sz D j ρ - (D.hc ρ).b a + c0 D - D.R.t) :=
    jd_inj _ (fun a a' hl e => by
      have := F.b_mono a a' hl; try dsimp only at e
      linarith)
  have iC5 : Function.Injective
      (fun a : Fin (D.R.k - 1) => -(sz D j ρ + (D.hc ρ).v a + c0 D) - 1) :=
    jd_inj _ (fun a a' hl e => by
      have := F.v_anti a a' hl; try dsimp only at e
      linarith)
  have iL5 : Function.Injective
      (fun a : Fin D.R.m => -(sz D j ρ - (D.hc ρ).b a + c0 D) - 1) :=
    jd_inj _ (fun a a' hl e => by
      have := F.b_mono a a' hl; try dsimp only at e
      linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro up u hu
    cases up
    · simp only [dualS, jd_cloudT_f, reflS, AdmissibleParameterJ.refl, cloudJ, Set.mem_setOf_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have hv := F.v_le a
      have hv0 : (0 : ℝ) ≤ (((D.hc ρ).v a : ℚ) : ℝ) := by exact_mod_cast F.v_nonneg a
      have hu' : u = sz D j ρ + (D.hc ρ).v a - ((D.R.t : ℚ) + 1) / 2 := by linarith
      have hpos : 0 < u := by have := F.v_nonneg a; linarith
      rw [abs_of_pos hpos]
      subst hu'
      push_cast
      constructor <;> linarith
    · simp only [dualS, cloudJumpSet_true, cloudJ, Set.mem_setOf_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have hv := F.v_le a
      have hv0 : (0 : ℝ) ≤ (((D.hc ρ).v a : ℚ) : ℝ) := by exact_mod_cast F.v_nonneg a
      have hu' : u = -(sz D j ρ + (D.hc ρ).v a + ((D.R.t : ℚ) + 1) / 2) := by linarith
      have hneg : u < 0 := by have := F.v_nonneg a; linarith
      rw [abs_of_neg hneg]
      subst hu'
      push_cast
      constructor <;> linarith
  · intro up u hu
    cases up
    · simp only [dualS, jd_lowT_f, reflS, AdmissibleParameterJ.refl, lowJ, Set.mem_setOf_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have hl := F.low_le a
      rw [Rat.cast_abs, abs_le] at hl
      have hu' : u = sz D j ρ - (D.hc ρ).b a - ((D.R.t : ℚ) + 1) / 2 := by linarith
      subst hu'
      push_cast at hl ⊢
      constructor <;> linarith [hl.1, hl.2]
    · simp only [dualS, lowJumpSet_true, lowJ, Set.mem_setOf_eq] at hu
      obtain ⟨a, ha⟩ := hu
      have hl := F.low_le a
      rw [Rat.cast_abs, abs_le] at hl
      have hu' : u = -(sz D j ρ - (D.hc ρ).b a) - ((D.R.t : ℚ) + 1) / 2 := by linarith
      subst hu'
      push_cast at hl ⊢
      constructor <;> linarith [hl.1, hl.2]
  · intro up hu
    cases up
    · simp only [dualS, jd_JW_f, reflS, AdmissibleParameterJ.refl, cloudJ, lowJ, Set.mem_union,
        Set.mem_setOf_eq] at hu
      rcases hu with ⟨a, ha⟩ | ⟨a, ha⟩
      · have := jd_cl F a; linarith
      · by_cases hja : j ≤ a.1
        · have := jd_lneg F a hja; linarith
        · have := jd_lpos F a (by omega); linarith
    · simp only [dualS, jumpUnion_true, cloudJ, lowJ, Set.mem_union, Set.mem_setOf_eq] at hu
      rcases hu with ⟨a, ha⟩ | ⟨a, ha⟩
      · have := jd_cl F a; linarith
      · by_cases hja : j ≤ a.1
        · have := jd_lneg F a hja; linarith
        · have := jd_lpos F a (by omega); linarith
  · refine (jd_ncard _ iL4 (fun a => j ≤ a.1) _ ?_).trans (jd_card_ge hjm)
    intro u
    simp only [dualS, jd_JW_f, reflS, AdmissibleParameterJ.refl, cloudJ, lowJ, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hu⟩
      · have := jd_cl F a; linarith
      · refine ⟨a, ?_, by linarith⟩
        by_contra hlt; push_neg at hlt
        have := jd_lpos F a hlt; linarith
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Or.inr ⟨a, by ring⟩, by have := jd_lneg F a ha; linarith⟩
  · refine (jd_ncard_union _ _ iC5 iL5 (fun a => a.1 < j) ?_ _ ?_).trans
      (by rw [jd_card_lt hjm])
    · intro a b e
      try dsimp only at e
      have := jd_cl_low F a b; linarith
    · intro u
      simp only [dualS, jumpUnion_true, cloudJ, lowJ, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hu⟩
        · exact Or.inl ⟨a, by linarith⟩
        · refine Or.inr ⟨a, ?_, by linarith⟩
          by_contra hlt; push_neg at hlt
          have := jd_lneg F a hlt; linarith
      · rintro (⟨a, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨Or.inl ⟨a, by ring⟩, by have := jd_cl F a; linarith⟩
        · exact ⟨Or.inr ⟨a, by ring⟩, by have := jd_lpos F a ha; linarith⟩
end GlobalTheory.JumpSets
