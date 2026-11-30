-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevChainRel.levRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:44:45.798986+00:00
-- url     : https://prove2.me/submissions/88d45540-c546-46af-b107-74c2398a719f

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_ab.hex_cf.Thm_GlobalTheory_CompanionTheory_LevChainRel_Tc_comm
import Theorems.hex_32.hex_b5.Thm_GlobalTheory_CompanionTheory_LevChainRel_half_sum_bracket_half_sum
import Theorems.hex_8a.hex_11.Thm_GlobalTheory_CompanionTheory_LevChainRel_half_diff_bracket_half_diff
import Theorems.hex_e9.hex_f1.Thm_GlobalTheory_CompanionTheory_LevChainRel_half_sum_commute_half_diff
import Theorems.hex_d6.hex_1f.Thm_GlobalTheory_CompanionTheory_LevChainRel_leviFamilyOne_eq_half_sum
import Theorems.hex_2c.hex_9f.Thm_GlobalTheory_CompanionTheory_LevChainRel_leviFamilyTwo_eq_half_diff
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LevChainRel
theorem _root_.solution : LevRel := by
  intro n lev hm V _ _ E1 E2 h a b c d hab hcd
  have key : ∀ s t : Bool,
      GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 s a b * GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 t c d -
                   GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 t c d * GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 s a b =
        (if b = c then GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 (xor s t) a d else 0) -
          (if d = a then GlobalTheory.CompanionTheory.LevChainRel.Tc lev E1 E2 (xor s t) c b else 0) :=
    fun s t => GlobalTheory.CompanionTheory.LevChainRel.Tc_comm hm h s t hab hcd
  have h1 := key false false
  have h2 := key false true
  have h3 := key true false
  have h4 := key true true
  simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 hab, GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 hcd,
      GlobalTheory.CompanionTheory.LevChainRel.half_sum_bracket_half_sum h1 h2 h3 h4]
    split_ifs with hbc hda hda
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 (show lev a = lev d by rw [hab, hbc, hcd]),
        GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 (show lev c = lev b by rw [hcd, hda, hab])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 (show lev a = lev d by rw [hab, hbc, hcd])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 (show lev c = lev b by rw [hcd, hda, hab])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · simp only [smul_add, smul_sub, smul_zero]
      abel
  · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 hab, GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 hcd,
      GlobalTheory.CompanionTheory.LevChainRel.half_diff_bracket_half_diff h1 h2 h3 h4]
    split_ifs with hbc hda hda
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 (show lev a = lev d by rw [hab, hbc, hcd]),
        GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 (show lev c = lev b by rw [hcd, hda, hab])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 (show lev a = lev d by rw [hab, hbc, hcd])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 (show lev c = lev b by rw [hcd, hda, hab])]
      simp only [smul_add, smul_sub, smul_zero]
      abel
    · simp only [smul_add, smul_sub, smul_zero]
      abel
  · rw [GlobalTheory.CompanionTheory.LevChainRel.leviFamilyOne_eq_half_sum E1 E2 hab, GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff E1 E2 hcd]
    exact GlobalTheory.CompanionTheory.LevChainRel.half_sum_commute_half_diff h1 h2 h3 h4
end GlobalTheory.CompanionTheory.LevChainRel
