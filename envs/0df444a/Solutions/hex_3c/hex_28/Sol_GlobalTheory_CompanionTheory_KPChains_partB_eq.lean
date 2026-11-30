-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KPChains.partB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:31:22.368173+00:00
-- url     : https://prove2.me/submissions/1d86a32e-8508-491b-9242-c6eb22ef1474

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
import Theorems.hex_05.hex_94.Thm_GlobalTheory_CompanionTheory_KPChains_cstL_eq
import Theorems.hex_96.hex_22.Thm_GlobalTheory_CompanionTheory_KPChains_sum_sub
import Theorems.hex_06.hex_26.Thm_GlobalTheory_CompanionTheory_KPChains_half_sum
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp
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
open Finset
noncomputable section
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KPChains
open GlobalTheory.CompanionTheory.RealMult (cp Pair2)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq cp_jacobi sum_cp)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {R : Type} [Ring R] [Algebra ℂ R]
open Classical
namespace GlobalTheory.CompanionTheory.KPChains
theorem _root_.solution {S : Lt n → Prop} (hS : IsClosedL S) (an cr : Lt n → R) (haa : ∀ i j, an i * an j + an j * an i = 0) :
    (1 / 2 : ℂ) • ∑ i : {l // S l}, ∑ j : {l // S l}, ∑ k : {l // S l},
      cstL i.1 j.1 k.1 • (cr k.1 * an j.1 * an i.1) = partB S an cr := by
  have hY : ∀ (i j k : {l // S l}), cr k.1 * an i.1 * an j.1 = -(cr k.1 * an j.1 * an i.1) := by
    intro i j k
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (haa i.1 j.1), mul_neg, mul_assoc]
  simp only [cstL_eq]
  rw [half_sum (fun i j k : {l // S l} => ttL i.1 j.1 k.1) (fun i j k : {l // S l} => cr k.1 * an j.1 * an i.1) hY]
  have e1 : ∀ i j : {l // S l}, ∑ k : {l // S l}, ttL i.1 j.1 k.1 • (cr k.1 * an j.1 * an i.1) =
      ∑ k : Lt n, if S i.1 ∧ S j.1 ∧ i.1.2.1.2 = j.1.2.1.1 ∧ k.1 = xor i.1.1 j.1.1 ∧ k.2.1.1 = i.1.2.1.1 ∧
        k.2.1.2 = j.1.2.1.2 then cr k * an j.1 * an i.1 else 0 := by
    intro i j
    rw [sum_sub S (fun k => ttL i.1 j.1 k • (cr k * an j.1 * an i.1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : i.1.2.1.2 = j.1.2.1.1 ∧ k.1 = xor i.1.1 j.1.1 ∧ k.2.1.1 = i.1.2.1.1 ∧ k.2.1.2 = j.1.2.1.2
    · have hk : S k := hS i.1 j.1 k i.2 j.2 hc.1 hc.2.1 (Prod.ext hc.2.2.1 hc.2.2.2)
      simp [ttL, hc, hk, i.2, j.2]
    · have hc' : ¬(S i.1 ∧ S j.1 ∧ i.1.2.1.2 = j.1.2.1.1 ∧ k.1 = xor i.1.1 j.1.1 ∧ k.2.1.1 = i.1.2.1.1 ∧
          k.2.1.2 = j.1.2.1.2) := fun h => hc h.2.2
      rw [if_neg hc']
      simp [ttL, hc]
  simp only [e1]
  have e2 : ∀ G : Lt n → Lt n → R, (∀ i j, ¬(S i ∧ S j) → G i j = 0) →
      ∑ i : {l // S l}, ∑ j : {l // S l}, G i.1 j.1 = ∑ i, ∑ j, G i j := by
    intro G hG
    rw [sum_sub S (fun i => ∑ j : {l // S l}, G i j.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : S i
    · rw [if_pos hi, sum_sub S (G i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · exact (hG i j fun h => hj h.2).symm
    · rw [if_neg hi]
      exact (Finset.sum_eq_zero fun j _ => hG i j fun h => hi h.1).symm
  rw [e2 (fun i j => ∑ k : Lt n, if S i ∧ S j ∧ i.2.1.2 = j.2.1.1 ∧ k.1 = xor i.1 j.1 ∧ k.2.1.1 = i.2.1.1 ∧
        k.2.1.2 = j.2.1.2 then cr k * an j * an i else 0)]
  · rfl
  · intro i j hij
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg fun h => hij ⟨h.1, h.2.1⟩]
end GlobalTheory.CompanionTheory.KPChains
