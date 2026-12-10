-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.segCoreAt_of_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:50.876995+00:00
-- url     : https://prove2.me/submissions/15e682c3-7d20-43fe-bef8-74b159f23d71

import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum
import Theorems.hex_bd.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_mono
import Theorems.hex_6f.hex_b3.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_add
import Theorems.hex_a7.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_uTop
import Theorems.hex_1d.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ch_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_17.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_block_y_zero_le_of_bound
import Theorems.hex_32.hex_e3.Thm_Formalism_MainNotions_ColumnSystems_Pf_block_y_zero_le_z_zero
import Theorems.hex_25.hex_8f.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_E
import Theorems.hex_4a.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_deg_U
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_74.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dEps_E
import Theorems.hex_38.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_dEps_U
import Theorems.hex_6a.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dEps_chW_eq_sum
import Theorems.hex_58.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_eq
import Theorems.hex_c3.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_S
import Theorems.hex_aa.hex_b3.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_top
import Theorems.hex_e0.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_lev_deg
import Theorems.hex_b3.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_level_bounds
import Theorems.hex_bb.hex_60.Thm_Formalism_MainNotions_ColumnSystems_Pf_mEps_int
import Theorems.hex_54.hex_b0.Thm_Formalism_MainNotions_ColumnSystems_Pf_mEps_pol
import Theorems.hex_04.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_coarseA
import Theorems.hex_f3.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_coarseA_ge
import Theorems.hex_e6.hex_da.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_coarseC
import Theorems.hex_65.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_digits
import Theorems.hex_fd.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_ez_le
import Theorems.hex_e3.hex_9b.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_ord
import Theorems.hex_85.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_rowInc_le
import Theorems.hex_0c.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_segMon_eq
import Theorems.hex_61.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_segment_chain_degree_even
import Theorems.hex_d1.hex_97.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_eq
import Theorems.hex_e2.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_uTot_mem
import Theorems.hex_46.hex_9f.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_congr
import Theorems.hex_00.hex_db.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mEps
import Theorems.hex_74.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mono
import Theorems.hex_fb.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_mul
import Theorems.hex_f7.hex_0e.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_pairs
import Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_d8.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_16.hex_87.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_intPol_mul__3be4286d3b10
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hN : NumCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    SegCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ _ O _ _ _ _ S hSq hD hH hc mm hmm n hn1 hnc β hβ L e he1 hen j
  intro (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ)
  intro hju Gu du hGI hGP hdu hGY A hcz hcw hcy hcx hy0 hγ dz dy dx
  classical
  have hp : 0 < X.p := hD.1.pos
  have hKz : CharZero (KK O) := Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_charZero_prime S hD.1
  have hsN : segS X.TT j ≤ X.N1 := (hH.1.2.2.2.2.1 j).2
  have hQ1 : 1 ≤ X.p ^ X.G' * e := Nat.mul_pos (pow_pos hp _) he1
  obtain ⟨hroom, hnum⟩ := hN X hD hH hc mm hmm n hn1 hnc e he1 hen j (β j) (hβ j)
  obtain ⟨hdig, hU, hSt, hoP, -⟩ := hβ j
  have hA' := nb_coarseA C0 CE1 CE2 X j ju (L.jp j) du A hp dz
  have hC' := nb_coarseC C0 CE1 CE2 X j ju (L.jp j) du A hp dy
  have hdig' := nb_digits C0 CE1 CE2 X j ju (L.jp j) du A hp dz dy
  have hez : ∀ i, ∑ c, ezA C0 CE1 CE2 X j A i c ≤ X.p ^ X.G' * e := fun i =>
    nb_ez_le C0 CE1 CE2 X j A hp (β j) hdig _ i (hcw i)
  have hlb := level_bounds X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j) (L.lv j) (L.jp j) (L.ok j)
  have hjE : ∀ i : ℕ, jE (X.seg C0 CE1 CE2 j) ju i ≤ jE (X.seg C0 CE1 CE2 j) (L.lv j) i := fun i => jE_mono _ hju i

  have hduW : ∀ i : Fin (segS X.TT j), du (chW i) ≤
      (if i.val < (X.seg C0 CE1 CE2 j).sigma then (β j).w i else (β j).o i) - jE (X.seg C0 CE1 CE2 j) (L.lv j) i.val := by
    intro i
    have h1 := hdu (chW i)
    have h2 := lev_deg X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j) (L.lv j) (L.jp j) (chW i)
    have h3 := segment_chain_degree_even X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (β j) (chW i) i rfl
    have q : (chW i).val / 2 = i.val := by show 2 * i.val / 2 = _; omega
    rw [h3, q] at h2
    have h1' : du (chW i) ≤ ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).lettersAt (L.lv j) (L.jp j)).deg (chW i) := h1
    omega
  have hduU : du (chU _) ≤ (β j).oPlus - L.jp j := by
    have h1 := hdu (chU _)
    have h2 := lev_deg X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j) (L.lv j) (L.jp j) (chU _)
    have h3 := chain_deg_U X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (β j) (chU _) rfl
    rw [h3, if_pos (show (chU (segS X.TT j)).val = 2 * segS X.TT j from rfl)] at h2
    have h1' : du (chU _) ≤ ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).lettersAt (L.lv j) (L.jp j)).deg (chU _) := h1
    omega

  have hy0U : ∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ i.val → y0A C0 CE1 CE2 X j A i ≤ X.p ^ X.G' * e := by
    intro i hi
    have h := hcy i
    rw [if_neg (by omega)] at h
    have := block_y_zero_le_of_bound C0 CE1 CE2 X j A hp (β j) hdig _ hQ1 i 0 h
    omega
  have hy0S : ∀ i : Fin (segS X.TT j), i.val < (X.seg C0 CE1 CE2 j).sigma → y0A C0 CE1 CE2 X j A i ≤ (β j).sg i + X.p ^ X.G' * e := by
    intro i hi
    have h := hcy i
    rw [if_pos hi] at h
    exact block_y_zero_le_of_bound C0 CE1 CE2 X j A hp (β j) hdig _ hQ1 i _ h
  have hyz : ∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ i.val → y0A C0 CE1 CE2 X j A i ≤ z0A C0 CE1 CE2 X j A i := by
    intro i hi
    have h1 := hcz i
    rw [if_neg (by omega)] at h1
    have h2 := hcy i
    rw [if_neg (by omega), mul_zero, add_zero] at h2
    have h3 := hroom i hi
    exact block_y_zero_le_z_zero C0 CE1 CE2 X j A hp (β j) hdig _ hQ1 i _ (by omega) h1 h2

  have oU : ∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ i.val → (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A).o i =
      jE (X.seg C0 CE1 CE2 j) ju i.val + du (chW i) + y0A C0 CE1 CE2 X j A i + ∑ c, ezA C0 CE1 CE2 X j A i c := by
    intro i hi
    show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then 0 else _) = _
    rw [if_neg (by omega)]
  have wS : ∀ i : Fin (segS X.TT j), i.val < (X.seg C0 CE1 CE2 j).sigma → (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A).w i = du (chW i) + ∑ c, ezA C0 CE1 CE2 X j A i c := by
    intro i hi
    show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then _ else 0) = _
    rw [if_pos hi]
  have sgS : ∀ i : Fin (segS X.TT j), i.val < (X.seg C0 CE1 CE2 j).sigma → (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A).sg i = y0A C0 CE1 CE2 X j A i := by
    intro i hi
    show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then _ else 0) = _
    rw [if_pos hi]
  have oP : (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A).oPlus = L.jp j + du (chU _) + ∑ c, axA X j A c := rfl
  have dx' : L.jp j + du (chU _) + (A ((topEnd X j, true), 0) + ∑ c, axA X j A c) = (segAPlus X.TT X.aT j) := by
    rw [← dx, Fin.sum_univ_succ]
    rfl
  have hcx' : ∑ c, axA X j A c ≤ X.p ^ X.G' * e := hcx
  obtain ⟨hBL', hthr⟩ := hnum (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A) hdig' (fun i => nb_coarseA_ge C0 CE1 CE2 X j ju (L.jp j) du A hp (β j) i)
    (by
      intro i hi
      have a1 := hA' i
      have a2 := oU i hi
      have a3 := hyz i hi
      have a4 := hy0U i hi
      have a5 := hez i
      have a6 := hduW i
      rw [if_neg (by omega)] at a6
      have a7 := hjE i.val
      have a8 := (hlb.1 i hi).1
      refine ⟨by omega, by omega, ?_, ?_⟩
      · show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then _ else 0) = 0
        rw [if_neg (by omega)]
      · show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then _ else 0) = 0
        rw [if_neg (by omega)])
    (by
      intro i hi
      have a1 := hA' i
      have a2 := wS i hi
      have a3 := sgS i hi
      have a4 := hy0S i hi
      have a5 := hez i
      have a6 := hduW i
      rw [if_pos hi] at a6
      have a7 := hC' i
      refine ⟨?_, by omega, by omega, by omega, by omega⟩
      show (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then 0 else _) = 0
      rw [if_pos hi])
    (by omega) (by have := hlb.2; omega)
  refine ⟨(segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A), hBL', nb_ord C0 CE1 CE2 X j ju (L.jp j) du A,
    uTot O X.m (X.seg C0 CE1 CE2 j) ju (L.jp j) (Gu * (mEps (KK O) (ezA C0 CE1 CE2 X j A) (eyA C0 CE1 CE2 X j A) (axA X j A)))
      (fun l => z0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l)) (fun l => y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l))
      (A ((topEnd X j, true), 0)) (L.γ j), ?_, ?_⟩
  · refine uTot_mem (fun l => hyz _ (Nat.le_add_right _ _)) ?_ (by omega) (du + (dEps (ezA C0 CE1 CE2 X j A) (eyA C0 CE1 CE2 X j A) (axA X j A)))
      (intPol_mul' hGI (mEps_int _ _ _)) (hom_Pol_mul (KK O) hGP (mEps_pol (KK O) _ _ _)) ?_ ?_ ?_
    · intro l
      have hi : (X.seg C0 CE1 CE2 j).sigma ≤ (uTop (X.seg C0 CE1 CE2 j) l).val := Nat.le_add_right _ _
      have a1 := hA' (uTop (X.seg C0 CE1 CE2 j) l)
      have a2 := oU _ hi
      have a3 := hyz _ hi
      omega
    · intro a
      rw [jE_add]
      simp only [Pi.add_apply]
      rcases ch_cases a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [chain_deg_U X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) _ (chU _) rfl, dEps_U,
          if_pos (show (chU (segS X.TT j)).val = 2 * segS X.TT j from rfl)]
        have q : (chU (segS X.TT j)).val / 2 = segS X.TT j := by show 2 * segS X.TT j / 2 = _; omega
        rw [q, jE_top, jE_top, oP]
        omega
      · have q : (chW i).val / 2 = i.val := by show 2 * i.val / 2 = _; omega
        have hne : ¬ (chW i).val = 2 * segS X.TT j := by have := i.2; show ¬ 2 * i.val = _; omega
        rw [segment_chain_degree_even X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) _ (chW i) i rfl, dEps_chW_eq_sum, q, if_neg hne]
        by_cases hi : i.val < (X.seg C0 CE1 CE2 j).sigma
        · rw [if_pos hi, wS i hi, jE_S _ _ hi, jE_S _ _ hi]
          omega
        · rw [if_neg hi, oU i (by omega), jE_uTop (X.seg C0 CE1 CE2 j) (y0A C0 CE1 CE2 X j A) i (by omega)]
          omega
      · have q : (chE i).val / 2 = i.val := by show (2 * i.val + 1) / 2 = _; omega
        have hne : ¬ (chE i).val = 2 * segS X.TT j := by show ¬ 2 * i.val + 1 = _; omega
        rw [chain_deg_E X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) _ (chE i) i rfl, dEps_E, q, if_neg hne, hC' i]
        by_cases hi : i.val < (X.seg C0 CE1 CE2 j).sigma
        · rw [if_pos hi, sgS i hi, jE_S _ _ hi, jE_S _ _ hi]
          omega
        · rw [if_neg hi, jE_uTop (X.seg C0 CE1 CE2 j) (y0A C0 CE1 CE2 X j A) i (by omega)]
          omega
    · have h1 := L.hγ j
      have h2 : L.jp j ≤ (X.seg C0 CE1 CE2 j).bPlus := le_trans (L.ok j).2 (min_le_right _ _)
      have h1' : ∑ c, L.γ j c = (X.seg C0 CE1 CE2 j).bPlus - L.jp j := h1
      omega
    · intro m hm k
      have hW : ∀ i : Fin (segS X.TT j), (L.LL j).vec (chW i) = true := by
        intro i
        show decide ((2 * i.val) % 2 = 0) = true
        simp
      have hE : ∀ i : Fin (segS X.TT j), (L.LL j).vec (chE i) = false := by
        intro i
        show decide ((2 * i.val + 1) % 2 = 0) = false
        simp
      have g0 := hGY k
      have g1 := ycond_mEps (K := KK O) (L.LL j) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k) hE
        (ezA C0 CE1 CE2 X j A) (eyA C0 CE1 CE2 X j A) (axA X j A)
      have g2 := ycond_pairs (K := KK O) (r := X.m) (X.seg C0 CE1 CE2 j) (L.LL j) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k) hW hE
        (fun l => y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) - m l)
      have g3 := ycond_mul (L.LL j) _ _ _ (ycond_mul (L.LL j) _ _ _ g0 g1) g2
      have hinc := rowInc_le (r := X.m) (X.seg C0 CE1 CE2 j) (L.LL j) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k)
        (ezA C0 CE1 CE2 X j A) (axA X j A) (fun l => y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) - m l) (X.p ^ X.G' * e) hez hcx'
        (fun l => le_trans (Nat.sub_le _ _) (hy0U _ (Nat.le_add_right _ _)))
      have hcong := ycond_congr (K := KK O) (r := X.m)
        (LL := (blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + ((n - e : ℕ) : ℝ) * ka1 X) (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A)).lettersAt (fun l => ju l + m l) (L.jp j)) (LL' := L.LL j) rfl
        ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + ((n - e : ℕ) : ℝ) * ka1 X) (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A)).T.J k) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + ((n - e : ℕ) : ℝ) * ka1 X) (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A)).T.thr k)
      rw [hcong]
      refine ycond_mono (L.LL j) _ ?_ g3
      have t1 := thr_eq X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j) k
      have t2 := thr_eq X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + ((n - e : ℕ) : ℝ) * ka1 X) (segmentBlockOfMonomial C0 CE1 CE2 X j ju (L.jp j) du A) k
      have hV : ((∑ i, ((∑ c, ezA C0 CE1 CE2 X j A i c : ℕ) : ℤ) *
            (vWt (L.LL j) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k) (chW i) : ℤ)) +
          ((∑ c, axA X j A c : ℕ) : ℤ) * (vWt (L.LL j) ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k) (chU _) : ℤ)) +
          ∑ l, ((y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) - m l : ℕ) : ℤ) *
            (pWt ((blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (mm + (n : ℝ) * ka1 X) (β j)).T.J k) (chW (uTop (X.seg C0 CE1 CE2 j) l)) (chE (uTop (X.seg C0 CE1 CE2 j) l)) : ℤ) ≤
          ((X.N1 : ℤ) + 1) * (((X.m : ℤ) + 1) + (X.p : ℤ) ^ X.G' * e) := by
        refine le_trans hinc ?_
        have b1 : ((segS X.TT j : ℕ) : ℤ) ≤ X.N1 := by exact_mod_cast hsN
        have b2 : (0 : ℤ) ≤ ((X.p ^ X.G' * e : ℕ) : ℤ) := Int.natCast_nonneg _
        have b3 : ((X.p ^ X.G' * e : ℕ) : ℤ) = (X.p : ℤ) ^ X.G' * e := by push_cast; ring
        have b4 : (0 : ℤ) ≤ (X.m : ℤ) := Int.natCast_nonneg _
        have b5 : (0 : ℤ) ≤ (X.N1 : ℤ) := Int.natCast_nonneg _
        rw [← b3]
        nlinarith
      have hfin := hthr (capIdx (X.seg C0 CE1 CE2 j) k) _ hV
      have t1' : (BDk C0 CE1 CE2 (mm + (n : ℝ) * ka1 X) X β j).T.thr k = _ := t1
      rw [t1', t2, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · have hhead : L.head O j ju Gu = ioA (KK O) X.p C0 CE1 CE2 X j
        ((∏ l, EhS O X.m (X.seg C0 CE1 CE2 j) l ^ ju l) * EpS O X.m (X.seg C0 CE1 CE2 j) ^ L.jp j *
          rename (chainEmb (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t) Gu) := rfl
    rw [hhead, segMon_eq O C0 CE1 CE2 X j ju (L.jp j) du A (L.γ j) ?_ hy0 hγ, ioBlock_eq]
    · unfold uTot
      simp only [map_mul]
      ring
    · intro i hi
      have a1 := hA' i
      have a2 := wS i hi
      rw [jE_S _ _ hi] at a1
      omega
end Formalism.MainNotions.ColumnSystems.Pf
