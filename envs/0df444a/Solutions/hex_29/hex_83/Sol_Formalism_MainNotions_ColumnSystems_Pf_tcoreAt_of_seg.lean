-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tcoreAt_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:18:40.166586+00:00
-- url     : https://prove2.me/submissions/44f75a79-1398-4e21-9b9d-11824f2a3c6b

import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
import Theorems.hex_13.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_eval_odd
import Theorems.hex_e4.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_eval_end
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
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
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
import Theorems.hex_7f.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_symFam_span
import Theorems.hex_4a.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgStdX_at
import Theorems.hex_c1.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgWN_fs
import Theorems.hex_7d.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgWN_true_zero_eq_zero
import Theorems.hex_1d.hex_a3.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgWN_ts
import Theorems.hex_c8.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_head_wh
import Theorems.hex_6a.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_mono_split
import Theorems.hex_00.hex_9b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_nd_eval
import Theorems.hex_97.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_segMon_wh
import Theorems.hex_45.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_std_eq
import Theorems.hex_07.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_top_weight_false_zero_eq_one
import Theorems.hex_6e.hex_4c.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_tgWN
import Theorems.hex_c7.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_wLet
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
import Theorems.hex_29.hex_67.Thm_UpperTheory_Reformulated_B_SymmetricFamilySpan_symFam_span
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
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (h : SegCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    TCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ _ O _ _ _ _ S hSq hD hH hc mm hmm n hn1 hnc β hβ L Std hStd e he1 hen ju hju Gu du hGI hGP hdu hY A hA1 hA2 hA3
    hPol hnd
  classical
  have h2 : 2 ≤ numSeg X.TT := hH.1.2.2.2.1
  by_cases hT0 : (∏ j, L.head O j (ju j) (Gu j)) * monomial A 1 = 0
  · rw [hT0]; exact Submodule.zero_mem _
  have hS := tg_std_eq O h2 L Std hStd
  have sv : ∀ (pl : TgPlace X) (b : Bool) (c : Fin (X.m + 1)), Std ((tgTop X pl, b), c) = tgStdE L pl b c := by
    intro pl b c
    rw [hS]
    exact tgStdX_at h2 L pl b c
  have hsplit : (∏ j, L.head O j (ju j) (Gu j)) * monomial A 1 = ∏ j, (L.head O j (ju j) (Gu j) * segMon O X j A) := by
    rw [tg_mono_split O X h2, Finset.prod_mul_distrib]
  have hwh : ∀ ω : (X.TT × Bool) × Fin (X.m + 1) → ℕ, (∀ x (c c' : Fin X.m), ω (x, c.succ) = ω (x, c'.succ)) →
      (∀ j (i : Fin (segS X.TT j)), ω ((topOdd X j i, true), 0) + ω ((topOdd X j i, false), 0) =
        ω ((topOdd X j i, true), Fin.succ 0) + ω ((topOdd X j i, false), Fin.succ 0)) →
      (∀ j, ω ((topEnd X j, true), 0) + ω ((topEnd X j, false), 0) =
        ω ((topEnd X j, true), Fin.succ 0) + ω ((topEnd X j, false), Fin.succ 0)) →
      IsWeightedHomogeneous ω ((∏ j, L.head O j (ju j) (Gu j)) * monomial A 1)
        (∑ j, (tgHD L j (ju j) (du j) ω + tgWM X j A ω)) := by
    intro ω a1 a2 a3
    rw [hsplit]
    exact IsWeightedHomogeneous.prod _ _ _ fun j _ =>
      (tg_head_wh O L j (ju j) (Gu j) (du j) (hGP j) ω a1 (a2 j) (a3 j)).mul (tg_segMon_wh O j A ω)
  obtain ⟨m0, hm0⟩ := MvPolynomial.ne_zero_iff.1 hT0
  have hdeg : ∀ x : X.TT × Bool, ∑ j, (tgHD L j (ju j) (du j) (wLet X x) + tgWM X j A (wLet X x)) =
      hhDegs X.TT X.aT X.bT x := by
    intro x
    have a1 := hwh (wLet X x) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hm0
    have a2 : multideg m0 x = hhDegs X.TT X.aT X.bT x :=
      ((mem_restrictSupport_iff _).1 hPol) (Finset.mem_coe.2 (mem_support_iff.2 hm0)) x
    rw [← a1, weight_wLet, a2]
  have hA0 : ∀ j, A ((topEnd X j, false), 0) = 0 := by
    intro j
    rw [hA3 j 0]
    exact sv ⟨j, none⟩ false 0
  have hnu : ∑ j, nuSeg C0 CE1 CE2 X j (ju j) (L.jp j) (du j) A ≤ ordFam C0 CE1 CE2 X β + e := by
    have a1 := hwh (tgWN X)
      (fun x c c' => by obtain ⟨t, b⟩ := x; cases b <;> simp [tgWN_ts, tgWN_fs])
      (fun j i => by rw [tgWN_true_zero_eq_zero, top_weight_false_zero_eq_one, tgWN_ts, tgWN_fs])
      (fun j => by rw [tgWN_true_zero_eq_zero, top_weight_false_zero_eq_one, tgWN_ts, tgWN_fs]) hm0
    have a2 := hnd m0 (mem_support_iff.2 hm0)
    rw [← weight_tgWN, a1] at a2
    refine le_trans (le_of_eq ?_) a2
    refine Finset.sum_congr rfl fun j _ => ?_
    have t := tg_nd_eval L j (ju j) (du j) A
    rw [hA0 j, add_zero] at t
    exact t.symm
  have key : ∀ j, ∃ b' : SegBlock (segS X.TT j) X.m,
        BLk C0 Cde CE1 CE2 X (((X.c - (n - e) : ℕ) : ℝ) * ka1 X) j b' ∧
        blockOrd X.p (X.seg C0 CE1 CE2 j) b' = nuSeg C0 CE1 CE2 X j (ju j) (L.jp j) (du j) A ∧
        ∃ u ∈ (blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j)
            (mm + ((n - e : ℕ) : ℝ) * ka1 X) b').SSZ O (r := X.m),
          L.head O j (ju j) (Gu j) * segMon O X j A = ioBlock (KK O) X.p C0 CE1 CE2 X j b' u := by
    intro j
    refine h X O S hSq hD hH hc mm hmm n hn1 hnc β hβ L e he1 hen j (ju j) (hju j) (Gu j) (du j) (hGI j) (hGP j) (hdu j)
      (hY j) A ?_ ?_ ?_ ?_ (hA0 j) ?_ ?_ ?_ ?_
    · intro i
      have a := hA1 (topOdd X j i, true)
      have b : Std ((topOdd X j i, true), 0) - A ((topOdd X j i, true), 0) ≤
          ∑ c, (Std ((topOdd X j i, true), c) - A ((topOdd X j i, true), c)) :=
        Finset.single_le_sum (f := fun c => Std ((topOdd X j i, true), c) - A ((topOdd X j i, true), c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      have v : Std ((topOdd X j i, true), 0) = (β j).rz i 0 + (X.seg C0 CE1 CE2 j).P X.p i *
          (coarseA X.p (X.seg C0 CE1 CE2 j) (β j) i -
            (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).w i else (β j).o i)) := by
        have := sv ⟨j, some i⟩ true 0
        simpa [tgStdE, tgTop] using this
      omega
    · intro i
      have a := hA2 (topOdd X j i, true)
      rw [Fin.sum_univ_succ] at a
      have v : ∀ c : Fin X.m, Std ((topOdd X j i, true), c.succ) = (β j).rz i c.succ := by
        intro c
        have := sv ⟨j, some i⟩ true c.succ
        simpa [tgStdE, tgTop, Fin.succ_ne_zero] using this
      simp only [v] at a
      omega
    · intro i
      have a := hA2 (topOdd X j i, false)
      have b : A ((topOdd X j i, false), 0) - Std ((topOdd X j i, false), 0) ≤
          ∑ c, (A ((topOdd X j i, false), c) - Std ((topOdd X j i, false), c)) :=
        Finset.single_le_sum (f := fun c => A ((topOdd X j i, false), c) - Std ((topOdd X j i, false), c))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      have v : Std ((topOdd X j i, false), 0) = (β j).ry i 0 + (X.seg C0 CE1 CE2 j).P X.p i *
          (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (β j).sg i else 0) := by
        have := sv ⟨j, some i⟩ false 0
        simpa [tgStdE, tgTop] using this
      omega
    · have a := hA2 (topEnd X j, true)
      rw [Fin.sum_univ_succ] at a
      have v : ∀ c : Fin X.m, Std ((topEnd X j, true), c.succ) = 0 := by
        intro c
        have := sv ⟨j, none⟩ true c.succ
        simpa [tgStdE, tgTop, Fin.succ_ne_zero] using this
      simp only [v, Nat.sub_zero] at a
      omega
    · intro c
      rw [hA3 j c.succ]
      exact sv ⟨j, none⟩ false c.succ
    · intro i
      have a := hdeg (topOdd X j i, true)
      rw [tg_eval_odd L ju du A j i true] at a
      have hb : hhDegs X.TT X.aT X.bT (topOdd X j i, true) = (X.seg C0 CE1 CE2 j).bTop i := by
        show hhDeg X.aT X.bT (segPos X.TT j i) true = X.bT (segPos X.TT j i)
        unfold hhDeg
        rw [if_pos rfl, if_neg (pos_mem X.TT j i).2]
      rw [hb] at a
      exact a
    · intro i
      have a := hdeg (topOdd X j i, false)
      rw [tg_eval_odd L ju du A j i false] at a
      have hb : hhDegs X.TT X.aT X.bT (topOdd X j i, false) = segATop X.TT X.aT j i := by
        show hhDeg X.aT X.bT (segPos X.TT j i) false = X.aT (segPos X.TT j i)
        unfold hhDeg
        rw [if_neg (by simp), if_neg (pos_mem X.TT j i).2]
      rw [hb] at a
      exact a
    · have a := hdeg (topEnd X j, true)
      rw [tg_eval_end L ju du A j] at a
      have hb : hhDegs X.TT X.aT X.bT (topEnd X j, true) = segAPlus X.TT X.aT j := by
        show hhDeg X.aT X.bT (segNext X.TT j) true = X.aT (segNext X.TT j)
        unfold hhDeg
        rw [if_pos rfl, if_pos (next_mem X.TT j).2]
      rw [hb] at a
      exact a
  choose β' hBL hord u hu hEq using key
  rw [hsplit, Finset.prod_congr rfl fun j _ => hEq j]
  show symFam (KK O) X.p C0 CE1 CE2 X β' u ∈ _
  refine symFam_span β' (fun j => genSet O (r := X.m)
    (blockData X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j)
      (mm + ((n - e : ℕ) : ℝ) * ka1 X) (β' j))) _ ?_ u (fun j => hu j)
  intro s hs
  refine Submodule.subset_span ⟨β', hBL, ?_, s, hs, rfl⟩
  unfold ordFam
  rw [Finset.sum_congr rfl fun j _ => hord j]
  exact hnu
end Formalism.MainNotions.ColumnSystems.Pf
