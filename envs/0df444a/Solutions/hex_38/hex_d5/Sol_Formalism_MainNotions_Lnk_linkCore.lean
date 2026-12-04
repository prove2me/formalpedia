-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.linkCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:00:21.279223+00:00
-- url     : https://prove2.me/submissions/e18724f0-a3d1-4a04-ad84-314f9633ac4b

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d8.hex_5e.Thm_Formalism_LFunctionChainParameters_LChain_Model_fPl_eq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_0d.hex_51.Thm_Formalism_MainNotions_FamCore_coverS_carry
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a4.hex_e2.Thm_Formalism_MainNotions_Lnk_Mod_av_facts
import Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_Lnk_Mod_card_thick_set_model_eq
import Theorems.hex_aa.hex_af.Thm_Formalism_MainNotions_Lnk_Mod_data_Count5
import Theorems.hex_44.hex_35.Thm_Formalism_MainNotions_Lnk_Mod_data_DIV
import Theorems.hex_ed.hex_25.Thm_Formalism_MainNotions_Lnk_Mod_data_EComp5
import Theorems.hex_97.hex_8a.Thm_Formalism_MainNotions_Lnk_Mod_data_HComp
import Theorems.hex_6c.hex_70.Thm_Formalism_MainNotions_Lnk_Mod_data_HHBound
import Theorems.hex_78.hex_ff.Thm_Formalism_MainNotions_Lnk_Mod_data_SlopeIneq
import Theorems.hex_80.hex_d2.Thm_Formalism_MainNotions_Lnk_Mod_data_Slopes
import Theorems.hex_fc.hex_54.Thm_Formalism_MainNotions_Lnk_Mod_fPl_eq
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_79.Thm_Formalism_MainNotions_Lnk_Mod_ident
import Theorems.hex_82.hex_8d.Thm_Formalism_MainNotions_Lnk_Mod_mem_thick_set_model_iff
import Theorems.hex_28.hex_bc.Thm_Formalism_MainNotions_Lnk_Mod_model_slopes_five
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_f6.hex_f6.Thm_Formalism_MainNotions_Lnk_Mod_s_card
import Theorems.hex_b9.hex_bc.Thm_Formalism_MainNotions_Lnk_Mod_s_eps
import Theorems.hex_80.hex_23.Thm_Formalism_MainNotions_Lnk_Mod_s_k
import Theorems.hex_48.hex_71.Thm_Formalism_MainNotions_Lnk_Mod_s_m
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x
import Theorems.hex_a9.hex_c0.Thm_Formalism_MainNotions_Lnk_Mod_tieArith
import Theorems.hex_25.hex_d6.Thm_Formalism_MainNotions_Lnk_Mod_tieGlobal
import Theorems.hex_2b.hex_8f.Thm_Formalism_MainNotions_Lnk_Mod_tieLocal
import Theorems.hex_20.hex_44.Thm_Formalism_MainNotions_Lnk_Mod_tiePts
import Theorems.hex_21.hex_02.Thm_Formalism_MainNotions_Lnk_Mod_w_off
import Theorems.hex_ea.hex_1c.Thm_Formalism_MainNotions_Lnk_Mod_w_tie
import Theorems.hex_33.hex_fe.Thm_Formalism_MainNotions_Lnk_Nc_nonneg
import Theorems.hex_ff.hex_32.Thm_Formalism_MainNotions_Lnk_card_TT
import Theorems.hex_dc.hex_16.Thm_Formalism_MainNotions_Lnk_exp_neg_le_half
import Theorems.hex_e1.hex_c4.Thm_Formalism_MainNotions_Lnk_hval_lt
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_Lnk_loss_bound_nonneg
import Theorems.hex_4e.hex_82.Thm_Formalism_MainNotions_Lnk_sc_a_pos
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_18.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_card_HA
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_99.hex_d7.Thm_P2M_Formalism_MainNotions_Lnk_Mod_card_TT__d3aee8f92a61
import Theorems.hex_d9.hex_e5.Thm_P2M_Formalism_MainNotions_Lnk_sc_b__pos_6f31656fcefc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}
set_option maxHeartbeats 1600000
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (Fm : FamP eps) (Cabs CH eL C5 c6 : ℝ) (hCabs : 0 ≤ Cabs) (hCH : 0 ≤ CH) (heL : 0 ≤ eL) (hc6 : 0 < c6)
    (hCount : CountF Fm) (hSM : SlopesMF Fm) (hSN : SlopesNF Fm) (hLat : LatF Fm) (hNodes : NodesF Fm)
    (hFr : FrameF Fm CH) (hLoss : LossFS Fm eL) (hChar : CharF Fm) (hWin : WinF Fm)
    (cTT : ChosenTT Fm) (cQD : ChosenQD Fm C5) (cTh : ChosenThin Fm c6) (lI : LinkIRR Fm) (lD : LinkDIV Fm Cabs CH) :
    ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm Cabs eL K cHH eK CL x := by
  obtain ⟨xQD, hQD⟩ := cQD
  obtain ⟨xTh, hTh⟩ := cTh
  obtain ⟨Cc, xC, hCc, hC⟩ := hCount
  obtain ⟨Cs, xS, hCs, hS⟩ := hSM
  obtain ⟨C1, xN, hC1, hN⟩ := hSN
  obtain ⟨xL, hL⟩ := hLat
  obtain ⟨xO, hO⟩ := hNodes
  obtain ⟨xF, hF⟩ := hFr
  obtain ⟨Cl, xLo, hCl, hLo⟩ := hLoss
  obtain ⟨xCh, hChr⟩ := hChar c6 C5
  obtain ⟨eK, xW, heK, hW⟩ := hWin c6 hc6
  obtain ⟨xTT, hTT⟩ := cTT
  obtain ⟨xI, hI⟩ := lI
  obtain ⟨Cd, xD, hD⟩ := lD
  have hCd' : (0 : ℝ) ≤ max Cd 0 := le_max_right _ _
  have hCdle : Cd ≤ max Cd 0 := le_max_left _ _
  refine ⟨max Cd 0 + Cc + Cs + C1 + Cl + 6, CH, eK, C5,
    Fm.x1 + 1 + |xQD| + |xTh| + |xC| + |xS| + |xN| + |xL| + |xO| + |xF| + |xLo| + |xCh| + |xW| + |xTT| + |xI| + |xD|,
    fun x hx hxw => ?_⟩
  have hpos := Fm.one_lt_family_threshold
  have habs : 0 ≤ |xQD| ∧ 0 ≤ |xTh| ∧ 0 ≤ |xC| ∧ 0 ≤ |xS| ∧ 0 ≤ |xN| ∧ 0 ≤ |xL| ∧ 0 ≤ |xO| ∧ 0 ≤ |xF| ∧ 0 ≤ |xLo| ∧
      0 ≤ |xCh| ∧ 0 ≤ |xW| ∧ 0 ≤ |xTT| ∧ 0 ≤ |xI| ∧ 0 ≤ |xD| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _,
      abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := habs
  have hx1 : Fm.x1 < x := by linarith
  have hxQD : x ≥ xQD := by linarith [le_abs_self xQD]
  have hxTh : x ≥ xTh := by linarith [le_abs_self xTh]
  have hxC : x ≥ xC := by linarith [le_abs_self xC]
  have hxS : x ≥ xS := by linarith [le_abs_self xS]
  have hxN : x ≥ xN := by linarith [le_abs_self xN]
  have hxL : x ≥ xL := by linarith [le_abs_self xL]
  have hxO : x ≥ xO := by linarith [le_abs_self xO]
  have hxF : x ≥ xF := by linarith [le_abs_self xF]
  have hxLo : x ≥ xLo := by linarith [le_abs_self xLo]
  have hxCh : x ≥ xCh := by linarith [le_abs_self xCh]
  have hxW : x ≥ xW := by linarith [le_abs_self xW]
  have hxTT : x ≥ xTT := by linarith [le_abs_self xTT]
  have hxI : x ≥ xI := by linarith [le_abs_self xI]
  have hxD : x ≥ xD := by linarith [le_abs_self xD]
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith

  obtain ⟨i0, av, bv, hadm, ⟨i1, hc1⟩, hloss⟩ := hLo x hxLo hxw
  have hcov : ∀ u0 : (Fm.D x i0).R.A, ∃ i : Fm.Ix x, (Fm.D x i).host.u0.val = hval _ u0 ∧
      ∀ t : (Fm.D x i).host.TT, (Fm.L x i).aT t = av (t : (Fm.D x i).R.A).val ∧
        (Fm.L x i).bT t = bv (t : (Fm.D x i).R.A).val :=
    fun u0 => Fm.coverS_carry x hx1 i1 av bv hc1 (hval _ u0) (by rw [Fm.R_eq x i1 i0]; exact hval_lt _ u0)
  choose pt hpt1 hpt2 using hcov
  let M : Mod Fm x := ⟨i0, av, bv, pt, hpt1, hpt2⟩
  have iq : Fact M.q.Prime := ⟨(Fm.D x i0).host.hyp.1⟩
  have id : Fact M.d.Prime := ⟨(Fm.D x i0).host.hyp.2.1⟩

  obtain ⟨etaB, eB, hη0, he0, he4, h6, hFa⟩ := hF x hxF
  have hFa' : ∀ u0 : M.e.A, Frame_at (Fm.D x (M.pt u0)) etaB eB := fun u0 => hFa (M.pt u0)
  unfold Frame_at at hFa'
  choose ηv ev hηv0 hηvB hev0 hevB hfr using hFa'

  obtain ⟨ell, hell1, hell2, hell3, hell4⟩ := hChr x hxCh i0 M.e M.AD rfl HEq.rfl

  have heps : 0 < eps := by have h := (Fm.L x i0).sc.eps_pos; rwa [Fm.L_eps] at h
  have hez : 0 < Fm.ez := div_pos heps (lt_of_lt_of_le one_pos Fm.one_le_J)
  have heps1 : eps ≤ 1 := by have h := (Fm.L x i0).sc.eps_lt; rw [Fm.L_eps] at h; linarith
  have hsx : (Fm.L x i0).sc.x = x := Fm.L_x x i0 hx1
  have hse : (Fm.L x i0).sc.eps = eps := Fm.L_eps x i0
  have hWu : ∀ u0 : M.e.A, Win_at (Fm.L x (M.pt u0)) eK c6 := fun u0 => hW x hxW (M.pt u0)
  have hW0 := hW x hxW i0
  unfold Win_at at hW0
  rw [hsx, hse] at hW0
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, w11, w12, w13, w14, w15, -, w17⟩ := hW0
  have ha0 := sc_a_pos (Fm.L x i0).sc
  have hb'0 := sc_b'_pos (Fm.L x i0).sc
  have hb0 : 0 < (Fm.L x i0).sc.b := Real.exp_pos _
  have hab : (Fm.L x i0).sc.a = x * (Fm.L x i0).sc.b := by
    show (Fm.L x i0).sc.x * (Fm.L x i0).sc.b = _
    rw [hsx]
  have hLx : (Fm.L x i0).sc.L = x ^ eps := by
    show (Fm.L x i0).sc.x ^ (Fm.L x i0).sc.eps = _
    rw [hsx, hse]
  have hxe : 1 ≤ x ^ eps := Real.one_le_rpow hx1' heps.le
  have hb1 : 1 ≤ (Fm.L x i0).sc.b := by
    show 1 ≤ Real.exp (Fm.L x i0).sc.L
    rw [hLx]; exact Real.one_le_exp (by linarith)
  have hk5 := (Fm.D x i0).R.k_ge
  have hk1 : (1 : ℝ) ≤ ((Fm.D x i0).R.k : ℝ) := by exact_mod_cast (by omega : 1 ≤ (Fm.D x i0).R.k)
  have hnod := fun u0 : M.e.A => hO x hxO (M.pt u0) M.e M.m M.T2 u0 (M.w u0) (M.he u0) (M.hm u0)
    (fun h => by rw [M.mem_thick_set_model_iff, Fm.realisedChain_torus_eq x M.i0 (M.pt u0)]) (M.point_base_value u0) (M.w_tie u0) (M.w_off u0)
  have hcut : ∀ (u0 : M.e.A) (j : Fin M.m) (t : M.e.A) (ρ : E0 × M.e.A), t ∈ M.TT → InPhi ρ →
      M.a t / M.w u0 j ρ ≤ (⌈2 * (Fm.L x i0).sc.a⌉₊ : ℝ) := by
    intro u0 j t ρ ht hρ
    obtain ⟨ha1, ha2, -⟩ := M.av_facts hx1 (hWu 0) ((M.mem_TT t).mp ht)
    have hw1 := (hnod u0).1 j ρ hρ
    have hat : 0 ≤ M.a t := le_trans ha0.le ha1
    calc M.a t / M.w u0 j ρ ≤ M.a t := div_le_self hat hw1
      _ ≤ 2 * (Fm.L x i0).sc.a := ha2
      _ ≤ _ := Nat.le_ceil _
  have hDu := fun u0 : M.e.A => hD x hxD (M.pt u0)
  have hLau : ∀ u0 : M.e.A, 0 ≤ (Fm.L x (M.pt u0)).La := fun u0 => (hWu u0).2.2.2.2.1
  have hnT : (1 : ℝ) ≤ (Fintype.card ↥(Fm.TTn x) : ℝ) := by
    have h1 := (hTT x hxTT i0).1
    have hd : 0 < (Fm.L x i0).sc.delta1 := by
      unfold Scale.delta1; rw [hsx]; exact Real.rpow_pos_of_pos hx0 _
    have hn : (0 : ℝ) < ((Fm.D x i0).R.n : ℝ) := by
      have : 0 < (Fm.D x i0).R.n := (Fm.D x i0).R.toFrame.ord_pos
      exact_mod_cast this
    have h2 : (0 : ℝ) < ((Fm.D x i0).host.TT.card : ℝ) := lt_of_lt_of_le (by positivity) h1
    rw [card_TT Fm x i0] at h2
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp h2)
  have hXpp0 : 0 ≤ (Fm.L x i0).sc.X'' (Fm.D x i0).R.n := by
    unfold Scale.X'' Scale.w''
    exact div_nonneg ha0.le (div_nonneg hb'0.le (mul_nonneg (by rw [hsx]; exact hx0.le) (Nat.cast_nonneg _)))
  have hX' : (Fm.L x i0).sc.X' = Real.exp (x ^ (eps / 3)) := by
    show Real.exp ((Fm.L x i0).sc.x ^ ((Fm.L x i0).sc.eps / 3)) = _
    rw [hsx, hse]

  have L1 : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).HidaSetting (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) :=
    ⟨hx0, hb0, ha0.le, hb'0.le, lt_of_lt_of_le one_pos hk1, w17, Nat.mul_pos two_pos (Fm.D x i0).R.toFrame.ord_pos,
      fun τ => le_trans ha0.le (M.av_facts hx1 (hWu 0) τ.2).1,
      fun u0 j ρ => lt_of_lt_of_le one_pos ((hnod u0).1 j _ (Finset.mem_filter.mp (M.eP ρ).2).2),
      fun u0 u => Nat.cast_pos.mpr ((hL x hxL (M.pt u0)).1 u).1,
      fun u0 u => Nat.cast_pos.mpr ((Fm.D x (M.pt u0)).mem u).A.T_prime.pos,
      fun u0 u => ((hL x hxL (M.pt u0)).1 u).2, hC1,
      (by
        have h := Real.exp_lt_exp.mpr (show -(x ^ (Fm.ez / 7)) < 0 by
          have := Real.rpow_pos_of_pos hx0 (Fm.ez / 7); linarith)
        rwa [Real.exp_zero] at h), hη0, he0, he4⟩
  have L2 : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).DIV (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) := by
    apply M.data_DIV hx1
    intro u0 u
    have h := (hDu u0).2.2.2.2.2.2.1 u
    have hX1 : 0 ≤ ((Fm.D x (M.pt u0)).host.TT.card : ℝ) * ((Fm.L x (M.pt u0)).sc.a * (Fm.L x (M.pt u0)).La) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sc_a_pos _).le (hLau u0))
    have hX2 : 0 ≤ ((Fm.D x (M.pt u0)).R.m : ℝ) * (((Fm.L x (M.pt u0)).B0 + (Fm.L x (M.pt u0)).Nc) *
        (Fm.L x (M.pt u0)).sc.x ^ (Cabs * (Fm.L x (M.pt u0)).sc.eps)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (loss_bound_nonneg _) (Nc_nonneg _))
        (Real.rpow_nonneg (lt_trans one_pos (Fm.L x (M.pt u0)).sc.one_lt_alt).le _))
    have e1 := up hCdle hX1
    have e2 := up hCdle hX2
    show _ ≤ _ + max Cd 0 * _ * _ * _ + max Cd 0 * _ * _ * _ ^ (Cabs * _)
    simp only [mul_assoc] at h e1 e2 ⊢
    linarith
  have L3 : EComp5 (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) := by
    apply M.data_EComp5 hx1
    intro u0 u j hj
    exact le_trans ((hDu u0).2.2.2.2.2.2.2.1 u j hj) (up hCdle (loss_bound_nonneg _))
  have L4 : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).HComp (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) := by
    apply M.data_HComp hx1
    intro u0 u u'
    exact le_trans ((hDu u0).2.2.2.2.2.2.2.2 u u') (up hCdle (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sc_a_pos _).le) (hLau u0))
      (mul_nonneg (Nat.cast_nonneg _) (loss_bound_nonneg _))))
  have L5 : Count5 (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) :=
    M.data_Count5 hx1 _ _ _ _ _ _ _ (fun u0 => hC x hxC (M.pt u0))
  have L6 : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).Slopes (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) :=
    M.data_Slopes hx1 _ _ _ _ _ _ _ (fun u0 => hS x hxS (M.pt u0))
  have L7 : QuotientSlopeBoundsWith (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH)
      ((Fm.L x i0).sc.X'' (Fm.D x i0).R.n) :=
    M.model_slopes_five hx1 _ _ _ _ _ _ _ (fun u0 => hN x hxN (M.pt u0))
  have L8 : LossBounds (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) := by
    intro u0
    obtain ⟨hio, hask⟩ := hloss (M.pt u0) (M.pt_w u0)
    have h1 := hask M.e M.m M.AD ⌈2 * (Fm.L x i0).sc.a⌉₊ M.TT M.a (M.w u0) (M.reads u0) (M.hAD u0) (hcut u0)
    rw [M.s_card u0, M.s_m u0, M.s_sc hx1 u0, M.s_x hx1, M.s_eps] at h1 hio
    exact ⟨h1, hio⟩
  have liftZP_newton : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).SlopeIneq := M.data_SlopeIneq _ _ _ _ _ _ hfr
  have ParameterUpperBound : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).HHBound (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH) :=
    M.data_HHBound hx1 _ _ _ _ _ _ _ rfl (fun u0 => (hDu u0).2.1) (fun u0 => (hL x hxL (M.pt u0)).2)
  have liftZP_unit : (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev).FParams := fun u0 =>
    ⟨(hI x hxI (M.pt u0)).1, (hI x hxI (M.pt u0)).2, hηv0 u0, hηvB u0, hev0 u0, hevB u0⟩

  have hK6 : (6 : ℝ) ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have k1 : max Cd 0 ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have k2 : Cc ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have k3 : Cs ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have k4 : C1 ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have k5 : Cl ≤ max Cd 0 + Cc + Cs + C1 + Cl + 6 := by linarith
  have E0 : ErrWindows0 (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH)
      ((Fm.L x i0).sc.X'' (Fm.D x i0).R.n) eK (max Cd 0 + Cc + Cs + C1 + Cl + 6) :=
    ⟨hx1', heps, heps1, hb1, le_of_eq hab.symm, hnT, w1, w2, heK, hk1, w3, w4, (by show 0 ≤ (Fm.L x i0).sc.L; rw [hLx]; linarith),
      (by show (Fm.L x i0).sc.L ≤ 2 * x ^ eps; rw [hLx]; linarith), w5, w6, hb'0.le, w7, hXpp0, w8,
      fun τ => ⟨le_trans ha0.le (M.av_facts hx1 (hWu 0) τ.2).1, (M.av_facts hx1 (hWu 0) τ.2).2.1⟩,
      loss_bound_nonneg _, Nc_nonneg _,
      fun u0 => by
        have h := (hWu u0).2.2.2.2.2.2.2.2.2.1
        rw [M.s_k u0] at h
        exact h,
      exp_neg_le_half (Real.one_le_rpow hx1' (by positivity : 0 ≤ Fm.ez / 7)), hη0, he0,
      ⟨hCd', k1, hCd', k1, hCd', k1, hCc, k2, hCs, k3, hC1, k4, hCl, k5, hCabs, heL, hCH⟩⟩
  have E1 : ErrWindows (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) (mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH)
      ((Fm.L x i0).sc.X'' (Fm.D x i0).R.n) eK (max Cd 0 + Cc + Cs + C1 + Cl + 6) := by
    refine ⟨E0, ?_⟩
    show (etaB + 4 * Real.sqrt eB) * (x ^ CH * (Fm.L x i0).sc.b) ≤
      (max Cd 0 + Cc + Cs + C1 + Cl + 6) * x ^ eps * ((Fintype.card ↥(Fm.TTn x) : ℝ) * (Fm.L x i0).sc.a)
    have s1 : (etaB + 4 * Real.sqrt eB) * (x ^ CH * (Fm.L x i0).sc.b) ≤ 6 * (Fm.L x i0).sc.b := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 hb0.le
    have s2 : (Fm.L x i0).sc.b ≤ (Fintype.card ↥(Fm.TTn x) : ℝ) * (Fm.L x i0).sc.a := by
      rw [hab]
      calc (Fm.L x i0).sc.b = 1 * (1 * (Fm.L x i0).sc.b) := by ring
        _ ≤ (Fintype.card ↥(Fm.TTn x) : ℝ) * (x * (Fm.L x i0).sc.b) :=
          mul_le_mul hnT (mul_le_mul_of_nonneg_right hx1' hb0.le) (by linarith) (by linarith)
    have s3 : (6 : ℝ) ≤ (max Cd 0 + Cc + Cs + C1 + Cl + 6) * x ^ eps :=
      calc (6 : ℝ) ≤ (max Cd 0 + Cc + Cs + C1 + Cl + 6) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hxe (by linarith)
    calc _ ≤ 6 * (Fm.L x i0).sc.b := s1
      _ ≤ 6 * ((Fintype.card ↥(Fm.TTn x) : ℝ) * (Fm.L x i0).sc.a) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right s3 (by positivity)
  have hcardH : (Fintype.card M.e.A : ℝ) = ((Fm.D x i0).R.n : ℝ) := by rw [card_HA]; rfl
  have B1 : BNBounds (M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev) M.T2 := by
    constructor
    · apply le_of_eq
      show (Fm.L x i0).B0 = (2 * (Fintype.card M.e.A : ℝ)) * (M.m : ℝ) * (Fm.L x i0).sc.b * x ^ eps
      rw [hcardH]
      unfold SizeData₂.B0 sizeBudget bSize Scale.b Scale.L Ranks.f
      rw [hsx, hse]; push_cast; ring
    · apply le_of_eq
      show (Fm.L x i0).Nc = (M.T2.card : ℝ) * ((Fm.D x i0).R.k : ℝ) * (Fm.L x i0).sc.b * x ^ eps /
        ((Fintype.card M.e.A : ℝ) * ((Fintype.card M.e.A : ℝ) * x ^ (-eps)))
      rw [hcardH, M.card_thick_set_model_eq]
      unfold SizeData₂.Nc budgetNc rankBudget bSize Scale.b Scale.L
      rw [hsx, hse]
  have R1 : GrowthInequalityRemainingHyps M.AD ell ⌈2 * (Fm.L x i0).sc.a⌉₊ M.TT M.T2 M.a M.w x eps (Fm.L x i0).sc.b
      (Fm.L x i0).sc.b' (Fm.L x i0).etaSz (Fm.L x i0).sc.X' (Real.exp (-(c6 * x ^ (eps / 8)))) C5 :=
    ⟨⟨(Fm.L x i0).etaSz_pos.le, Real.exp_pos _, hb'0,
      le_of_eq (by rw [← hab]; exact div_mul_cancel₀ _ (Real.exp_pos _).ne'), (Real.exp_pos _).le,
      fun t ht => (M.av_facts hx1 (hWu 0) ((M.mem_TT t).mp ht)).2.2,
      ⟨fun u0 j ρ hρ => lt_of_lt_of_le one_pos ((hnod u0).1 j ρ hρ),
        fun u0 j ρ hρ => by
          have h := (hnod u0).2.1 j ρ hρ
          rw [M.s_sc hx1 u0, Fm.eta_eq x (M.pt u0) M.i0] at h
          exact h,
        fun u0 j ρ hρ hρ' => by
          have h := (hnod u0).2.2 j ρ hρ hρ'
          rw [M.s_sc hx1 u0] at h
          exact h⟩,
      fun u0 j t ρ ht hρ => hcut u0 j t ρ ht hρ⟩,
      by rw [hX']; exact hell3 (hTh x hxTh i0), hell4 (hQD x hxQD i0)⟩
  have W1 : CostWindows x (fPl M.e.A) (Fm.L x i0).sc.b (Fm.L x i0).etaSz (Real.exp (-(c6 * x ^ (eps / 8)))) := by
    rw [M.fPl_eq]; exact ⟨w11, w12⟩
  have S1 : RestSize eps x (Fintype.card M.e.A) M.TT.card M.T2.card M.m (Fm.L x i0).sc.b
      ((Fm.D x i0).R.k : ℝ) (Fm.L x i0).sc.a := by
    have h1 := (hTT x hxTT i0).1
    unfold Scale.delta1 at h1
    rw [hsx, hse, card_TT Fm x i0, ← M.card_TT'] at h1
    refine ⟨by rw [hab]; have := mul_pos hx0 hb0; linarith, ?_, ?_, w13, ?_⟩
    · rw [hcardH]; exact h1
    · rw [hcardH, M.card_thick_set_model_eq]; exact w15
    · rw [hcardH]; exact w14
  exact ⟨i0, M.m, M.f, M.pt, av, bv, ↥(Fm.TTn x), inferInstance,
    M.data ⌈2 * (Fm.L x i0).sc.a⌉₊ CH etaB eB ηv ev, mkC (max Cd 0) Cabs Cc Cs C1 Cl eL CH,
    (Fm.L x i0).sc.X'' (Fm.D x i0).R.n, ell, ⌈2 * (Fm.L x i0).sc.a⌉₊, M.TT, M.T2, M.a, M.w, M.eT, M.eP,
    (Fm.L x i0).etaSz, (Fm.L x i0).sc.X', Real.exp (-(c6 * x ^ (eps / 8))),
    M.tiePts, M.tieGlobal hx1 _ _ _ _ _ _, M.tieLocal _ _ _ _ _ _, M.tieArith ell hell1, rfl, rfl, le_refl _, le_refl _,
    le_refl _, M.ident _ _ _ _ _ _ ell hell2,
    ⟨L1, L2, L3, L4, L5, L6, L7, L8, liftZP_newton, ParameterUpperBound, liftZP_unit⟩, E1, B1, R1, W1, S1⟩
end Formalism.MainNotions.Lnk
