-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss7.chosenW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:47:38.152144+00:00
-- url     : https://prove2.me/submissions/e26e4808-a4dc-4b3f-affd-b5cd4cf9f3bd

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Theorems.hex_9b.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_size_alt_alt
import Theorems.hex_6b.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_exists_le_of_sum
import Theorems.hex_36.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_term_le
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_af.hex_f6.Thm_Formalism_G0_ChoiceOfTopsP_term_le
import Theorems.hex_4a.hex_2c.Thm_Formalism_G0_TailConcavityP_term_le
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Sig_eq
import Theorems.hex_0f.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_Loss_mean_SigO
import Theorems.hex_b7.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_Loss_mem_sAt
import Theorems.hex_98.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sAt_eq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_6e.hex_da.Thm_Formalism_MainNotions_Lnk_Sig_nonneg
import Theorems.hex_fb.hex_93.Thm_Formalism_MainNotions_Lnk_admissible_weight_of_vector
import Theorems.hex_9a.hex_3a.Thm_Formalism_MainNotions_Lnk_ev_le_rpow
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq
import Theorems.hex_1a.hex_2b.Thm_Formalism_MainNotions_Lnk_wt_nonempty
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_04.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_pd_one_le_X__8789cf5d4623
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss7
theorem _root_.solution (hG : LinkG Fm) : ChosenW Fm := by
  obtain ⟨C, xG, δ, -, hG⟩ := hG
  obtain ⟨a24, -, h24⟩ := Lnk.ev_le_rpow ((1 : ℝ) / 4) (by norm_num) 24
  refine ⟨max (Fm.x1 + 1) (max xG a24), fun x hxx hxWin => ?_⟩
  have hx : Fm.x1 < x := by
    have := le_trans (le_max_left _ _) hxx
    linarith
  have eG : x ≥ xG := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
  have e24 : x ≥ a24 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
  obtain ⟨i0⟩ := Fm.Ix_win x hxWin
  have h4 : G.MeanKappaBound (Fm.Gx x i0) Fm.GK := (hG x eG i0).2.2.2.2
  have := Lnk.wt_nonempty (i0 := i0) hx
  have hsx := Fm.L_x x i0 hx
  have hx0 : 0 < (Fm.L x i0).sc.x := lt_trans one_pos (Fm.L x i0).sc.one_lt_alt
  have hcard : (0 : ℝ) < (Fintype.card (Lnk.Wt Fm x i0) : ℝ) := by exact_mod_cast Fintype.card_pos
  set θ : ℝ := (Fm.L x i0).sc.x ^ (-(Fm.L x i0).sc.eps) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hx0 _
  set s0 : ℝ := ((Fm.D x i0).R.m : ℝ) * ((Fm.D x i0).host.TT.card : ℝ) * (Fm.L x i0).sc.x ^ (-12 : ℝ) with hs0
  have hs00 : 0 ≤ s0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hx0.le _)
  have hA0 : 0 ≤ 2 / θ + 4 := by
    have : 0 ≤ 2 / θ := div_nonneg (by norm_num) hθ0.le
    linarith
  have hSig : ∀ p (o : Lnk.Wt Fm x i0), 0 ≤ SigO p o := fun p o =>
    Lnk.Sig_nonneg (Fm.Gx x i0) Fm.GK Fm.GK_nonneg (Fm.ex x hx i0).kapI_def _ _ p
  have hlp : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / p := fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

  have hX' : (Fm.L x i0).sc.X' = Real.exp ((Fm.L x i0).sc.x ^ ((Fm.L x i0).sc.eps / 3)) := rfl
  have hM : ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p ≤ 2 * (Fm.L x i0).sc.x ^ ((Fm.L x i0).sc.eps / 3) := by
    have h1 := Formalism.L2.GlobalTheoryTheory.Places.mertens (Fm.L x i0).sc.X' (pd_one_le_X' _)
    rw [hX', Real.log_exp, ← hX'] at h1
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hlp p)) h1
    intro p hp
    have hc := (mem_sAt Fm.GK).mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hc.2.1), hc.1⟩

  have hsum : ∑ o : Lnk.Wt Fm x i0, lhsW (sAt (Fm.L x i0) Fm.GK) θ (fun p => SigO p o) ≤
      (Fintype.card (Lnk.Wt Fm x i0) : ℝ) *
        ((2 / θ + 4) * s0 * (2 * (Fm.L x i0).sc.x ^ ((Fm.L x i0).sc.eps / 3))) := by
    have t1 : ∑ o : Lnk.Wt Fm x i0, lhsW (sAt (Fm.L x i0) Fm.GK) θ (fun p => SigO p o) ≤
        ∑ o : Lnk.Wt Fm x i0, ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p * ((2 / θ + 4) * SigO p o) := by
      refine Finset.sum_le_sum fun o _ => ?_
      unfold lhsW
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (term_le θ _ hθ0 (hSig p o)) (hlp p)
    have t2 : ∑ o : Lnk.Wt Fm x i0, ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p * ((2 / θ + 4) * SigO p o) =
        ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p * ((2 / θ + 4) * ∑ o : Lnk.Wt Fm x i0, SigO p o) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have t3 : ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p * ((2 / θ + 4) * ∑ o : Lnk.Wt Fm x i0, SigO p o) ≤
        ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p *
          ((2 / θ + 4) * (s0 * (Fintype.card (Lnk.Wt Fm x i0) : ℝ))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hmean := mean_SigO hx h4 p ((mem_sAt Fm.GK).mp hp)
      rw [div_le_iff₀ hcard] at hmean
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean hA0) (hlp p)
    have t4 : ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p *
          ((2 / θ + 4) * (s0 * (Fintype.card (Lnk.Wt Fm x i0) : ℝ))) =
        ((2 / θ + 4) * (s0 * (Fintype.card (Lnk.Wt Fm x i0) : ℝ))) * ∑ p ∈ sAt (Fm.L x i0) Fm.GK, Real.log (p : ℝ) / p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    have t5 := mul_le_mul_of_nonneg_left hM
      (show 0 ≤ (2 / θ + 4) * (s0 * (Fintype.card (Lnk.Wt Fm x i0) : ℝ)) from
        mul_nonneg hA0 (mul_nonneg hs00 hcard.le))
    calc _ ≤ _ := t1
      _ = _ := t2
      _ ≤ _ := t3
      _ = _ := t4
      _ ≤ _ := t5
      _ = _ := by ring
  obtain ⟨o, ho⟩ := exists_le_of_sum _ _ hsum
  have hS := Fm.sizes x hx i0
  have hsize := size_alt_alt hS.1 hS.2.1 hS.2.2.2.2.2.2.2.1 (by rw [hsx]; exact h24 x e24)
  refine ⟨i0, Lnk.avOf o, Lnk.bvOf o, Lnk.admissible_weight_of_vector o, fun i hi => ?_⟩
  unfold ChW_at
  rw [cands_eq, sAt_eq (i0 := i0) hx i, Lnk.sc_eq Fm hx i i0]
  simp only [Sig_eq hx i o hi]
  exact le_trans ho hsize
end Formalism.L2.GlobalTheoryTheory.Loss7
