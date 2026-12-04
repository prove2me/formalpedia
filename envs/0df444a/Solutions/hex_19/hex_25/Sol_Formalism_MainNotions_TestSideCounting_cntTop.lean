-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.cntTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:34:58.266608+00:00
-- url     : https://prove2.me/submissions/1ef29e4a-c4f5-4616-9910-1295f8813468

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Theorems.hex_3f.hex_4d.Thm_Formalism_MainNotions_TestSideCounting_card_TN
import Theorems.hex_b7.hex_00.Thm_Formalism_MainNotions_TestSideCounting_dGT_weylDim
import Theorems.hex_0b.hex_1a.Thm_Formalism_MainNotions_TestSideCounting_nuOf_cast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_90.hex_1d.Thm_Formalism_L2_G_Model_card_SSZ
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_G_Model_card_ssIdx
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_G_Model_intl_zero
import Theorems.hex_cb.hex_02.Thm_Formalism_L2_G_Model_weylQ
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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


section
open Finset
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.CountingSumsFrames
open Formalism.L2.G.Model (Intl SSZ intl_zero card_SSZ card_ssIdx weylQ)
private lemma weylDim_add_const' (n : ℕ) (μ : Fin n → ℤ) (c : ℤ) :
    Formalism.CountingSumsFrames.weylDim n (fun t => μ t + c) = Formalism.CountingSumsFrames.weylDim n μ := by
  unfold Formalism.CountingSumsFrames.weylDim
  simp only [add_sub_add_right_eq_sub]
private lemma weylDim_const_sub_rev (m : ℕ) (μ : Fin m → ℤ) (c : ℤ) :
    Formalism.CountingSumsFrames.weylDim m (fun t => c - μ t.rev) = Formalism.CountingSumsFrames.weylDim m μ := by
  unfold Formalism.CountingSumsFrames.weylDim
  rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun j => ?_)
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Fin.revPerm_apply]
  have hr : ∀ x : Fin m, ((x.rev : ℕ) : ℚ) = (m : ℚ) - 1 - ((x : ℕ) : ℚ) := by
    intro x
    have := x.isLt
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hr i, hr j]
  by_cases h : i < j
  · have h' : j.rev < i.rev := Fin.rev_lt_rev.mpr h
    rw [if_pos h, if_pos h']
    push_cast
    congr 1 <;> ring
  · have h' : ¬ j.rev < i.rev := fun h2 => h (Fin.rev_lt_rev.mp h2)
    rw [if_neg h, if_neg h']
end Formalism.MainNotions.TestSideCounting
end
end

set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases Formalism.CountingSumsFrames
open Formalism.L2.G.Model (Intl SSZ intl_zero card_SSZ card_ssIdx weylQ)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : CntTop := by
  intro m _ lo hlo _ vec
  cases vec with
  | true =>
    rw [if_pos rfl]
    have hν : ∀ t : Fin m, nuOf lo t.succ ≤ nuOf lo 0 := fun t => by
      have h1 := nuOf_cast lo hlo t.succ
      have h2 := nuOf_cast lo hlo 0
      have h3 := hlo (Fin.zero_le t.succ)
      omega
    rw [Nat.card_congr ((xsEquiv m true true (nuOf lo)).trans (equivE m (nuOf lo) hν)), card_TN]
    have hanti : Antitone (fun t : Fin m => ((nuOf lo t.succ : ℕ) : ℤ)) := by
      intro a b hab
      simp only [nuOf_cast lo hlo]
      linarith [hlo (Fin.succ_le_succ_iff.mpr hab)]
    rw [dGT_weylDim _ _ hanti]
    simp only [nuOf_cast lo hlo]
    exact weylDim_add_const' m (fun i => lo i.succ) _
  | false =>
    rw [if_neg Bool.false_ne_true]
    have hL : Antitone (fun i : Fin (m + 1) => -lo i.rev) := by
      intro a b hab
      have := hlo (Fin.rev_le_rev.mpr hab)
      simp only
      linarith
    have hν : nuOf (fun i : Fin (m + 1) => -lo i.rev) (Fin.last m) = 0 := by
      simp [nuOf]
    rw [Nat.card_congr ((xsEquiv m true false _).trans (equivO m _ hν)), card_TN]
    have hf : (fun t : Fin m => ((nuOf (fun i : Fin (m + 1) => -lo i.rev) t.castSucc : ℕ) : ℤ)) =
        fun t => lo 0 - lo t.rev.succ := by
      funext t
      rw [nuOf_cast _ hL]
      simp only [Fin.rev_castSucc, Fin.rev_last]
      ring
    have hanti : Antitone (fun t : Fin m => lo 0 - lo t.rev.succ) := by
      intro a b hab
      have := hlo (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr hab))
      simp only
      linarith
    rw [hf, dGT_weylDim _ _ hanti]
    exact weylDim_const_sub_rev m (fun i => lo i.succ) (lo 0)
end Formalism.MainNotions.TestSideCounting
