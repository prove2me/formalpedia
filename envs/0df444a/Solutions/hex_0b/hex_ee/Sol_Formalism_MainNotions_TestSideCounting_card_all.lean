-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.card_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:53.89779+00:00
-- url     : https://prove2.me/submissions/8b8aa669-c53c-45ab-86bf-727387b62d6d

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Theorems.hex_89.hex_4f.Thm_Formalism_MainNotions_TestSideCounting_cntSpec
import Theorems.hex_19.hex_25.Thm_Formalism_MainNotions_TestSideCounting_cntTop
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
open Formalism.MainNotions.Pf14 (restW dT flW flatDeg vecE remainingWeightVectorCount)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {n' m : ℕ} (hm : 2 ≤ m) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hdom : IsDominant lam0) :
    ((Nat.card (∀ s : Fin n', ↥(Xs m (decide (s ∈ TT)) (vecE n' s) (nuOf (lamAt (restW TT lam0) s)))) : ℕ) : ℚ) =
      remainingWeightVectorCount TT lam0 := by
  have hR0 : ∀ s, s ∉ TT → restW TT lam0 s = lam0 s := by
    intro s hs
    funext i
    simp [restW, flW, dT, hs]
  have hR1 : ∀ s, s ∈ TT → ∀ i : Fin (m + 1), i ≠ 0 → restW TT lam0 s i = lam0 s i := by
    intro s hs i hi
    simp [restW, flW, Pi.single_apply, hi]
  have hR2 : ∀ s, s ∈ TT → restW TT lam0 s 0 = lam0 s 1 := by
    intro s hs
    have h01 : lam0 s 1 ≤ lam0 s 0 := hdom s (Fin.zero_le 1)
    simp [restW, flW, dT, hs, flatDeg, Int.toNat_of_nonneg (sub_nonneg.mpr h01)]
  have h1v : ((1 : Fin (m + 1)) : ℕ) = 1 := by
    first
    | exact Nat.mod_eq_of_lt (by omega)
    | (simp; omega)
  have h10 : (1 : Fin (m + 1)) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [h1v] at this
    simp at this
  have hAnti : ∀ s, s ∈ TT → Antitone (restW TT lam0 s) := by
    intro s hs a b hab
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        exact le_rfl
      · have hb1 : (1 : Fin (m + 1)) ≤ b := by
          rw [Fin.le_iff_val_le_val, h1v]
          have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
          omega
        rw [hR1 s hs b hb, hR2 s hs]
        exact hdom s hb1
    · have hb : b ≠ 0 := by
        rintro rfl
        exact ha (Fin.le_zero_iff.mp hab)
      rw [hR1 s hs a ha, hR1 s hs b hb]
      exact hdom s hab
  have hR01 : ∀ s, s ∈ TT → restW TT lam0 s 0 = restW TT lam0 s 1 := by
    intro s hs
    rw [hR2 s hs, hR1 s hs 1 h10]
  rw [Nat.card_pi]
  push_cast
  rw [← Finset.prod_mul_prod_compl TT]
  unfold remainingWeightVectorCount
  congr 1
  · refine Finset.prod_congr rfl fun s hs => ?_
    have hl : lamAt (restW TT lam0) s =
        if vecE n' s = true then restW TT lam0 s else fun i => -restW TT lam0 s i.rev := by
      simp [lamAt, vecE]
    rw [show decide (s ∈ TT) = true from decide_eq_true hs, hl,
      cntTop m hm _ (hAnti s hs) (hR01 s hs)]
    congr 1
    funext i
    exact hR1 s hs i.succ (Fin.succ_ne_zero i)
  · refine Finset.prod_congr rfl fun s hs => ?_
    rw [Finset.mem_compl] at hs
    rw [show decide (s ∈ TT) = false from decide_eq_false hs]
    have hA : Antitone (lamAt (restW TT lam0) s) := by
      unfold lamAt
      rw [hR0 s hs]
      split_ifs
      · exact hdom s
      · intro a b hab
        have := hdom s (Fin.rev_le_rev.mpr hab)
        simp only
        linarith
    rw [cntSpec m _ hA]
    unfold lamAt
    rw [hR0 s hs]
    split_ifs
    · rfl
    · have := weylDim_const_sub_rev (m + 1) (lam0 s) 0
      simpa using this
end Formalism.MainNotions.TestSideCounting
