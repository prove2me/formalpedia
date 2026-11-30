-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.tower_hyp_of_integer_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:25.292143+00:00
-- url     : https://prove2.me/submissions/f0c40626-6f94-4628-98d7-1e688c0a1f00

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Theorems.hex_a2.hex_1c.Thm_Formalism_MainNotions_LeviCoordinates_noncompact_gaps_of_spacing
import Theorems.hex_21.hex_3c.Thm_Formalism_MainNotions_LeviCoordinates_sub_ge_of_spaced_seq
import Theorems.hex_22.hex_a3.Thm_Formalism_MainNotions_LeviCoordinates_lt_gapCentre
import Theorems.hex_09.hex_8e.Thm_Formalism_MainNotions_LeviCoordinates_gapCentre_lt_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : D7) (X : ThetaX D) (t : ℕ) (h1 : Odd t) (h2 : D.R.r + 5 ≤ t) (h18 : 1801 ≤ D.R.r + t) (uZ : Fin D.R.k → ℤ)
    (vZ : Fin (D.R.k - 1) → ℤ) (bN : ℕ → ℤ)
    (huv : ∀ i : Fin (D.R.k - 1), vZ i ≤ uZ ⟨i.1, by omega⟩ ∧ uZ ⟨i.1 + 1, by omega⟩ < vZ i)
    (hub : ∀ i, -bN 0 ≤ uZ i)
    (hb : ∀ i, i + 1 < D.R.m → 2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4 ≤ bN (i + 1) - bN i) :
    Hyp3 X (towerOfIntegers D X t h1 h2 uZ vZ bN (2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4)) := by
  have hpow : (0:ℤ) ≤ ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 := by positivity
  have ht0 : (0:ℤ) ≤ (t : ℤ) := by positivity
  generalize hGd : 2 * ((D.R.r + D.R.m * t : ℕ) : ℤ) ^ 3 + (t : ℤ) + 4 = G at hb ⊢
  have hGt : (t : ℤ) + 4 ≤ G := by rw [← hGd]; linarith
  have hG0 : (0:ℤ) ≤ G := by linarith
  have hG2 : (2:ℤ) ≤ G := by linarith
  have hmono := sub_ge_of_spaced_seq hG0 bN hb
  have hle : ∀ i j, i ≤ j → j < D.R.m → bN i ≤ bN j := by
    intro i j hij hj
    rcases Nat.lt_or_eq_of_le hij with h | h
    · have := hmono i j h hj
      linarith
    · rw [h]
  have he1 : ∀ j, G - 1 ≤ 2 * (gapCentre D.R.m G bN j - bN j) := by
    intro j
    unfold gapCentre
    split_ifs with h
    · have := hb j h
      omega
    · omega
  have he2 : ∀ j, j + 1 < D.R.m → G ≤ 2 * (bN (j + 1) - gapCentre D.R.m G bN j) := by
    intro j h
    unfold gapCentre
    rw [if_pos h]
    have := hb j h
    omega
  have hsep : ∀ j j', j < j' → j' < D.R.m →
      2 * G - 1 ≤ 2 * (gapCentre D.R.m G bN j' - gapCentre D.R.m G bN j) := by
    intro j j' hjj hj'
    have e1 := he2 j (by omega)
    have e2 := he1 j'
    have e3 := hle (j + 1) j' (by omega) hj'
    linarith
  have hvb : ∀ i : Fin (D.R.k - 1), -bN 0 + 1 ≤ vZ i := by
    intro i
    have e1 := (huv i).2
    have e2 := hub ⟨i.1 + 1, by omega⟩
    linarith
  have hGq : ((G : ℤ) : ℚ) = 2 * ((D.R.r + D.R.m * t : ℕ) : ℚ) ^ 3 + (t : ℚ) + 4 := by
    rw [← hGd]
    push_cast
    try ring
  have htq : (0:ℚ) ≤ (t : ℚ) := by positivity
  unfold Hyp3
  refine ⟨h18, ?_, ?_, ?_, ?_, fun τ => rfl⟩
  · intro τ
    refine ⟨fun i => ⟨?_, ?_⟩, fun hk hm => ?_, fun j => ?_, fun j hj => ?_⟩
    · dsimp only [towerOfIntegers]
      have c : ((vZ i : ℤ) : ℚ) ≤ _ := Int.cast_le.mpr (huv i).1
      linarith
    · dsimp only [towerOfIntegers]
      have c : (((uZ _ + 1 : ℤ)) : ℚ) ≤ _ := Int.cast_le.mpr (Int.add_one_le_of_lt (huv i).2)
      push_cast at c
      linarith
    · dsimp only [towerOfIntegers]
      have c : ((-bN 0 : ℤ) : ℚ) ≤ _ := Int.cast_le.mpr (hub ⟨D.R.k - 1, by omega⟩)
      push_cast at c
      linarith
    · dsimp only [towerOfIntegers]
      exact_mod_cast lt_gapCentre hG2 bN hb j.1
    · dsimp only [towerOfIntegers]
      exact_mod_cast gapCentre_lt_succ hG2 bN hb j.1 hj
  · intro τ
    exact ⟨fun i => ⟨uZ i, rfl⟩, fun i => ⟨vZ i, rfl⟩, fun j => ⟨bN j.1, rfl⟩,
      fun j => ⟨gapCentre D.R.m G bN j.1, rfl⟩⟩
  · intro τ j
    have hj := j.isLt
    have hE1 := he1 j.1
    have hb0j := hle 0 j.1 (Nat.zero_le _) hj
    have hGtq : (t : ℚ) + 4 ≤ ((G : ℤ) : ℚ) := by exact_mod_cast hGt
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun j' hj' x hx => ?_⟩
    · dsimp only [towerOfIntegers]
      have e1 := hub i
      have key : (t : ℤ) + 3 ≤ 2 * (uZ i + gapCentre D.R.m G bN j.1) := by linarith
      have keyq : (((t : ℤ) + 3 : ℤ) : ℚ) ≤ ((2 * (uZ i + gapCentre D.R.m G bN j.1) : ℤ) : ℚ) :=
        Int.cast_le.mpr key
      push_cast at keyq
      rw [le_abs]
      left
      linarith
    · dsimp only [towerOfIntegers]
      have e1 := hvb i
      have key : (t : ℤ) + 3 ≤ 2 * (vZ i + gapCentre D.R.m G bN j.1) := by linarith
      have keyq : (((t : ℤ) + 3 : ℤ) : ℚ) ≤ ((2 * (vZ i + gapCentre D.R.m G bN j.1) : ℤ) : ℚ) :=
        Int.cast_le.mpr key
      push_cast at keyq
      rw [le_abs]
      left
      linarith
    · dsimp only [towerOfIntegers]
      rcases Nat.lt_or_ge j.1 i.1 with hij | hij
      · have e1 := hle (j.1 + 1) i.1 (by omega) i.isLt
        have e2 := he2 j.1 (by omega)
        have key : (t : ℤ) + 3 ≤ 2 * (bN i.1 - gapCentre D.R.m G bN j.1) := by linarith
        have keyq : (((t : ℤ) + 3 : ℤ) : ℚ) ≤ ((2 * (bN i.1 - gapCentre D.R.m G bN j.1) : ℤ) : ℚ) :=
          Int.cast_le.mpr key
        push_cast at keyq
        rw [le_abs]
        right
        linarith
      · have e1 := hle i.1 j.1 hij hj
        have key : (t : ℤ) + 3 ≤ 2 * (gapCentre D.R.m G bN j.1 - bN i.1) := by linarith
        have keyq : (((t : ℤ) + 3 : ℤ) : ℚ) ≤ ((2 * (gapCentre D.R.m G bN j.1 - bN i.1) : ℤ) : ℚ) :=
          Int.cast_le.mpr key
        push_cast at keyq
        rw [le_abs]
        left
        linarith
    · dsimp only [towerOfIntegers] at hx ⊢
      unfold TPar.block at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have ha' : (a : ℚ) + 1 ≤ (t : ℚ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ha)
      have ha0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg _
      have hne : j'.1 ≠ j.1 := fun h => hj' (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · have s := hsep j'.1 j.1 h hj
        have sq : (((2 * G - 1 : ℤ)) : ℚ) ≤ ((2 * (gapCentre D.R.m G bN j.1 - gapCentre D.R.m G bN j'.1) : ℤ) : ℚ) :=
          Int.cast_le.mpr s
        push_cast at sq
        rw [le_abs]
        left
        linarith
      · have s := hsep j.1 j'.1 h j'.isLt
        have sq : (((2 * G - 1 : ℤ)) : ℚ) ≤ ((2 * (gapCentre D.R.m G bN j'.1 - gapCentre D.R.m G bN j.1) : ℤ) : ℚ) :=
          Int.cast_le.mpr s
        push_cast at sq
        rw [le_abs]
        right
        linarith
  · apply noncompact_gaps_of_spacing _ ((G : ℤ) : ℚ)
    · dsimp only [towerOfIntegers]
      rw [hGq]
      linarith
    · intro τ i h0
      dsimp only [towerOfIntegers]
      have c : ((-bN 0 + 1 : ℤ) : ℚ) ≤ _ := Int.cast_le.mpr (hvb i)
      push_cast at c
      linarith
    · intro τ i i' hii'
      dsimp only [towerOfIntegers]
      exact_mod_cast hmono i.1 i'.1 hii' i'.isLt
    · intro τ i h
      dsimp only [towerOfIntegers]
      exact_mod_cast gapCentre_lt_succ hG2 bN hb i.1 h
end Formalism.MainNotions.LeviCoordinates
