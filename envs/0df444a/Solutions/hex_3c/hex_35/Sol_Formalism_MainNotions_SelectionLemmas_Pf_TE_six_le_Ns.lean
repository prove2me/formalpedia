-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.six_le_Ns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:31.167669+00:00
-- url     : https://prove2.me/submissions/35b03c23-a342-4ac9-b323-a1656febc648

import Definitions.hex_34.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SortGetDSpec
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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


section
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
section Num61
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
private theorem fr_lt_fr_of_lt {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) :
    ∀ i i', i < i' → i' < r → F.fr j i < F.fr j i' := by
  intro i i' hii' hi'
  induction i' with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hii' with h | h
    · exact (ih h (by omega)).trans (hV.2.2.1 j k hi')
    · subst h
      exact hV.2.2.1 j i hi'
private theorem fr_le_fr_of_le {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) (i : ℕ)
    (hi : i < r) : F.fr j 0 ≤ F.fr j i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h]
  · exact (fr_lt_fr_of_lt hV j 0 i h hi).le
private theorem fr_le_fr_last {F : Frames n' r} {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (j : ℤ) (i : ℕ)
    (hi : i < r) : F.fr j i ≤ F.fr j (r - 1) := by
  rcases Nat.lt_or_ge i (r - 1) with h | h
  · exact (fr_lt_fr_of_lt hV j i (r - 1) h (by omega)).le
  · rw [show i = r - 1 by omega]
end Num61
end Formalism.MainNotions.SelectionLemmas.Pf.TE
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hX : X.Hyp p K) : 6 ≤ X.Ns := by
  have hV := hX.valid
  have hr2 := hX.r2
  have hg : X.F.fr 0 (r - 1) < X.F.fr 1 0 := by
    have h0 := hV.2.2.2.1 0
    simpa using h0
  have hle : ∀ j : ℤ, ∀ i, i < r → X.F.fr j 0 ≤ X.F.fr j i := fun j i hi => fr_le_fr_of_le hV j i hi
  have hleT : ∀ j : ℤ, ∀ i, i < r → X.F.fr j i ≤ X.F.fr j (r - 1) := fun j i hi => fr_le_fr_last hV j i hi
  have hinj : ∀ j : ℤ, Set.InjOn (fun i => X.F.fr j i) (Finset.range r) := by
    intro j a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only at hab
    rcases lt_trichotomy a b with h | h | h
    · have h2 := fr_lt_fr_of_lt hV j a b h hb
      omega
    · exact h
    · have h2 := fr_lt_fr_of_lt hV j b a h ha
      omega
  have hAc : ((Finset.range r).image (fun i => X.F.fr 0 i)).card = r := by
    rw [Finset.card_image_of_injOn (hinj 0), Finset.card_range]
  have hCc : ((Finset.range r).image (fun i => X.F.fr 1 i)).card = r := by
    rw [Finset.card_image_of_injOn (hinj 1), Finset.card_range]
  have hBc : r ≤ (X.F.LLset 1).card := (hV.2.2.2.2.2.2.1 1).1
  have hsub : (Finset.range r).image (fun i => X.F.fr 0 i) ∪ X.F.LLset 1 ∪
      (Finset.range r).image (fun i => X.F.fr 1 i) ⊆ X.F.letters 1 := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    simp only [Frames.letters, sub_self, Finset.mem_filter, Finset.mem_Icc]
    rcases hx with (⟨i, hi, rfl⟩ | hB) | ⟨i, hi, rfl⟩
    · refine ⟨⟨hle 0 i hi, ?_⟩, (hV.2.2.2.2.1 0 i hi).1⟩
      have h1 := hleT 0 i hi
      have h2 := hle 1 (r - 1) (by omega)
      omega
    · simp only [Frames.LLset, sub_self, Finset.mem_filter, Finset.mem_Ioo] at hB
      refine ⟨⟨?_, ?_⟩, hB.2⟩
      · have h1 := hle 0 (r - 1) (by omega)
        omega
      · have h1 := hle 1 (r - 1) (by omega)
        omega
    · refine ⟨⟨?_, hleT 1 i hi⟩, (hV.2.2.2.2.1 1 i hi).1⟩
      have h1 := hle 0 (r - 1) (by omega)
      have h2 := hle 1 i hi
      omega
  have hdAB : Disjoint ((Finset.range r).image (fun i => X.F.fr 0 i)) (X.F.LLset 1) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [Finset.mem_image, Finset.mem_range] at hxA
    obtain ⟨i, hi, rfl⟩ := hxA
    simp only [Frames.LLset, sub_self, Finset.mem_filter, Finset.mem_Ioo] at hxB
    have h1 := hleT 0 i hi
    omega
  have hdABC : Disjoint ((Finset.range r).image (fun i => X.F.fr 0 i) ∪ X.F.LLset 1)
      ((Finset.range r).image (fun i => X.F.fr 1 i)) := by
    rw [Finset.disjoint_left]
    intro x hx hxC
    simp only [Finset.mem_image, Finset.mem_range] at hxC
    obtain ⟨i, hi, rfl⟩ := hxC
    have h1 := hle 1 i hi
    rcases Finset.mem_union.mp hx with hxA | hxB
    · simp only [Finset.mem_image, Finset.mem_range] at hxA
      obtain ⟨i', hi', he⟩ := hxA
      have h2 := hleT 0 i' hi'
      omega
    · simp only [Frames.LLset, sub_self, Finset.mem_filter, Finset.mem_Ioo] at hxB
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB, hAc, hCc] at hcard
  have h3 := hX.card 1
  omega
end Formalism.MainNotions.SelectionLemmas.Pf.TE
