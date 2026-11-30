-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:09:46.881162+00:00
-- url     : https://prove2.me/submissions/7c5ba777-ee72-4fbc-ab80-726e90048a15

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Theorems.hex_de.hex_38.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_first
import Theorems.hex_a5.hex_11.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_second
import Theorems.hex_36.hex_10.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_third
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
section Pos
variable {α : Type*} [BEq α] [LawfulBEq α]
end Pos
variable {n : ℕ}
private theorem eq_of_idxOf_eq_of_mem {β : Type*} [BEq β] [LawfulBEq β] (l : List β) (u v : β) (hu : u ∈ l)
    (hv : v ∈ l) (h : l.idxOf u = l.idxOf v) : u = v := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    by_cases hau : a = u
    · by_cases hav : a = v
      · exact hau.symm.trans hav
      · subst hau
        simp [List.idxOf_cons, hav] at h
    · by_cases hav : a = v
      · subst hav
        simp [List.idxOf_cons, hau] at h
      · simp [List.idxOf_cons, hau, hav] at h
        have hu' : u ∈ t := (List.mem_cons.mp hu).resolve_left (fun h' => hau h'.symm)
        have hv' : v ∈ t := (List.mem_cons.mp hv).resolve_left (fun h' => hav h'.symm)
        exact ih hu' hv' h
end Formalism.MainNotions.G.ExtremalProjector
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {j : ℕ} (l1 l2 : List (Fin n × Fin n)) (b c j' e : Fin n)
    (h : NO n j (l1 ++ (b, c) :: (j', c) :: (j', e) :: l2)) (hj : j'.val = j) (hjb : j < b.val)
    (hbc : b.val < c.val) : e = b := by
  unfold NO at h
  obtain ⟨hnd, hall, hcomp, hord⟩ := h
  set L := l1 ++ (b, c) :: (j', c) :: (j', e) :: l2 with hL
  have hjb' : j'.val < b.val := by omega
  have hjj : j ≤ j'.val := by omega
  have hnb : j' ≠ b := fun h' => by rw [h'] at hjb'; exact lt_irrefl _ hjb'
  have hmem : ∀ u, u ∈ l1 → u ∉ (b, c) :: (j', c) :: (j', e) :: l2 := fun u hu hu' =>
    List.disjoint_of_nodup_append hnd hu hu'
  have n0 : (b, c) ∉ l1 := fun hu => hmem _ hu (by simp)
  have n1 : (j', c) ∉ l1 := fun hu => hmem _ hu (by simp)
  have n2 : (j', e) ∉ l1 := fun hu => hmem _ hu (by simp)
  have ht := List.Nodup.of_append_right hnd
  have hce : (j', c) ≠ (j', e) := by
    intro heq
    exact (List.nodup_cons.mp (List.nodup_cons.mp ht).2).1 (by simp [heq])
  have hec : e ≠ c := fun h' => hce (by rw [h'])
  have hbj : (b, c) ≠ (j', c) := fun h' => hnb (congrArg Prod.fst h').symm
  have hbje : (b, c) ≠ (j', e) := fun h' => hnb (congrArg Prod.fst h').symm
  have i0 : L.idxOf (b, c) = l1.length := idxOf_append_first l1 _ (b, c) n0
  have i1 : L.idxOf (j', c) = l1.length + 1 := idxOf_append_second l1 ((j', e) :: l2) (b, c) (j', c) hbj n1
  have i2 : L.idxOf (j', e) = l1.length + 2 := idxOf_append_third l1 l2 (b, c) (j', c) (j', e) hbje hce n2
  have inj : ∀ u v, u ∈ L → v ∈ L → L.idxOf u = L.idxOf v → u = v := by
    intro u v hu hv h'
    exact eq_of_idxOf_eq_of_mem L u v hu hv h'
  have hje : j'.val < e.val := (hall (j', e) (by simp [hL])).2
  have o1 := hord j' b c hjj hjb' hbc
  rw [i1, i0] at o1
  by_contra hne
  rcases lt_trichotomy e.val b.val with heb | heb | heb
  · have hec' : e.val < c.val := by omega
    have o2 := hord j' e c hjj hje hec'
    rw [i2, i1] at o2
    have hs : L.idxOf (e, c) ≠ l1.length := by
      rw [← i0]
      intro h'
      exact hne (congrArg Prod.fst (inj _ _ (hcomp e c (by omega) hec') (by simp [hL]) h'))
    have o3 := hord e b c (by omega) heb hbc
    rw [i0] at o3
    have o4 := hord j' e b hjj hje heb
    rw [i2] at o4
    omega
  · exact hne (Fin.ext heb)
  · have hr1 : L.idxOf (b, e) ≠ l1.length := by
      rw [← i0]
      intro h'
      exact hec (congrArg Prod.snd (inj _ _ (hcomp b e (by omega) heb) (by simp [hL]) h'))
    have hr2 : L.idxOf (b, e) ≠ l1.length + 1 := by
      rw [← i1]
      intro h'
      exact hnb (congrArg Prod.fst (inj _ _ (hcomp b e (by omega) heb) (by simp [hL]) h')).symm
    have o2 := hord j' b e hjj hjb' heb
    rw [i2] at o2
    rcases lt_or_gt_of_ne (fun h' : e.val = c.val => hec (Fin.ext h')) with hce' | hce'
    · have o3 := hord j' e c hjj hje hce'
      rw [i2, i1] at o3
      have hs : L.idxOf (e, c) ≠ l1.length := by
        rw [← i0]
        intro h'
        exact hne (congrArg Prod.fst (inj _ _ (hcomp e c (by omega) hce') (by simp [hL]) h'))
      have o4 := hord b e c (by omega) heb hce'
      rw [i0] at o4
      omega
    · have o3 := hord j' c e hjj (by omega) hce'
      rw [i1, i2] at o3
      have o4 := hord b c e (by omega) hbc hce'
      rw [i0] at o4
      omega
end Formalism.MainNotions.G.ExtremalProjector
