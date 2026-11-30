-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBD.newLetters1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:18:54.230396+00:00
-- url     : https://prove2.me/submissions/4b7f5645-0df7-43dc-ab61-9aaec31181e6

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_23.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RoomOffGridSymmetric
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_64.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleAtOfAdmissibleList
import Theorems.hex_53.hex_61.Thm_Formalism_FourierDecayAlt_P_PBD_admissible_list_of_word
import Theorems.hex_29.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBD_four_lt_sq
import Theorems.hex_b2.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBD_grid1_point_far_from_letters
import Theorems.hex_3a.hex_58.Thm_Formalism_FourierDecayAlt_P_PBD_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBD
open Formalism.FourierDecayAlt NumberField Finset
namespace Formalism.FourierDecayAlt.P.PBD
theorem _root_.solution : NewLetters1 := by
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S hG hR hC v a K haA hlen
  classical
  obtain ⟨w, hw⟩ := haA
  have ha : AdmList S v a := by rw [← hw]; exact admissible_list_of_word S w v
  have hT1 : K ≤ (S.grid1 v \ (a.map nodeOf).toFinset).card := by
    have h1 := Finset.le_card_sdiff ((a.map nodeOf).toFinset) (S.grid1 v)
    have h2 := List.toFinset_card_le (a.map nodeOf)
    have h3 := (hR v).1
    rw [List.length_map] at h2
    omega
  obtain ⟨U, hUT, hUc⟩ := Finset.exists_subset_card_eq hT1
  have hmem : ∀ y ∈ U.toList, y ∈ S.grid1 v ∧ y ∉ a.map nodeOf := by
    intro y hy
    have h := hUT (Finset.mem_toList.1 hy)
    rw [Finset.mem_sdiff, List.mem_toFinset] at h
    exact h
  have hpw : U.toList.Pairwise fun y y' => 4 < |y - y'| := by
    refine U.nodup_toList.pairwise_of_forall_ne fun y hy y' hy' hne => ?_
    have h := (hG v).2.2.2.1 y (hmem y hy).1 y' (hmem y' hy').1 hne 0 (by simp) 0 (by simp)
    simp only [add_zero] at h
    linarith [(four_lt_sq S).1]
  have hlen2 : U.toList.length + a.length ≤ S.Ntop := by
    rw [Finset.length_toList, hUc]
    omega
  obtain ⟨h1, h2, h3, h4⟩ := extend S hG hC v a ⟨w, hw⟩ U.toList hpw
    (fun y hy z hz => ⟨grid1_point_far_from_letters S hG v a ha (hmem y hy).1 (hmem y hy).2 z hz (by simp),
      grid1_point_far_from_letters S hG v a ha (hmem y hy).1 (hmem y hy).2 z hz (by simp)⟩)
    (fun i hi => Finset.mem_union_right _ (hmem _ (List.getElem_mem hi)).1) hlen2
  exact ⟨U.toList, by rw [Finset.length_toList, hUc], U.nodup_toList, fun y hy => (hmem y hy).1, h1, h2, h3, h4,
    hpw⟩
end Formalism.FourierDecayAlt.P.PBD
