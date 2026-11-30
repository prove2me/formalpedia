-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.window_condition_failure_prob_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:32.759947+00:00
-- url     : https://prove2.me/submissions/21a028d6-fff4-491a-9a0b-60984b3982d3

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_0a.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_card_windows_containing_le
import Theorems.hex_a2.hex_d8.Thm_Formalism_MainNotions_G_TopChoiceBounds_window_subset_union_bound
import Theorems.hex_1c.hex_78.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_card_insert_inter
import Theorems.hex_6f.hex_3c.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_prob_or_le_add
import Theorems.hex_fd.hex_b1.Thm_Formalism_G0_TopsConditionalProbabilityWindows_P_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (n : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (L₂ K i₀ : ℕ) (hn : 1 ≤ n) :
    P ((range n).erase i₀) δ (fun t => ¬ CondA n (insert i₀ t) L₂ K) ≤
      L₂ * (L₂.choose K : ℝ) * δ ^ K + n * (L₂.choose (K + 1) : ℝ) * δ ^ (K + 1) := by
  classical
  calc _ ≤ P ((range n).erase i₀) δ (fun t =>
          (∃ i ∈ (range n).filter (fun i => i₀ ∈ window n i L₂),
            ∃ S ∈ powersetCard K ((window n i L₂).erase i₀), S ⊆ t) ∨
          (∃ i ∈ range n, ∃ S ∈ powersetCard (K + 1) ((window n i L₂).erase i₀), S ⊆ t)) := by
        apply P_mono h0 h1
        intro t _ h
        unfold CondA at h
        push Not at h
        obtain ⟨i, hi, hK⟩ := h
        by_cases hw : i₀ ∈ window n i L₂
        · left
          have hc := card_insert_inter i₀ t (window n i L₂)
          obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
            (show K ≤ (t ∩ (window n i L₂).erase i₀).card by omega)
          exact ⟨i, mem_filter.2 ⟨mem_range.2 hi, hw⟩, S,
            mem_powersetCard.2 ⟨hS.trans inter_subset_right, hSc⟩, hS.trans inter_subset_left⟩
        · right
          have hc : (insert i₀ t ∩ window n i L₂).card ≤ (t ∩ (window n i L₂).erase i₀).card := by
            apply card_le_card
            intro y hy
            rw [mem_inter, mem_insert] at hy
            have hne : y ≠ i₀ := fun e => hw (e ▸ hy.2)
            rw [mem_inter, mem_erase]
            exact ⟨hy.1.resolve_left hne, hne, hy.2⟩
          obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
            (show K + 1 ≤ (t ∩ (window n i L₂).erase i₀).card by omega)
          exact ⟨i, mem_range.2 hi, S,
            mem_powersetCard.2 ⟨hS.trans inter_subset_right, hSc⟩, hS.trans inter_subset_left⟩
    _ ≤ _ + _ := prob_or_le_add h0 h1 _ _
    _ ≤ _ := by
        apply add_le_add
        · refine le_trans (window_subset_union_bound n δ h0 h1 L₂ K i₀ hn _) ?_
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast card_windows_containing_le n L₂ i₀
        · refine le_trans (window_subset_union_bound n δ h0 h1 L₂ (K + 1) i₀ hn _) ?_
          rw [card_range]
end Formalism.MainNotions.G.TopChoiceBounds
