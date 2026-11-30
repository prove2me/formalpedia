-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.binomial_tail_le_choose_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:22.438601+00:00
-- url     : https://prove2.me/submissions/9641e8d5-6af4-4792-83c4-f0efe9b00032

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
import Theorems.hex_57.hex_f5.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_prob_le_card_eq_binUpper
import Theorems.hex_fd.hex_b1.Thm_Formalism_G0_TopsConditionalProbabilityWindows_P_mono
import Theorems.hex_d8.hex_fc.Thm_Formalism_G0_TopsConditionalProbabilityWindows_prob_exists_le_sum
import Theorems.hex_12.hex_8c.Thm_Formalism_G0_TopsConditionalProbabilityWindows_prob_subset_eq_pow_card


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
theorem _root_.solution (G N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : binUpper G δ N ≤ (G.choose N : ℝ) * δ ^ N := by
  classical
  have e := prob_le_card_eq_binUpper (range G) δ N
  rw [card_range] at e
  rw [← e]
  calc P (range G) δ (fun a => N ≤ a.card)
      ≤ P (range G) δ (fun a => ∃ T ∈ powersetCard N (range G), T ⊆ a) := by
        apply P_mono h0 h1
        intro t ht hN
        obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hN
        exact ⟨T, mem_powersetCard.2 ⟨hT.trans (mem_powerset.1 ht), hc⟩, hT⟩
    _ ≤ ∑ T ∈ powersetCard N (range G), P (range G) δ (fun a => T ⊆ a) :=
        prob_exists_le_sum h0 h1 (powersetCard N (range G)) (fun T a => T ⊆ a)
    _ = ∑ T ∈ powersetCard N (range G), δ ^ N := by
        apply sum_congr rfl
        intro T hT
        rw [prob_subset_eq_pow_card δ (mem_powersetCard.1 hT).1, (mem_powersetCard.1 hT).2]
    _ = _ := by rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
end Formalism.MainNotions.G.TopChoiceBounds
