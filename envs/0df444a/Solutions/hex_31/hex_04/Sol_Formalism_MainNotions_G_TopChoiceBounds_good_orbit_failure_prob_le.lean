-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.good_orbit_failure_prob_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:36.927247+00:00
-- url     : https://prove2.me/submissions/66e25d8f-006d-4be2-9be8-af7f0efcc5d4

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
import Theorems.hex_0c.hex_64.Thm_Formalism_MainNotions_G_TopChoiceBounds_window_condition_failure_prob_le
import Theorems.hex_1f.hex_a1.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_condProbAt_eq
import Theorems.hex_13.hex_3f.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_partB
import Theorems.hex_b3.hex_6a.Thm_Formalism_G0_TopsChoiceProbabilityLemmas_partC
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
theorem _root_.solution (n : ℕ) (δ : ℝ) (L₂ K r u M₀ G' N₁ i₀ : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hu : 1 ≤ u)
    (hn : (M₀ + 1) * ((6 * r + 1) * u) ≤ n) (hi : i₀ < n) :
    condProbAt n δ i₀ (fun T => ¬ GoodOrbitIntervalTileCondition n T L₂ K r u M₀ G' N₁) ≤
      L₂ * (L₂.choose K : ℝ) * δ ^ K + n * (L₂.choose (K + 1) : ℝ) * δ ^ (K + 1) +
      n * (1 - markedBound δ r u) ^ M₀ + n * binUpper G' δ (N₁ - 1) := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [condProbAt_eq n δ i₀ hi]
  calc P ((range n).erase i₀) δ (fun t => ¬ GoodOrbitIntervalTileCondition n (insert i₀ t) L₂ K r u M₀ G' N₁)
      ≤ P ((range n).erase i₀) δ (fun t => ¬ CondA n (insert i₀ t) L₂ K ∨
          (¬ CondTiles n (insert i₀ t) r u M₀ ∨ ¬ CondIntervals n (insert i₀ t) G' N₁)) := by
        apply P_mono h0 h1
        intro t _ h
        unfold GoodOrbitIntervalTileCondition at h
        tauto
    _ ≤ P ((range n).erase i₀) δ (fun t => ¬ CondA n (insert i₀ t) L₂ K) +
          P ((range n).erase i₀) δ (fun t => ¬ CondTiles n (insert i₀ t) r u M₀ ∨
            ¬ CondIntervals n (insert i₀ t) G' N₁) :=
        prob_or_le_add h0 h1 (fun t => ¬ CondA n (insert i₀ t) L₂ K)
          (fun t => ¬ CondTiles n (insert i₀ t) r u M₀ ∨ ¬ CondIntervals n (insert i₀ t) G' N₁)
    _ ≤ P ((range n).erase i₀) δ (fun t => ¬ CondA n (insert i₀ t) L₂ K) +
          (P ((range n).erase i₀) δ (fun t => ¬ CondTiles n (insert i₀ t) r u M₀) +
            P ((range n).erase i₀) δ (fun t => ¬ CondIntervals n (insert i₀ t) G' N₁)) :=
        add_le_add le_rfl (prob_or_le_add h0 h1 (fun t => ¬ CondTiles n (insert i₀ t) r u M₀)
          (fun t => ¬ CondIntervals n (insert i₀ t) G' N₁))
    _ ≤ (L₂ * (L₂.choose K : ℝ) * δ ^ K + n * (L₂.choose (K + 1) : ℝ) * δ ^ (K + 1)) +
          (n * (1 - markedBound δ r u) ^ M₀ + n * binUpper G' δ (N₁ - 1)) :=
        add_le_add (window_condition_failure_prob_le n δ h0 h1 L₂ K i₀ hn1)
          (add_le_add (partB h0 h1 hu hn) (partC n δ h0 h1 G' N₁ i₀ hn1))
    _ = _ := by ring
end Formalism.MainNotions.G.TopChoiceBounds
