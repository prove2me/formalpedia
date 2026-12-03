-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restAllE_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:09.028371+00:00
-- url     : https://prove2.me/submissions/36c148e7-7a1e-409b-870b-2e3898c38cdd

import Definitions.hex_57.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegmentWeightedCountingBoundOfAllRemainingBounds
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
import Definitions.hex_0c.hex_18.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOpenConditions
import Theorems.hex_c6.hex_77.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_thr_mono_seg
import Theorems.hex_5f.hex_03.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_ratioCondition_of_segFacts
import Theorems.hex_25.hex_17.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDepth_proved
import Theorems.hex_be.hex_fb.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restFree_proved
import Theorems.hex_d6.hex_17.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_segFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpenE D) : RestAllE D :=
  thr_mono_seg (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hY hD hb h1 h2 hP Ckap Cs => by
    obtain ⟨CM, hCM, hX⟩ := hP Ckap Cs
    have he : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
    refine ⟨CM, max (2 * ((30 + CM) * Real.exp 3 + 5) * Real.exp 3) (18 * (1 + CM) + 20), hCM,
      le_max_of_le_right (by linarith), le_max_left _ _, fun X hA hH => ?_⟩
    obtain ⟨a, b, c, d⟩ := hX X hA hH
    have hS := segFacts hY hb hD h1 h2 hH
    exact ⟨a, b, c, d, restFree_proved hS, ratioCondition_of_segFacts hS,
      restDepth_proved CM _ (by linarith) hCM (le_max_right _ _) hH⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
