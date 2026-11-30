-- Prove2me | solution 1 for GlobalTheory.T.mark_norm_sq_eq_similitudeFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:59.906177+00:00
-- url     : https://prove2.me/submissions/9f278150-6571-4dd2-ae50-0630d8011a00

import Mathlib
import Definitions.hex_63.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkNormSqEqSimilitudeFactor
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkNormSqEqSimilitudeFactorStatement
import Theorems.hex_41.hex_60.Thm_GlobalTheory_LKMid_Pair_mark_norm_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (μ : ℂ), P.Mark μ → ‖μ‖ ^ 2 = ((P.c : ℚ) : ℝ) := by
  first | (exact @GlobalTheory.LKMid.Pair.mark_norm_sq) | (exact GlobalTheory.LKMid.Pair.mark_norm_sq) | (intros; apply GlobalTheory.LKMid.Pair.mark_norm_sq  <;> assumption)
end _root_.GlobalTheory.T
