-- Prove2me | solution 1 for GlobalTheory.T.lowerZeroUpperBlockIndicator_sq_sum_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:05.847131+00:00
-- url     : https://prove2.me/submissions/48120a45-4ca8-42ad-b025-9d390470718b

import Mathlib
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCard
import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_2d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCardStatement
import Theorems.hex_e8.hex_4e.Thm_GlobalTheory_LevelVecNorm_suppInd_sq_sum_eq_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [CommRing k] {b a : ℕ} (r t : ℕ), b = r + t → a = r → ∀ H : Subgroup (GL (Fin r) k),
  ∑ᶠ z : Matrix (Fin b) (Fin a) k, GlobalTheory.LevelVecNorm.suppInd r H z ^ 2 = (Nat.card H : ℝ) := by
  first | exact @GlobalTheory.LevelVecNorm.suppInd_sq_sum_eq_card | exact GlobalTheory.LevelVecNorm.suppInd_sq_sum_eq_card | (intros; apply GlobalTheory.LevelVecNorm.suppInd_sq_sum_eq_card <;> assumption)
end _root_.GlobalTheory.T
