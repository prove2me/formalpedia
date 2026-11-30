-- Prove2me | solution 1 for GlobalTheory.T.eventually_rankNums_imp_parameter_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:16:02.834432+00:00
-- url     : https://prove2.me/submissions/ba370e3e-11a8-443b-8abf-3495ca64d669

import Mathlib
import Definitions.hex_d3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalf
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalfStatement
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_Diag_PG_rankNums_first_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ m f k lrd Del : ℝ, RankNums x eps CD m f k lrd Del → C * m ^ 5 * f * x ^ eps ≤ k ∧ Real.log f ≤ Real.sqrt (m / 2 - 1) ∧ C * x ^ eps ≤ f * Real.log k ∧ C * (m ^ 2 * x ^ eps) ≤ k ∧ C ≤ m ∧ C * x ^ eps ≤ m - 1 ∧ C ≤ k ∧ 1 < x ^ eps := by
  first | exact @GlobalTheory.Diag.PG.rankNums_first_half | exact GlobalTheory.Diag.PG.rankNums_first_half | (intros; apply GlobalTheory.Diag.PG.rankNums_first_half <;> assumption)
end _root_.GlobalTheory.T
