-- Prove2me | solution 1 for GlobalTheory.T.lSeriesSummable_twist_pow_of_summable_sq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:35.983498+00:00
-- url     : https://prove2.me/submissions/4c1ac330-341c-4c25-9116-4edb7be416b5

import Mathlib
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummable
import Mathlib
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummableStatement
import Theorems.hex_0a.hex_f1.Thm_GlobalTheory_lseriesSummable_twist_pow_of_sq_summable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (ψ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖ψ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → LSeriesSummable (fun n : ℕ => ψ n * (n : ℂ) ^ (e - 1) * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by
  first | exact @GlobalTheory.lseriesSummable_twist_pow_of_sq_summable | exact GlobalTheory.lseriesSummable_twist_pow_of_sq_summable | (intros; apply GlobalTheory.lseriesSummable_twist_pow_of_sq_summable <;> assumption)
end _root_.GlobalTheory.T
