-- Prove2me | solution 1 for P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:47:08.979383+00:00
-- url     : https://prove2.me/submissions/815a3ec7-48dd-400c-854b-1b10105a42f0

import Mathlib
import Definitions.hex_78.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSum
import Mathlib
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableCardDivisorsSqDivOneAddRpowStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSumStatement
import Theorems.hex_84.hex_1c.Thm_GlobalTheory_DivConvSum_lSeriesSummable_mul_divisorSum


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
theorem _root_.solution : ∀ (e : ℕ) (ψ θ g b : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → (∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2) → LSeriesSummable (fun n : ℕ => g n * b n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by
  first | exact @GlobalTheory.DivConvSum.lSeriesSummable_mul_divisorSum | exact GlobalTheory.DivConvSum.lSeriesSummable_mul_divisorSum | (intros; apply GlobalTheory.DivConvSum.lSeriesSummable_mul_divisorSum <;> assumption)
end _root_.GlobalTheory.T
