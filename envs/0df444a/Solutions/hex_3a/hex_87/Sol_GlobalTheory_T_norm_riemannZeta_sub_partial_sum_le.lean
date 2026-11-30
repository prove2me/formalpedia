-- Prove2me | solution 1 for GlobalTheory.T.norm_riemannZeta_sub_partial_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:23:40.155368+00:00
-- url     : https://prove2.me/submissions/54ae0010-53f5-4fc0-a77a-0189970cb0c7

import Mathlib
import Definitions.hex_ce.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLeStatement
import Theorems.hex_50.hex_f3.Thm_GlobalTheory_ZetaPartialSum_norm_zeta_sub_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ s : ℂ, 0 < s.re → s ≠ 1 → ∀ M : ℕ, 1 ≤ M → ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - (M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ ‖s‖ / s.re * (M : ℝ) ^ (-s.re) := by
  first | exact @GlobalTheory.ZetaPartialSum.norm_zeta_sub_sum_le | exact GlobalTheory.ZetaPartialSum.norm_zeta_sub_sum_le | (intros; apply GlobalTheory.ZetaPartialSum.norm_zeta_sub_sum_le <;> assumption)
end _root_.GlobalTheory.T
