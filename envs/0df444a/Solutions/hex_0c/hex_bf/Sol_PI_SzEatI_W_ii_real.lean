-- Prove2me | solution 1 for PI.SzEatI.W.ii_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:43.762512+00:00
-- url     : https://prove2.me/submissions/5efcaf2b-0cce-44d2-b0f8-dada18fd9fc2

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution (lp c6 s p f b : ℝ) (hlp : 0 ≤ lp) (hp : 0 < p) (hs0 : 0 ≤ s) (hs : s ≤ f * (5 * b)) :
    lp * (c6 * s / p) ≤ 5 * |c6| * f * b * (lp / p) := by
  have h1 : c6 * s ≤ |c6| * (f * (5 * b)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hs0).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have h2 : c6 * s / p ≤ |c6| * (f * (5 * b)) / p := div_le_div_of_nonneg_right h1 hp.le
  calc lp * (c6 * s / p) ≤ lp * (|c6| * (f * (5 * b)) / p) := mul_le_mul_of_nonneg_left h2 hlp
    _ = 5 * |c6| * f * b * (lp / p) := by ring
end PI.SzEatI.W
