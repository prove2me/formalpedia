-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.first_bound_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:59.014054+00:00
-- url     : https://prove2.me/submissions/85d6293c-1d46-47ba-b981-c54fdf0edd29

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (C c η l X' xn Y b : ℝ) (hC0 : 0 ≤ C) (hc0 : 0 ≤ c) (hη0 : 0 ≤ η) (hl0 : 0 ≤ l) (hxn0 : 0 ≤ xn)
    (hC : C ≤ Y) (hc : c ≤ Y) (hη : η ≤ Y) (hl : l ≤ Y) (hxn : xn ≤ Y) (hX : 1 ≤ X') (hY : 10 ≤ Y)
    (hb : Y ^ 7 * X' ≤ b) : C * (c + η) * l * (X' * xn + 2) ≤ b := by
  have hY0 : 0 ≤ Y := by linarith
  have hX0 : 0 ≤ X' := by linarith
  have h1 : c + η ≤ 2 * Y := by linarith
  have h2 : X' * xn + 2 ≤ X' * (2 * Y) := by nlinarith
  have a1 : C * (c + η) ≤ Y * (2 * Y) := mul_le_mul hC h1 (by linarith) hY0
  have a2 : C * (c + η) * l ≤ Y * (2 * Y) * Y :=
    mul_le_mul a1 hl hl0 (mul_nonneg hY0 (by linarith))
  have a3 : C * (c + η) * l * (X' * xn + 2) ≤ Y * (2 * Y) * Y * (X' * (2 * Y)) :=
    mul_le_mul a2 h2 (by nlinarith [mul_nonneg hX0 hxn0]) (mul_nonneg (mul_nonneg hY0 (by linarith)) hY0)
  have h10 : (10 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
  have h4 : 4 * Y ^ 4 ≤ Y ^ 7 := by
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ Y ^ 3 by norm_num at h10; linarith) (pow_nonneg hY0 4)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hX0]
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
