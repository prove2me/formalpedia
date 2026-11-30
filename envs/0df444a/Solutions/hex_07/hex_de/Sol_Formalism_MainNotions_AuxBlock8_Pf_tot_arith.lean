-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.tot_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:16.869219+00:00
-- url     : https://prove2.me/submissions/cadfbc57-e802-4b11-9598-d27c9c362c1a

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_82.hex_e1.Thm_Formalism_MainNotions_AuxBlock8_Pf_pow7
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (x ε m T : ℝ) (hx : 1 < x) (hε : 0 < ε) (hm0 : 0 ≤ m) (hT0 : 0 ≤ T)
    (e2 : m ≤ x ^ (ε / 100) * x ^ (1 / 2 : ℝ)) (e3 : T ≤ 2 * x ^ (2 + 8 * ε + ε / 100))
    (f7 : 48 * x ^ (ε + ε / 100 + 1 / 2 + (2 + 8 * ε + ε / 100) + -12 + ε / 3 + ε / 3) ≤ x ^ (-9 : ℝ)) :
    (x ^ ε + 1) * m * T * x ^ (-12 : ℝ) * (x ^ (ε / 3) * (2 + x ^ (ε / 3))) ≤ x ^ (-9 : ℝ) / 4 := by
  have hx0 : 0 < x := by linarith
  have hp7 := pow7 x hx0 ε (ε / 100) (1 / 2) (2 + 8 * ε + ε / 100) (-12) (ε / 3) (ε / 3)
  rw [← hp7] at f7
  have q1 : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have q5 : 1 ≤ x ^ (ε / 3) := Real.one_le_rpow hx.le (by positivity)
  generalize x ^ ε = A at *
  generalize x ^ (ε / 100) * x ^ (1 / 2 : ℝ) = B at *
  generalize x ^ (2 + 8 * ε + ε / 100) = C at *
  have p4 : 0 ≤ x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  generalize x ^ (-12 : ℝ) = E at *
  generalize x ^ (ε / 3) = Y at *
  generalize x ^ (-9 : ℝ) = R at *
  have hB : 0 ≤ B := le_trans hm0 e2
  have hC : 0 ≤ C := by linarith
  have e1 : A + 1 ≤ 2 * A := by linarith
  have e4 : Y * (2 + Y) ≤ 3 * (Y * Y) := by nlinarith
  have step : (A + 1) * m * T * E * (Y * (2 + Y)) ≤ (2 * A) * B * (2 * C) * E * (3 * (Y * Y)) := by
    apply mul_le_mul _ e4 (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_right _ p4
    apply mul_le_mul _ e3 hT0 (by positivity)
    exact mul_le_mul e1 e2 hm0 (by positivity)
  have : (2 * A) * B * (2 * C) * E * (3 * (Y * Y)) = 12 * (A * B * C * E * (Y * Y)) := by ring
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
