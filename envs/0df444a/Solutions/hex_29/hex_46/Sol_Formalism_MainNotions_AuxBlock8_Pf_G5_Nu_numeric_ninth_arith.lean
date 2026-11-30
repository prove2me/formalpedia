-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.numeric_ninth_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:25:38.217749+00:00
-- url     : https://prove2.me/submissions/af0b81bb-0880-4cf1-89c3-b3a3313a79b9

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (Xpp θ lg w a x S Y X' z : ℝ) (hXw : Xpp * w = a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ 2 * x) (hlgY : lg ≤ Y) (hw1 : 1 ≤ w) (hx : 0 < x)
    (hq1 : 8 * x * θ ^ 2 ≤ z) (hq2 : 16 * x * θ ≤ z * Xpp) (hS0 : 0 ≤ S) (hSY : S ≤ Y) (hY : 10 ≤ Y) (hX1 : 1 ≤ Xpp)
    (hXY : Xpp ≤ X' * Y) (hX'0 : 0 ≤ X') (e7 : Y ^ 7 * X' ≤ a * z) :
    (Xpp * (θ + 3 * S / w) + 2) * (lg * (θ * w + S)) ≤ a * z := by
  have hw0 : 0 < w := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hXp0 : 0 ≤ Xpp := by linarith
  have ha0 : 0 ≤ a := by rw [← hXw]; positivity
  have e : (Xpp * (θ + 3 * S / w) + 2) * (lg * (θ * w + S)) =
      lg * ((Xpp * w) * θ ^ 2) + lg * (2 * θ * w) +
        lg * ((Xpp * θ + 2) * S + 3 * S * Xpp * θ + 3 * S ^ 2 * (Xpp / w)) := by
    field_simp
    ring
  rw [e, hXw]
  have T1a : lg * (a * θ ^ 2) ≤ a * z / 4 := by
    calc lg * (a * θ ^ 2) ≤ (2 * x) * (a * θ ^ 2) := mul_le_mul_of_nonneg_right hlg (by positivity)
      _ = a * (8 * x * θ ^ 2) / 4 := by ring
      _ ≤ a * z / 4 := by
          have := mul_le_mul_of_nonneg_left hq1 ha0
          linarith
  have T1b : lg * (2 * θ * w) ≤ a * z / 4 := by
    calc lg * (2 * θ * w) ≤ (2 * x) * (2 * θ * w) := mul_le_mul_of_nonneg_right hlg (by positivity)
      _ = (16 * x * θ) * w / 4 := by ring
      _ ≤ (z * Xpp) * w / 4 := by
          have := mul_le_mul_of_nonneg_right hq2 hw0.le
          linarith
      _ = a * z / 4 := by rw [← hXw]; ring
  have hXw' : Xpp / w ≤ Xpp := div_le_self hXp0 hw1
  have hXw0 : 0 ≤ Xpp / w := by positivity
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have a0 : Xpp * θ ≤ Xpp := by nlinarith
  have a1 : (Xpp * θ + 2) * S ≤ (3 * Xpp) * Y := mul_le_mul (by linarith) hSY hS0 (by linarith)
  have a2 : 3 * S * Xpp * θ ≤ 3 * Y * Xpp := by
    have h1 : 3 * S * Xpp ≤ 3 * Y * Xpp := by gcongr
    have h2 : 3 * S * Xpp * θ ≤ 3 * S * Xpp * 1 := mul_le_mul_of_nonneg_left hθ1 (by positivity)
    linarith
  have a3 : 3 * S ^ 2 * (Xpp / w) ≤ 3 * Y ^ 2 * Xpp := by gcongr
  have a4 : Y * Xpp ≤ Y ^ 2 * Xpp := mul_le_mul_of_nonneg_right hYY hXp0
  have t2 : (Xpp * θ + 2) * S + 3 * S * Xpp * θ + 3 * S ^ 2 * (Xpp / w) ≤ 9 * Y ^ 2 * Xpp := by linarith
  have t20 : 0 ≤ (Xpp * θ + 2) * S + 3 * S * Xpp * θ + 3 * S ^ 2 * (Xpp / w) := by positivity
  have T2 : lg * ((Xpp * θ + 2) * S + 3 * S * Xpp * θ + 3 * S ^ 2 * (Xpp / w)) ≤ a * z / 80 := by
    have h3 : (1000 : ℝ) ≤ Y ^ 3 := by
      calc (1000 : ℝ) = 10 ^ 3 := by norm_num
        _ ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
    have h4 : 0 ≤ Y ^ 4 * X' := by positivity
    have h5 : 720 * (Y ^ 4 * X') ≤ Y ^ 7 * X' := by
      calc 720 * (Y ^ 4 * X') ≤ Y ^ 3 * (Y ^ 4 * X') := mul_le_mul_of_nonneg_right (by linarith) h4
        _ = Y ^ 7 * X' := by ring
    calc lg * ((Xpp * θ + 2) * S + 3 * S * Xpp * θ + 3 * S ^ 2 * (Xpp / w)) ≤ Y * (9 * Y ^ 2 * Xpp) :=
          mul_le_mul hlgY t2 t20 hY0
      _ ≤ Y * (9 * Y ^ 2 * (X' * Y)) := by gcongr
      _ = 9 * (Y ^ 4 * X') := by ring
      _ ≤ a * z / 80 := by linarith
  have haz : 0 ≤ a * z := le_trans (by positivity) e7
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
