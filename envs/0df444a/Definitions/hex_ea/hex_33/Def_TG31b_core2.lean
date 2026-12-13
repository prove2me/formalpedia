-- Prove2me | Definitions.hex_ea.hex_33.Def_TG31b_core2
-- name    : TG31b_core2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T18:45:52.641352+00:00
-- url     : https://prove2.me/theorems/ea338fb3-47fe-5d09-8530-ce92647756d9
-- title:
--   Type I port chunk TG31b_core2
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: TG31b_core2
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_24.hex_30.Def_TG28c_split2
import Definitions.hex_2a.hex_6d.Def_TG29b
import Definitions.hex_a3.hex_ed.Def_TG29c6
import Definitions.hex_56.hex_ba.Def_TG30d
import Definitions.hex_be.hex_fb.Def_TG22
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Mathlib
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/SecondFinal: Type II node ====

open Real

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

/-- The Type II bound of the second choice in cases (a) and (b). -/
theorem typeII_second {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T))
    (hc : T / 6 < q ∨ ((q : ℝ) ≤ T / 6 ∧ 8 < |δ| ∧ 8 * (T / 6) < |δ| * q)) :
    ‖typeII α (T ^ 3) (U2 T) (V2 T)‖ ≤ 1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by
  have hL := fifteen_six_le_log hT
  have hP : 0 ≤ T ^ 2 * √T := by positivity
  rcases hc with hc | ⟨hq, hδ8, hδq⟩
  · rcases le_or_gt (16 * (q : ℝ)) (T ^ 3 / U2 T) with h16 | h16
    · have h1 := typeII_a1 hT h hc h16
      have h2 := a1_numeric hL
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hP)
    · exact typeII_a2 hT h h16
  · have h1 := typeII_b hT h hq hδ8 hδq
    have h2 := b_numeric hL
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hP)

end TernaryGoldbach.MinorArcs


