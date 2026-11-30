-- Prove2me | solution 1 for UpperTheory.Win.two_mul_div_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:22:35.931022+00:00
-- url     : https://prove2.me/submissions/836ada29-a2d8-421c-8821-7a86ce9ccabc

import Mathlib
import Definitions.hex_7c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDivSqrtLeFourExp
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BadRowsShareBoundTwoPrimesStatement
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare Formalism.BasicNotions Formalism.MainNotions
open UpperTheory UpperTheory.Win
namespace UpperTheory.Win
theorem _root_.solution {x z c P Q : ℝ} (hx : Real.exp 209 ≤ x) (hz : 0 < z) (hP1 : P ≤ x ^ (c + 1))
    (hP2 : P ≤ x ^ (10 : ℝ)) (hQ1 : x ^ (c + 5) < Q) (hQ2 : x ^ (z / 5 - z / 100) ≤ Real.log Q) :
    2 * P / Q ≤ Real.exp (-(x ^ (z / 7))) := by
  have hx2 : 2 ≤ x := by have := Real.add_one_le_exp (209 : ℝ); linarith
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := (Real.rpow_pos_of_pos hx0 _).trans hQ1
  have hl : 209 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have e2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have ep : ∀ a : ℝ, x ^ a = Real.exp (Real.log x * a) := fun a => Real.rpow_def_of_pos hx0 a
  rw [div_le_iff₀ hQ0]
  rcases le_total (x ^ (z / 7)) (3 * Real.log x) with h | h
  · calc 2 * P ≤ Real.exp (Real.log 2) * Real.exp (Real.log x * (c + 1)) := by
          rw [← e2, ← ep]; linarith
      _ ≤ Real.exp (-(x ^ (z / 7))) * Real.exp (Real.log x * (c + 5)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := by
          rw [← ep]
          exact mul_le_mul_of_nonneg_left hQ1.le (Real.exp_pos _).le
  · set v := x ^ (z / 7) with hv
    have hv1 : 625 ≤ v := by linarith
    have h5 : (5 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
      have e : (5 : ℝ) = (625 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (625 : ℝ) = 5 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [e]
      exact Real.rpow_le_rpow (by norm_num) hv1 (by norm_num)
    have h6 : v * v ^ (1 / 4 : ℝ) ≤ x ^ (z / 5 - z / 100) := by
      rw [hv, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h7 : 5 * v ≤ Real.log Q := by nlinarith
    calc 2 * P ≤ Real.exp (Real.log 2) * Real.exp (Real.log x * 10) := by
          rw [← e2, ← ep]; linarith
      _ ≤ Real.exp (-v) * Real.exp (Real.log Q) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_log hQ0]
end UpperTheory.Win
