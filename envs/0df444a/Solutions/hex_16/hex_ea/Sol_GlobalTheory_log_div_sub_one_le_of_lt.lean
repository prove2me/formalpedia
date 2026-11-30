-- Prove2me | solution 1 for GlobalTheory.log_div_sub_one_le_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:24.477929+00:00
-- url     : https://prove2.me/submissions/52821284-c21c-4357-b5f4-6f98a484fed9

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {B p : ℕ} (hB : 1 ≤ B) (h : B < p) :
    Real.log p / ((p : ℝ) - 1) ≤ (Real.log B + 1) / B := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hp : (B : ℝ) + 1 ≤ p := by exact_mod_cast h
  have hl : 0 ≤ Real.log B := Real.log_natCast_nonneg _
  have h1 : Real.log (p / B) ≤ p / B - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at h1
  have h2 : (Real.log p - Real.log B) * B ≤ p - B := by
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ B)
    rwa [sub_mul ((p : ℝ) / B), div_mul_cancel₀ _ (by linarith), one_mul] at this
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hl (by linarith : (0 : ℝ) ≤ p - 1 - B)]
end GlobalTheory
