-- Prove2me | solution 1 for ProperEqExtensive.Sec4.alpha_choice_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:39:34.386338+00:00
-- url     : https://prove2.me/submissions/aec82e57-d5ba-41a6-9936-fb9637fcdfe1

import Mathlib
import Theorems.hex_e2.hex_30.Thm_ProperEqExtensive_Sec4_lemma_4_6_outside_valid

namespace ProperEqExtensive.Sec4

theorem alpha_choice_admissible' (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ ls : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) (hls0 : 0 ≤ ls)
    (hls : ls ≤ lσ / (2 * N * d)) :
    |x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls| ≤ lσ / (2 * N * d) ∧
      0 < ls + (x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls) := by
  obtain ⟨ht0, htL⟩ := lemma_4_6_outside_valid N d k hN hd ε hε0 hε1 x lσ hx hxl
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, by linarith⟩

end ProperEqExtensive.Sec4

theorem solution (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (x lσ ls : ℝ) (hx : 0 < x) (hxl : x ≤ N * lσ) (hls0 : 0 ≤ ls)
    (hls : ls ≤ lσ / (2 * N * d)) :
    |x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls| ≤ lσ / (2 * N * d) ∧
      0 < ls + (x / (4 * (N : ℝ) ^ 2 * d) * ε ^ k - ls) :=
  ProperEqExtensive.Sec4.alpha_choice_admissible' N d k hN hd ε hε0 hε1 x lσ ls hx hxl hls0 hls
