-- Prove2me | solution 1 for Hsu2026.ex2_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:29:12.166022+00:00
-- url     : https://prove2.me/submissions/718f9c3f-174f-43a2-ab8f-72d935babd67

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

theorem solution (γ : ℝ) (hγ : 0 < γ) :
    (4 * γ + 4 * γ ^ 2 < 2 * (1 / 2 - γ) ^ 2 ↔ γ < (Real.sqrt 10 - 3) / 2) ∧
      2 * (1 / 2 - (1 / 20 : ℝ)) ^ 2 = 81 / 200 ∧ 4 * (1 / 20 : ℝ) + 4 * (1 / 20) ^ 2 = 21 / 100 ∧
      1 - 81 / 200 + 21 / 100 = (161 / 200 : ℝ) := by
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by norm_num, by norm_num, by norm_num⟩
  · by_contra hc
    push_neg at hc
    nlinarith
  · nlinarith
