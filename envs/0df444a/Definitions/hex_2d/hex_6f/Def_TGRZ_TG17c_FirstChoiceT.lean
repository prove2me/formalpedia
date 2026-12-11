-- Prove2me | Definitions.hex_2d.hex_6f.Def_TGRZ_TG17c_FirstChoiceT
-- name    : TGRZ_TG17c_FirstChoiceT
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T11:52:06.777203+00:00
-- url     : https://prove2.me/theorems/2d6f6f83-8fd8-54d4-9e91-f4243f165b0c
-- title:
--   first_choice_t: the first-choice parameters lie in range
-- statement:
--   At the first choice of parameters, |delta| q <= 4T/3 and 2 <= delta0 q <= T/3.

import Mathlib
import Definitions.hex_f2.hex_58.Def_TGRZ_TG14_TypeILogProof
import Definitions.hex_d5.hex_0b.Def_TGRZ_TG17_FCParams
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset

theorem first_choice_t {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2)) (hqT : (q : ℝ) ≤ T / 6) :
    |δ| * q ≤ 4 * T / 3 ∧ 2 ≤ delta0 δ * q ∧ delta0 δ * q ≤ T / 3 := by
  obtain ⟨hq, -, -, hδQ, -⟩ := h
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hδq : |δ| * q ≤ 4 * T / 3 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < T ^ 3 by positivity),
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hδQ
    have : |δ| * q * (3 / 4 * T ^ 2) ≤ 4 * T / 3 * (3 / 4 * T ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨hδq, ?_, ?_⟩
  · unfold delta0; nlinarith [le_max_left 2 (|δ| / 4)]
  · unfold delta0
    rcases le_total 2 (|δ| / 4) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith


end TernaryGoldbach.MinorArcs


