-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_S0inf_eq_zero_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T00:39:03.557681+00:00
-- url     : https://prove2.me/submissions/81dc9e58-5a59-4ab1-a900-df20e6e80408

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums

open Finset

namespace Helfgott

/-- `η₂(t) = 0` for `0 < t ≤ 1/4`. -/
theorem etaTwo_eq_zero_of_le_quarter {t : ℝ} (h0 : 0 < t) (h4 : t ≤ 1 / 4) :
    etaTwo t = 0 := by
  simp only [etaTwo]
  rw [if_pos h0]
  have h2t : 0 < 2 * t := by linarith
  have hlog : Real.log (2 * t) ≤ -Real.log 2 := by
    have h1 : Real.log (2 * t) ≤ Real.log (1 / 2 : ℝ) := by
      refine Real.log_le_log h2t ?_
      linarith
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      simp
    linarith
  have habs : |Real.log (2 * t)| = -Real.log (2 * t) := abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hz : Real.log 2 - |Real.log (2 * t)| ≤ 0 := by rw [habs]; linarith
  rw [max_eq_right hz, mul_zero]

end Helfgott

open Helfgott

set_option maxHeartbeats 400000 in
theorem solution (α : AddCircle (1 : ℝ)) (x : ℝ) (V : ℕ)
    (hx : 0 < x) (hV : (V : ℝ) ≤ x / 4) :
    S0inf α x V = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hnV : (n : ℝ) ≤ V := by exact_mod_cast (Finset.mem_Icc.1 hn).2
  have hpos : 0 < (n : ℝ) / x := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact div_pos this hx
  have hle4 : (n : ℝ) / x ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hx (by norm_num : (0 : ℝ) < 4)]
    linarith
  by_cases ho : Odd n
  · rw [if_pos ho, wt, etaTwo_eq_zero_of_le_quarter hpos hle4]
    simp
  · rw [if_neg ho]
