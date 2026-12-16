-- Prove2me | solution 1 for Helfgott.ghatYbook_nonneg_level_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:35:48.794023+00:00
-- url     : https://prove2.me/submissions/59e51463-acd9-4272-8113-f9a136b5730c

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_a7.hex_04.Thm_Helfgott_ghatYbook_nonneg_gamma
open MeasureTheory
open Real
open scoped BigOperators Classical

open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → 0 ≤ ghatYbook (x / 49) (n : ℝ)) := by
  intro n hn _hnr
  have hz1 : (1 : ℝ) ≤ x / 49 := by
    norm_num at hx ⊢
    nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 150000) hn)
  exact ghatYbook_nonneg_gamma hz1 hnpos
