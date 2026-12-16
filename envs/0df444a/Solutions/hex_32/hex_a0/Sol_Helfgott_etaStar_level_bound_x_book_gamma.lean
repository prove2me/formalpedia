-- Prove2me | solution 1 for Helfgott.etaStar_level_bound_x_book_gamma
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:36:50.118061+00:00
-- url     : https://prove2.me/submissions/c31bc435-fd2f-4748-8275-44f15fe94505
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_23.hex_a7.Thm_Helfgott_etaStar_level_bound_x49_book_gamma
import Theorems.hex_64.hex_9e.Thm_Helfgott_etaStar_base_gap_book
import Theorems.hex_30.hex_74.Thm_Helfgott_ghatYbook_r0_ge_gamma
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open scoped BigOperators Classical
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ α ∉ majorArcs 8 150000 x,
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ)) := by
  intro α hα
  have hy0 : (0 : ℝ) < x / 49 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hy : (1e25 : ℝ) ≤ x / 49 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  by_cases hαy : α ∈ majorArcs 8 150000 (x / 49)
  · have hg := etaStar_base_gap_book x hx α hαy hα
    have hrg := ghatYbook_r0_ge_gamma hy
    calc ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := hg
      _ ≤ ghatYbook (x / 49) 150000 * (x / 49) := mul_le_mul_of_nonneg_right hrg hy0.le
      _ = (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ) := by ring
  · exact etaStar_level_bound_x49_book_gamma x hx r₂ h150 hrange hxy 150000 le_rfl
      (Nat.le_of_lt h150) α hαy
