-- Prove2me | solution 1 for Helfgott.etaStar_level_bound_x_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:20:39.231037+00:00
-- url     : https://prove2.me/submissions/80ee6f6f-f1cd-4703-8de4-4f15f035a221
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_51.hex_2a.Thm_Helfgott_etaStar_level_bound_x49_book
import Theorems.hex_64.hex_9e.Thm_Helfgott_etaStar_base_gap_book
import Theorems.hex_0e.hex_bf.Thm_Helfgott_ghatYbook_r0_ge
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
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
    have hrg := ghatYbook_r0_ge hy
    calc ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := hg
      _ ≤ ghatYbook (x / 49) 150000 * (x / 49) := mul_le_mul_of_nonneg_right hrg hy0.le
      _ = (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ) := by ring
  · exact etaStar_level_bound_x49_book x hx r₂ h150 hrange hxy 150000 le_rfl
      (Nat.le_of_lt h150) α hαy
