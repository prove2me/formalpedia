-- Prove2me | solution 2 for Helfgott.etaTwo_pointwise_level_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T22:20:59.389191+00:00
-- url     : https://prove2.me/submissions/c2f020a7-8731-4af6-a19b-ebd0ec6094ae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_4d.hex_ab.Thm_Helfgott_etaTwo_dirichlet_approx_book
import Theorems.hex_da.hex_91.Thm_Helfgott_etaTwo_offArc_denominator_book
import Theorems.hex_54.hex_53.Thm_Helfgott_gxbook_antitoneOn_book
import Theorems.hex_d0.hex_f0.Thm_Helfgott_etaTwo_gx_first_case_book_bounded
import Theorems.hex_c9.hex_27.Thm_Helfgott_etaTwo_gx_first_case_book_large
import Theorems.hex_f7.hex_57.Thm_Helfgott_etaTwo_second_case_book
open MeasureTheory Real
open scoped BigOperators Classical

namespace Helfgott

theorem cube_root_facts_book {x : ℝ} (hx : 2.16e20 ≤ x) :
    6e6 ≤ x ^ (1 / 3 : ℝ) ∧ (x ^ (1 / 3 : ℝ)) ^ 3 = x ∧
      x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 ∧
      x ^ (5 / 6 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 * √(x ^ (1 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  refine ⟨?_, h3, ?_, ?_⟩
  · have : (6e6 : ℝ) = ((6e6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0,
      ← Real.rpow_add' hx0 (by norm_num)]
    norm_num

theorem min_mul_max_le_book {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d) :
    min 1 w * max 1 (d / 8) ≤ max 1 (w * d / 8) := by
  rcases le_total w 1 with h | h
  · rw [min_eq_right h, mul_max_of_nonneg _ _ hw.le, mul_one]
    exact max_le_max h (le_of_eq (by ring))
  · rw [min_eq_left h, one_mul]
    exact max_le_max le_rfl (by nlinarith)

theorem r_le_cube_root_book {z δ : ℝ} {q : ℕ} (hz : 2.16e20 ≤ z) (hq1 : 1 ≤ q)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hq : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6) :
    max 1 (|δ| / 8) * q ≤ z ^ (1 / 3 : ℝ) / 6 := by
  obtain ⟨hT, hT3, hT23, -⟩ := cube_root_facts_book hz
  have hz0 : 0 < z := by linarith
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hd := hδ
  rw [abs_div, abs_of_pos hz0, div_le_div_iff₀ hz0 (by rw [hT23]; positivity), one_mul] at hd
  rcases le_total 1 (|δ| / 8) with hm | hm
  · rw [max_eq_right hm]
    have : |δ| * q * (3 / 4 * (z ^ (1 / 3 : ℝ)) ^ 2) ≤ (z ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [hT3]
      calc |δ| * q * (3 / 4 * (z ^ (1 / 3 : ℝ)) ^ 2) = |δ| * (q * (3 / 4 * z ^ (2 / 3 : ℝ))) := by
            rw [hT23]; ring
        _ ≤ z := hd
    have hT0 : 0 < z ^ (1 / 3 : ℝ) := by linarith
    nlinarith
  · rw [max_eq_left hm]; linarith

end Helfgott

open Helfgott

theorem solution (y w G : ℝ) (n : ℕ) (α : AddCircle (1 : ℝ))
    (hy : 0 < y) (hα : α ∉ majorArcs 8 n y) (hw : 0 < w)
    (hz : 2.16e20 ≤ w * y) (hlow : 670 ≤ min 1 w * (n : ℝ))
    (hG1 : min 1 w * (n : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) / 6 →
      gxbook (w * y) (min 1 w * (n : ℝ)) ≤ G)
    (hG2 : 0.276 * (w * y) ^ (5 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) +
      1234 * (w * y) ^ (2 / 3 : ℝ) * Real.log (w * y) ≤ G * (w * y)) :
    ‖coordinatedExpSum etaTwo (w * y) α‖ ≤ G * (w * y) := by
  have hz0 : 0 < w * y := mul_pos hw hy
  obtain ⟨hT, hT3, hT23, -⟩ := cube_root_facts_book hz
  have hQ1 : (1 : ℝ) ≤ 3 / 4 * (w * y) ^ (2 / 3 : ℝ) := by rw [hT23]; nlinarith
  obtain ⟨δ, a, q, hq1, hcop, hqQ, hδ, happroxZ⟩ :=
    etaTwo_dirichlet_approx_book (w * y) hz0 (3 / 4 * (w * y) ^ (2 / 3 : ℝ)) hQ1 α
  -- transfer the approximation from scale `w*y` to scale `y`
  have happroxY : α + α = (((a : ℝ) / (q : ℝ) + (δ / w) / y : ℝ) : AddCircle (1 : ℝ)) := by
    rw [happroxZ]
    congr 1
    rw [div_div]
  have hden := etaTwo_offArc_denominator_book n y (δ / w) a q α hy hq1 hcop happroxY hα
  have hden' : (n : ℝ) ≤ max 1 (|δ| / w / 8) * (q : ℝ) := by
    simpa [abs_div, abs_of_pos hw] using hden
  have hmm := min_mul_max_le_book (w := w) (d := |δ| / w) hw
    (div_nonneg (abs_nonneg δ) hw.le)
  have he : w * (|δ| / w) / 8 = |δ| / 8 := by field_simp
  rw [he] at hmm
  have hrw : min 1 w * (n : ℝ) ≤ max 1 (|δ| / 8) * (q : ℝ) := by
    calc min 1 w * (n : ℝ)
        ≤ min 1 w * (max 1 (|δ| / w / 8) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hden' (le_min zero_le_one hw.le)
      _ = (min 1 w * max 1 (|δ| / w / 8)) * (q : ℝ) := by ring
      _ ≤ max 1 (|δ| / 8) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hmm (Nat.cast_nonneg q)
  by_cases hqcase : (q : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) / 6
  · have hrup : max 1 (|δ| / 8) * (q : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) / 6 :=
      r_le_cube_root_book (z := w * y) (δ := δ) (q := q) hz hq1 hδ hqcase
    have hr670 : 670 ≤ max 1 (|δ| / 8) * (q : ℝ) := le_trans hlow hrw
    have hfirst : ‖coordinatedExpSum etaTwo (w * y) α‖ ≤
        gxbook (w * y) (max 1 (|δ| / 8) * (q : ℝ)) * (w * y) := by
      by_cases hrT : max 1 (|δ| / 8) * (q : ℝ) ≤ (10 : ℝ) ^ 127
      · exact etaTwo_gx_first_case_book_bounded (w * y) δ a q α hz happroxZ hq1 hcop hqQ hδ
          hqcase hr670 hrT
      · exact etaTwo_gx_first_case_book_large (w * y) δ a q α hz happroxZ hq1 hcop hqQ hδ
          hqcase hr670 (lt_of_not_ge hrT)
    have hmono := gxbook_antitoneOn_book (w * y) hz
    have hle : gxbook (w * y) (max 1 (|δ| / 8) * (q : ℝ)) ≤
        gxbook (w * y) (min 1 w * (n : ℝ)) :=
      hmono ⟨hlow, hrw.trans hrup⟩ ⟨le_trans hlow hrw, hrup⟩ hrw
    exact hfirst.trans (mul_le_mul_of_nonneg_right
      (hle.trans (hG1 (hrw.trans hrup))) (mul_nonneg hw.le hy.le))
  · push_neg at hqcase
    have hsecond := etaTwo_second_case_book (w * y) δ a q α hz happroxZ hq1 hcop hqQ hδ hqcase
    exact hsecond.trans hG2