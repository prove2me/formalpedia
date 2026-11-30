-- Prove2me | solution 1 for LL_S72PerronWindow.leaf_log_sum
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:11:39.820931+00:00
-- url     : https://prove2.me/submissions/894a20d3-1d64-41fb-a1de-ddbe96af6f64

import Mathlib
import Definitions.hex_c2.hex_c7.Def_LL_S72PerronWindow_rightInterval

open Classical Complex
open scoped BigOperators
open MeasureTheory

namespace Sol_LL_S72PerronWindow

open LL_S72PerronWindow

lemma harm_bound (n : ℕ) : ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [← e]; exact h

lemma g1_sum (n0 B : ℕ) :
    ∑ m ∈ Finset.range B, (if n0 ≤ m then 1 / (((m - n0 : ℕ) : ℝ) + 1) else 0) =
      ∑ i ∈ Finset.range (B - n0), 1 / ((i : ℝ) + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n0 ≤ B
    · rw [if_pos h, show B + 1 - n0 = (B - n0) + 1 by omega, Finset.sum_range_succ]
    · rw [if_neg h, show B + 1 - n0 = B - n0 by omega, add_zero]

lemma g2_sum (n0 : ℕ) :
    ∑ m ∈ Finset.range n0, 1 / (((n0 - m : ℕ) : ℝ) + 1) ≤
      ∑ i ∈ Finset.range n0, 1 / ((i : ℝ) + 1) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [show n0 - (n0 - 1 - j) = j + 1 by omega]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma log_nat_le {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (h : (n : ℝ) ≤ T) : Real.log n ≤ Real.log T := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [Real.log_nonneg hT]
  · exact Real.log_le_log (by exact_mod_cast h0) h

theorem leaf_log_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ w : ℝ, x ^ (11 / 20 + ε) / 2 ≤ w →
      w ≤ 6 * x ^ (11 / 20 + ε) →
        ∑ m ∈ rightInterval ε x, (w / m) ^ (1 / 2 : ℝ) /
            (1 + x ^ (11 / 20 + ε) * |Real.log (w / m)|) ≤
          K * (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) := by
  refine ⟨36 * 412, by norm_num, 1, ?_⟩
  intro x hx w hw1 hw2
  set Y := x ^ (11 / 20 + ε) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hYpos : 0 < Y := by linarith
  have hwpos : 0 < w := by linarith
  set n0 := ⌊w⌋₊ with hn0
  have hn0w : (n0 : ℝ) ≤ w := Nat.floor_le hwpos.le
  have hwn0 : w < (n0 : ℝ) + 1 := Nat.lt_floor_add_one w
  set g1 : ℕ → ℝ := fun m => if n0 ≤ m then 1 / (((m - n0 : ℕ) : ℝ) + 1) else 0 with hg1
  set g2 : ℕ → ℝ := fun m => if m < n0 then 1 / (((n0 - m : ℕ) : ℝ) + 1) else 0 with hg2
  have hg1nn : ∀ m, 0 ≤ g1 m := fun m => by simp only [hg1]; split_ifs <;> positivity
  have hg2nn : ∀ m, 0 ≤ g2 m := fun m => by simp only [hg2]; split_ifs <;> positivity
  have hterm : ∀ m ∈ rightInterval ε x, (w / m) ^ (1 / 2 : ℝ) /
      (1 + Y * |Real.log (w / m)|) ≤ 36 * (g1 m + g2 m) := by
    intro m hm
    simp only [rightInterval, Finset.mem_Ioc] at hm
    have hmY : Y < m := Nat.lt_of_floor_lt hm.1
    have hm2Y : (m : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by positivity)).1 hm.2
    have hmpos : (0 : ℝ) < m := by linarith
    have hA : (w / m) ^ (1 / 2 : ℝ) ≤ 6 := by
      have h1 : w / m ≤ 6 := by rw [div_le_iff₀ hmpos]; linarith
      have h0 : 0 ≤ w / m := by positivity
      calc (w / m) ^ (1 / 2 : ℝ) ≤ 6 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow h0 h1 (by norm_num)
        _ ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := by norm_num
    have hlog : |w - m| ≤ 6 * (Y * |Real.log (w / m)|) := by
      rcases le_or_gt (m : ℝ) w with h | h
      · have hl : 1 - (w / m)⁻¹ ≤ Real.log (w / m) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        rw [inv_div] at hl
        have hl0 : 0 ≤ Real.log (w / m) :=
          Real.log_nonneg (by rw [le_div_iff₀ hmpos]; linarith)
        rw [abs_of_nonneg hl0, abs_of_nonneg (by linarith)]
        have h2 : w - m ≤ w * Real.log (w / m) := by
          have : 1 - (m : ℝ) / w = (w - m) / w := by field_simp
          rw [this, div_le_iff₀ hwpos] at hl; linarith
        have h3 := mul_le_mul_of_nonneg_right hw2 hl0
        nlinarith
      · have hl : 1 - (m / w)⁻¹ ≤ Real.log (m / w) :=
          Real.one_sub_inv_le_log_of_pos (by positivity)
        rw [inv_div] at hl
        have hlw : Real.log (w / m) = -Real.log (m / w) := by
          rw [← Real.log_inv, inv_div]
        have hl0 : 0 ≤ Real.log (m / w) :=
          Real.log_nonneg (by rw [le_div_iff₀ hwpos]; linarith)
        rw [hlw, abs_neg, abs_of_nonneg hl0, abs_of_neg (by linarith)]
        have h2 : (m : ℝ) - w ≤ m * Real.log (m / w) := by
          have : 1 - w / (m : ℝ) = (m - w) / m := by field_simp
          rw [this, div_le_iff₀ hmpos] at hl; linarith
        have h3 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 6 * Y by linarith) hl0
        nlinarith
    have hD : (6 + |(m : ℝ) - w|) / 6 ≤ 1 + Y * |Real.log (w / m)| := by
      rw [abs_sub_comm]; linarith
    have hDpos : 0 < (6 + |(m : ℝ) - w|) / 6 := by positivity
    have hg : 1 / (6 + |(m : ℝ) - w|) ≤ g1 m + g2 m := by
      by_cases h : n0 ≤ m
      · have e1 : g1 m = 1 / (((m - n0 : ℕ) : ℝ) + 1) := by simp only [hg1, if_pos h]
        have e2 : g2 m = 0 := by simp only [hg2, if_neg (by omega : ¬ m < n0)]
        rw [e1, e2, add_zero]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [Nat.cast_sub h]
        have := le_abs_self ((m : ℝ) - w)
        linarith
      · have e1 : g1 m = 0 := by simp only [hg1, if_neg h]
        have e2 : g2 m = 1 / (((n0 - m : ℕ) : ℝ) + 1) := by
          simp only [hg2, if_pos (by omega : m < n0)]
        rw [e1, e2, zero_add]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [Nat.cast_sub (by omega)]
        have := neg_abs_le ((m : ℝ) - w)
        linarith
    calc (w / m) ^ (1 / 2 : ℝ) / (1 + Y * |Real.log (w / m)|)
        ≤ 6 / ((6 + |(m : ℝ) - w|) / 6) := div_le_div₀ (by norm_num) hA hDpos hD
      _ = 36 * (1 / (6 + |(m : ℝ) - w|)) := by field_simp; ring
      _ ≤ 36 * (g1 m + g2 m) := by linarith
  set b := ⌊2 * Y⌋₊ with hb
  have hbY : (b : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hsub : rightInterval ε x ⊆ Finset.range (b + 1) := by
    intro m hm
    simp only [rightInterval, Finset.mem_Ioc] at hm
    rw [Finset.mem_range]; exact Nat.lt_succ_of_le hm.2
  have hS1 : ∑ m ∈ rightInterval ε x, g1 m ≤ 1 + Real.log (6 * Y) := by
    calc ∑ m ∈ rightInterval ε x, g1 m ≤ ∑ m ∈ Finset.range (b + 1), g1 m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hg1nn m)
      _ = ∑ i ∈ Finset.range (b + 1 - n0), 1 / ((i : ℝ) + 1) := g1_sum n0 (b + 1)
      _ ≤ 1 + Real.log ((b + 1 - n0 : ℕ) : ℝ) := harm_bound _
      _ ≤ 1 + Real.log (6 * Y) := by
          have : ((b + 1 - n0 : ℕ) : ℝ) ≤ 6 * Y := by
            have h1 : ((b + 1 - n0 : ℕ) : ℝ) ≤ (b : ℝ) + 1 := by
              have : b + 1 - n0 ≤ b + 1 := Nat.sub_le _ _
              exact_mod_cast this
            linarith
          linarith [log_nat_le (by linarith) this]
  have hS2 : ∑ m ∈ rightInterval ε x, g2 m ≤ 1 + Real.log (6 * Y) := by
    have hsub2 : (rightInterval ε x).filter (fun m => m < n0) ⊆ Finset.range n0 := by
      intro m hm; simp only [Finset.mem_filter] at hm; exact Finset.mem_range.2 hm.2
    calc ∑ m ∈ rightInterval ε x, g2 m
        = ∑ m ∈ (rightInterval ε x).filter (fun m => m < n0),
            1 / (((n0 - m : ℕ) : ℝ) + 1) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ m ∈ Finset.range n0, 1 / (((n0 - m : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun m _ _ => by positivity)
      _ ≤ ∑ i ∈ Finset.range n0, 1 / ((i : ℝ) + 1) := g2_sum n0
      _ ≤ 1 + Real.log (n0 : ℝ) := harm_bound _
      _ ≤ 1 + Real.log (6 * Y) := by
          linarith [log_nat_le (show (1:ℝ) ≤ 6 * Y by linarith) (show (n0 : ℝ) ≤ 6 * Y by linarith)]
  have hZ1 : 1 ≤ Y ^ (1 / 200 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hlogY : Real.log Y ≤ Y ^ (1 / 200 : ℝ) / (1 / 200) :=
    Real.log_le_rpow_div hYpos.le (by norm_num)
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num); linarith
  have hlog6Y : Real.log (6 * Y) = Real.log 6 + Real.log Y :=
    Real.log_mul (by norm_num) hYpos.ne'
  calc ∑ m ∈ rightInterval ε x, (w / m) ^ (1 / 2 : ℝ) / (1 + Y * |Real.log (w / m)|)
      ≤ ∑ m ∈ rightInterval ε x, 36 * (g1 m + g2 m) := Finset.sum_le_sum hterm
    _ = 36 * (∑ m ∈ rightInterval ε x, g1 m + ∑ m ∈ rightInterval ε x, g2 m) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 36 * 412 * Y ^ (1 / 200 : ℝ) := by
        rw [hlog6Y] at hS1 hS2
        have : Y ^ (1 / 200 : ℝ) / (1 / 200) = 200 * Y ^ (1 / 200 : ℝ) := by field_simp
        rw [this] at hlogY
        nlinarith

end Sol_LL_S72PerronWindow

open LL_S72PerronWindow in
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ w : ℝ, x ^ (11 / 20 + ε) / 2 ≤ w →
      w ≤ 6 * x ^ (11 / 20 + ε) →
        ∑ m ∈ rightInterval ε x, (w / m) ^ (1 / 2 : ℝ) /
            (1 + x ^ (11 / 20 + ε) * |Real.log (w / m)|) ≤
          K * (x ^ (11 / 20 + ε)) ^ (1 / 200 : ℝ) := Sol_LL_S72PerronWindow.leaf_log_sum hε
