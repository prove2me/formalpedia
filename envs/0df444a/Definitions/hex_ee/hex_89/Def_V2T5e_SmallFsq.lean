-- Prove2me | Definitions.hex_ee.hex_89.Def_V2T5e_SmallFsq
-- name    : V2T5e_SmallFsq
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T23:33:27.597074+00:00
-- url     : https://prove2.me/theorems/ee89055c-3ce9-5419-b1e4-67f86df23a79
-- title:
--   V2T5e_SmallFsq
-- statement:
--   [H, p.83] Q(n) bound and f(X) <= 1.27X

import Mathlib
import Definitions.hex_f9.hex_fb.Def_V2T5a_SmallFsq
import Definitions.hex_0d.hex_ca.Def_V2T5b_SmallFsq
import Definitions.hex_92.hex_a6.Def_V2T5b2_SmallFsq
import Definitions.hex_3e.hex_26.Def_V2T5c_SmallFsq
import Definitions.hex_26.hex_4c.Def_V2T5d_SmallFsq

open Finset
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma LSeries.notation

namespace TernaryGoldbach.Prelim.Small

theorem Q_le (n : ℕ) : ∑ m ∈ range (n + 1), sqInd m ≤ ((n - n / 4 : ℕ) : ℝ) := by
  have h1 : ∀ m ∈ range (n + 1), sqInd m ≤ if m ≠ 0 ∧ ¬ 4 ∣ m then (1 : ℝ) else 0 := by
    intro m _
    unfold sqInd
    split_ifs with h h'
    · exact le_rfl
    · exfalso
      push Not at h'
      have h4 : 2 * 2 ∣ m := h' h.2
      have hu := h.1 2 h4
      rw [Nat.isUnit_iff] at hu; omega
    · norm_num
    · norm_num
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_boole]
  congr 1
  have e : (range (n + 1)).filter (fun m => m ≠ 0 ∧ ¬ 4 ∣ m) = (Ioc 0 n).filter (fun m => ¬ 4 ∣ m) := by
    ext m; simp only [mem_filter, mem_range, mem_Ioc]; omega
  rw [e]
  have h2 := card_filter_add_card_filter_not (s := Ioc 0 n) (fun m => 4 ∣ m)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at h2
  omega

set_option maxHeartbeats 1000000 in
/-- **`f(X) ≤ 1.27 X` for `X ≥ 0`** ([H, p. 83]). -/
theorem fsq_le' {X : ℝ} (hX : 0 ≤ X) : ∑' m, fsqTerm X m ≤ 1.27 * X := by
  rw [fsq_split hX]
  obtain ⟨n, hn⟩ : ∃ n, ⌊X⌋₊ = n := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ X := by rw [← hn]; exact Nat.floor_le hX
  have hn2 : X < n + 1 := by rw [← hn]; exact Nat.lt_floor_add_one X
  rw [hn]
  obtain ⟨S, hSdef⟩ : ∃ S, ∑' k, sqInd (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ) ^ 2 = S :=
    ⟨_, rfl⟩
  rw [hSdef]
  have hS0 : 0 ≤ S := by
    rw [← hSdef]; exact tsum_nonneg fun k => div_nonneg (sqInd_nonneg _) (by positivity)
  have hX2 : 0 ≤ X ^ 2 / 2 := by positivity
  rcases lt_or_ge n 200 with h200 | h200
  · -- the kernel-checked range
    obtain ⟨hc1, hc2⟩ := chk_prop h200
    have hQ : ∑ m ∈ range (n + 1), sqInd m ≤ ((Qc n : ℚ) : ℝ) := by
      unfold Qc; push_cast; exact sum_le_sum fun m _ => sqInd_le_cq m
    have hS : S ≤ ((Sc n : ℚ) : ℝ) := by
      have hMn : n < Mn n := by unfold Mn; split_ifs <;> omega
      have h := tail_le (n + 1) (Mn n - n) (by omega) (by omega)
      have e : ((Mn n - n + (n + 1) : ℕ) : ℝ) - 1 = (Mn n : ℝ) := by
        rw [show Mn n - n + (n + 1) = Mn n + 1 by omega]; push_cast; ring
      rw [e, hSdef] at h
      unfold Sc; push_cast at h ⊢; exact h
    have hSc0 : (0 : ℝ) ≤ ((Sc n : ℚ) : ℝ) := hS0.trans hS
    have hc1' := (Rat.cast_le (K := ℝ)).2 hc1
    have hc2' := (Rat.cast_le (K := ℝ)).2 hc2
    push_cast at hc1' hc2'
    have hmono : X ^ 2 / 2 * S ≤ X ^ 2 / 2 * ((Sc n : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hS hX2
    -- concavity between `n` and `n + 1`
    have ht0 : 0 ≤ X - n := by linarith
    have ht1 : 0 ≤ n + 1 - X := by linarith
    have hconc : ((Qc n : ℚ) : ℝ) + X ^ 2 / 2 * ((Sc n : ℚ) : ℝ) ≤ 1.27 * X := by
      nlinarith [mul_nonneg ht1 (sub_nonneg.2 hc1'), mul_nonneg ht0 (sub_nonneg.2 hc2'),
        mul_nonneg (mul_nonneg ht0 ht1) hSc0]
    linarith
  · -- `n ≥ 200`
    have hQ := Q_le n
    have hn0 : (200 : ℝ) ≤ n := by exact_mod_cast h200
    have hS : S ≤ 1 / (n : ℝ) := by
      have hs : Summable (fun k : ℕ => 1 / ((k + (n + 1) : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff (n + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      have h1 : ∑' k, sqInd (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ) ^ 2 ≤
          ∑' k : ℕ, 1 / ((k + (n + 1) : ℕ) : ℝ) ^ 2 :=
        Summable.tsum_le_tsum (fun k => div_le_div_of_nonneg_right (sqInd_le_one _) (by positivity))
          (summable_sqInd_div (n + 1)) hs
      have h2 := tsum_inv_sq_tail (M := n + 1) (by omega)
      have e : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      rw [e] at h2
      rw [hSdef] at h1
      linarith
    have hQ' : ((n - n / 4 : ℕ) : ℝ) ≤ (3 * n + 3) / 4 := by
      have h4 : n ≤ 4 * (n / 4) + 3 := by omega
      have h4' : ((n : ℕ) : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h4
      rw [Nat.cast_sub (Nat.div_le_self n 4)]
      linarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hXS : X ^ 2 / 2 * S ≤ X ^ 2 / 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hS hX2
    have hXn : X ^ 2 / 2 * (1 / (n : ℝ)) ≤ X / 2 + X / 400 := by
      have h1 : X ^ 2 ≤ X * (n + 1) := by nlinarith
      have h2 : X ≤ X * n / 200 := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith


end TernaryGoldbach.Prelim.Small


