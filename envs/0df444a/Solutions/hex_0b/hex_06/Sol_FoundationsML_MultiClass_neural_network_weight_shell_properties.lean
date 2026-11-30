-- Prove2me | solution 1 for FoundationsML.MultiClass.neural_network_weight_shell_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:47.459016+00:00
-- url     : https://prove2.me/submissions/8ebaa048-d1b8-4d63-adf8-5577f0cc21df

import Mathlib

open Real

theorem solution (Δ : ℤ → Set ℝ)
    (hΔ : ∀ k, Δ k = if k = 1 then Set.Ico (1 / 2) 2 else Set.Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) :
    (∀ W : ℝ, 0 < W → ∃ k : ℤ, k ≠ 0 ∧ W ∈ Δ k) ∧
    (∀ (k : ℤ) (W : ℝ), k ≠ 0 → W ∈ Δ k →
      0 < W ∧ W ≤ (2 : ℝ) ^ k ∧
      Real.log (|(k : ℝ)| + 1) ≤ Real.log (2 + |Real.logb 2 W|) ∧
      (∀ L : ℝ, 0 ≤ L → 2 * L * (2 : ℝ) ^ k + 1 ≤ 8 * L * W + 1) ∧
      (k ≠ 1 → ∀ L : ℝ, 0 ≤ L → 2 * L * (2 : ℝ) ^ k + 1 ≤ 4 * L * W + 1)) ∧
    ¬ (∀ (k : ℤ) (W L : ℝ), k ≠ 0 → W ∈ Δ k → 0 ≤ L →
      2 * L * (2 : ℝ) ^ k + 1 ≤ 4 * L * W + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- partition
    intro W hW
    set n : ℤ := ⌊Real.logb 2 W⌋ with hn
    have hlo : (2 : ℝ) ^ n ≤ W := by
      have : (n : ℝ) ≤ Real.logb 2 W := Int.floor_le _
      have := Real.rpow_le_rpow_of_exponent_le h2.le this
      rwa [Real.rpow_logb (by norm_num) h2.ne' hW, Real.rpow_intCast] at this
    have hhi : W < (2 : ℝ) ^ (n + 1) := by
      have : Real.logb 2 W < ((n + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one _
      have := Real.rpow_lt_rpow_of_exponent_lt h2 this
      rwa [Real.rpow_logb (by norm_num) h2.ne' hW, Real.rpow_intCast] at this
    by_cases h1 : n = 0 ∨ n = -1
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hΔ, if_pos rfl]
      rcases h1 with h | h
      · rw [h] at hlo hhi; simp at hlo hhi; constructor <;> linarith
      · rw [h] at hlo hhi; norm_num at hlo hhi; constructor <;> linarith
    · push Not at h1
      refine ⟨n + 1, by omega, ?_⟩
      rw [hΔ, if_neg (by omega)]
      simp only [add_sub_cancel_right]
      exact ⟨hlo, hhi⟩
  · intro k W hk hW
    rw [hΔ] at hW
    by_cases hk1 : k = 1
    · subst hk1
      rw [if_pos rfl] at hW
      obtain ⟨h1, h2'⟩ := hW
      refine ⟨by linarith, by simp; linarith, ?_, fun L hL => ?_, fun h => absurd rfl h⟩
      · apply Real.log_le_log (by norm_num)
        have := abs_nonneg (Real.logb 2 W); push_cast; simp; linarith
      · simp; nlinarith
    · rw [if_neg hk1] at hW
      obtain ⟨h1, h2'⟩ := hW
      have hp : 0 < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) _
      have hW0 : 0 < W := lt_of_lt_of_le hp h1
      have hk2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
      have hlin : ∀ L : ℝ, 0 ≤ L → 2 * L * (2 : ℝ) ^ k + 1 ≤ 4 * L * W + 1 := by
        intro L hL; rw [hk2]; nlinarith
      refine ⟨hW0, h2'.le, ?_, fun L hL => by nlinarith [hlin L hL], fun _ => hlin⟩
      -- log bound: |k| - 1 ≤ |logb 2 W|
      apply Real.log_le_log (by positivity)
      have hlog1 : ((k : ℝ) - 1) ≤ Real.logb 2 W := by
        rw [Real.le_logb_iff_rpow_le h2 hW0]
        have : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
        rw [← this, Real.rpow_intCast]; exact h1
      have hlog2 : Real.logb 2 W < (k : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow h2 hW0, Real.rpow_intCast]; exact h2'
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_neg (by linarith : (k : ℝ) < 0), abs_of_neg (by linarith : Real.logb 2 W < 0)]
        linarith
      · have hkr : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        rw [abs_of_pos (by linarith : (0 : ℝ) < k), abs_of_pos (by linarith : 0 < Real.logb 2 W)]
        linarith
  · intro h
    have hmem : (1 / 2 : ℝ) ∈ Δ 1 := by
      rw [hΔ, if_pos rfl]; constructor <;> norm_num
    have := h 1 (1 / 2) 1 one_ne_zero hmem zero_le_one
    norm_num at this
