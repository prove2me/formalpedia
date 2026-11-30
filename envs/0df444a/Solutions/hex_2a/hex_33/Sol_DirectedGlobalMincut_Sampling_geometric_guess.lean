-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.geometric_guess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:16.255055+00:00
-- url     : https://prove2.me/submissions/43e9d402-f5b5-4f96-9297-0f112294c68e

import Mathlib

namespace GG

theorem gg (lam : ℝ) (hlam : 1 ≤ lam) :
    ∃ j : ℕ, lam ≤ (5 / 4 : ℝ) ^ j ∧ (5 / 4 : ℝ) ^ j ≤ 5 / 4 * lam ∧
      4 / 5 * (5 / 4 : ℝ) ^ j ≤ lam ∧ lam < 4 / 3 * (4 / 5 * (5 / 4 : ℝ) ^ j) := by
  classical
  have hex : ∃ j : ℕ, lam ≤ (5 / 4 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt lam (by norm_num : (1 : ℝ) < 5 / 4)
    exact ⟨j, hj.le⟩
  let j := Nat.find hex
  have hj : lam ≤ (5 / 4 : ℝ) ^ j := Nat.find_spec hex
  have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ j := by positivity
  have hup : (5 / 4 : ℝ) ^ j ≤ 5 / 4 * lam := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos'
    · rw [h0]; norm_num; linarith
    · have hlt : ¬ lam ≤ (5 / 4 : ℝ) ^ (j - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      have : (5 / 4 : ℝ) ^ j = 5 / 4 * (5 / 4 : ℝ) ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; nlinarith
  refine ⟨j, hj, hup, by linarith, by nlinarith⟩

end GG

theorem solution (lam : ℝ) (hlam : 1 ≤ lam) :
    ∃ j : ℕ, lam ≤ (5 / 4 : ℝ) ^ j ∧ (5 / 4 : ℝ) ^ j ≤ 5 / 4 * lam ∧
      4 / 5 * (5 / 4 : ℝ) ^ j ≤ lam ∧ lam < 4 / 3 * (4 / 5 * (5 / 4 : ℝ) ^ j) :=
  GG.gg lam hlam
