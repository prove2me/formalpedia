-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.balanced_generator_box
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:21:25.50221+00:00
-- url     : https://prove2.me/submissions/5e164222-af96-423b-a91b-9ed0e01b8f3c

import Mathlib

namespace RLT136GB

lemma s_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
lemma s_gt : 4 < Real.sqrt 17 := by
  rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s_lt : Real.sqrt 17 < 4.2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem in_box (p : ℕ) (a b : ℤ)
    (h1l : (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 + Real.sqrt 17) / 2))
    (h1u : a + b * ((1 + Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p)
    (h2l : (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 - Real.sqrt 17) / 2))
    (h2u : a + b * ((1 - Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p) :
    |a| ≤ 20 * ⌈Real.sqrt p⌉ ∧ |b| ≤ 20 * ⌈Real.sqrt p⌉ := by
  have hs := s_gt; have hs2 := s_lt
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hc : Real.sqrt p ≤ (⌈Real.sqrt p⌉ : ℝ) := Int.le_ceil _
  have hb1 : (b : ℝ) * Real.sqrt 17 ≤ 8 * Real.sqrt p := by nlinarith
  have hb2 : -(8 * Real.sqrt p) ≤ (b : ℝ) * Real.sqrt 17 := by nlinarith
  have hbu : (b : ℝ) ≤ 2 * Real.sqrt p := by
    by_contra h; push Not at h; nlinarith
  have hbl : -(2 * Real.sqrt p) ≤ (b : ℝ) := by
    by_contra h; push Not at h; nlinarith
  have hau : (a : ℝ) ≤ 10 * Real.sqrt p := by nlinarith
  have hal : -(10 * Real.sqrt p) ≤ (a : ℝ) := by nlinarith
  constructor
  · rw [abs_le]; constructor
    · have : (-(20 * ⌈Real.sqrt p⌉ : ℤ) : ℝ) ≤ a := by push_cast; linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ ((20 * ⌈Real.sqrt p⌉ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · rw [abs_le]; constructor
    · have : (-(20 * ⌈Real.sqrt p⌉ : ℤ) : ℝ) ≤ b := by push_cast; linarith
      exact_mod_cast this
    · have : (b : ℝ) ≤ ((20 * ⌈Real.sqrt p⌉ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

theorem total_positivity (p : ℝ) (hp : 0 < p) (a b : ℝ) (hn : a ^ 2 + a * b - 4 * b ^ 2 = p)
    (ht : 0 < 2 * a + b) :
    0 < a + b * ((1 + Real.sqrt 17) / 2) ∧ 0 < a + b * ((1 - Real.sqrt 17) / 2) := by
  have hs := s_sq
  set x := a + b * ((1 + Real.sqrt 17) / 2)
  set y := a + b * ((1 - Real.sqrt 17) / 2)
  have hxy : x * y = p := by simp only [x, y]; nlinarith
  have hsum : x + y = 2 * a + b := by simp only [x, y]; ring
  constructor
  · by_contra h; push Not at h
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [h0, zero_mul] at hxy; linarith
    · have : y < 0 := by nlinarith
      linarith
  · by_contra h; push Not at h
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [h0, mul_zero] at hxy; linarith
    · have : x < 0 := by nlinarith
      linarith

end RLT136GB

theorem solution :
    (∀ (p : ℕ) (a b : ℤ),
      (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 + Real.sqrt 17) / 2) →
      a + b * ((1 + Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p →
      (Real.sqrt 17 - 4) * Real.sqrt p ≤ a + b * ((1 - Real.sqrt 17) / 2) →
      a + b * ((1 - Real.sqrt 17) / 2) ≤ (4 + Real.sqrt 17) * Real.sqrt p →
      |a| ≤ 20 * ⌈Real.sqrt p⌉ ∧ |b| ≤ 20 * ⌈Real.sqrt p⌉) ∧
    (∀ (p a b : ℝ), 0 < p → a ^ 2 + a * b - 4 * b ^ 2 = p → 0 < 2 * a + b →
      0 < a + b * ((1 + Real.sqrt 17) / 2) ∧ 0 < a + b * ((1 - Real.sqrt 17) / 2)) :=
  ⟨fun p a b h1 h2 h3 h4 => RLT136GB.in_box p a b h1 h2 h3 h4,
    fun p a b hp hn ht => RLT136GB.total_positivity p hp a b hn ht⟩
