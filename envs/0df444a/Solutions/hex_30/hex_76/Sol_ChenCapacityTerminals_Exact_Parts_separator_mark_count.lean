-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.separator_mark_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:11.291488+00:00
-- url     : https://prove2.me/submissions/d4100803-d63e-478c-a4ad-38f3b4c4c01e

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (M n d k bV : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hb : bV ≤ M)
    (hk : k * (⌈(M * d : ℝ) / n⌉₊ + 1) ≤ bV) :
    (k : ℝ) ≤ (n : ℝ) / d := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  set t := ⌈(M * d : ℝ) / n⌉₊ with ht
  have htle : (M * d : ℝ) / n ≤ t := Nat.le_ceil _
  have hkR : (k : ℝ) * (t + 1) ≤ M := by
    have : ((k * (t + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.trans hb
    push_cast at this; exact this
  -- k * (M d / n) < k (t+1) ≤ M, so k ≤ n/d (when M = 0, k = 0)
  rw [le_div_iff₀ hdR]
  have h1 : (k : ℝ) * ((M * d : ℝ) / n) ≤ M := by
    have : (k : ℝ) * ((M * d : ℝ) / n) ≤ (k : ℝ) * (t + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have : (k : ℝ) * (t + 1) ≤ 0 := by simpa using hkR
    have ht0 : (0:ℝ) < t + 1 := by positivity
    have hk0 : (k : ℝ) ≤ 0 := by nlinarith
    have : (k : ℝ) = 0 := le_antisymm hk0 (by positivity)
    rw [this, zero_mul]; positivity
  · have hMR : (0:ℝ) < M := by exact_mod_cast hM
    have : (k : ℝ) * d * M ≤ n * M := by
      have e : (k : ℝ) * ((M * d : ℝ) / n) = (k : ℝ) * d * M / n := by ring
      rw [e, div_le_iff₀ hnR] at h1; linarith
    nlinarith
