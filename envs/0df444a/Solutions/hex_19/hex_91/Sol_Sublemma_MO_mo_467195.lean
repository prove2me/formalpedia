-- Prove2me | solution 1 for Sublemma.MO.mo_467195
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:04.146734+00:00
-- url     : https://prove2.me/submissions/4603d66d-4462-4c9a-ad1f-29109528abe3

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ (c x : ℝ) (u : ℕ → ℝ), 0 < c → c < 1 → 0 < x → x ≤ 1 → u 0 = x →
    (∀ n, u n ≤ c → u (n + 1) = u n + (1 - c)) →
    (∀ n, c < u n → u (n + 1) = u n - c) →
    ∀ n : ℕ, u n = (x - n * c) - (⌈x - n * c⌉ : ℝ) + 1 := by
  intro c x u hc0 hc1 hx0 hx1 h0 hle hgt n
  induction n with
  | zero =>
    have : ⌈x⌉ = 1 := by
      rw [Int.ceil_eq_iff]; constructor <;> norm_num <;> linarith
    simp [h0, this]
  | succ n ih =>
    set v : ℝ := x - n * c with hv
    set k : ℤ := ⌈v⌉ with hk
    have hk1 : (k : ℝ) - 1 < v := by have := Int.ceil_lt_add_one v; linarith
    have hk2 : v ≤ k := Int.le_ceil v
    set w : ℝ := v - k + 1 with hw
    have hw0 : 0 < w := by linarith
    have hw1 : w ≤ 1 := by linarith
    have e : x - ((n + 1 : ℕ) : ℝ) * c = v - c := by rw [hv]; push_cast; ring
    rw [e]
    rcases le_or_gt w c with h | h
    · have hu : u n ≤ c := by rw [ih]; exact h
      rw [hle n hu, ih]
      have : ⌈v - c⌉ = k - 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; linarith
    · have hu : c < u n := by rw [ih]; exact h
      rw [hgt n hu, ih]
      have : ⌈v - c⌉ = k := by
        rw [Int.ceil_eq_iff]; constructor <;> linarith
      rw [this]; linarith
