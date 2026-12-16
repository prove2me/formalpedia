-- Prove2me | solution 1 for Sublemma.MO.mo_449289
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:34.449522+00:00
-- url     : https://prove2.me/submissions/cc0e02e8-e38e-4664-bf06-688f0b605407

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution :
  let f (n : ℕ) : ℕ := (n ^ 2 + n + 4) / 2
  let g : ℕ → ℕ := fun n => ([0, 5, 9, 17, 29, 47, 73, 109, 155] : List ℕ).getD n 0
  (∀ n, n ≥ 1 → n ≤ 7 → g n < g (n + 1)) ∧
    (∀ n, n ≥ 1 → n ≤ 8 → f n + 1 < g n ∧ g n + 1 < f (f n) ∧ g n ≠ n) ∧
    (∀ n, n ≥ 1 → f n ≤ 8 → f (g n) = g (f n)) := by
  intro f g
  refine ⟨?_, ?_, ?_⟩
  · intro n h1 h7
    interval_cases n <;> decide
  · intro n h1 h8
    interval_cases n <;> decide
  · intro n h1 h8
    have hn : n ≤ 3 := by
      by_contra hc
      have h4 : 4 ≤ n := by omega
      have h24 : 24 ≤ n ^ 2 + n + 4 := by nlinarith
      have h12 : 24 / 2 ≤ (n ^ 2 + n + 4) / 2 := Nat.div_le_div_right h24
      unfold f at h8
      omega
    interval_cases n <;> decide
