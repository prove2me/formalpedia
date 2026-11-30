-- Prove2me | solution 1 for Kyprianou.Ch05.countableHitTailClockZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:34:25.271054+00:00
-- url     : https://prove2.me/submissions/67d465a9-ecc3-424f-b8e6-12927d603d22

import Mathlib.Data.ENNReal.Operations
import Mathlib.Order.CompleteLattice.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- If positive singleton clocks have infimum zero, removing any
finite initial segment leaves the infimum zero. -/
theorem solution (T : ℕ → ℝ≥0∞) (hpos : ∀ n, 0 < T n)
    (hzero : (⨅ n, T n) = 0) (k : ℕ) :
    (⨅ n : ℕ, T (k + n)) = 0 := by
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    apply le_antisymm _ bot_le
    by_contra hn
    have hp : 0 < (⨅ n : ℕ, T (k + 1 + n)) := lt_of_not_ge hn
    let a := min (T k) (⨅ n : ℕ, T (k + 1 + n))
    have ha : 0 < a := lt_min (hpos k) hp
    have hb : a ≤ ⨅ n : ℕ, T (k + n) := by
      apply le_iInf
      intro n
      cases n with
      | zero => simpa [a] using min_le_left (T k) (⨅ n : ℕ, T (k + 1 + n))
      | succ n =>
        have he : k + n.succ = k + 1 + n := by omega
        rw [he]
        exact (min_le_right (T k) (⨅ n : ℕ, T (k + 1 + n))).trans
          (iInf_le (fun n : ℕ => T (k + 1 + n)) n)
    rw [ih] at hb
    exact (not_le_of_gt ha) hb
