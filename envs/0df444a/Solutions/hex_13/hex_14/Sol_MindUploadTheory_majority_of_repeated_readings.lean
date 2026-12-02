-- Prove2me | solution 1 for MindUploadTheory.majority_of_repeated_readings
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:42:05.891232+00:00
-- url     : https://prove2.me/submissions/f19c32ec-f81d-480d-9081-42957af9284d

import Mathlib.Data.Fintype.Card

theorem solution (t : Nat) (b : Bool) (r : Fin (2 * t + 1) → Bool)
    (h : (Finset.univ.filter (fun k => r k ≠ b)).card ≤ t) :
    decide (t < (Finset.univ.filter (fun k => r k = true)).card) = b := by
  -- #{k | r k = true} + #{k | r k ≠ true} = 2 * t + 1
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * t + 1)))) (fun k => r k = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  cases b with
  | true =>
    -- at most `t` readings are wrong, so at least `t + 1` read `true`
    simp only [ne_eq] at h
    simp only [decide_eq_true_eq]
    omega
  | false =>
    -- the wrong readings are exactly the `true` readings, and there are at most `t`
    have hf : (Finset.univ.filter (fun k => r k ≠ false)) =
        Finset.univ.filter (fun k => r k = true) := by
      ext k; simp
    rw [hf] at h
    simp only [decide_eq_false_iff_not, not_lt]
    exact h
