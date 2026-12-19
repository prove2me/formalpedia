-- Prove2me | solution 1 for ChoresWMMS.slot_fractional_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:59:44.733718+00:00
-- url     : https://prove2.me/submissions/ba38b380-9451-4ce6-a17b-fd7f2167ea9f

import Mathlib

open Finset

namespace ChoresWMMS.SFM

lemma sum_F (q : ℕ) (z : ℝ) :
    ∑ s ∈ range q, min (max (z - s) 0) 1 = min (max z 0) q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rcases le_total z q with h | h
    · have h1 : max (z - q) 0 = 0 := max_eq_right (by linarith)
      rw [h1, min_eq_left zero_le_one, add_zero]
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      rw [min_eq_left (show max z 0 ≤ q from max_le h hq),
        min_eq_left (show max z 0 ≤ q + 1 from by
          have := max_le h hq; linarith)]
    · have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hz : max z 0 = z := max_eq_left (by linarith)
      rw [hz, min_eq_right h, max_eq_left (by linarith)]
      rcases le_total (z - q) 1 with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h2, min_eq_right (by linarith)]

end ChoresWMMS.SFM

open ChoresWMMS.SFM

theorem solution (n q : ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k)
    (X : ℕ → ℝ) (hXdef : ∀ k, X k = ∑ j ∈ range k, x j)
    (F : ℕ → ℝ → ℝ) (hFdef : ∀ s z, F s z = min (max (z - s) 0) 1)
    (hq : X n ≤ q) :
    (∀ k, k < n → ∑ s ∈ range q, (F s (X (k + 1)) - F s (X k)) = x k) ∧
    (∀ s, ∑ k ∈ range n, (F s (X (k + 1)) - F s (X k)) ≤ 1) ∧
    (∀ k s, 0 ≤ F s (X (k + 1)) - F s (X k)) := by
  have hXmono : Monotone X := by
    intro a b hab
    rw [hXdef, hXdef]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun j _ _ => hx j)
  have hX0 : ∀ k, 0 ≤ X k := by
    intro k; rw [hXdef]; exact Finset.sum_nonneg (fun j _ => hx j)
  have hsumF : ∀ z : ℝ, 0 ≤ z → z ≤ q → ∑ s ∈ range q, F s z = z := by
    intro z hz0 hzq
    simp only [hFdef]
    rw [sum_F, max_eq_left hz0, min_eq_left hzq]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.sum_sub_distrib, hsumF _ (hX0 _) (le_trans (hXmono (by omega)) hq),
      hsumF _ (hX0 _) (le_trans (hXmono (by omega)) hq), hXdef, hXdef, Finset.sum_range_succ]
    ring
  · intro s
    rw [Finset.sum_range_sub (fun k => F s (X k)) n]
    have h1 : F s (X n) ≤ 1 := by rw [hFdef]; exact min_le_right _ _
    have h2 : 0 ≤ F s (X 0) := by rw [hFdef]; exact le_min (le_max_right _ _) zero_le_one
    linarith
  · intro k s
    rw [hFdef, hFdef]
    have := hXmono (Nat.le_succ k)
    exact sub_nonneg.mpr (min_le_min_right _ (max_le_max_right _ (by linarith)))
