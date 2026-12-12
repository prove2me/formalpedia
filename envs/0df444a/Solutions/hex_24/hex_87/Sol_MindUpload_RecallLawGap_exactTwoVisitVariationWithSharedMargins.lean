-- Prove2me | solution 1 for MindUpload.RecallLawGap.exactTwoVisitVariationWithSharedMargins
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:40:55.428528+00:00
-- url     : https://prove2.me/submissions/0904a175-3fe7-412f-bfea-c5947575b95a

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution
    (p q h : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∃ r s : ℝ,
      0 ≤ r ∧ r ≤ p ∧ r ≤ q ∧ 0 ≤ 1-p-q+r ∧
      0 ≤ s ∧ s ≤ p ∧ s ≤ q ∧ 0 ≤ 1-p-q+s ∧
      h = (|r-s| + |(p-r)-(p-s)| + |(q-r)-(q-s)| +
        |(1-p-q+r)-(1-p-q+s)|)/2) ↔
      0 ≤ h ∧ h ≤ 2*(min p q - max 0 (p+q-1)) := by
  constructor
  · rintro ⟨r, s, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    have e1 : (p-r)-(p-s) = -(r-s) := by ring
    have e2 : (q-r)-(q-s) = -(r-s) := by ring
    have e3 : (1-p-q+r)-(1-p-q+s) = r-s := by ring
    rw [e1, e2, e3, abs_neg]
    have hL : max 0 (p+q-1) ≤ min p q := by
      apply max_le <;> apply le_min <;> linarith
    refine ⟨by positivity, ?_⟩
    have a1 : max 0 (p+q-1) ≤ r := max_le h1 (by linarith)
    have a2 : max 0 (p+q-1) ≤ s := max_le h5 (by linarith)
    have b1 : r ≤ min p q := le_min h2 h3
    have b2 : s ≤ min p q := le_min h6 h7
    have : |r-s| ≤ min p q - max 0 (p+q-1) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · rintro ⟨h0, h1⟩
    have hL : max 0 (p+q-1) ≤ min p q := by
      apply max_le <;> apply le_min <;> linarith
    have m1 := le_max_left 0 (p+q-1)
    have m2 := le_max_right 0 (p+q-1)
    have n1 := min_le_left p q
    have n2 := min_le_right p q
    refine ⟨max 0 (p+q-1), max 0 (p+q-1) + h/2, m1, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    have e1 : (p-max 0 (p+q-1))-(p-(max 0 (p+q-1) + h/2)) = h/2 := by ring
    have e2 : (q-max 0 (p+q-1))-(q-(max 0 (p+q-1) + h/2)) = h/2 := by ring
    have e3 : (1-p-q+max 0 (p+q-1))-(1-p-q+(max 0 (p+q-1) + h/2)) = -(h/2) := by ring
    have e4 : max 0 (p+q-1) - (max 0 (p+q-1) + h/2) = -(h/2) := by ring
    rw [e1, e2, e3, e4, abs_neg, abs_of_nonneg (by linarith : 0 ≤ h/2)]
    ring

