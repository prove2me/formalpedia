-- Prove2me | solution 1 for MindUpload.PrevalenceSwap.exactTruePositiveShiftUnderPrevalenceSwaps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:31:03.914845+00:00
-- url     : https://prove2.me/submissions/3eab123c-b959-4f16-8c72-d25aa64030ed

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice

theorem solution
    (a b c d B delta : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (_hB : 0 ≤ B) :
    (∃ u v w z : ℤ,
      0 ≤ u ∧ u ≤ b ∧ 0 ≤ v ∧ v ≤ a ∧
      0 ≤ w ∧ w ≤ d ∧ 0 ≤ z ∧ z ≤ c ∧
      u+w = v+z ∧ v+z ≤ B ∧ delta = u-v) ↔
    -(min B (min a d)) ≤ delta ∧ delta ≤ min B (min b c) := by
  constructor
  · rintro ⟨u, v, w, z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    constructor
    · rw [neg_le]
      simp only [le_min_iff]
      omega
    · simp only [le_min_iff]
      omega
  · rintro ⟨h1, h2⟩
    simp only [le_min_iff] at h2
    have h1' : -delta ≤ min B (min a d) := by linarith
    simp only [le_min_iff] at h1'
    by_cases h : 0 ≤ delta
    · exact ⟨delta, 0, 0, delta, h, h2.2.1, le_refl _, ha, le_refl _, hd, h, h2.2.2, by ring, by simpa using h2.1, by ring⟩
    · replace h : delta < 0 := not_le.mp h
      exact ⟨0, -delta, -delta, 0, le_refl _, hb, by omega, h1'.2.1, by omega, h1'.2.2, le_refl _, hc, by ring, by simpa using h1'.1, by ring⟩
