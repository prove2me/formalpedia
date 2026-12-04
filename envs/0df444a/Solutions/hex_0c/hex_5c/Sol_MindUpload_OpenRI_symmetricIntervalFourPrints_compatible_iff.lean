-- Prove2me | solution 1 for MindUpload.OpenRI.symmetricIntervalFourPrints_compatible_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:05:27.969025+00:00
-- url     : https://prove2.me/submissions/a2d26bc5-f170-480f-87c6-7112473ba682

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace MindUpload.OpenRI

theorem symmetricIntervalFourPrints_compatible_iff
    (c₀ c₁ r₀ r₁ l₀ l₁ u₀ u₁ : ℝ)
    (hr : r₀ < r₁) (hl : l₀ < l₁) (hu : u₀ < u₁) :
    let lo := max c₀ (max (l₀ + r₀) ((l₀ + u₀) / 2))
    let hi := min c₁ (min (u₁ - r₀) (min (l₁ + r₁) ((l₁ + u₁) / 2)))
    (∃ c r : ℝ, c₀ ≤ c ∧ c < c₁ ∧ r₀ ≤ r ∧ r < r₁ ∧
      l₀ ≤ c - r ∧ c - r < l₁ ∧ u₀ ≤ c + r ∧ c + r < u₁) ↔
    lo < hi ∧ u₀ - r₁ < hi := by
  intro lo hi
  constructor
  · rintro ⟨c, r, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hlo : lo ≤ c := by
      simp only [lo, max_le_iff]
      refine ⟨h1, by linarith, by linarith⟩
    have hhi : c < hi := by
      simp only [hi, lt_min_iff]
      refine ⟨h2, by linarith, by linarith, by linarith⟩
    exact ⟨lt_of_le_of_lt hlo hhi, by linarith⟩
  · rintro ⟨H1, H2⟩
    have hA : lo ≤ max lo (u₀ - r₁) := le_max_left _ _
    have hB : u₀ - r₁ ≤ max lo (u₀ - r₁) := le_max_right _ _
    have hM : max lo (u₀ - r₁) < hi := max_lt H1 H2
    set c := (max lo (u₀ - r₁) + hi) / 2 with hc
    have hclo : lo ≤ c := by linarith
    have hcB : u₀ - r₁ < c := by linarith
    have hchi : c < hi := by linarith
    simp only [lo, max_le_iff] at hclo
    simp only [hi, lt_min_iff] at hchi
    obtain ⟨a1, a2, a3⟩ := hclo
    obtain ⟨b1, b2, b3, b4⟩ := hchi
    set A := max r₀ (u₀ - c) with hAdef
    set M := min (c - l₀) (min (u₁ - c) r₁) with hMdef
    have hA1 : r₀ ≤ A := le_max_left _ _
    have hA2 : u₀ - c ≤ A := le_max_right _ _
    have hAle : A ≤ c - l₀ := max_le (by linarith) (by linarith)
    have hAlt1 : A < u₁ - c := max_lt (by linarith) (by linarith)
    have hAlt2 : A < r₁ := max_lt hr (by linarith)
    have hM1 : M ≤ c - l₀ := min_le_left _ _
    have hM2 : M ≤ u₁ - c := le_trans (min_le_right _ _) (min_le_left _ _)
    have hM3 : M ≤ r₁ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hBM : c - l₁ < M := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    by_cases hcase : (c - l₁ + M) / 2 ≤ A
    · refine ⟨c, A, a1, b1, hA1, hAlt2, by linarith, by linarith, by linarith, by linarith⟩
    · rw [not_le] at hcase
      refine ⟨c, (c - l₁ + M) / 2, a1, b1, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
end MindUpload.OpenRI

open MindUpload.OpenRI in
theorem solution
    (c₀ c₁ r₀ r₁ l₀ l₁ u₀ u₁ : ℝ)
    (hr : r₀ < r₁) (hl : l₀ < l₁) (hu : u₀ < u₁) :
    let lo := max c₀ (max (l₀ + r₀) ((l₀ + u₀) / 2))
    let hi := min c₁ (min (u₁ - r₀) (min (l₁ + r₁) ((l₁ + u₁) / 2)))
    (∃ c r : ℝ, c₀ ≤ c ∧ c < c₁ ∧ r₀ ≤ r ∧ r < r₁ ∧
      l₀ ≤ c - r ∧ c - r < l₁ ∧ u₀ ≤ c + r ∧ c + r < u₁) ↔
    lo < hi ∧ u₀ - r₁ < hi :=
  MindUpload.OpenRI.symmetricIntervalFourPrints_compatible_iff c₀ c₁ r₀ r₁ l₀ l₁ u₀ u₁ hr hl hu
