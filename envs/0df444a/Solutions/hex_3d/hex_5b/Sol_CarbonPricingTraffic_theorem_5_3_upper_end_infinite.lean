-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_3_upper_end_infinite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:28:57.903485+00:00
-- url     : https://prove2.me/submissions/53220edc-acc8-490c-a80b-05d280069be9

import Mathlib

theorem solution {X : Type} (WE : ℝ → Set X) (G : X → ℝ)
    (B Bmin lthr : ℝ) (hne : ∀ l, 0 ≤ l → (WE l).Nonempty)
    (hthr : ∀ l, lthr ≤ l → ∀ x ∈ WE l, G x = Bmin) (hB : Bmin ≤ B) :
    ¬ BddAbove {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} ↔ B = Bmin := by
  constructor
  · intro hub
    by_contra hne'
    have hlt : Bmin < B := lt_of_le_of_ne hB (Ne.symm hne')
    apply hub
    refine ⟨lthr, fun l ⟨_, x, hx, hBx⟩ => ?_⟩
    by_contra h
    push Not at h
    have := hthr l h.le x hx
    linarith
  · intro hEq
    rintro ⟨M, hM⟩
    set l := max (max lthr 0) M + 1 with hl
    have hl0 : 0 ≤ l := by
      have := le_max_right lthr 0
      have := le_max_left (max lthr 0) M
      linarith
    obtain ⟨x, hx⟩ := hne l hl0
    have hthrl : lthr ≤ l := by
      have := le_max_left lthr 0
      have := le_max_left (max lthr 0) M
      linarith
    have hGx := hthr l hthrl x hx
    have hmem : l ∈ {l : ℝ | 0 ≤ l ∧ ∃ x ∈ WE l, B ≤ G x} := ⟨hl0, x, hx, by rw [hGx, hEq]⟩
    have := hM hmem
    have := le_max_right (max lthr 0) M
    linarith
