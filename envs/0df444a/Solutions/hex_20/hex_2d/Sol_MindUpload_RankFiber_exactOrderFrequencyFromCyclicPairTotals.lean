-- Prove2me | solution 1 for MindUpload.RankFiber.exactOrderFrequencyFromCyclicPairTotals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T08:52:11.644062+00:00
-- url     : https://prove2.me/submissions/68ea135c-3188-4f4f-b1aa-0cbfba158b49

import Mathlib.Tactic.Ring

theorem solution (n a b c t : ℤ) :
    let k := a+b+c-n
    (∃ sA sB sC dA dB : ℤ,
      0 ≤ sA ∧ 0 ≤ sB ∧ 0 ≤ sC ∧ 0 ≤ dA ∧ 0 ≤ dB ∧ 0 ≤ t ∧
      sA+sB+sC+dA+dB+t = n ∧
      sA+dB+t = a ∧ sB+dA+t = b ∧ sC+dA+dB = c) ↔
    max 0 (k-c) ≤ t ∧ t ≤ k-max 0 (k-a)-max 0 (k-b) := by
  intro k
  constructor
  · rintro ⟨sA, sB, sC, dA, dB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only [k]
    omega
  · intro h
    obtain ⟨h1, h2⟩ := h
    simp only [k] at h1 h2
    refine ⟨a - (a+b+c-n-t-max 0 (a+b+c-n-a)) - t, b - max 0 (a+b+c-n-a) - t, c - (a+b+c-n-t), max 0 (a+b+c-n-a), a+b+c-n-t-max 0 (a+b+c-n-a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
