-- Prove2me | solution 1 for MindUpload.InterleaveSlack.exactAlternatingClockMargin
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:36:00.850048+00:00
-- url     : https://prove2.me/submissions/6cd82361-764c-4db1-b240-ce7bcd18fd73

import Mathlib.Tactic.Ring

theorem solution (a₁ a₂ a₃ b₁ b₂ L U h : ℤ) (hLU : L ≤ U) :
    let f := max (a₁-b₁) (a₂-b₂)
    let g := min (a₂-b₁) (a₃-b₂)
    (∃ d : ℤ, L ≤ d ∧ d ≤ U ∧
      a₁+h ≤ b₁+d ∧ b₁+d+h ≤ a₂ ∧
      a₂+h ≤ b₂+d ∧ b₂+d+h ≤ a₃) ↔
    h ≤ min (min (U-f) (g-L)) ((g-f)/2) := by
  dsimp only
  constructor
  · rintro ⟨d, hL, hU, h₁, h₂, h₃, h₄⟩
    omega
  · intro hgap
    refine ⟨max L (max (a₁ - b₁) (a₂ - b₂) + h), ?_⟩
    omega
