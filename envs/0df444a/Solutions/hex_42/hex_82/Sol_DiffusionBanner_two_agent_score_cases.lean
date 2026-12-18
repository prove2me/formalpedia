-- Prove2me | solution 1 for DiffusionBanner.two_agent_score_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:29:27.801098+00:00
-- url     : https://prove2.me/submissions/9d6d4079-d0a9-456f-973e-a026008f06cb

import Definitions.hex_e9.hex_4a.Def_DiffusionBanner_TwoAgentScore

open DiffusionBanner

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b₁ b₂ : ℝ) (s12 s1 : E) (hb₂ : 0 ≤ b₂) (hle : b₂ ≤ b₁) (hpos : 0 < b₁ + b₂) :
    (b₁ = b₂ →
        twoAgentNormalizedBid b₁ b₂ = 1 / 2 ∧ twoAgentWeight b₁ b₂ = 0 ∧
          twoAgentCompositeScore b₁ b₂ s12 s1 = s12) ∧
      (twoAgentNormalizedBid b₁ b₂ = 1 →
        twoAgentWeight b₁ b₂ = 1 ∧ twoAgentCompositeScore b₁ b₂ s12 s1 = s1)  := by
  constructor
  · intro he
    have hn : twoAgentNormalizedBid b₁ b₂ = 1 / 2 := by
      unfold twoAgentNormalizedBid
      field_simp [ne_of_gt hpos]
      linarith
    have hw : twoAgentWeight b₁ b₂ = 0 := by norm_num [twoAgentWeight, hn]
    exact ⟨hn, hw, by simp [twoAgentCompositeScore, hw]⟩
  · intro hn
    have hw : twoAgentWeight b₁ b₂ = 1 := by norm_num [twoAgentWeight, hn]
    exact ⟨hw, by simp [twoAgentCompositeScore, hw]⟩
