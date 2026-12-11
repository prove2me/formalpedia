-- Prove2me | solution 1 for MindUpload.DriftProbe.exactAlternatingProbeDriftRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:42:14.982861+00:00
-- url     : https://prove2.me/submissions/45bf2bcc-0105-40f7-ab7a-0b48cdaa4204

import Mathlib

theorem solution (u m v R a : ℤ) :
    (∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ, a₂ = a ∧
      a₁+b₁ = u ∧ b₂-a₂ = m ∧ a₃+b₃ = v ∧
      |a₂-a₁|+|b₂-b₁|+|a₃-a₂|+|b₃-b₂| ≤ R) ↔
    |u-v| ≤ R ∧ (u+v-R-2*m+3)/4 ≤ a ∧ a ≤ (u+v+R-2*m)/4 := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, a₃, b₃, rfl, h1, h2, h3, h4⟩
    have e1 := abs_nonneg (a₂-a₁)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le] at *
      rcases abs_cases (a₂-a₁) with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases abs_cases (b₂-b₁) with ⟨x2,_⟩|⟨x2,_⟩ <;> rcases abs_cases (a₃-a₂) with ⟨x3,_⟩|⟨x3,_⟩ <;> rcases abs_cases (b₃-b₂) with ⟨x4,_⟩|⟨x4,_⟩ <;> constructor <;> omega
    · rcases abs_cases (a₂-a₁) with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases abs_cases (b₂-b₁) with ⟨x2,_⟩|⟨x2,_⟩ <;> rcases abs_cases (a₃-a₂) with ⟨x3,_⟩|⟨x3,_⟩ <;> rcases abs_cases (b₃-b₂) with ⟨x4,_⟩|⟨x4,_⟩ <;> omega
    · rcases abs_cases (a₂-a₁) with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases abs_cases (b₂-b₁) with ⟨x2,_⟩|⟨x2,_⟩ <;> rcases abs_cases (a₃-a₂) with ⟨x3,_⟩|⟨x3,_⟩ <;> rcases abs_cases (b₃-b₂) with ⟨x4,_⟩|⟨x4,_⟩ <;> omega
  · rintro ⟨h1, h2, h3⟩
    rw [abs_le] at h1
    refine ⟨a, u-a, a, m+a, a, v-a, rfl, by ring, by ring, by ring, ?_⟩
    rcases abs_cases (a-a) with ⟨x1,_⟩|⟨x1,_⟩ <;> rcases abs_cases (m+a-(u-a)) with ⟨x2,_⟩|⟨x2,_⟩ <;> rcases abs_cases (a-a) with ⟨x3,_⟩|⟨x3,_⟩ <;> rcases abs_cases (v-a-(m+a)) with ⟨x4,_⟩|⟨x4,_⟩ <;> omega
