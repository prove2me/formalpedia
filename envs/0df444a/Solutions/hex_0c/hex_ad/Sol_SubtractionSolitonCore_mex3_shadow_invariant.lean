-- Prove2me | solution 1 for SubtractionSolitonCore.mex3_shadow_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:51:07.885385+00:00
-- url     : https://prove2.me/submissions/dd9c19f3-6a7b-4c22-9373-2fb5dce4bc73

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (a b w : Nat) (h : w ≠ mex2 a b) :
    mex3 a b w = mex2 a b := by
  unfold mex3 mex2 at *
  by_cases h0 : a ≠ 0 ∧ b ≠ 0
  · simp [h0] at h ⊢
    intro hw; exact absurd hw h
  · by_cases h1 : a ≠ 1 ∧ b ≠ 1
    · simp [h0, h1] at h ⊢
      have hw : w ≠ 1 := h
      have : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ w ≠ 0) := fun x => h0 ⟨x.1, x.2.1⟩
      simp [this, h1.1, h1.2, hw]
    · simp [h0, h1] at h ⊢
      have : ¬ (a ≠ 0 ∧ b ≠ 0 ∧ w ≠ 0) := fun x => h0 ⟨x.1, x.2.1⟩
      have h1 : ¬ (a ≠ 1 ∧ b ≠ 1 ∧ w ≠ 1) := fun x => h1 ⟨x.1, x.2.1⟩
      simp [this, h1]
      by_cases a2 : a = 2 <;> by_cases b2 : b = 2 <;> simp_all
