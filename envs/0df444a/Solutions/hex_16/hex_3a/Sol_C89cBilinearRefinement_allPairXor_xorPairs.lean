-- Prove2me | solution 1 for C89cBilinearRefinement.allPairXor_xorPairs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:23:05.432817+00:00
-- url     : https://prove2.me/submissions/6ada42f0-ccc0-4438-81f0-b091ae53dcc4

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ (ps1 ps2 : List (Bool × Bool)) (c1 c2 : Bool),
      ps1.length = ps2.length →
      allPairXor c1 ps1 = true →
      allPairXor c2 ps2 = true →
      allPairXor (xor c1 c2) (xorPairs ps1 ps2) = true := by
  intro ps1
  induction ps1 with
  | nil => intro ps2 c1 c2 _ _ _; cases ps2 <;> simp [allPairXor, xorPairs]
  | cons p r ih =>
    intro ps2 c1 c2 h h1 h2
    cases ps2 with
    | nil => simp at h
    | cons q s =>
      obtain ⟨a1, b1⟩ := p
      obtain ⟨a2, b2⟩ := q
      simp only [allPairXor, xorPairs, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
      refine ⟨?_, ih s c1 c2 (by simpa using h) h1.2 h2.2⟩
      rw [← h1.1, ← h2.1]
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
