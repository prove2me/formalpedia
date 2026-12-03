-- Prove2me | solution 1 for APFPaper5.K1.Foundation.no_mark_between_in_span
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:50:50.899011+00:00
-- url     : https://prove2.me/submissions/4b219a20-507a-4d55-b68d-a2b60b24358a

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem no_mark_between_in_rank_two (a b : ℝ) (hsum : a + b = 1) (hunit : a * a + b * b = 1) :
    a = 0 ∨ a = 1 := by
  have hb : b = 1 - a := by linarith
  rw [hb] at hunit
  have h : a * (a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem solution (B : V → V → ℝ) (hB : IsBilinear B) (p p' q : V) (a b : ℝ)
    (hpp : B p p = 1) (hp'p' : B p' p' = 1) (hpp' : B p p' = 0) (hp'p : B p' p = 0)
    (hq : q = a • p + b • p') (hqq : B q q = 1) (hnorm : B p q + B p' q = 1) :
    B p q = 0 ∨ B p q = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hpq : B p q = a := by
    rw [hq]
    simp only [h3, h4, hpp, hpp']
    ring
  have hp'q : B p' q = b := by
    rw [hq]
    simp only [h3, h4, hp'p, hp'p']
    ring
  have hexp : B q q = a * a + b * b := by
    rw [hq]
    simp only [h1, h2, h3, h4, hpp, hp'p', hpp', hp'p]
    ring
  rw [hexp] at hqq
  rw [hpq, hp'q] at hnorm
  rw [hpq]
  exact no_mark_between_in_rank_two a b hnorm hqq
