-- Prove2me | solution 1 for LefebvreVariations.chromatic_number_plane_at_least_4
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:00:44.707126+00:00
-- url     : https://prove2.me/submissions/35c22586-a90e-4aa4-a9b6-e0d0b3f493d3

import Mathlib

lemma fin3_third : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → d = a := by
  intro a b c d; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

lemma fin3_spindle (a b c d b' c' d' : Fin 3)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : b ≠ d) (h5 : c ≠ d)
    (h6 : a ≠ b') (h7 : a ≠ c') (h8 : b' ≠ c') (h9 : b' ≠ d') (h10 : c' ≠ d') (h11 : d ≠ d') : False :=
  h11 ((fin3_third a b c d h1 h2 h3 h4 h5).trans (fin3_third a b' c' d' h6 h7 h8 h9 h10).symm)

theorem solution :
    ∀ (col : ℝ × ℝ → Fin 3),
      ∃ p q : ℝ × ℝ, (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 ∧ col p = col q := by
  intro col
  by_contra hcon
  push_neg at hcon
  set s3 := Real.sqrt 3
  set s11 := Real.sqrt 11
  have h3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : s11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  set A : ℝ × ℝ := (0, 0)
  set D : ℝ × ℝ := (s11 / 2, 1 / 2)
  set D' : ℝ × ℝ := (s11 / 2, -(1 / 2))
  set B : ℝ × ℝ := (s11 / 4 - s3 / 12, 1 / 4 + s3 * s11 / 12)
  set C : ℝ × ℝ := (s11 / 4 + s3 / 12, 1 / 4 - s3 * s11 / 12)
  set B' : ℝ × ℝ := (s11 / 4 - s3 / 12, -(1 / 4 + s3 * s11 / 12))
  set C' : ℝ × ℝ := (s11 / 4 + s3 / 12, -(1 / 4 - s3 * s11 / 12))
  have e : ∀ p q : ℝ × ℝ, (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 → col p ≠ col q := hcon
  apply fin3_spindle (col A) (col B) (col C) (col D) (col B') (col C') (col D')
  all_goals
    apply e
    simp only [A, B, C, D, B', C', D']
    ring_nf
    try rw [h3, h11]
    try ring_nf
    try nlinarith [h3, h11]
