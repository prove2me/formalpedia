-- Prove2me | solution 1 for Sublemma.MO.mo_2897
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:42.025074+00:00
-- url     : https://prove2.me/submissions/b521a1db-a219-4a08-bf13-e4414ec49fb6

import Mathlib

set_option autoImplicit false

/-!
Take `a = x` real and `b = (1 + i) / (2 √3 x)` with `x = √((√3 + 1) / (2 √3))`.
The three quantities are the squared coordinates of the Bloch vector of `(a, b)`,
here `(1, 1, 1) / √3`, so each equals `1 / 3`, and `|a|² + |b|² = 1`.
-/

theorem solution :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq (star a*b + star b*a) = 1/3 ∧
      Complex.normSq (star a*a - star b*b) = 1/3 ∧
      Complex.normSq (star a*b - star b*a) = 1/3 := by
  obtain ⟨s, hspos, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 3 :=
    ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨x, hxpos, hx2⟩ : ∃ x : ℝ, 0 < x ∧ x ^ 2 = (s + 1) / (2 * s) :=
    ⟨Real.sqrt ((s + 1) / (2 * s)), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  refine ⟨(x : ℂ), ⟨1 / (2 * s * x), 1 / (2 * s * x)⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    field_simp <;> ring_nf
  all_goals
    have h3 : s ^ 3 = 3 * s := by rw [pow_succ, hs2]
    have h4 : s ^ 4 = 9 := by nlinarith [hs2]
    have h5 : s ^ 5 = 9 * s := by rw [pow_succ, h4]
    have h6 : s ^ 6 = 27 := by nlinarith [hs2, h4]
    have h7 : s ^ 7 = 27 * s := by rw [pow_succ, h6]
    have h8 : s ^ 8 = 81 := by nlinarith [hs2, h4]
    have hs0 : s ≠ 0 := hspos.ne'
    try rw [show x ^ 8 = (x ^ 2) ^ 4 by ring]
    try rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
    rw [hx2]
    field_simp
    ring_nf
    try simp only [hs2, h3, h4, h5, h6, h7, h8]
    try ring_nf
    try nlinarith [hs2, hspos]
