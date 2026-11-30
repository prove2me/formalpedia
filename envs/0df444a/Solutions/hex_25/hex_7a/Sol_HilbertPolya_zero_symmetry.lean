-- Prove2me | solution 1 for HilbertPolya.zero_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T06:28:33.165479+00:00
-- url     : https://prove2.me/submissions/bce5e035-2099-43c6-8557-9537b7ac466e

import Mathlib.NumberTheory.LSeries.RiemannZeta

theorem solution :
    ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → (riemannZeta s = 0 ↔ riemannZeta (1 - s) = 0) := by
  have reflect_zero (z : ℂ) (hz : 0 < z.re ∧ z.re < 1) (hzero : riemannZeta z = 0) :
      riemannZeta (1 - z) = 0 := by
    have hneg (n : ℕ) : z ≠ -(n : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hpos := hz.1
      rw [hre] at hpos
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hpos
    have hone : z ≠ 1 := by
      intro h
      simpa [h] using hz.2
    rw [riemannZeta_one_sub hneg hone, hzero, mul_zero]
  intro s hs
  refine ⟨reflect_zero s hs, ?_⟩
  intro hzero
  have h_reflect : 0 < (1 - s).re ∧ (1 - s).re < 1 := by
    simpa only [Complex.sub_re, Complex.one_re] using
      And.intro (sub_pos.mpr hs.2) (sub_lt_self (1 : ℝ) hs.1)
  simpa only [sub_sub_cancel] using reflect_zero (1 - s) h_reflect hzero
