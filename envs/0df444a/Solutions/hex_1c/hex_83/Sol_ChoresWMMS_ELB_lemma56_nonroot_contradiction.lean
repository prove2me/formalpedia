-- Prove2me | solution 1 for ChoresWMMS.ELB.lemma56_nonroot_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:05:12.092295+00:00
-- url     : https://prove2.me/submissions/ebd78462-2b7d-41a0-b028-3a660e2caf32

import Mathlib

theorem solution (t : ℕ) (τ χ Wi ni nj : ℝ) (ht : 0 < t) (hχ : 0 < χ) (hW : 0 < Wi)
    (hni : 1 < ni) (hnj : 0 < nj) (hsmall : τ < 1 / (χ * Wi)) :
    τ * (χ * Wi / nj) < 1 / nj ∧
    τ * ((t : ℝ) * χ * Wi) < t ∧
    (t : ℝ) < 2 - 1 / ni + ((t : ℝ) - 1) ∧
    τ * ((t : ℝ) * χ * Wi) < 2 - 1 / ni + ((t : ℝ) - 1) := by
  have hcw : 0 < χ * Wi := mul_pos hχ hW
  have h1 : τ * (χ * Wi) < 1 := by
    rw [lt_div_iff₀ hcw] at hsmall; linarith
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hA : τ * (χ * Wi / nj) < 1 / nj := by
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hnj]; exact h1
  have hB : τ * ((t : ℝ) * χ * Wi) < t := by
    have : τ * ((t : ℝ) * χ * Wi) = t * (τ * (χ * Wi)) := by ring
    rw [this]; nlinarith
  have hC : (t : ℝ) < 2 - 1 / ni + ((t : ℝ) - 1) := by
    have : 1 / ni < 1 := by rw [div_lt_one (by linarith)]; exact hni
    linarith
  exact ⟨hA, hB, hC, hB.trans hC⟩
