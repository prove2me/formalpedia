-- Prove2me | solution 1 for AgnosticTNS.Aux.T48.realisable_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:55.22518+00:00
-- url     : https://prove2.me/submissions/221d6a35-e3bf-4db0-acaf-618dc7ad6759

import Mathlib

theorem solution (L : ℕ) (hL : 1 ≤ L) (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    (∀ t : ℕ, t ≤ L → 1 / 2 ≤ 1 - 2 * t * (ε ^ 2 / (128 * L))) ∧
    ((L + 1 : ℝ) * (δ / (2 * L)) ≤ δ) ∧
    (∀ (d r a q : ℕ), r ≤ d ^ q → r * d ^ a ≤ d ^ (a + q)) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨fun t ht => ?_, ?_, fun d r a q h => ?_⟩
  · have ht' : (t : ℝ) ≤ L := by exact_mod_cast ht
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have h1 : 2 * t * (ε ^ 2 / (128 * L)) ≤ 1 / 64 := by
      rw [show 2 * (t : ℝ) * (ε ^ 2 / (128 * L)) = (t / L) * ε ^ 2 / 64 by field_simp; ring]
      have : (t : ℝ) / L ≤ 1 := by rw [div_le_one (by linarith)]; exact ht'
      have h0 : 0 ≤ (t : ℝ) / L := by positivity
      have : (t : ℝ) / L * ε ^ 2 ≤ 1 := by nlinarith
      linarith
    linarith
  · rw [show (L + 1 : ℝ) * (δ / (2 * L)) = δ * ((L + 1) / (2 * L)) by ring]
    have : ((L : ℝ) + 1) / (2 * L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  · calc r * d ^ a ≤ d ^ q * d ^ a := Nat.mul_le_mul_right _ h
      _ = d ^ (a + q) := by rw [← pow_add, add_comm]
