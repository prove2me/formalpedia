-- Prove2me | solution 1 for Aliev2026.wild_nowhere_continuous
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:16:29.755518+00:00
-- url     : https://prove2.me/submissions/f1b03aea-42b5-4c40-a18d-4da83e03cbdb

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
open Aliev2026

theorem solution (D : Derivation ℚ ℝ ℝ) (hD : D ≠ 0) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    ¬ ContinuousAt (fun v => c * D v ^ 2) u := by
  intro hcont
  obtain ⟨a, ha⟩ : ∃ a, D a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext (fun x => by simpa using h x))
  have hq : ∀ q : ℚ, D (q : ℝ) = 0 := fun q => by
    have := D.map_algebraMap q
    simpa using this
  have hsmul : ∀ (n : ℕ) (x : ℝ), D ((n : ℝ) * x) = n * D x := fun n x => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hd : 0 < |D a| := abs_pos.mpr ha
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (|c|) (abs_pos.mpr hc)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * |D u| + 1) / |D a|)
  have hMd : 2 * |D u| + 1 < M * |D a| := by rwa [div_lt_iff₀ hd] at hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpos : 0 < δ / (M + 1) := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ / (M + 1) < a by linarith)
  have hh0 : 0 ≤ (M : ℝ) * (a - q) := mul_nonneg hM0 (by linarith)
  have hh1 : (M : ℝ) * (a - q) < δ := by
    have h1 : a - q < δ / (M + 1) := by linarith
    have h2 : (M : ℝ) * (a - q) ≤ (M + 1) * (a - q) := by nlinarith
    have h3 : (M + 1) * (a - q) < (M + 1) * (δ / (M + 1)) := by
      apply mul_lt_mul_of_pos_left h1; linarith
    rw [mul_div_cancel₀ _ (by linarith)] at h3
    linarith
  have hDh : D ((M : ℝ) * (a - q)) = M * D a := by
    rw [hsmul, map_sub, hq, sub_zero]
  have hdist : dist (u + (M : ℝ) * (a - q)) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh0]
    exact hh1
  have key := hball hdist
  rw [Real.dist_eq, map_add, hDh] at key
  have e : c * (D u + M * D a) ^ 2 - c * D u ^ 2 = c * (M * D a) * (2 * D u + M * D a) := by ring
  rw [e, abs_mul, abs_mul] at key
  have hMa : |(M : ℝ) * D a| = M * |D a| := by rw [abs_mul, abs_of_nonneg hM0]
  have t : (M : ℝ) * |D a| - 2 * |D u| ≤ |2 * D u + M * D a| := by
    have := abs_sub_abs_le_abs_sub ((M : ℝ) * D a) (-(2 * D u))
    rw [abs_neg, sub_neg_eq_add, hMa, abs_mul, abs_two, add_comm] at this
    exact this
  rw [hMa] at key
  have hu0 : 0 ≤ |D u| := abs_nonneg _
  have hc0 : 0 < |c| := abs_pos.mpr hc
  have h1 : 1 ≤ (M : ℝ) * |D a| := by linarith
  have h2 : 1 ≤ |2 * D u + M * D a| := by linarith
  have : |c| * 1 ≤ |c| * (M * |D a|) := mul_le_mul_of_nonneg_left h1 hc0.le
  have : |c| * (M * |D a|) * 1 ≤ |c| * (M * |D a|) * |2 * D u + M * D a| :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith


