-- Prove2me | solution 1 for PathoSubgrad.Circle.lemma_7_eq6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:39.087364+00:00
-- url     : https://prove2.me/submissions/83227e24-28f1-49b9-911f-43e841e5fcdb

import Mathlib
import Definitions.hex_0c.hex_4b.Def_PathoSubgrad_Circle_Setting
import Definitions.hex_e2.hex_ca.Def_PathoSubgrad_Circle_Construction

open PathoSubgrad.Circle
open NormedSpace (norm_normalize norm_smul_normalize)
open NormedSpace renaming normalize → radial

private lemma radius_lower_bound (i : ℕ) (hi : 3 ≤ i) : 2 / 3 ≤ ‖xs i‖ := by
  have hu : ‖(!₂[Real.cos (theta i), Real.sin (theta i)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hi' : (3 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : (-1 : ℝ) ≤ (-1 : ℝ) ^ i := (abs_le.mp (abs_neg_one_pow i).le).1
  have hq : -(1 / 3 : ℝ) ≤ (-1 : ℝ) ^ i / i := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < i)).2
    linarith
  rw [xs, norm_smul, Real.norm_eq_abs, hu, mul_one]
  exact le_trans (by linarith : 2 / 3 ≤ 1 + (-1 : ℝ) ^ i / i) (le_abs_self _)

private lemma radial_estimate (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ * ‖radial x - radial y‖ ≤ 2 * ‖x - y‖ := by
  have hy : ‖radial y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    · exact (norm_normalize h).le
  have herr : ‖y - ‖x‖ • radial y‖ ≤ ‖x - y‖ := by
    calc
      _ = ‖(‖y‖ - ‖x‖) • radial y‖ := by rw [sub_smul, norm_smul_normalize]
      _ ≤ |‖y‖ - ‖x‖| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hy
      _ ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  calc
    _ = ‖x - ‖x‖ • radial y‖ := by
      rw [← norm_smul_of_nonneg (norm_nonneg x), smul_sub, norm_smul_normalize]
    _ ≤ ‖x - y‖ + ‖y - ‖x‖ • radial y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖x - y‖ := by rw [two_mul]; exact add_le_add le_rfl herr

theorem solution : ∃ N : ℕ, ∀ i ≥ N, ∀ y : EuclideanSpace ℝ (Fin 2),
    dist (xs i) y ≤ (2 : ℝ) ^ (1 - (i : ℤ)) →
    ‖‖xs i‖⁻¹ • xs i - ‖y‖⁻¹ • y‖ ≤ 3 * dist (xs i) y := by
  refine ⟨3, ?_⟩
  intro i hi y _
  rw [dist_eq_norm]
  change ‖radial (xs i) - radial y‖ ≤ 3 * ‖xs i - y‖
  have h := mul_le_mul_of_nonneg_right (radius_lower_bound i hi)
    (norm_nonneg (radial (xs i) - radial y))
  linarith only [h.trans (radial_estimate (xs i) y)]
