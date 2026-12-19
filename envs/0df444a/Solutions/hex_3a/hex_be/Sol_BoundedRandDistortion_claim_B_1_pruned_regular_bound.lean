-- Prove2me | solution 1 for BoundedRandDistortion.claim_B_1_pruned_regular_bound
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:03:33.2857+00:00
-- url     : https://prove2.me/submissions/edac11db-0a2d-4552-9850-a9122e3624db

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

open BoundedRandDistortion

private theorem log_bounds (k : ℕ) (hk : 7 ≤ k) : 0 < Lk k ∧ Lk k ≤ 1 / 8 := by
  have h : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  unfold Lk
  refine ⟨div_pos (Real.log_pos (by linarith)) hp, (div_le_iff₀ hp).mpr ?_⟩
  rw [show (k : ℝ) / 4 = (k / 8 : ℝ) * 2 by ring,
    Real.log_mul (by positivity) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < (k / 8 : ℝ) by positivity),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem solution (k : ℕ) (hk : 7 ≤ k) :
    1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ)) ≤ 3 - Lk k + Lk k ^ 2 ∧
      3 - Lk k + Lk k ^ 2 ≤ 3 := by
  obtain ⟨hx, hx'⟩ := log_bounds k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set x := Lk k
  set t := 1 / 2 + 1 / 9 * x with ht
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1 - t := by linarith
  have hb : 1 / (t * (k + 1)) + 1 / (k : ℝ) / t ≤ 4 / (k : ℝ) := by
    have h₁ : 1 / (t * (k + 1)) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk']
      nlinarith [mul_nonneg (show 0 ≤ t - 1/2 by linarith) hk'.le]
    have h₂ : 1 / (k : ℝ) / t ≤ 2 / (k : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hk']
      nlinarith [mul_nonneg (show 0 ≤ t - 1/2 by linarith) hk'.le]
    have hh := add_le_add h₁ h₂
    rw [← add_div] at hh
    rw [show (2:ℝ) + 2 = 4 by norm_num] at hh
    exact hh
  have he : ((4 / k : ℝ) ^ ((1 : ℝ) / k)) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by positivity), show (4 / (k : ℝ)) = ((k : ℝ) / 4)⁻¹ from
      (inv_div _ _).symm, Real.log_inv]
    unfold x Lk
    congr 1
    ring
  have hpow : (1 / (t * (k + 1)) + 1 / (k : ℝ) / t) ^ ((1 : ℝ) / k) ≤ 1 / (1 + x) := by
    refine (Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ (1 : ℝ) / k)).trans ?_
    rw [he, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
  constructor
  · unfold lam
    have he₁ := mul_le_mul_of_nonneg_left hpow (div_pos ht0 ht1).le
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left he₁ (by norm_num : (0:ℝ) ≤ 2)) 1) ?_
    have hp : 0 < 1 + x := by positivity
    field_simp
    rw [ht]
    nlinarith [mul_nonneg hx.le (show 0 ≤ 1 / 2 - x by linarith),
      mul_nonneg (pow_nonneg hx.le 3) (show 0 ≤ 9 / 2 - x by linarith)]
  · nlinarith
