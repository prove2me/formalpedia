-- Prove2me | solution 1 for Auto.ennreal_chain_rpow_mono_two
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:01:32.569405+00:00
-- url     : https://prove2.me/submissions/f899855c-631b-4ddb-b06a-34bf61db9fb3

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

lemma lp_mono_aux {J : ℕ} (d : Fin J → ℝ)
    (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 2 ≤ r) :
    (∑ i, d i ^ r) ^ (1 / r) ≤
      (∑ i, d i ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) := by
  set S := ∑ i, d i ^ (2 : ℕ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set t := S ^ (1 / (2 : ℝ)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hS0 _
  have ht2 : t ^ (2 : ℝ) = S := by rw [ht, ← Real.rpow_mul hS0]; norm_num
  have hdt : ∀ i, d i ≤ t := by
    intro i
    have h1 : d i ^ (2 : ℕ) ≤ S := Finset.single_le_sum (f := fun i => d i ^ (2 : ℕ)) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have : d i = (d i ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i)]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
  have hr0 : r ≠ 0 := by linarith
  have hpt : ∀ i, d i ^ r ≤ t ^ (r - 2) * d i ^ (2 : ℕ) := by
    intro i
    have e : d i ^ r = d i ^ (r - 2) * d i ^ (2 : ℝ) := by
      rw [← Real.rpow_add' (hd i) (by simpa using hr0)]; ring_nf
    rw [e, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hd i) (hdt i) (by linarith)) (sq_nonneg _)
  have hsum : ∑ i, d i ^ r ≤ t ^ r := by
    calc ∑ i, d i ^ r ≤ ∑ i, t ^ (r - 2) * d i ^ (2 : ℕ) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = t ^ (r - 2) * S := by rw [← Finset.mul_sum]
      _ = t ^ (r - 2) * t ^ (2 : ℝ) := by rw [ht2]
      _ = t ^ r := by
          rcases eq_or_lt_of_le ht0 with h0 | h0
          · rw [← h0, Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0), mul_zero, Real.zero_rpow hr0]
          · rw [← Real.rpow_add h0]; ring_nf
  have hpos : 0 ≤ ∑ i, d i ^ r := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hd i) _)
  calc (∑ i, d i ^ r) ^ (1 / r) ≤ (t ^ r) ^ (1 / r) := Real.rpow_le_rpow hpos hsum (by positivity)
    _ = t := by rw [← Real.rpow_mul ht0, mul_one_div_cancel hr0, Real.rpow_one]

theorem solution{B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r : ℝ} (hr : 2 ≤ r) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹ ≤
      (∑ j : Fin J,
        (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
  have hr' : 0 < r := by linarith
  have h1 : ∀ (x : B) (s : ℝ), 0 ≤ s → ((‖x‖₊ : ℝ≥0∞)) ^ s = ENNReal.ofReal (‖x‖ ^ s) := by
    intro x s hs
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
    simp
  simp only [h1 _ r hr'.le, h1 _ 2 (by norm_num)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := lp_mono_aux (fun j : Fin J => ‖a (N j.succ) - a (N j.castSucc)‖) (fun _ => norm_nonneg _) hr
  simp only [Real.rpow_two, one_div] at this ⊢
  exact this
