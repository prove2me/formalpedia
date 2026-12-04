-- Prove2me | solution 1 for InfoBargaining.SellerPayoff.uniform_totalSurplus_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:10:01.533857+00:00
-- url     : https://prove2.me/submissions/d2ab587a-b0c9-4767-9d85-9a057634d69d

import Mathlib
import Definitions.hex_4f.hex_73.Def_InfoBargaining_SellerPayoff_FocalPrior_measure
import Definitions.hex_fa.hex_76.Def_InfoBargaining_SellerPayoff_totalSurplus

open MeasureTheory

namespace InfoBargaining.SellerPayoff

lemma uniform_priorMean : priorMean FocalPrior.uniform.measure = 1 / 2 := by
  simp only [priorMean, FocalPrior.measure]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp

lemma uniform_totalSurplus_eq (α c : ℝ) :
    totalSurplus FocalPrior.uniform.measure α c =
      ∫ w in (0:ℝ)..1, max (α * w + ((1 - α) / 2 - c)) 0 := by
  simp only [totalSurplus, postMeanLaw, uniform_priorMean]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [FocalPrior.measure]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  ext w
  congr 1
  ring

lemma lin_integral (α a s t : ℝ) :
    ∫ w in s..t, (α * w + a) = α * ((t ^ 2 - s ^ 2) / 2) + a * (t - s) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  simp
  ring

lemma A_formula (α c : ℝ) (hα : 0 < α) :
    (α ≤ |1 - 2 * c| → (∫ w in (0:ℝ)..1, max (α * w + ((1 - α) / 2 - c)) 0) = max (1 / 2 - c) 0) ∧
    (|1 - 2 * c| ≤ α →
      (∫ w in (0:ℝ)..1, max (α * w + ((1 - α) / 2 - c)) 0) = ((1 + α) / 2 - c) ^ 2 / (2 * α)) := by
  set a := (1 - α) / 2 - c with ha
  constructor
  · intro h
    rcases le_abs'.mp h with h | h
    · -- c ≥ (1+α)/2: integrand is 0
      have : (∫ w in (0:ℝ)..1, max (α * w + a) 0) = ∫ w in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [Set.uIcc_of_le zero_le_one] at hw
        have : α * w ≤ α := by nlinarith [hw.2]
        simp only
        rw [max_eq_right (by linarith)]
      rw [this]; simp; linarith
    · -- c ≤ (1-α)/2: integrand is linear
      have : (∫ w in (0:ℝ)..1, max (α * w + a) 0) = ∫ w in (0:ℝ)..1, (α * w + a) := by
        apply intervalIntegral.integral_congr
        intro w hw
        rw [Set.uIcc_of_le zero_le_one] at hw
        have : 0 ≤ α * w := by nlinarith [hw.1]
        simp only
        rw [max_eq_left (by linarith)]
      rw [this, lin_integral, max_eq_left (by linarith)]
      ring
  · intro h
    have h1 := (abs_le.mp h).1
    have h2 := (abs_le.mp h).2
    set w0 := -a / α with hw0
    have hw0a : α * w0 = -a := by rw [hw0]; field_simp
    have hw0l : 0 ≤ w0 := by rw [hw0]; apply div_nonneg _ hα.le; linarith
    have hw0r : w0 ≤ 1 := by rw [hw0, div_le_one hα]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := w0)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have e1 : (∫ w in (0:ℝ)..w0, max (α * w + a) 0) = ∫ w in (0:ℝ)..w0, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hw0l] at hw
      have : α * w ≤ α * w0 := by nlinarith [hw.2]
      simp only
      rw [max_eq_right (by linarith)]
    have e2 : (∫ w in w0..1, max (α * w + a) 0) = ∫ w in w0..1, (α * w + a) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hw0r] at hw
      have : α * w0 ≤ α * w := by nlinarith [hw.1]
      simp only
      rw [max_eq_left (by linarith)]
    rw [e1, e2, lin_integral]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, zero_add]
    have : (1 + α) / 2 - c = α + a := by rw [ha]; ring
    rw [this]
    field_simp
    rw [hw0]
    field_simp
    ring

end InfoBargaining.SellerPayoff

theorem solution :
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ c : ℝ,
      (α ≤ |1 - 2 * c| → InfoBargaining.SellerPayoff.totalSurplus
          InfoBargaining.SellerPayoff.FocalPrior.uniform.measure α c = max (1 / 2 - c) 0) ∧
      (|1 - 2 * c| ≤ α →
        InfoBargaining.SellerPayoff.totalSurplus
          InfoBargaining.SellerPayoff.FocalPrior.uniform.measure α c =
            ((1 + α) / 2 - c) ^ 2 / (2 * α)) := by
  intro α hα c
  rw [InfoBargaining.SellerPayoff.uniform_totalSurplus_eq]
  exact InfoBargaining.SellerPayoff.A_formula α c hα.1
