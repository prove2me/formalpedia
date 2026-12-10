-- Prove2me | solution 1 for Mata2024.Bridges.concaveClineFromMixedDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:13.99177+00:00
-- url     : https://prove2.me/submissions/7a5701c5-5a8e-4593-91b6-46ae293ac1b0

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (β : ℝ)
    (hd : Antitone d) (hb : ∀ x, 1 ≤ d x ∧ d x ≤ β)
    (hf : Continuous f) (hD : ∀ x ≠ 0, HasDerivAt f (d x) x)
    (hC : ContinuousOn d (Ioi 0)) :
    Slopes f β ∧ ConcaveOn ℝ univ f ∧ Cline1 f d := by
  have hI (x y : ℝ) : IntervalIntegrable d volume x y :=
    (hd.antitoneOn _).intervalIntegrable
  have hPrim (x y : ℝ) (hxy : x ≤ y) : f y-f x = ∫ u in x..y, d u := by
    have H (a b : ℝ) (hab : a ≤ b) (hAB : b ≤ 0 ∨ 0 ≤ a) :
        f b-f a = ∫ u in a..b, d u := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn ?_ (hI a b)
      intro u hu
      apply hD
      rcases hAB with h|h
      · exact (hu.2.trans_le h).ne
      · exact (h.trans_lt hu.1).ne'
    by_cases h : y ≤ 0
    · exact H x y hxy (Or.inl h)
    by_cases h' : 0 ≤ x
    · exact H x y hxy (Or.inr h')
    have A := H x 0 (le_of_not_ge h') (Or.inl le_rfl)
    have B := H 0 y (le_of_not_ge h) (Or.inr le_rfl)
    linarith [intervalIntegral.integral_add_adjacent_intervals (hI x 0) (hI 0 y)]
  have hLoHi (x y : ℝ) (hxy : x ≤ y) :
      (y-x)*d y ≤ f y-f x ∧ f y-f x ≤ (y-x)*d x := by
    rw [hPrim x y hxy]
    constructor
    · have h := intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hI x y)
        (fun u hu => hd hu.2)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    · have h := intervalIntegral.integral_mono_on hxy (hI x y) intervalIntegrable_const
        (fun u hu => hd hu.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have hS : Slopes f β := by
    intro x y hxy
    have H := hLoHi x y hxy
    have hh : y-x ≤ (y-x)*d y := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb y).1 (sub_nonneg.mpr hxy)
    exact ⟨hh.trans H.1,
      H.2.trans ((mul_le_mul_of_nonneg_left (hb x).2 (sub_nonneg.mpr hxy)).trans_eq (mul_comm _ _))⟩
  refine ⟨hS,?_,hf,hC,fun x hx => hD x hx.ne',?_⟩
  · refine concaveOn_of_slope_anti_adjacent (convex_univ) (fun {x y z} _ _ hxy hyz => ?_)
    have H₁ := (hLoHi x y hxy.le).1
    have H₂ := (hLoHi y z hyz.le).2
    exact ((div_le_iff₀ (sub_pos.mpr hyz)).mpr (by simpa only [mul_comm] using H₂)).trans
      ((le_div_iff₀ (sub_pos.mpr hxy)).mpr (by simpa only [mul_comm] using H₁))
  · refine ⟨β,|f 0|+1,(zero_lt_one.trans_le ((hb 0).1.trans (hb 0).2)),by positivity,?_⟩
    intro x
    have hβ : 0 ≤ β := (zero_le_one.trans ((hb 0).1.trans (hb 0).2))
    have h : |f x-f 0| ≤ β*|x| := by
      rcases le_total 0 x with hx|hx
      · have H := hS 0 x hx
        rw [abs_of_nonneg hx,abs_of_nonneg (by linarith [H.1])]
        simpa only [sub_zero] using H.2
      · have H := hS x 0 hx
        rw [abs_of_nonpos hx,abs_of_nonpos (by linarith [H.1])]
        linarith [H.2]
    have H := abs_add_le (f x-f 0) (f 0)
    rw [sub_add_cancel] at H
    linarith
