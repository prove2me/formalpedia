-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingIntegralBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:06.333363+00:00
-- url     : https://prove2.me/submissions/2fbfab5c-4bc8-4d9c-959a-765fc78f38ce

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (T h M : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (F : ℝ → ℝ) (hI : ∀ a b, IntervalIntegrable F volume a b)
    (hF : ∀ s ∈ Icc 0 (T+h), 0 ≤ F s ∧ F s ≤ M) :
    (∫ s in (0:ℝ)..T, (F (s+h)-F s)) ≤ h*M := by
  have hshift : IntervalIntegrable (fun s => F (s+h)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_right] using (hI h (T+h)).comp_add_right h
  rw [intervalIntegral.integral_sub hshift (hI _ _),intervalIntegral.integral_comp_add_right,
    zero_add]
  have hbalance : ((∫ s in h..(T+h), F s) - ∫ s in (0:ℝ)..T, F s) =
      ((∫ s in T..(T+h), F s) - ∫ s in (0:ℝ)..h, F s) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hI 0 h) (hI h (T+h)),
      intervalIntegral.integral_add_adjacent_intervals (hI 0 T) (hI T (T+h))]
  rw [hbalance]
  have hleft : 0 ≤ (∫ s in (0:ℝ)..h, F s) :=
    intervalIntegral.integral_nonneg hh (fun s hs => (hF s ⟨hs.1,by linarith [hs.2]⟩).1)
  have hright : (∫ s in T..(T+h), F s) ≤ h*M := by
    have H := intervalIntegral.integral_mono_on (by linarith : T ≤ T+h) (hI _ _)
      intervalIntegrable_const (fun s hs => (hF s ⟨hT.trans hs.1,hs.2⟩).2)
    calc
      _ ≤ ∫ s in T..(T+h), M := H
      _ = _ := by simp [intervalIntegral.integral_const, add_sub_cancel_left]
  linarith
