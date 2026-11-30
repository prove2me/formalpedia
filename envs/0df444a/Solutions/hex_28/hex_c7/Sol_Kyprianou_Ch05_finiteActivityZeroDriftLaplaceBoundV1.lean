-- Prove2me | solution 1 for Kyprianou.Ch05.finiteActivityZeroDriftLaplaceBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:28:32.20775+00:00
-- url     : https://prove2.me/submissions/34e03adb-2ee1-4d8c-b056-da5b1202cc7d

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet 0 0 Pi Phi)
    (hFinite : Pi (Ioi (0 : ℝ)) ≠ ⊤) (theta : ℝ) (hTheta : 0 ≤ theta) :
    Phi theta ≤ (Pi (Ioi (0 : ℝ))).toReal  := by
  let mu := Pi.restrict (Ioi (0 : ℝ))
  have : IsFiniteMeasure mu := ⟨by
    dsimp [mu]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact lt_top_iff_ne_top.mpr hFinite⟩
  have hBounds : ∀ᵐ z ∂mu, ‖1 - Real.exp (-theta*z)‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
    have hn : Real.exp (-theta*z) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hTheta) hz.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)]
    exact sub_le_self _ (Real.exp_nonneg _)
  have hi : Integrable (fun z : ℝ => 1 - Real.exp (-theta*z)) mu :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) hBounds
  rw [hTriplet.2.2.2.2 theta hTheta]
  simp only [zero_mul,zero_add]
  calc
    _ ≤ ∫ z : ℝ, (1 : ℝ) ∂mu := by
      apply integral_mono_ae hi (integrable_const 1)
      exact ae_of_all _ fun z => sub_le_self _ (Real.exp_nonneg _)
    _ = _ := by simp [mu,Measure.real]
