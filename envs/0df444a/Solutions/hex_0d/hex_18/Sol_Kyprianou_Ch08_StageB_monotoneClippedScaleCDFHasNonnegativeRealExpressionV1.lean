-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.monotoneClippedScaleCDFHasNonnegativeRealExpressionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:04:49.176898+00:00
-- url     : https://prove2.me/submissions/ca0a16bc-5c65-425a-a47e-b0165680c213

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (hWc : ContinuousOn W (Ici (0 : ℝ)))
    (hWm : MonotoneOn W (Ici (0 : ℝ))) (h0 : 0 ≤ W 0)
    (hWp : ∀ t > 0, 0 < W t) (a x C : ℝ) (hx : 0 ≤ x) (hC : 0 < C) :
    let F := fun y : ℝ => C*W y - (∫ t in (0 : ℝ)..(max (y-x) 0), W t)
    MonotoneOn (fun y => ENNReal.ofReal (F y)) (Icc (0 : ℝ) a) →
    ∀ y ∈ Icc (0 : ℝ) a, 0 ≤ F y := by
  intro F hmono y hy
  rcases hy.1.eq_or_lt with hz | hypos
  · subst y
    have hclip : max ((0 : ℝ)-x) 0 = 0 := max_eq_right (by linarith)
    simp only [F,hclip,intervalIntegral.integral_same,sub_zero]
    exact mul_nonneg hC.le h0
  let v := min y (C/2)
  let b := max (v-x) 0
  have hv : 0 < v := lt_min hypos (by linarith)
  have hvy : v ≤ y := min_le_left _ _
  have hvC : v < C := (min_le_right _ _).trans_lt (by linarith)
  have hb : 0 ≤ b := le_max_right _ _
  have hbv : b ≤ v := max_le (sub_le_self _ hx) hv.le
  have hI : IntervalIntegrable W volume 0 b :=
    ContinuousOn.intervalIntegrable_of_Icc hb (hWc.mono (fun _ hz => hz.1))
  have hJ : (∫ t in (0 : ℝ)..b, W t) ≤ v*W v := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..b, W v := intervalIntegral.integral_mono_on hb hI
        (intervalIntegrable_const) (fun t ht => hWm ht.1 hv.le (ht.2.trans hbv))
      _ = b*W v := by simp [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ v*W v := mul_le_mul_of_nonneg_right hbv (hWp v hv).le
  have hFv : 0 < F v := by
    change 0 < C*W v-(∫ t in (0 : ℝ)..b, W t)
    nlinarith [mul_pos (sub_pos.mpr hvC) (hWp v hv)]
  have hE : ENNReal.ofReal (F v) ≤ ENNReal.ofReal (F y) :=
    hmono ⟨hv.le, hvy.trans hy.2⟩ hy hvy
  exact le_of_lt (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hFv).trans_le hE))
