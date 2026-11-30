-- Prove2me | solution 1 for Kyprianou.Ch05.creepingAddGraphNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:57:53.670461+00:00
-- url     : https://prove2.me/submissions/03c41e28-c0f1-4c3f-b2df-f280f4078617

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
/-- Tonelli interchanges the two integrals, and each first-variable section is an atomless singleton. -/
theorem solution (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ v : ℝ, U {v} = 0) (x : ℝ) :
    (∫⁻ v, ∫⁻ j, (if v + j = x then (1 : ℝ≥0∞) else 0) ∂Pi ∂U) = 0 := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      if z.1 + z.2 = x then (1 : ℝ≥0∞) else 0) := by
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const)
      measurable_const measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ = ∫⁻ _j : ℝ, (0 : ℝ≥0∞) ∂Pi := by
      apply lintegral_congr
      intro j
      have he : (fun v : ℝ => if v + j = x then (1 : ℝ≥0∞) else 0) =
          ({x - j} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext v
        by_cases hv : v + j = x
        · have hv' : v = x - j := by linarith
          simp [hv, hv']
        · have hv' : v ≠ x - j := by
            intro heq
            apply hv
            linarith
          simp [hv, hv']
      rw [he, lintegral_indicator (measurableSet_singleton (x - j))]
      simp [hU]

    _ = 0 := lintegral_zero
