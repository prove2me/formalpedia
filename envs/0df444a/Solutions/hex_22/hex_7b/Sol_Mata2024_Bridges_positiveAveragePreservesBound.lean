-- Prove2me | solution 1 for Mata2024.Bridges.positiveAveragePreservesBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:11:46.768458+00:00
-- url     : https://prove2.me/submissions/0198e354-577b-4df7-9eef-230540164ac7

import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ→ℝ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ y, ‖f y‖≤C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ x, ‖(∫ s in ε..2*ε,f (x+s))/ε‖ ≤ C := by
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict (Ioc ε (2*ε)) : Measure ℝ)
  obtain ⟨hP,hμ,hInt,hAvg⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hP
  intro x
  rw [← hAvg]
  have H := norm_integral_le_of_norm_le
    (integrable_const C : Integrable (fun _ : ℝ => C) μ) (ae_of_all _ (fun s => hB (x+s)))
  simpa only [integral_const,probReal_univ,one_smul] using H
