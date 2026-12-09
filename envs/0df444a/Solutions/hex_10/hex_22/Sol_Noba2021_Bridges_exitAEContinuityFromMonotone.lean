-- Prove2me | solution 1 for Noba2021.Bridges.exitAEContinuityFromMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:43.593047+00:00
-- url     : https://prove2.me/submissions/10ec697f-dfb0-41bb-9ecf-668bfc9cd232

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (u d : ℝ → ℝ) (a : ℝ)
    (hu : Monotone u) (hd : Antitone d) :
    ∀ᵐ x ∂volume.restrict (Icc 0 a),
      ContinuousWithinAt u (Icc 0 a) x ∧ ContinuousWithinAt d (Icc 0 a) x := by
  have hcU : {x | ¬ ContinuousAt u x}.Countable := hu.countable_not_continuousAt
  have hcD : {x | ¬ ContinuousAt d x}.Countable := hd.countable_not_continuousAt
  have hu' : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt u x :=
    ae_iff.mpr (hcU.measure_zero _)
  have hd' : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt d x :=
    ae_iff.mpr (hcD.measure_zero _)
  filter_upwards [ae_mono Measure.restrict_le_self hu', ae_mono Measure.restrict_le_self hd']
    with x hux hdx
  exact ⟨hux.continuousWithinAt, hdx.continuousWithinAt⟩
