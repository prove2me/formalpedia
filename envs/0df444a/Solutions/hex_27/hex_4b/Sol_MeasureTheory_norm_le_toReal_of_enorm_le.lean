-- Prove2me | solution 1 for MeasureTheory.norm_le_toReal_of_enorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:16:43.642123+00:00
-- url     : https://prove2.me/submissions/ff3ca2bc-eac6-408a-a3f9-f0b97415d582

import Mathlib

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

set_option autoImplicit false

theorem solution [NormedAddCommGroup E] {r : ℝ≥0∞} (hr : r ≠ ∞) {x : E}
    (hle : ‖x‖ₑ ≤ r) :
    ‖x‖ ≤ r.toReal := by
  have h := ENNReal.toReal_mono hr hle
  rwa [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg x)] at h

