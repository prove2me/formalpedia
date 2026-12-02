-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureMapCompV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:07:03.435612+00:00
-- url     : https://prove2.me/submissions/b9bd5a24-da84-4e51-9b23-782bab15ab73

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α β γ : Type) [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (f : α → β) (g : β → γ) (hf : Measurable f) (hg : Measurable g) :
    Measure.map (g ∘ f) μ = Measure.map g (Measure.map f μ) := by
  exact (Measure.map_map hg hf).symm
