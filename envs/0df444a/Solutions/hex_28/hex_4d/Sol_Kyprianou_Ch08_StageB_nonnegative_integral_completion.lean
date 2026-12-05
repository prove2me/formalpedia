-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegative_integral_completion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:04.752479+00:00
-- url     : https://prove2.me/submissions/c8d1a147-8422-42c0-94ea-472feef89b54

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) :
    (∫⁻ w, f w ∂P.completion) = ∫⁻ w, f w ∂P := by
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hjP : Measure.map j P.completion = P := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have hm : AEMeasurable f (Measure.map j P.completion) := hjP.symm ▸ hf
  have hE := lintegral_map' hm hj.aemeasurable
  rw [hjP] at hE
  exact hE.symm
