-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonStripMeasurableAmbientV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:40:57.911492+00:00
-- url     : https://prove2.me/submissions/1ab41c0c-c8a4-485f-b458-2e1613c4fe37

import Mathlib
import Theorems.hex_89.hex_42.Thm_Kyprianou_Ch05_pointFamilyRegionLintegralMeasurableV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (s t : ℝ) :
    Measurable (fun w => (∫⁻ z in Ioc s t ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal) := by
  have hm := pointFamilyRegionLintegralMeasurableV1 ((volume : Measure ℝ).prod Pi)
    K Z (Ioc s t ×ˢ ({y : E | 0 < q y})) (measurableSet_Ioc.prod (measurableSet_lt (measurable_const : Measurable (fun _ : E => (0 : ℝ))) hq))
    (fun z => ENNReal.ofReal (q z.2)) (ENNReal.measurable_ofReal.comp (hq.comp measurable_snd))
  exact ENNReal.measurable_toReal.comp (hm.mono
    (prmEvalSigma_le hd.measurable_count hd.measurable_point _) le_rfl)
