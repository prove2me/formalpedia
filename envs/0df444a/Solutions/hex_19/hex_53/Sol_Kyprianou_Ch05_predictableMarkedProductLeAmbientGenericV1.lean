-- Prove2me | solution 1 for Kyprianou.Ch05.predictableMarkedProductLeAmbientGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:43.997861+00:00
-- url     : https://prove2.me/submissions/dc2ade97-9e1f-40fe-8b4a-40537ce0b8dc

import Theorems.hex_8b.hex_ad.Thm_AvramDividend_Classical_ripple_predictable_le_ambient_product
import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Generic mark-space extension: predictableMarkedProductLeAmbient. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) :
    F.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((NNReal × Omega) × E)) := by
  have hPred := AvramDividend.Classical.ripple_predictable_le_ambient_product F
  have hfst : @Measurable ((NNReal × Omega) × E) (NNReal × Omega)
      inferInstance F.predictable Prod.fst :=
    fun S hS => (hPred S hS).preimage measurable_fst
  have hpair : @Measurable ((NNReal × Omega) × E) ((NNReal × Omega) × E)
      inferInstance (F.predictable.prod inferInstance) (fun z => (z.1, z.2)) :=
    hfst.prodMk measurable_snd
  intro S hS
  simpa using hpair hS
