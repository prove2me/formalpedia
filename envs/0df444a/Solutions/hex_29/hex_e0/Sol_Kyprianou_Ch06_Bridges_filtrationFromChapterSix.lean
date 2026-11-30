-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.filtrationFromChapterSix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:43:45.157217+00:00
-- url     : https://prove2.me/submissions/ff0c5496-d041-4954-8f76-6b0d5bc3fd49

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Probability.Process.Filtration
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Package the Chapter 6 increasing sub-sigma-algebras into the Mathlib filtration and identify the two stopping-time predicates. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (F : NNReal → MeasurableSpace Ω)
    (hF : Kyprianou.Ch06.IsFiltration F) :
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      (∀ t, G t = F t) ∧
      (∀ T : Ω → WithTop NNReal, Kyprianou.Ch06.IsStopTime F T ↔ IsStoppingTime G T) := by
  let G : Filtration NNReal (inferInstance : MeasurableSpace Ω) := ⟨F,hF.1,hF.2⟩
  refine ⟨G,fun _ => rfl,fun T => ?_⟩
  rfl
