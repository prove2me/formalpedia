-- Prove2me | solution 1 for Kyprianou.Ch05.closedTimeBandIntensityFiniteGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:51.851856+00:00
-- url     : https://prove2.me/submissions/80171a8d-9227-47f9-91a3-cd964fa1da3c

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

/-- Generic mark-space extension: closedTimeBandIntensityFinite. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    (levyMeasure : Measure E) [SigmaFinite levyMeasure]
    (t : NNReal) (B : Set E) (hB : levyMeasure B < ⊤) :
    referenceIntensity levyMeasure (Set.Icc (0 : Real) (t : Real) ×ˢ B) ≠ ⊤ := by
  have h : Set.Icc (0 : Real) (t : Real) ∩ Set.Ici 0 =
      Set.Icc (0 : Real) (t : Real) := Set.inter_eq_left.mpr (fun _ hx => hx.1)
  rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
    h, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne
