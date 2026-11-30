-- Prove2me | solution 1 for Kyprianou.Ch06.pairClockIndepOfJointSurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:14:09.687761+00:00
-- url     : https://prove2.me/submissions/4628699a-3ffd-45a0-bb36-07757c11aa51

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_ae.hex_61.Thm_Kyprianou_Ch06_competingClockUpperRectangleMeasureExt

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Joint upper-tail factorisation determines independence of the two clocks. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (h : ∀ s t : WithTop NNReal,
      P {w | s < f w ∧ t < g w} =
        P {w | s < f w} * P {w | t < g w}) :
    IndepFun f g P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hf hg).2
  let : IsProbabilityMeasure (P.map (fun w => (f w, g w))) :=
    Measure.isProbabilityMeasure_map (hf.prodMk hg)
  apply Kyprianou.Ch06.competingClockUpperRectangleMeasureExt
  intro S T hS hT
  have hs : MeasurableSet S := by
    rcases hS with rfl | ⟨s,rfl⟩
    · exact MeasurableSet.univ
    · exact measurableSet_Ioi
  have ht : MeasurableSet T := by
    rcases hT with rfl | ⟨t,rfl⟩
    · exact MeasurableSet.univ
    · exact measurableSet_Ioi
  rw [Measure.map_apply_of_aemeasurable (hf.prodMk hg) (hs.prod ht),
    Measure.prod_prod, Measure.map_apply_of_aemeasurable hf hs,
    Measure.map_apply_of_aemeasurable hg ht]
  rcases hS with rfl | ⟨s,rfl⟩ <;> rcases hT with rfl | ⟨t,rfl⟩
  · simp
  · simp [preimage]
  · simp [preimage]
  · exact h s t
