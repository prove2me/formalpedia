-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.positiveOccupationCoefficientIffPositiveIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:14:25.149723+00:00
-- url     : https://prove2.me/submissions/dac0409f-e9bd-455e-9348-522a0bb1df50

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (a : NNReal)
    (hOccupation : (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))) :
    0 < a ↔
      (∃ t : NNReal, 0 < P {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))}) := by
  constructor
  · intro ha
    obtain ⟨t, ht⟩ := hL.2.2.2.1
    refine ⟨t, ?_⟩
    have heq : {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))} =ᵐ[P]
        {w | L t w ≠ 0} := by
      filter_upwards [hOccupation] with w hw
      change (0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))) = (L t w ≠ 0)
      rw [hw t]
      have ha' : (0 : Real) < (a : Real) := by exact_mod_cast ha
      have hLpos : (0 : Real) < (L t w : Real) ↔ L t w ≠ 0 := by
        exact_mod_cast (bot_lt_iff_ne_bot : 0 < L t w ↔ L t w ≠ 0)
      rw [mul_pos_iff_of_pos_left ha', hLpos]
    exact (measure_congr heq).symm ▸ ht
  · rintro ⟨t, ht⟩
    by_contra hn
    have hz : a = 0 := le_antisymm (le_of_not_gt hn) zero_le
    have heq : {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))} =ᵐ[P] (∅ : Set Omega) := by
      filter_upwards [hOccupation] with w hw
      change (0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))) = False
      rw [hw t, hz]
      simp
    rw [measure_congr heq, measure_empty] at ht
    exact (lt_irrefl 0) ht
