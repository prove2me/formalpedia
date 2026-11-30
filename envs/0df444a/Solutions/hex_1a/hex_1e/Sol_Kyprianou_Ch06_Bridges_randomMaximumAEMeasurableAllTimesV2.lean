-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:46:53.653561+00:00
-- url     : https://prove2.me/submissions/ffd66fc5-50bc-4b9c-8529-fafec2447b72

import Theorems.hex_6a.hex_3a.Thm_Kyprianou_Ch06_randomPositiveTimeMaximumMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The running maximum at any almost surely measurable finite random time
is almost surely measurable, including a possible atom at time zero. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (T : Omega → NNReal) (hT : AEMeasurable T P) :
    AEMeasurable (fun w => runningMaximum X (T w) w) P := by
  classical
  let S := hT.mk T
  have hS : Measurable S := hT.measurable_mk
  let e := fun w => if S w = 0 then (1 : NNReal) else S w
  have he : Measurable e := Measurable.ite
    (measurableSet_eq_fun hS measurable_const) measurable_const hS
  have hep : ∀ᵐ w ∂P, 0 < e w := by
    filter_upwards [] with w
    dsimp [e]
    split
    · exact zero_lt_one
    · rename_i hn
      exact pos_of_ne_zero hn
  have hM := (randomPositiveTimeMaximumMeasurable P X hX e he hep).1
  let M := hM.mk (fun w => runningMaximum X (e w) w)
  have hm : Measurable M := hM.measurable_mk
  let g := fun w => if S w = 0 then X 0 w else M w
  have hg : Measurable g := Measurable.ite
    (measurableSet_eq_fun hS measurable_const) (hX.1 0) hm
  apply hg.aemeasurable.congr
  filter_upwards [hT.ae_eq_mk, hM.ae_eq_mk] with w hw hmw
  change T w = S w at hw
  change runningMaximum X (e w) w = M w at hmw
  rw [hw]
  by_cases hz : S w = 0
  · simp [g, hz, runningMaximum]
  · simp [g, hz, ← hmw, e]
