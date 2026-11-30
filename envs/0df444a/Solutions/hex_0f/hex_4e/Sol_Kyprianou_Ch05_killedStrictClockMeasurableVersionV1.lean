-- Prove2me | solution 1 for Kyprianou.Ch05.killedStrictClockMeasurableVersionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:49:28.738687+00:00
-- url     : https://prove2.me/submissions/650f06df-9c0f-4831-a71d-224205ddf0fa

import Mathlib
import Theorems.hex_ea.hex_38.Thm_Kyprianou_Ch05_monotonePassageClockNonnegativeV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ C : Omega → ENNReal, Measurable C ∧
      (∀ᵐ w ∂P, C w = (strictUpcrossing Y death x w : ENNReal))  := by
  classical
  obtain ⟨T, hTm, hT⟩ := monotonePassageClockNonnegativeV1 x hx
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hY := hKilled.1.1
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hY.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hY)
  let B := hW.mk W
  have hB : Measurable B := hW.measurable_mk
  have hTm' : Measurable (fun f => (T f : WithTop NNReal)) := hTm
  have hD : Measurable death := hKilled.2.2.1
  let C : Omega → WithTop NNReal := fun w =>
    if (T (B w) : WithTop NNReal) < death w then (T (B w) : WithTop NNReal) else ⊤
  have hC : Measurable C := Measurable.ite
    (measurableSet_lt (hTm'.comp hB) hD) (hTm'.comp hB) measurable_const
  refine ⟨fun w => (C w : ENNReal),hC,?_⟩
  filter_upwards [hW.ae_eq_mk, hKilled.1.2] with w hw hm
  have hh := strictKilledClockFromUnkilledV1 Y death x w (T (W w))
    (hT _ hm (congrFun hY.start_zero w))
  change C w = strictUpcrossing Y death x w
  unfold C
  rw [show B w = W w from hw.symm]
  exact hh.symm
