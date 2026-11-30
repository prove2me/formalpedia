-- Prove2me | solution 1 for Kyprianou.Ch05.finitePassageGeometricBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:52:42.327964+00:00
-- url     : https://prove2.me/submissions/c0cece9c-3b00-4269-9138-0328ff2b8430

import Theorems.hex_96.hex_36.Thm_Kyprianou_Ch05_levyCoordinateMeasurableCompletion
import Theorems.hex_f3.hex_a6.Thm_Kyprianou_Ch05_unkilledPassageFinite_iff_nat
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Non-passage probability bounded by Laplace transform -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (x : Real) (n : Nat) (hn : 0 < n) :
    P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤
      (∫⁻ w, ENNReal.ofReal (Real.exp (-Y (n : NNReal) w)) ∂P) := by
  let B := {w | ¬ PassageFinite Y death x w}
  change P B * ENNReal.ofReal (Real.exp (-x)) ≤ _
  have hsub : P B ≤ P {w | Y (n : NNReal) w ≤ x} := by
    apply measure_mono_ae
    filter_upwards [hKilled.1.2] with w hw
    intro hB
    exact le_of_not_gt fun hgt => hB
      ((unkilledPassageFinite_iff_nat Y death (hKilled.2.2.2.1 rfl) x w hw).2 ⟨n,hn,hgt⟩)
  rw [mul_comm]
  refine (mul_le_mul_right hsub _).trans ?_
  have hc : NullMeasurable (Y (n : NNReal)) P :=
    levyCoordinateMeasurableCompletion P Y hKilled.1.1 (n : NNReal)
  have hm : NullMeasurableSet {w | Y (n : NNReal) w ≤ x} P :=
    hc measurableSet_Iic
  rw [← lintegral_indicator_const₀ hm]
  apply lintegral_mono
  intro w
  by_cases hw : Y (n : NNReal) w ≤ x
  · simp only [Set.indicator_of_mem (show w ∈ {w | Y (n : NNReal) w ≤ x} from hw)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hw))
  · have hw' : w ∉ {w | Y (n : NNReal) w ≤ x} := hw
    simp [Set.indicator_of_notMem hw']
