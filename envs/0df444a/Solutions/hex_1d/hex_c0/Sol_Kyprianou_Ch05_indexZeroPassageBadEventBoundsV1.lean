-- Prove2me | solution 1 for Kyprianou.Ch05.indexZeroPassageBadEventBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:48:26.387327+00:00
-- url     : https://prove2.me/submissions/fa29a9c8-3764-49e4-a6cc-b5658f480c31

import Theorems.hex_af.hex_23.Thm_Kyprianou_Ch05_markedPositivePassageNullMeasurableV1
import Theorems.hex_93.hex_59.Thm_Kyprianou_Ch05_smallPrelevelLargeOvershootKernelLowerV1
import Theorems.hex_a1.hex_8c.Thm_Kyprianou_Ch05_probabilityComplementFromLowerMassV1
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Bound the small-index adverse events by one minus the potential-tail product. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x a m : Real) (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) :
    (P {w | PassageFinite Y death x w ∧
      Yleft (passageFiniteTime Y death x w) w / x > a}).toReal ≤
        1-((U 0) (Icc 0 (a*x))).toReal * (Pi (Ioi ((1+m)*x))).toReal ∧
    (P {w | PassageFinite Y death x w ∧
      passageOvershoot Y death x w / x ≤ m}).toReal ≤
        1-((U 0) (Icc 0 (a*x))).toReal * (Pi (Ioi ((1+m)*x))).toReal := by
  let A := Ioi (m*x)
  let B := Icc ((1-a)*x) x
  let E : Set Omega := {w | PassageFinite Y death x w ∧
    0 < passageOvershoot Y death x w ∧ passageOvershoot Y death x w ∈ A ∧
    passageUndershoot Y Yleft death x w ∈ B}
  have hAp : A ⊆ Ioi 0 := fun _ h => (mul_pos hm hx).trans h
  have hBp : B ⊆ Icc 0 x := fun _ h =>
    ⟨(mul_nonneg (sub_nonneg.mpr ha1) hx.le).trans h.1,h.2⟩
  have hn : NullMeasurableSet E P :=
    markedPositivePassageNullMeasurableV1 P Y Yleft death hKilled hLeft
      x hx A B measurableSet_Ioi measurableSet_Icc hAp hBp
  have hl : U 0 (Icc 0 (a*x)) * Pi (Ioi ((1+m)*x)) ≤ P E := by
    change _ ≤ positiveJointPassageLaw P Y Yleft death x A B
    rw [killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
      (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential
      x hx A B measurableSet_Ioi measurableSet_Icc hAp hBp]
    exact smallPrelevelLargeOvershootKernelLowerV1 (U 0) Pi x a m hx ha ha1 hm
  constructor
  · rw [← ENNReal.toReal_mul]
    apply probabilityComplementFromLowerMassV1 P E _ hn _ _ hl
    intro w hw he
    have hp : (1-a)*x ≤ x-Yleft (passageFiniteTime Y death x w) w := he.2.2.2.1
    have hle : Yleft (passageFiniteTime Y death x w) w / x ≤ a :=
      (div_le_iff₀ hx).2 (by nlinarith)
    exact (not_lt_of_ge hle) hw.2
  · rw [← ENNReal.toReal_mul]
    apply probabilityComplementFromLowerMassV1 P E _ hn _ _ hl
    intro w hw he
    have hp : m*x < passageOvershoot Y death x w := he.2.2.1
    exact (not_lt_of_ge hw.2) ((lt_div_iff₀ hx).2 hp)
