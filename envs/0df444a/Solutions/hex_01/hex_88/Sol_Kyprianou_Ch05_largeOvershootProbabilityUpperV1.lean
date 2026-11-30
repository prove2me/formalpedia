-- Prove2me | solution 1 for Kyprianou.Ch05.largeOvershootProbabilityUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:45:12.396579+00:00
-- url     : https://prove2.me/submissions/b25eb6d7-7352-4104-95d0-3734631688a7

import Theorems.hex_4b.hex_ca.Thm_Kyprianou_Ch05_largeOvershootKernelUpperV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Finite positive overshoot probability is bounded by the potential-tail product. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x r : Real) (hx : 0 < x) (hr : 0 < r)
    (hU : (U 0) (Icc 0 x) < ⊤) (hPi : Pi (Ioi r) < ⊤) :
    (P {w | PassageFinite Y death x w ∧ r < passageOvershoot Y death x w}).toReal ≤
      ((U 0) (Icc 0 x)).toReal*(Pi (Ioi r)).toReal := by
  have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  have hE : P {w | PassageFinite Y death x w ∧ r < passageOvershoot Y death x w} =
      positiveJointPassageLaw P Y Yleft death x (Ioi r) (Icc 0 x) := by
    unfold positiveJointPassageLaw
    apply measure_congr
    filter_upwards [hB] with w hw
    change (PassageFinite Y death x w ∧ r < passageOvershoot Y death x w) =
      (PassageFinite Y death x w ∧ 0 < passageOvershoot Y death x w ∧
        r < passageOvershoot Y death x w ∧ passageUndershoot Y Yleft death x w ∈ Icc 0 x)
    apply propext
    constructor
    · intro h
      have hh := (hw h.1).2.2
      exact ⟨h.1,hr.trans h.2,h.2,⟨sub_nonneg.mpr hh.2,sub_le_self x hh.1⟩⟩
    · exact fun h => ⟨h.1,h.2.2.1⟩
  rw [hE,killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential x hx _ _
    measurableSet_Ioi measurableSet_Icc (Ioi_subset_Ioi hr.le) Subset.rfl,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top hU hPi).ne
    (largeOvershootKernelUpperV1 (U 0) Pi x r)
