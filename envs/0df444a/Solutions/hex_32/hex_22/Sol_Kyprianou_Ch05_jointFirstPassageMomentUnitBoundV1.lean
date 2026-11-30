-- Prove2me | solution 1 for Kyprianou.Ch05.jointFirstPassageMomentUnitBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:12:49.059565+00:00
-- url     : https://prove2.me/submissions/87825796-95e5-4ab5-b1aa-f61ae1effed6

import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Nonnegative exponential marks of a finite crossing have expectation between zero and one. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (jumpOnly : Bool) :
    0 ≤ jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly ∧
      jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly ≤ 1 := by
  classical
  unfold jointFirstPassageMoment
  have hN : ∀ᵐ w ∂P, 0 ≤ (if PassageFinite Y death x w ∧
      (jumpOnly = false ∨ 0 < passageOvershoot Y death x w) then
      Real.exp (-beta*Yleft (passageFiniteTime Y death x w) w-
        gamma*passageOvershoot Y death x w) else 0) := Eventually.of_forall fun w => by
    split <;> positivity
  refine ⟨integral_nonneg_of_ae hN,?_⟩
  have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  calc
    _ ≤ ∫ _ : Omega, (1 : Real) ∂P := by
      apply integral_mono_of_nonneg hN (integrable_const 1)
      filter_upwards [hB] with w hw
      split
      · rename_i h
        have ht := hw h.1
        apply Real.exp_le_one_iff.mpr
        have hO : 0 ≤ passageOvershoot Y death x w := sub_nonneg.mpr ht.2.1
        nlinarith [mul_nonneg hb ht.2.2.1,mul_nonneg hg hO]
      · exact zero_le_one
    _ = 1 := by simp
