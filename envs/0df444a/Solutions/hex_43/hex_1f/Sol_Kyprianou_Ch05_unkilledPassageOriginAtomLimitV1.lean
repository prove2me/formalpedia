-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageOriginAtomLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:39.903399+00:00
-- url     : https://prove2.me/submissions/e69878d9-f9fe-4c15-8fa4-e2916bf14f9e

import Theorems.hex_08.hex_e9.Thm_Kyprianou_Ch05_unkilledPassageOriginMassLimitV1
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Order.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem _root_.solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
    Tendsto (fun x : Real =>
      ((Measure.map (fun w => (passageOvershoot Y death x w,
        passageUndershoot Y Yleft death x w)) P) {(0,0)}).toReal)
      atTop (nhds (d / (∫ w, Y 1 w ∂P))) := by
  exact (_root_.Kyprianou.Ch05.unkilledPassageOriginMassLimitV1 P Y Yleft death d Pi Phi hKilled hTriplet hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean hNonLattice)
