-- Prove2me | solution 1 for Kyprianou.Ch05.stablePositivePassageAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:28:19.877008+00:00
-- url     : https://prove2.me/submissions/cad4e704-23a3-4cb5-89b7-43e207147c95

import Theorems.hex_fc.hex_c2.Thm_Kyprianou_Ch05_stablePositivePassageMassOneV1
import Theorems.hex_97.hex_74.Thm_Kyprianou_Ch05_positivePassageEventNullMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- The stable positive passage event holds almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x := by
  let E : Set Omega := {w | PassageFinite Y death x w ∧
    0 < passageOvershoot Y death x w ∧
    passageOvershoot Y death x w ∈ Ioi 0 ∧
    passageUndershoot Y Yleft death x w ∈ Ioc 0 x}
  have hm : P E = 1 :=
    stablePositivePassageMassOneV1 P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft x hx
  have hn : NullMeasurableSet E P :=
    positivePassageEventNullMeasurableV1 P Y Yleft death hKilled hLeft x hx
  have hc : P Eᶜ = 0 := by
    rw [measure_compl₀ hn (by rw [hm]; exact ENNReal.one_ne_top), hm, measure_univ]
    simp
  exact mem_ae_iff.mpr hc
