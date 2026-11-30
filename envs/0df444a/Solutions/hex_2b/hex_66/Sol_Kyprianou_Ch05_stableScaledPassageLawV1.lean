-- Prove2me | solution 1 for Kyprianou.Ch05.stableScaledPassageLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:28:22.226781+00:00
-- url     : https://prove2.me/submissions/090b9c23-22e3-47aa-bc89-c972943209a2

import Theorems.hex_3e.hex_bc.Thm_Kyprianou_Ch05_stablePositivePassageAEV1
import Theorems.hex_af.hex_0a.Thm_Kyprianou_Ch05_positivePassagePairAEMeasurableV1
import Theorems.hex_38.hex_79.Thm_Kyprianou_Ch05_stableScaledPassageRectV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Compare both scaled laws on every measurable rectangle. -/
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
 :
  ∀ x y : Real, 0 < x → 0 < y →
    Measure.map (fun w : Omega => (passageOvershoot Y death x w / x,
      passageUndershoot Y Yleft death x w / x)) P =
    Measure.map (fun w : Omega => (passageOvershoot Y death y w / y,
      passageUndershoot Y Yleft death y w / y)) P := by
  intro x y hx hy
  have hFull := stablePositivePassageAEV1 P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft x hx
  have hm := positivePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx hFull
  haveI : IsProbabilityMeasure (P.map (fun w : Omega =>
    (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x))) :=
    Measure.isProbabilityMeasure_map hm
  apply Measure.ext_prod
  intro A B hA hB
  rw [stableScaledPassageRectV1 P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft x hx A B hA hB,
    stableScaledPassageRectV1 P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft y hy A B hA hB]
