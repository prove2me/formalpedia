-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55CreepingZeroInfiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:27:20.913973+00:00
-- url     : https://prove2.me/submissions/1358790d-2049-4f44-8e70-6d0326a9f927

import Theorems.hex_33.hex_56.Thm_Kyprianou_Ch05_creepingEquivalenceDensity
import Theorems.hex_8f.hex_3a.Thm_Kyprianou_Ch05_exponentialCreepingMomentZeroOfProbabilityV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : ℝ)) = ⊤)
    (hd : d = 0) :
    ∀ alpha x : ℝ, 0 ≤ alpha → 0 < x →
      exponentialCreepingMoment P Y death alpha x = 0  := by
  intro alpha x ha hx
  have hL (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, Real.exp (-b*Y t w) ∂P) = Real.exp (-(t:ℝ)*(Phi b-0)) := by
    simpa using hLaplaceLaw t b hb
  have hc := creepingEquivalenceDensity P Y Yleft death 0 d Pi Phi hKilled
    hTriplet hL hLeft hInfinite U hPotential
  exact exponentialCreepingMomentZeroOfProbabilityV1 P Y death alpha x (hc.1 hd x hx)
