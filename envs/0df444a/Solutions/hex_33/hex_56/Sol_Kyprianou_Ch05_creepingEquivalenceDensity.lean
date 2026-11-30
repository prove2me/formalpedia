-- Prove2me | solution 1 for Kyprianou.Ch05.creepingEquivalenceDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:48:25.949033+00:00
-- url     : https://prove2.me/submissions/8393ff45-e586-42d5-9102-94ee3722cd97

import Theorems.hex_41.hex_8f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasureV1
import Theorems.hex_eb.hex_03.Thm_Kyprianou_Ch05_creepingDensityFromMeasureIdentityV1
import Theorems.hex_9d.hex_96.Thm_Kyprianou_Ch05_killedPotentialPositiveHalflineNonzeroV1
import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_1d.hex_8d.Thm_Kyprianou_Ch05_creepingProbabilityContinuous
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- Laplace uniqueness identifies the creeping occupation measure with drift times the killed potential. Lemma 5.11 supplies conditional continuity and positivity; the nonzero positive potential forces positive creeping when drift is positive. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
  ((d = 0 →
     ∀ x : Real, 0 < x → creepingProbability P Y death x = 0) ∧
   (0 < d →
     ∃ u : Real → Real,
       ContinuousOn u (Set.Ioi (0 : Real)) ∧
       (∀ x : Real, 0 < x → 0 < u x) ∧
       ((U 0).restrict (Set.Ioi (0 : Real)) =
         ((volume : Measure Real).restrict (Set.Ioi (0 : Real))).withDensity
           (fun x : Real => ENNReal.ofReal (u x))) ∧
       (∀ x : Real, 0 < x →
         creepingProbability P Y death x = d * u x)))
 := by
  let p := creepingProbability P Y death
  have hn := killedPotentialPositiveHalflineNonzeroV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite U hPotential
  have hm := creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled
  have hi := creepingProbabilityOccupationMeasureV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite U hPotential
  have hp := creepingProbabilityContinuous P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite
  apply creepingDensityFromMeasureIdentityV1 p ((U 0).restrict (Ioi 0)) d hn
    (fun x _ => (creepingProbabilityRangeV1 P Y death x).1) hm _ hi
  intro h
  obtain ⟨_,hc,hpos⟩ := hp h
  exact ⟨hc.mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self), fun x hx => hpos x hx.le⟩
