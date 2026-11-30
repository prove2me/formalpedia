-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:18:56.055804+00:00
-- url     : https://prove2.me/submissions/b82f1919-9957-46c9-9cd4-3986fcf62a5e

import Theorems.hex_e5.hex_94.Thm_Kyprianou_Ch05_creepingProbabilityBounds
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_ae.hex_94.Thm_Kyprianou_Ch05_creepingMarkovSandwichV1
import Theorems.hex_e6.hex_b4.Thm_Kyprianou_Ch05_creepingProbabilityZeroV1
import Theorems.hex_bb.hex_e3.Thm_Kyprianou_Ch05_creepingNearHighPointsFromSupV1
import Theorems.hex_92.hex_44.Thm_Kyprianou_Ch05_creepingNearOneFromRootBoundV1
import Theorems.hex_4d.hex_5b.Thm_Kyprianou_Ch05_creepingContinuousFromNearOneV1
import Theorems.hex_69.hex_eb.Thm_Kyprianou_Ch05_creepingPositiveFromNearOneV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- Use Lemma 5.10 and the accepted analytic lemmas to obtain the right limit, continuity and positivity. The independent zero-clock result supplies the value at zero. -/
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
 :
  let p := creepingProbability P Y death
  ((∃ x : Real, 0 < x ∧ 0 < p x) →
     (Tendsto p (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ∧
     ContinuousOn p (Set.Ici (0 : Real)) ∧
     (∀ x : Real, 0 ≤ x → 0 < p x))
 := by
  let p := creepingProbability P Y death
  change (∃ x : ℝ, 0 < x ∧ 0 < p x) →
    Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) ∧
    ContinuousOn p (Ici 0) ∧ (∀ x : ℝ, 0 ≤ x → 0 < p x)
  intro hp
  have hB := creepingProbabilityBounds P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  have hM := creepingMarkovSandwichV1 P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  have h0 := creepingProbabilityZeroV1 P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite
  have hR (t : ℝ) := creepingProbabilityRangeV1 P Y death t
  have hN := creepingNearHighPointsFromSupV1 p (hB.1 hp)
  have hLim := creepingNearOneFromRootBoundV1 p (fun t _ => (hR t).2) hN hB.2
  exact ⟨hLim, creepingContinuousFromNearOneV1 p h0 (fun t _ => hR t) hM hLim,
    creepingPositiveFromNearOneV1 p h0 (fun a b ha hb => (hM a b ha hb).1) hLim⟩
