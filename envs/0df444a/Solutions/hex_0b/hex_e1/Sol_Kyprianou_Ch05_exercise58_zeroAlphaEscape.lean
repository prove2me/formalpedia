-- Prove2me | solution 1 for Kyprianou.Ch05.exercise58_zeroAlphaEscape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:30:46.925467+00:00
-- url     : https://prove2.me/submissions/713ca26e-b1c4-41b2-92b2-c94267e0bac8

import Mathlib
import Theorems.hex_ef.hex_e1.Thm_Kyprianou_Ch05_exercise58_tailRatioLimit
import Theorems.hex_71.hex_5f.Thm_Kyprianou_Ch05_exercise58_crossingProbability
import Theorems.hex_46.hex_c6.Thm_Kyprianou_Ch05_WorkerF_killedOvershootAE
import Theorems.hex_b3.hex_cf.Thm_Kyprianou_Ch05_WorkerF_killedOvershootNonnegative
import Theorems.hex_2b.hex_41.Thm_Kyprianou_Ch05_WorkerF_conditionalExpBounds
import Theorems.hex_56.hex_ad.Thm_Kyprianou_Ch05_WorkerF_escapeFromExponentialBounds
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Exercise 5.8, full five parts including the alpha=0 escape case. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (alpha = 0 →
     (∀ u : Real, 0 ≤ u →
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             u < passageOvershoot Y death x omega}).toReal /
             (P {omega : Omega |
               PassageFinite Y death x omega}).toReal)
         atTop (nhds 1)) ∧
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
            PassageFinite Y death x omega ∧
            passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                PassageFinite Y death x omega}).toReal)
        atTop (nhds 0))
 := by
  intro ha
  let L : ℝ → ℝ := fun x => conditionalOvershootTransform P Y death 1 x
  let tail : ℝ → ℝ → ℝ := fun u x =>
    (P {w | PassageFinite Y death x w ∧ u < passageOvershoot Y death x w}).toReal /
      (P {w | PassageFinite Y death x w}).toReal
  let atom : ℝ → ℝ := fun x =>
    (P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}).toReal /
      (P {w | PassageFinite Y death x w}).toReal
  have hl := exercise58_tailRatioLimit
    P Y death eta d alpha Pi Phi U hEta hKilled hTriplet hLaplaceLaw
      hPotential hClassL hExtMoment hExtendedPhi 1 (by norm_num)
  have hL : Tendsto L atTop (nhds 0) := by simpa [L, ha] using hl
  have hB (x : ℝ) (hx : 0 ≤ x) :
      (∀ u : ℝ, 0 ≤ u → 0 ≤ 1-tail u x ∧ 1-tail u x ≤ Real.exp u * L x) ∧
      (0 ≤ atom x ∧ atom x ≤ L x) := by
    obtain ⟨hE,hF⟩ := Kyprianou.Ch05.WorkerF.killedOvershootAE
      P Y death eta x hKilled hx
    have hN := Kyprianou.Ch05.WorkerF.killedOvershootNonnegative
      P Y death eta x hKilled hx
    have hp : 0 < (P {w | PassageFinite Y death x w}).toReal := by
      rw [exercise58_crossingProbability
        P Y death eta d alpha Pi Phi U hEta hKilled hTriplet hLaplaceLaw
        hPotential hClassL hExtMoment hExtendedPhi x hx]
      exact mul_pos hEta (hClassL.2.2.2.2.1 x hx)
    exact Kyprianou.Ch05.WorkerF.conditionalExpBounds
      P {w | PassageFinite Y death x w} (passageOvershoot Y death x) hE hF hN hp
  have hA : ∀ᶠ x in atTop, 0 ≤ atom x ∧ atom x ≤ L x :=
    (eventually_ge_atTop (0 : ℝ)).mono fun x hx => (hB x hx).2
  have hS (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (tail u) atTop (nhds 1) ∧ Tendsto atom atTop (nhds 0) :=
    Kyprianou.Ch05.WorkerF.escapeFromExponentialBounds
      L (tail u) atom (Real.exp u) hL
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => (hB x hx).1 u hu) hA
  exact ⟨fun u hu => (hS u hu).1, (hS 0 le_rfl).2⟩
