-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55_overshootDoubleLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:48.007936+00:00
-- url     : https://prove2.me/submissions/ebb82845-44e1-4e1d-adc8-4505fbc75d67

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Theorems.hex_e0.hex_49.Thm_Kyprianou_Ch05_exercise55OvershootDoubleLaplacePositiveV1
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Theorems.hex_f3.hex_a6.Thm_Kyprianou_Ch05_unkilledPassageFinite_iff_nat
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
 :
  (∀ alpha beta q : Real, 0 ≤ alpha → 0 ≤ beta → beta < q →
      ((0 < alpha + Phi q →
        (∫ x in Set.Ioi (0 : Real),
           Real.exp (-q*x) *
             exponentialOvershootMoment P Y death alpha beta x ∂volume) =
          (1 - (alpha + Phi beta) / (alpha + Phi q)) / (q-beta)) ∧
       (alpha + Phi q = 0 →
        (∫ x in Set.Ioi (0 : Real),
           Real.exp (-q*x) *
             exponentialOvershootMoment P Y death alpha beta x ∂volume) = 0))) := by
  intro alpha beta q ha hb hbq
  constructor
  · intro hc
    exact exercise55OvershootDoubleLaplacePositiveV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft alpha beta q ha hb hbq hc
  · intro hc
    have hq : 0 < q := lt_of_le_of_lt hb hbq
    have hp : 0 ≤ Phi q := passageExponentGeKillingV1 0 d Pi Phi hTriplet q hq.le
    have hp0 : Phi q = 0 := by linarith
    have hmean (n : ℕ) : (∫ w, Real.exp (-q * Y (n : NNReal) w) ∂P) = 1 := by
      rw [hLaplaceLaw _ q hq.le, hp0]
      simp
    have hz := subordinator_zero_of_unitLaplace P Y hKilled.1.1 hKilled.1.2 q hq hmean
    have hzero (x : ℝ) (hx : 0 < x) :
        exponentialOvershootMoment P Y death alpha beta x = 0 := by
      unfold exponentialOvershootMoment
      have he : (fun w : Omega => if PassageFinite Y death x w then
          Real.exp (-alpha * (passageFiniteTime Y death x w : ℝ) -
            beta * passageOvershoot Y death x w) else 0) =ᵐ[P] fun _ => 0 := by
        filter_upwards [hz, hKilled.1.2] with w hw hm
        have hn : ¬ PassageFinite Y death x w := by
          rw [unkilledPassageFinite_iff_nat Y death (hKilled.2.2.2.1 rfl) x w hm]
          simp [hw, not_lt.mpr hx.le]
        simp [hn]
      rw [integral_congr_ae he]
      simp
    calc
      _ = ∫ x in Ioi (0 : ℝ), (0 : ℝ) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change Real.exp (-q*x) * exponentialOvershootMoment P Y death alpha beta x = 0
        rw [hzero x hx, mul_zero]
      _ = 0 := by simp
