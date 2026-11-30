-- Prove2me | solution 1 for Kyprianou.Ch05.weakPassageProbabilityLimitForcesPositiveExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:30:14.299708+00:00
-- url     : https://prove2.me/submissions/e86d0ad1-8e1c-4c1d-8a39-b6b2c94549d6

import Theorems.hex_a1.hex_f5.Thm_Kyprianou_Ch05_unkilledNoPositivePassageOfZeroExponentV1
import Theorems.hex_55.hex_e4.Thm_Kyprianou_Ch05_killedLaplaceExponent_nonneg
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- A probability weak limit of the normalised passage pair forces a positive Laplace exponent. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (l : Filter Real) [NeBot l] (hp : ∀ᶠ x in l, 0 < x)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu))) :
    0 < Phi 1 := by
  by_contra! hn
  have hz : Phi 1 = 0 := le_antisymm hn
    (Kyprianou.Ch05.killedLaplaceExponent_nonneg 0 d Pi Phi hTriplet 1 zero_le_one)
  have h := Kyprianou.Ch05.unkilledNoPositivePassageOfZeroExponentV1
    P Y death Phi hKilled hLaplaceLaw hz
  have ht : IsBoundedContinuousTest (fun _ : Real × Real => (1 : Real)) :=
    ⟨continuous_const,⟨1,zero_le_one,by simp⟩⟩
  have hlim := hW _ ht
  have hzero : ∀ᶠ x in l, (∫ w in {w : Omega | PassageFinite Y death x w},
      (1 : Real) ∂P) = 0 := by
    filter_upwards [hp] with x hx
    have hempty : {w : Omega | PassageFinite Y death x w} =ᵐ[P] (∅ : Set Omega) := by
      filter_upwards [h] with w hw
      change PassageFinite Y death x w = False
      exact propext (iff_false_intro (hw x hx))
    rw [setIntegral_const,Measure.real,measure_congr hempty]
    simp
  have hlim' : Tendsto (fun _ : Real => (0 : Real)) l (nhds 1) := by
    simpa using hlim.congr' hzero
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim')
