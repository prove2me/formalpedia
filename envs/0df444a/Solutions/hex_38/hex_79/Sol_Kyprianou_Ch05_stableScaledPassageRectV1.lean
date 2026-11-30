-- Prove2me | solution 1 for Kyprianou.Ch05.stableScaledPassageRectV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:28:22.213804+00:00
-- url     : https://prove2.me/submissions/ac97d65c-962a-4dd7-ac70-a1c763c9b63c

import Theorems.hex_3e.hex_bc.Thm_Kyprianou_Ch05_stablePositivePassageAEV1
import Theorems.hex_af.hex_0a.Thm_Kyprianou_Ch05_positivePassagePairAEMeasurableV1
import Theorems.hex_c3.hex_2a.Thm_Kyprianou_Ch05_positiveScaledPassageRectangleV1
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_9f.hex_45.Thm_Kyprianou_Ch05_exercise56_stableLevyDensity
import Theorems.hex_f6.hex_f0.Thm_Kyprianou_Ch05_exercise56_stablePotentialDensity
import Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch05_stablePassageKernelDensityV1
import Theorems.hex_b6.hex_0c.Thm_Kyprianou_Ch05_stableScaledDensityRectV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Stable scaled law on arbitrary measurable rectangles. -/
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
    (x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.map (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P
      (A ×ˢ B) =
    ∫⁻ u in A ∩ Ioi (0 : Real), ∫⁻ y in B ∩ Ioc (0 : Real) 1,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by
  have hFull := stablePositivePassageAEV1 P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft x hx
  have hm := positivePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx hFull
  let A0 := A ∩ Ioi (0 : Real)
  let B0 := B ∩ Ioc (0 : Real) 1
  let A1 := (fun u : Real => u/x) ⁻¹' A0
  let B1 := (fun y : Real => y/x) ⁻¹' B0
  have hA0 : MeasurableSet A0 := hA.inter measurableSet_Ioi
  have hB0 : MeasurableSet B0 := hB.inter measurableSet_Ioc
  have hA1 : MeasurableSet A1 := hA0.preimage (by fun_prop)
  have hB1 : MeasurableSet B1 := hB0.preimage (by fun_prop)
  have hAp : A1 ⊆ Ioi 0 := by
    intro u hu
    have h : 0 < u/x := hu.2
    exact (div_pos_iff.mp h).resolve_right (fun h => (not_lt_of_ge hx.le) h.2) |>.1
  have hBp : B1 ⊆ Ioc 0 x := by
    intro y hy
    have h : y/x ∈ Ioc 0 1 := hy.2
    exact ⟨(div_pos_iff.mp h.1).resolve_right (fun h => (not_lt_of_ge hx.le) h.2) |>.1,
      by simpa using (div_le_iff₀ hx).mp h.2⟩
  have hPi := exercise56_stableLevyDensity P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  have hU := exercise56_stablePotentialDensity P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  rw [positiveScaledPassageRectangleV1 P Y Yleft death x hx hFull hm A B hA hB]
  change positiveJointPassageLaw P Y Yleft death x A1 B1 = _
  rw [killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential
    x hx _ _ hA1 hB1 hAp (fun z hz => ⟨(hBp hz).1.le,(hBp hz).2⟩),
    hU,hPi,stablePassageKernelDensityV1 alpha x hAlpha.1 hAlpha.2 hx
      A1 B1 hA1 hB1 hAp hBp]
  exact stableScaledDensityRectV1 alpha x hx A0 B0 hA0 hB0 inter_subset_right inter_subset_right
