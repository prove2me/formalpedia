-- Prove2me | solution 2 for Kyprianou.Ch05.jointLawFromVanishingAndCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:48.281117+00:00
-- url     : https://prove2.me/submissions/9c8a57a5-e9f9-4a89-b5e4-940021073a0e

import Theorems.hex_87.hex_a0.Thm_Kyprianou_Ch05_unkilledPassageTestCentrePositiveV1
import Theorems.hex_44.hex_a7.Thm_Kyprianou_Ch05_passageJumpIntegralCentreV1
import Theorems.hex_98.hex_f3.Thm_Kyprianou_Ch05_passageJumpMassNormalizeV1
import Theorems.hex_7b.hex_ac.Thm_Kyprianou_Ch05_subordinatorTailIntegrabilityV1
import Theorems.hex_a1.hex_2b.Thm_Kyprianou_Ch05_subordinatorFiniteMeanJumpMomentV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch05
/-- Centre bounded tests and use the normalised jump mass. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (hVan : ∀ f : Real × Real → Real, IsBoundedContinuousTest f → f (0, 0) = 0 →
     Tendsto (fun x : Real => passageTestExpectation P Y Yleft death x f) atTop
       (nhds ((1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Ici (0 : Real), ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume))))
    (hCreep : Tendsto (fun x : Real => creepingProbability P Y death x) atTop (nhds (d / (∫ omega, Y 1 omega ∂P)))) :
  ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
     Tendsto (fun x : Real => passageTestExpectation P Y Yleft death x f) atTop
       (nhds (d / (∫ omega, Y 1 omega ∂P) * f (0, 0) + (1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Ici (0 : Real), ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume))) := by
  intro f hf
  let c := f (0,0)
  let g : Real × Real → Real := fun p => f p-c
  have hg : IsBoundedContinuousTest g := by
    obtain ⟨M,hM,hb⟩ := hf.2
    refine ⟨hf.1.sub continuous_const, M+|c|, by positivity, ?_⟩
    intro p
    change |f p-c| ≤ M+|c|
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hb p) le_rfl)
  have hg0 : g (0,0) = 0 := sub_self _
  let mu := ∫ w, Y 1 w ∂P
  letI : SigmaFinite Pi :=
    (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  obtain ⟨hTI,hfin⟩ := subordinatorTailIntegrabilityV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hFiniteMean
  have hm := subordinatorFiniteMeanJumpMomentV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hFiniteMean
  have hmass := passageJumpMassNormalizeV1 Pi d mu hTriplet.2.1 hPositiveMean hm
  have hJ := passageJumpIntegralCentreV1 Pi hTI hfin f hf c
  rw [hmass] at hJ
  have hlim := (hVan g hg hg0).add ((tendsto_const_nhds : Tendsto (fun _ : Real => c) atTop (nhds c)))
  change Tendsto (fun x => passageTestExpectation P Y Yleft death x g + c)
    atTop (nhds ((1/mu)*(∫ y in Ici 0, ∫ z in Ioi y, g (z-y,y) ∂Pi ∂volume)+c)) at hlim
  have he : (fun x => passageTestExpectation P Y Yleft death x g + c) =ᶠ[atTop]
      (fun x => passageTestExpectation P Y Yleft death x f) := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    change passageTestExpectation P Y Yleft death x (fun p => f p-c)+c = _
    rw [unkilledPassageTestCentrePositiveV1 P Y Yleft death hKilled hLeft
      hFiniteMean hPositiveMean x hx f hf c, sub_add_cancel]
  have hL : (1/mu)*(∫ y in Ici 0, ∫ z in Ioi y, g (z-y,y) ∂Pi ∂volume)+c =
      d/mu*c+(1/mu)*(∫ y in Ici 0, ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume) := by
    change (1/mu)*(∫ y in Ici 0, ∫ z in Ioi y, (f (z-y,y)-c) ∂Pi ∂volume)+c = _
    rw [hJ]
    have hmu : mu ≠ 0 := ne_of_gt hPositiveMean
    field_simp
    <;> ring
  rw [hL] at hlim
  exact hlim.congr' he
