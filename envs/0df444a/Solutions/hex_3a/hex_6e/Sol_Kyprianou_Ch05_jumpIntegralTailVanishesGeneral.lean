-- Prove2me | solution 1 for Kyprianou.Ch05.jumpIntegralTailVanishesGeneral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:36:41.754139+00:00
-- url     : https://prove2.me/submissions/c67df96c-4ac6-48b7-8b20-c7fcffdb8855

import Theorems.hex_7b.hex_ac.Thm_Kyprianou_Ch05_subordinatorTailIntegrabilityV1
import Theorems.hex_52.hex_de.Thm_Kyprianou_Ch05_boundedJumpKernelIntegrableV1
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
open Kyprianou.Ch05
/-- Jump integral tail, general tests: truncated and full jump terms differ by at most epsilon eventually. -/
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
    (hNonLattice : NonLatticeMeasure (U 0)) :
  ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
    ∀ ε : Real, 0 < ε → ∀ᶠ x : Real in atTop,
      |(1 / (∫ omega, Y 1 omega ∂P)) *
        (∫ y in Set.Ici (0 : Real), ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) -
        (1 / (∫ omega, Y 1 omega ∂P)) *
        (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume)| ≤ ε := by
  intro f hf ε hε
  have hnu := killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet
  letI : SigmaFinite Pi := hnu.sigmaFinite
  obtain ⟨ht,hfin⟩ := subordinatorTailIntegrabilityV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hFiniteMean
  obtain ⟨M,_,hM⟩ := hf.2
  let G := fun y : Real => ∫ z in Set.Ioi y, f (z-y,y) ∂Pi
  have hi : IntegrableOn G (Set.Ici (0 : Real)) volume :=
    boundedJumpKernelIntegrableV1 Pi f hf.1 M hM ht hfin
  have hlim := tendsto_integral_Ico_integral_Ici (μ := (volume : Measure Real))
    0 hi (tendsto_id : Tendsto (id : Real → Real) atTop atTop)
  have hlim' : Tendsto (fun x : Real => ∫ y in Set.Icc (0 : Real) x, G y ∂volume)
      atTop (nhds (∫ y in Set.Ici (0 : Real), G y ∂volume)) := by
    simpa only [integral_Icc_eq_integral_Ico, id_eq] using hlim
  have hscaled := hlim'.const_mul (1 / (∫ w, Y 1 w ∂P))
  filter_upwards [(Metric.tendsto_nhds.mp hscaled) ε hε] with x hx
  simpa only [Real.dist_eq, abs_sub_comm, G] using le_of_lt hx
