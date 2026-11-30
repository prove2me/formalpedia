-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPotentialLocalFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:50.743386+00:00
-- url     : https://prove2.me/submissions/9b7c4ebb-c67b-407c-8953-7a04bf84a507

import Theorems.hex_52.hex_2e.Thm_Kyprianou_Ch05_unkilledPotentialUnitProbability
import Theorems.hex_fa.hex_cc.Thm_Kyprianou_Ch05_unkilledPotentialUnitMeanV1
import Theorems.hex_4c.hex_5d.Thm_Kyprianou_Ch05_unkilledPotentialUnitSupportV1
import Theorems.hex_23.hex_6f.Thm_Kyprianou_Ch05_potentialRenewalIdentity
import Theorems.hex_2f.hex_8f.Thm_Kyprianou_Ch05_renewalLocalFiniteFromGrowth
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    ∀ x : Real, U 0 (Icc 0 x) ≠ ⊤ := by
  letI := unkilledPotentialUnitProbability P Y death hKilled U hPotential
  have hm := unkilledPotentialUnitMeanV1 P Y death hKilled U hPotential hFiniteMean
  have hs := unkilledPotentialUnitSupportV1 P Y death hKilled U hPotential
  have hr := potentialRenewalIdentity P Y death hKilled U hPotential
  have hp : 0 < ∫ z : Real, z ∂(U 1) := hm.2.symm ▸ hPositiveMean
  intro x
  have hf := renewalLocalFiniteFromGrowth (U 1) hs.1 hm.1 hp x
  rw [hr, Measure.add_apply] at hf
  exact (ENNReal.add_ne_top.mp hf).2
