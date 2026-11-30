-- Prove2me | solution 1 for Kyprianou.Ch05.jumpTruncatedStability
-- status  : ACCEPTED   (prove)
-- author  : @Jonats Zerep
-- created : 2026-11-27T09:35:17.966205+00:00
-- url     : https://prove2.me/submissions/e87a6e5d-95dd-4597-a016-2657eb6ba36e

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_26.hex_71.Thm_Kyprianou_Ch05_jumpTruncatedDifferenceBound
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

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
  ∀ f g : Real × Real → Real, IsBoundedContinuousTest f → IsBoundedContinuousTest g →
    f (0, 0) = 0 → g (0, 0) = 0 → ∀ η : Real, 0 < η →
    (∀ z : Real × Real, |f z - g z| ≤ η) → ∀ x : Real,
      |(1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) - (1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, g (z - y, y) ∂Pi ∂volume)| ≤ η * ((∫ y in Set.Ici (0 : Real), (Pi (Set.Ioi y)).toReal ∂volume) / (∫ omega, Y 1 omega ∂P)) := by
  intro f g hf hg hf0 hg0 η hη hsup x
  have hμ : 0 < (∫ omega, Y 1 omega ∂P) := hPositiveMean
  have hc : (0 : Real) ≤ 1 / (∫ omega, Y 1 omega ∂P) := le_of_lt (one_div_pos.mpr hμ)
  have hcore := Kyprianou.Ch05.jumpTruncatedDifferenceBound
    P Y Yleft death d Pi Phi hKilled hTriplet hLaplaceLaw hLeft U hPotential
    hFiniteMean hPositiveMean hNonLattice f g hf hg hf0 hg0 η hη hsup x
  calc |(1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) - (1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, g (z - y, y) ∂Pi ∂volume)|
      = (1 / (∫ omega, Y 1 omega ∂P)) * |(∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) - (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, g (z - y, y) ∂Pi ∂volume)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    _ ≤ (1 / (∫ omega, Y 1 omega ∂P)) * (η * (∫ y in Set.Ici (0 : Real), (Pi (Set.Ioi y)).toReal ∂volume)) :=
        mul_le_mul_of_nonneg_left hcore hc
    _ = η * ((∫ y in Set.Ici (0 : Real), (Pi (Set.Ioi y)).toReal ∂volume) / (∫ omega, Y 1 omega ∂P)) := by ring
