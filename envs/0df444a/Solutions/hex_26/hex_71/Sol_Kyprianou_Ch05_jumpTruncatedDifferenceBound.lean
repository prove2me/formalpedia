-- Prove2me | solution 1 for Kyprianou.Ch05.jumpTruncatedDifferenceBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:36:40.779081+00:00
-- url     : https://prove2.me/submissions/9aa1692f-10f5-4c5f-9456-a66a9da6fbd8

import Theorems.hex_7b.hex_ac.Thm_Kyprianou_Ch05_subordinatorTailIntegrabilityV1
import Theorems.hex_52.hex_de.Thm_Kyprianou_Ch05_boundedJumpKernelIntegrableV1
import Theorems.hex_96.hex_c4.Thm_Kyprianou_Ch05_boundedJumpKernelDifferenceV1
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
/-- Tonelli core of jump stability: the unscaled truncated jump terms of two
uniformly close tests differ by at most eta times the total tail mass. -/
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
      |(∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) -
       (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, g (z - y, y) ∂Pi ∂volume)| ≤
        η * (∫ y in Set.Ici (0 : Real), (Pi (Set.Ioi y)).toReal ∂volume) := by
  intro f g hf hg _ _ η hη hclose x
  letI : SigmaFinite Pi :=
    (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  obtain ⟨ht,hfin⟩ := subordinatorTailIntegrabilityV1 P Y death d Pi Phi
    hKilled hTriplet hLaplaceLaw hFiniteMean
  obtain ⟨M,_,hM⟩ := hf.2
  obtain ⟨N,_,hN⟩ := hg.2
  let A := Set.Icc (0 : Real) x
  let F := fun y : Real => ∫ z in Set.Ioi y, f (z-y,y) ∂Pi
  let G := fun y : Real => ∫ z in Set.Ioi y, g (z-y,y) ∂Pi
  have hsub : A ⊆ Set.Ici (0 : Real) := fun _ hy => hy.1
  have hF : IntegrableOn F A volume :=
    (boundedJumpKernelIntegrableV1 Pi f hf.1 M hM ht hfin).mono_set hsub
  have hG : IntegrableOn G A volume :=
    (boundedJumpKernelIntegrableV1 Pi g hg.1 N hN ht hfin).mono_set hsub
  have hbound : ∀ᵐ y ∂volume.restrict A, ‖F y - G y‖ ≤ η * (Pi (Set.Ioi y)).toReal := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hfin] with y hy
    exact boundedJumpKernelDifferenceV1 Pi y hy.ne f g hf.1 hg.1 M N η hM hN hclose
  have hEta : IntegrableOn (fun y => η * (Pi (Set.Ioi y)).toReal)
      (Set.Ici (0 : Real)) volume := ht.const_mul η
  change |(∫ y in A, F y ∂volume) - (∫ y in A, G y ∂volume)| ≤ _
  rw [← integral_sub hF hG, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y in A, η * (Pi (Set.Ioi y)).toReal ∂volume :=
      norm_integral_le_of_norm_le (hEta.mono_set hsub) hbound
    _ = η * (∫ y in A, (Pi (Set.Ioi y)).toReal ∂volume) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set ht (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        (ae_of_all _ hsub)) hη.le
