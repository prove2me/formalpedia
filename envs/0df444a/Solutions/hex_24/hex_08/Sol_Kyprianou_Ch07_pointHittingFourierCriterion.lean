-- Prove2me | solution 1 for Kyprianou.Ch07.pointHittingFourierCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:31:29.754154+00:00
-- url     : https://prove2.me/submissions/1a57b7d9-ec85-4707-8647-d482af55ebc2

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_1d.hex_4f.Thm_pointHittingExistenceIffFourierKernelIntegrableV2
import Theorems.hex_aa.hex_6c.Thm_pointHittingGaussianFourierKernelIntegrableV2
import Theorems.hex_b5.hex_4e.Thm_pointHittingUnboundedVariationNonpolarSetIsUnivV2
import Theorems.hex_62.hex_6d.Thm_pointHittingBoundedVariationZeroDriftPolarV2
import Theorems.hex_ea.hex_bb.Thm_pointHittingBoundedVariationPositiveRangeClassificationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let C : Set Real := {x | 0 < P
       {omega : Omega | ∃ t : NNReal, 0 < t ∧ X t omega = x}}
    let hitsCriterion : Prop :=
      Integrable (fun theta : Real =>
        ((1 : Complex) / (1 + Psi theta)).re) volume
    let jumpFiniteVariation : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let finiteVariation : Prop := sigma2 = 0 ∧ jumpFiniteVariation
    let effectiveDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    let upwardsSubordinator : Prop :=
      ∀ᵐ omega ∂P, Monotone (fun t : NNReal => X t omega)
    let downwardsSubordinator : Prop :=
      ∀ᵐ omega ∂P, Monotone (fun t : NNReal => -X t omega)
    ((C.Nonempty ↔ hitsCriterion) ∧
     (0 < sigma2 → hitsCriterion ∧ C = Set.univ) ∧
     (sigma2 = 0 → ¬ jumpFiniteVariation →
       hitsCriterion → C = Set.univ) ∧
     (finiteVariation →
       ((hitsCriterion ↔ effectiveDrift ≠ 0) ∧
        (effectiveDrift ≠ 0 →
          ((upwardsSubordinator → C = Set.Ioi 0) ∧
           (downwardsSubordinator → C = Set.Iio 0) ∧
           (¬ upwardsSubordinator → ¬ downwardsSubordinator →
             C = Set.univ)))))) := by
  classical
  dsimp only
  have hK := pointHittingExistenceIffFourierKernelIntegrableV2 P X b sigma2 Pi Psi hX hNonCompound hTriplet hPsi
  have hA := pointHittingGaussianFourierKernelIntegrableV2 P X b sigma2 Pi Psi hX hNonCompound hTriplet hPsi
  have hB := pointHittingUnboundedVariationNonpolarSetIsUnivV2 P X b sigma2 Pi Psi hX hNonCompound hTriplet hPsi
  have hC := pointHittingBoundedVariationZeroDriftPolarV2 P X b sigma2 Pi Psi hX hNonCompound hTriplet hPsi
  have hD := pointHittingBoundedVariationPositiveRangeClassificationV2 P X b sigma2 Pi Psi hX hNonCompound hTriplet hPsi
  refine ⟨hK, fun h => ⟨hA h, hB (.inl h) (hA h)⟩,
    fun _ h => hB (.inr h), ?_⟩
  rintro ⟨hs,hj⟩
  refine ⟨⟨?_,?_⟩, hD hs hj⟩
  · intro hF hd
    exact hC hs hj hd (hK.mpr hF)
  · intro hd
    apply hK.mp
    obtain ⟨hp,hq,hh⟩ := hD hs hj hd
    by_cases hu : ∀ᵐ w ∂P, Monotone (fun t : NNReal => X t w)
    · rw [hp hu]
      exact ⟨1, by norm_num⟩
    by_cases hv : ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w)
    · rw [hq hv]
      exact ⟨-1, by norm_num⟩
    rw [hh hu hv]
    exact ⟨0,Set.mem_univ _⟩
