-- Prove2me | solution 1 for Kyprianou.Ch07.upwardCreepingLevyTripletCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T05:48:36.804566+00:00
-- url     : https://prove2.me/submissions/e4fdbde8-aa41-45f7-8e3e-1cb67d0d55e4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_69.hex_0b.Thm_Kyprianou_Ch07_gaussianComponentUpwardCreeping
import Theorems.hex_bd.hex_aa.Thm_Kyprianou_Ch07_exercise7_6_FiniteVariationCreepingDrift
import Theorems.hex_77.hex_fc.Thm_Kyprianou_Ch07_upwardCreepingTripletPureJumpUBVCriterionV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch07

/-- Theorem 7.11, complete three-case upward creeping criterion. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    let unboundedPureJump : Prop :=
      sigma2 = 0 ∧ ¬ finiteVariationJumpMass
    let mixedJumpCriterion : Prop :=
      (∫⁻ t : Real in Set.Ioc 0 1,
         ENNReal.ofReal (t^2) /
         (∫⁻ z : Real in Set.Ico (-1) 0,
            ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤
    (0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      ((sigma2 = 0 ∧ finiteVariationJumpMass ∧ 0 < canonicalDrift) ∨
       (0 < sigma2) ∨
       (unboundedPureJump ∧ mixedJumpCriterion))) := by
  let F : Prop :=
    (∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤
  let d : ℝ := b - ∫ x : ℝ in {x | |x| < 1}, x ∂Pi
  let J : Prop :=
    (∫⁻ t : ℝ in Set.Ioc 0 1, ENNReal.ofReal (t^2) /
      (∫⁻ z : ℝ in Set.Ico (-1) 0,
        ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤
  let hit : Prop :=
    0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1
  change hit ↔ ((sigma2 = 0 ∧ F ∧ 0 < d) ∨ (0 < sigma2) ∨
    ((sigma2 = 0 ∧ ¬ F) ∧ J))
  by_cases hGauss : 0 < sigma2
  · have hHit : hit :=
      gaussianComponentUpwardCreeping P X b sigma2 Pi hX hNonCompound hTriplet hGauss
    exact ⟨fun _ => Or.inr (Or.inl hGauss), fun _ => hHit⟩
  · have hz : sigma2 = 0 := le_antisymm (le_of_not_gt hGauss) (zero_le : 0 ≤ sigma2)
    by_cases hF : F
    · let Psi (θ : ℝ) : ℂ := -(Complex.I * ((b * θ : ℝ) : ℂ) -
          (((sigma2 : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) +
          ∫ x : ℝ, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
            (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂Pi)
      have hp (t : NNReal) (θ : ℝ) :
          (∫ w, Complex.exp (Complex.I * ((θ * X t w : ℝ) : ℂ)) ∂P) =
            Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
        simpa only [Psi, neg_mul_neg] using hTriplet.2.2.2 t θ
      have hBV : (hit ↔ 0 < d) :=
        exercise7_6_FiniteVariationCreepingDrift P X b sigma2 Pi Psi hX hTriplet hp ⟨hz,hF⟩
      constructor
      · intro hHit
        exact Or.inl ⟨hz,hF,hBV.mp hHit⟩
      · intro h
        rcases h with hh | hh | hh
        · exact hBV.mpr hh.2.2
        · exact (hGauss hh).elim
        · exact (hh.1.2 hF).elim
    · have hJ : (hit ↔ J) :=
        upwardCreepingTripletPureJumpUBVCriterionV2 P X b sigma2 Pi hX hNonCompound hTriplet hz hF
      constructor
      · intro hHit
        exact Or.inr (Or.inr ⟨⟨hz,hF⟩,hJ.mp hHit⟩)
      · intro h
        rcases h with hh | hh | hh
        · exact (hF hh.2.1).elim
        · exact (hGauss hh).elim
        · exact hJ.mpr hh.2

