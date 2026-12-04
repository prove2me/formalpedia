-- Prove2me | solution 2 for Kyprianou.Ch07.upwardCreepingLevyTripletCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T07:32:44.69148+00:00
-- url     : https://prove2.me/submissions/ab84cfcd-baa6-4ac5-897b-77857c16416d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_bd.hex_aa.Thm_Kyprianou_Ch07_exercise7_6_FiniteVariationCreepingDrift
import Theorems.hex_c6.hex_d0.Thm_Kyprianou_Ch07_exercise7_6_GaussianAndTwoSidedCreeping
import Theorems.hex_77.hex_fc.Thm_Kyprianou_Ch07_upwardCreepingTripletPureJumpUBVCriterionV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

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
  classical
  let Psi (θ : ℝ) : ℂ := -(Complex.I * ((b * θ : ℝ) : ℂ) -
      (((sigma2 : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) +
      ∫ x : ℝ, (Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ)) - 1 -
        (if |x| < 1 then Complex.I * ((θ*x : ℝ) : ℂ) else 0)) ∂Pi)
  have hp (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ * X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
    simpa only [Psi, neg_mul_neg] using hTriplet.2.2.2 t θ
  dsimp only
  by_cases hz : sigma2 = 0
  · by_cases hfin : (∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤
    · have hb := Kyprianou.Ch07.exercise7_6_FiniteVariationCreepingDrift P X b sigma2 Pi Psi hX hTriplet hp ⟨hz,hfin⟩
      simpa [hz, hfin] using hb
    · have hu := Kyprianou.Ch07.upwardCreepingTripletPureJumpUBVCriterionV2 P X b sigma2 Pi hX hNonCompound hTriplet hz hfin
      simpa [hz, hfin] using hu
  · have hpos : 0 < sigma2 := pos_iff_ne_zero.mpr hz
    have hg := ((Kyprianou.Ch07.exercise7_6_GaussianAndTwoSidedCreeping P X b sigma2 Pi Psi hX hTriplet hp).2.mpr hpos).1
    simp [hpos, hg]
