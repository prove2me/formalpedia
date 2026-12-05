-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceBVDampedScale_smoothness_iff_jumpTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:03:50.398027+00:00
-- url     : https://prove2.me/submissions/c6169d20-013e-492d-81f1-1510d1fa677c

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_86.hex_9d.Thm_Kyprianou_Ch08_StageB_geometricScaleCdf_smoothness_iff_kernelV1
import Theorems.hex_ed.hex_1e.Thm_Kyprianou_Ch08_StageB_chooseScaleDampingWithHalfMassV1
import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_e5.hex_6f.Thm_Kyprianou_Ch08_StageB_dampedScalePrimitiveGeometricRenewalV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Theorems.hex_78.hex_8b.Thm_Kyprianou_Ch08_StageB_withDensity_positiveRestriction_eq_of_causalV1
import Theorems.hex_13.hex_43.Thm_Kyprianou_Ch08_StageB_affineExponentialMultiplier_contDiffOn_iffV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch08_StageB_contDiffOnIoiIffPrimitivePerturbationV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) (hW : IsQScale ψ q W) (n : ℕ) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) W (Ioi (0 : ℝ)) ↔
      ContDiffOn ℝ n (descendingJumpTail D.triplet.levyMeasure) (Ioi (0 : ℝ)) := by
  obtain ⟨θ,hθ,hΦ,_hdr,hsmall⟩ := chooseScaleDampingWithHalfMassV1 Ω P D ψ hψ hBV q hq
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  let K := descendingJumpTail D.triplet.levyMeasure
  let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x+q)))
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (κ x))
  let M := fun n => measureConvolvePow ν n
  let F := fun x : ℝ => Real.exp (-θ*x) * W x
  let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
  let ρ := ∫ x : ℝ, κ x
  obtain ⟨hd,hκm,hκI,hκp,hκz,hκA,_,_⟩ :=
    discountedScaleCausalSubcriticalTailV1 Ω P D ψ hψ hBV q θ hq hθ hΦ
  obtain ⟨G,hGf,hU,hCDF,hsum⟩ :=
    dampedScalePrimitiveGeometricRenewalV1 Ω P D ψ W hψ hBV q θ hq hθ hΦ hW
  have : IsFiniteMeasure G := ⟨hGf.lt_top⟩
  have hG : G = Measure.sum M := by
    ext A hA
    rw [hsum A hA, Measure.sum_apply _ hA]
  have hM0 : M 0 = Measure.dirac (0 : ℝ) := rfl
  have hν : ν = volume.withDensity (fun x => ENNReal.ofReal (κ x)) :=
    withDensity_positiveRestriction_eq_of_causalV1 κ hκz
  have hMrec (n : ℕ) : M (n+1) =
      (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n) := by
    change ν.conv (M n) = _
    rw [hν]
  have hFc : ContinuousOn F (Ici (0 : ℝ)) := by
    exact (by fun_prop : ContinuousOn (fun x : ℝ => Real.exp (-θ*x)) (Ici 0)).mul hW.2.2.2.1
  have hFp (x : ℝ) (_ : 0 ≤ x) : 0 ≤ F x := mul_nonneg (Real.exp_nonneg _) (hW.2.2.1 x)
  have hUc : ContinuousOn U (Ici (0 : ℝ)) :=
    (positiveScalePrimitiveContinuousV1 F hFc hFp d θ (le_of_lt hd) hθ.le).1
  let Fc := fun x : ℝ => F (max x 0)
  have hFca : Continuous Fc := by
    apply continuousOn_univ.mp
    exact hFc.comp ((continuous_id.max continuous_const).continuousOn)
      (fun x _ => le_max_right x 0)
  have hFEq (x : ℝ) (hx : 0 ≤ x) : Fc x = F x := by dsimp [Fc]; rw [max_eq_left hx]
  have hFm : Measurable F := by
    have heq : (Ici (0 : ℝ)).indicator Fc = F := by
      funext x
      by_cases hx : x ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hx, hFEq x hx]
      · rw [indicator_of_notMem hx]
        change 0 = Real.exp (-θ*x) * W x
        rw [hW.2.1 x (lt_of_not_ge hx), mul_zero]
    rw [← heq]
    exact hFca.measurable.indicator measurableSet_Ici
  have hFi (x : ℝ) (hx : 0 < x) : IntervalIntegrable F volume 0 x :=
    (hFca.intervalIntegrable _ _).congr_uIoo (fun y hy => by
      rw [uIoo_of_le hx.le] at hy
      exact hFEq y hy.1.le)
  have hStep1 := affineExponentialMultiplier_contDiffOn_iffV1 W F 1 (-θ) 0 one_ne_zero (n+1)
    (Ioi (0 : ℝ)) (fun x _ => by simp [F])
  have hStep2 := contDiffOnIoiIffPrimitivePerturbationV1 F U d θ hd.ne' hFm hFi
    (hFc.mono Ioi_subset_Ici_self) (fun _ _ => rfl) (n+1)
  have hStep3 := geometricScaleCdf_smoothness_iff_kernelV1 κ U G ρ hκm hκI hκz hκp hκA
    rfl hsmall hUc hU hCDF M hG hM0 hMrec n
  have hStep4 := affineExponentialMultiplier_contDiffOn_iffV1 K κ d⁻¹ (-θ) q (inv_ne_zero hd.ne') n
    (Ioi (0 : ℝ)) (fun x hx => by
      rw [show κ x = _ from indicator_of_mem hx _, mul_assoc])
  have hStep3' : ContDiffOn ℝ (n+1 : ℕ) U (Ioi (0 : ℝ)) ↔ ContDiffOn ℝ n κ (Ioi (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hStep3
  simpa only [Nat.cast_add, Nat.cast_one] using hStep1.trans (hStep2.trans (hStep3'.trans hStep4.symm))
