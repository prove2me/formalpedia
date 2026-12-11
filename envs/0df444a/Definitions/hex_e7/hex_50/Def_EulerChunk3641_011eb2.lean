-- Prove2me | Definitions.hex_e7.hex_50.Def_EulerChunk3641_011eb2
-- name    : EulerChunk3641_011eb2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:14:07.143149+00:00
-- url     : https://prove2.me/theorems/e7509900-ab02-5616-8923-93f8fab820fd
-- title:
--   EulerChunk3641_011eb2
-- statement:
--   EulerChunk3641_011eb2 following restaged handoff handoffs/euler/011eb2/chunk_011eb2.lean. Euler chunk 011eb restaged with L1 import Definitions.Def_EulerChunk3641_011ea2 (predecessor PUBLISHED tid e9a916cc, job 49ba8387); body byte-identical to staged 011eb after the import block, replacing the burned Def_EulerChunk3641_011ea import (never published). Remaining 18 Mathlib imports verbatim. Verified by gate rebuild EXIT0 against the 011ea2 olean in sandbox.
-- source:
--   Local v4.33.1 port; see handoffs/euler/011eb2/chunk_011eb2.lean (gate run141 restage).

import Definitions.hex_e9.hex_a9.Def_EulerChunk3641_011ea2
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! Two local energy steps for smooth harmonic functions on the unit ball. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff

def outerDerivativeBound : ℝ := derivativeBound outerCutoff outer_compact outer_smooth 1
def middleDerivativeBound : ℝ := derivativeBound middleCutoff middle_compact middle_smooth 1
def innerDerivativeBound : ℝ := derivativeBound innerCutoff inner_compact inner_smooth 1
def innerSecondBound : ℝ := derivativeBound innerCutoff inner_compact inner_smooth 2

theorem outer_bound_nonneg : 0 ≤ outerDerivativeBound :=
  le_trans (by norm_num) (one_le_derivativeBound _ _ _ _)
theorem middle_bound_nonneg : 0 ≤ middleDerivativeBound :=
  le_trans (by norm_num) (one_le_derivativeBound _ _ _ _)
theorem inner_bound_nonneg : 0 ≤ innerDerivativeBound :=
  le_trans (by norm_num) (one_le_derivativeBound _ _ _ _)
theorem inner_second_nonneg : 0 ≤ innerSecondBound :=
  le_trans (by norm_num) (one_le_derivativeBound _ _ _ _)

theorem outer_gradient_energy_le (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0) :
    (∫ x, outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2) ≤
      4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hi : Integrable (fun x => (1 : ℝ) ^ 2 * h x ^ 2) := by
    simpa only [one_pow, one_mul] using (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hb (x : Space) : ‖gradient outerCutoff x‖ ^ 2 ≤
      outerDerivativeBound ^ 2 * (1 : ℝ) ^ 2 := by
    simpa only [one_pow, mul_one, outerDerivativeBound] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_le_derivativeBound outerCutoff outer_compact outer_smooth x) 2
  have H := caccioppoli_weighted_bound outerCutoff (fun _ => 1) h outerDerivativeBound
    outer_compact outer_smooth hh
    (fun x hx => hharmonic x (outer_support_unitBall hx)) hi hb
  simpa only [one_pow, one_mul, ← lpNorm_sq_eq_integral_sq h hLp] using H

theorem outer_partial_energy_le (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (∫ x, outerCutoff x ^ 2 * partialDerivative h i x ^ 2) ≤
      4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hcomp : (∫ x, outerCutoff x ^ 2 * partialDerivative h i x ^ 2) ≤
      ∫ x, outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2 :=
    integral_mono
      (integrable_weighted_square _ _ outer_compact outer_smooth.continuous
        (contDiff_partialDerivative h hh i).continuous)
      (integrable_weighted_gradient_square _ _ outer_compact outer_smooth.continuous hh)
      (fun x => mul_le_mul_of_nonneg_left (partialDerivative_sq_le_gradient_sq h i x)
        (sq_nonneg (outerCutoff x)))
  exact hcomp.trans (outer_gradient_energy_le h hh hLp hharmonic)

theorem middle_second_energy_le (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (∫ x, middleCutoff x ^ 2 * ‖gradient (partialDerivative h i) x‖ ^ 2) ≤
      16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2 := by
  have hhi := contDiff_partialDerivative h hh i
  have H := caccioppoli_weighted_bound middleCutoff outerCutoff (partialDerivative h i)
    middleDerivativeBound middle_compact middle_smooth hhi
    (fun x hx => partialDerivative_harmonic_on h hh _ Metric.isOpen_ball hharmonic i x
      (middle_support_unitBall hx))
    (integrable_weighted_square _ _ outer_compact outer_smooth.continuous hhi.continuous)
    (cutoff_gradient_majorant middleCutoff outerCutoff middleDerivativeBound
      (norm_gradient_le_derivativeBound _ middle_compact middle_smooth)
      (fun _ hx => outer_one_on_middle_support hx))
  calc
    _ ≤ 4 * middleDerivativeBound ^ 2 *
        (∫ x, outerCutoff x ^ 2 * partialDerivative h i x ^ 2) := H
    _ ≤ 4 * middleDerivativeBound ^ 2 *
        (4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) :=
      mul_le_mul_of_nonneg_left (outer_partial_energy_le h hh hLp hharmonic i) (by positivity)
    _ = _ := by ring

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Scalar coordinate product rules for the localized harmonic estimates. -/

noncomputable section

namespace EulerMeanHarmonic

open InnerProductSpace EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff

theorem partialDerivative_add {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivative (f + g) i x = partialDerivative f i x + partialDerivative g i x := by
  unfold partialDerivative
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem partialDerivative_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDerivative (f * g) i x = g x * partialDerivative f i x + f x * partialDerivative g i x := by
  rw [← gradient_coordinate, gradient_mul hf hg]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_coordinate]

theorem secondPartial_mul (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    partialDerivative (partialDerivative (f * g) i) i x =
      g x * partialDerivative (partialDerivative f i) i x +
        2 * partialDerivative f i x * partialDerivative g i x +
        f x * partialDerivative (partialDerivative g i) i x := by
  have heq : partialDerivative (f * g) i =
      g * partialDerivative f i + f * partialDerivative g i := by
    funext y
    exact partialDerivative_mul ((hf.differentiable (by simp)).differentiableAt)
      ((hg.differentiable (by simp)).differentiableAt) i
  have hdf := contDiff_partialDerivative f hf i
  have hdg := contDiff_partialDerivative g hg i
  have h₁ : DifferentiableAt ℝ (g * partialDerivative f i) x :=
    ((hg.mul hdf).differentiable (by simp)).differentiableAt
  have h₂ : DifferentiableAt ℝ (f * partialDerivative g i) x :=
    ((hf.mul hdg).differentiable (by simp)).differentiableAt
  rw [heq, partialDerivative_add h₁ h₂ i,
    partialDerivative_mul (f := g) (g := partialDerivative f i)
      ((hg.differentiable (by simp)).differentiableAt)
      ((hdf.differentiable (by simp)).differentiableAt),
    partialDerivative_mul (f := f) (g := partialDerivative g i)
      ((hf.differentiable (by simp)).differentiableAt)
      ((hdg.differentiable (by simp)).differentiableAt)]
  ring

theorem sq_add_three_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual second-derivative estimate for the localized harmonic function. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff

theorem localized_second_pointwise (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (i : Fin 3) (x : Space) :
    partialDerivative (partialDerivative (innerCutoff * h) i) i x ^ 2 ≤
      3 * (innerSecondBound ^ 2 * h x ^ 2 +
        4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2) +
        middleCutoff x ^ 2 * ‖gradient (partialDerivative h i) x‖ ^ 2) := by
  have hη₂ : partialDerivative (partialDerivative innerCutoff i) i x ^ 2 ≤
      innerSecondBound ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_secondPartial_le_derivativeBound innerCutoff inner_compact inner_smooth i x) 2
    simpa only [sq_abs, innerSecondBound] using h
  have hη₁ : partialDerivative innerCutoff i x ^ 2 ≤
      innerDerivativeBound ^ 2 * outerCutoff x ^ 2 :=
    (partialDerivative_sq_le_gradient_sq innerCutoff i x).trans
      (cutoff_gradient_majorant innerCutoff outerCutoff innerDerivativeBound
        (norm_gradient_le_derivativeBound innerCutoff inner_compact inner_smooth)
        (fun _ hx => outer_one_on_inner_support hx) x)
  have hη₀ : innerCutoff x ^ 2 ≤ middleCutoff x ^ 2 :=
    cutoff_square_majorant innerCutoff middleCutoff abs_inner_le_one
      (fun _ hx => middle_one_on_inner_support hx) x
  have ha : (h x * partialDerivative (partialDerivative innerCutoff i) i x) ^ 2 ≤
      innerSecondBound ^ 2 * h x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hη₂ (sq_nonneg (h x))]
  have hb : (2 * partialDerivative innerCutoff i x * partialDerivative h i x) ^ 2 ≤
      4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2) := by
    have H := mul_le_mul hη₁ (partialDerivative_sq_le_gradient_sq h i x)
      (sq_nonneg (partialDerivative h i x)) (by positivity)
    nlinarith
  have hc : (innerCutoff x * partialDerivative (partialDerivative h i) i x) ^ 2 ≤
      middleCutoff x ^ 2 * ‖gradient (partialDerivative h i) x‖ ^ 2 := by
    have H := mul_le_mul hη₀ (partialDerivative_sq_le_gradient_sq (partialDerivative h i) i x)
      (sq_nonneg _) (sq_nonneg _)
    nlinarith
  rw [secondPartial_mul innerCutoff h inner_smooth hh i x]
  have H := sq_add_three_le
    (h x * partialDerivative (partialDerivative innerCutoff i) i x)
    (2 * partialDerivative innerCutoff i x * partialDerivative h i x)
    (innerCutoff x * partialDerivative (partialDerivative h i) i x)
  nlinarith

def interiorSecondEnergyConstant : ℝ :=
  3 * (innerSecondBound ^ 2 + 16 * innerDerivativeBound ^ 2 * outerDerivativeBound ^ 2 +
    16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2)

theorem interiorSecondEnergyConstant_nonneg : 0 ≤ interiorSecondEnergyConstant := by
  unfold interiorSecondEnergyConstant
  positivity

theorem localized_second_memLp (h : Space → ℝ) (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    MemLp (partialDerivative (partialDerivative (innerCutoff * h) i) i) 2 volume := by
  have hc : HasCompactSupport (innerCutoff * h) := inner_compact.mul_right (f' := h)
  have hc₁ : HasCompactSupport (partialDerivative (innerCutoff * h) i) :=
    hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hc₂ : HasCompactSupport (partialDerivative (partialDerivative (innerCutoff * h) i) i) :=
    hc₁.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  exact (contDiff_partialDerivative _
    (contDiff_partialDerivative _ (inner_smooth.mul hh) i) i).continuous.memLp_of_hasCompactSupport hc₂

theorem localized_second_energy_le (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    (lpNorm (partialDerivative (partialDerivative (innerCutoff * h) i) i) 2 volume) ^ 2 ≤
      interiorSecondEnergyConstant * (lpNorm h 2 volume) ^ 2 := by
  have hL := localized_second_memLp h hh i
  have hiL := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).1 hL
  have hi₀ := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hi₁ := integrable_weighted_gradient_square outerCutoff h outer_compact outer_smooth.continuous hh
  have hi₂ := integrable_weighted_gradient_square middleCutoff (partialDerivative h i)
    middle_compact middle_smooth.continuous (contDiff_partialDerivative h hh i)
  have hiA := hi₀.const_mul (innerSecondBound ^ 2)
  have hiB := hi₁.const_mul (4 * innerDerivativeBound ^ 2)
  have hiAB : Integrable (fun x => innerSecondBound ^ 2 * h x ^ 2 +
      4 * innerDerivativeBound ^ 2 * (outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2)) := hiA.add hiB
  have H := integral_mono hiL ((hiAB.add hi₂).const_mul 3)
    (fun x => localized_second_pointwise h hh i x)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hiAB hi₂, integral_add hiA hiB,
    integral_const_mul, integral_const_mul, ← lpNorm_sq_eq_integral_sq h hLp] at H
  rw [lpNorm_sq_eq_integral_sq _ hL]
  calc
    _ ≤ 3 * (innerSecondBound ^ 2 * (lpNorm h 2 volume) ^ 2 +
        4 * innerDerivativeBound ^ 2 *
          (∫ x, outerCutoff x ^ 2 * ‖gradient h x‖ ^ 2) +
        ∫ x, middleCutoff x ^ 2 * ‖gradient (partialDerivative h i) x‖ ^ 2) := H
    _ ≤ 3 * (innerSecondBound ^ 2 * (lpNorm h 2 volume) ^ 2 +
        4 * innerDerivativeBound ^ 2 *
          (4 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) +
        16 * middleDerivativeBound ^ 2 * outerDerivativeBound ^ 2 * (lpNorm h 2 volume) ^ 2) := by
      gcongr
      · exact outer_gradient_energy_le h hh hLp hharmonic
      · exact middle_second_energy_le h hh hLp hharmonic i
    _ = _ := by unfold interiorSecondEnergyConstant; ring

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A proved interior bound for ordinary three-dimensional harmonic functions

The constant is built from fixed smooth cutoffs and the already proved Fourier
Sobolev inequality. It is independent of the harmonic function. The argument
uses two actual Caccioppoli estimates; no harmonic mean-value theorem or
interior regularity estimate is assumed.
-/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus EulerSobolev
open scoped ContDiff

theorem localized_second_norm_le (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (i : Fin 3) :
    lpNorm (partialDerivative (partialDerivative (innerCutoff * h) i) i) 2 volume ≤
      Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).1
  rw [mul_pow, Real.sq_sqrt interiorSecondEnergyConstant_nonneg]
  exact localized_second_energy_le h hh hLp hharmonic i

theorem localized_norm_le (h : Space → ℝ) (hLp : MemLp h 2 volume) :
    lpNorm (innerCutoff * h) 2 volume ≤ lpNorm h 2 volume := by
  have H : lpNorm (innerCutoff * h) 2 volume ≤ lpNorm (fun x => ‖h x‖) 2 volume := by
    apply lpNorm_mono_real hLp.norm
    intro x
    calc
      ‖(innerCutoff * h) x‖ = |innerCutoff x| * ‖h x‖ := by
        simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖h x‖ := mul_le_mul_of_nonneg_right (abs_inner_le_one x) (norm_nonneg _)
      _ = ‖h x‖ := one_mul _
  simpa only [lpNorm_norm hLp.aestronglyMeasurable] using H

def harmonicInteriorConstant : ℝ :=
  embeddingConstant 3 2 (by norm_num) *
    (1 + (2 * Real.pi) ^ (-2 : ℤ) * (3 * Real.sqrt interiorSecondEnergyConstant))

theorem harmonicInteriorConstant_nonneg : 0 ≤ harmonicInteriorConstant := by
  unfold harmonicInteriorConstant embeddingConstant
  positivity

/-- A genuine L²-to-pointwise interior estimate on the unit ball in R³. -/
theorem harmonic_pointwise_halfBall (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (x : Space) (hx : x ∈ Metric.closedBall 0 (1/2 : ℝ)) :
    |h x| ≤ harmonicInteriorConstant * lpNorm h 2 volume := by
  have hc : HasCompactSupport (innerCutoff * h) := inner_compact.mul_right (f' := h)
  have H := scalar_pointwise_le_H2 (innerCutoff * h) (inner_smooth.mul hh) hc x
  have hval : (innerCutoff * h) x = h x := by
    rw [Pi.mul_apply, inner_one_on_halfBall hx, one_mul]
  rw [hval] at H
  have hsum : (∑ i : Fin 3,
      lpNorm (partialDerivative (partialDerivative (innerCutoff * h) i) i) 2 volume) ≤
      3 * (Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume) := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      localized_second_norm_le h hh hLp hharmonic i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using hsum
  calc
    _ ≤ embeddingConstant 3 2 (by norm_num) *
        (lpNorm (innerCutoff * h) 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
          ∑ i : Fin 3, lpNorm (partialDerivative (partialDerivative (innerCutoff * h) i) i) 2 volume) := H
    _ ≤ embeddingConstant 3 2 (by norm_num) *
        (lpNorm h 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
          (3 * (Real.sqrt interiorSecondEnergyConstant * lpNorm h 2 volume))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact add_le_add (localized_norm_le h hLp)
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by unfold harmonicInteriorConstant; ring

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! A dimensional r³ localization estimate, derived from the interior bound. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open scoped ContDiff

def harmonicSmallBallConstant : ℝ :=
  (Real.pi * 4 / 3) * harmonicInteriorConstant ^ 2

theorem harmonicSmallBallConstant_nonneg : 0 ≤ harmonicSmallBallConstant := by
  unfold harmonicSmallBallConstant
  positivity

theorem volume_ball_toReal (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : Space) r)).toReal = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

/-- The mass on a ball of radius r is bounded by r³ times the global L² mass. -/
theorem harmonic_smallBall_energy (h : Space → ℝ) (hh : ContDiff ℝ ∞ h)
    (hLp : MemLp h 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ h x = 0)
    (r : ℝ) (hr : 0 ≤ r) (hrhalf : r ≤ 1/2) :
    (∫ x in Metric.ball (0 : Space) r, h x ^ 2) ≤
      harmonicSmallBallConstant * r ^ 3 * lpNorm h 2 volume ^ 2 := by
  have hi : Integrable (fun x => h x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
  have hbound : ∀ x ∈ Metric.ball (0 : Space) r,
      h x ^ 2 ≤ (harmonicInteriorConstant * lpNorm h 2 volume) ^ 2 := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : Space) (1/2 : ℝ) :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrhalf)) hx
    have H := harmonic_pointwise_halfBall h hh hLp hharmonic x hx'
    calc
      h x ^ 2 = |h x| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) H 2
  calc
    _ ≤ ∫ _x in Metric.ball (0 : Space) r,
        (harmonicInteriorConstant * lpNorm h 2 volume) ^ 2 := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ball_lt_top.ne))
        Metric.isOpen_ball.measurableSet hbound
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      change (volume (Metric.ball (0 : Space) r)).toReal * _ = _
      rw [volume_ball_toReal r hr]
      unfold harmonicSmallBallConstant
      ring

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual compact mollification on R³ is smooth and contractive on scalar L². -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff Convolution

def scalarMollification (φ : ContDiffBump (0 : Space)) (f : Space → ℝ) : Space → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem scalarMollification_smooth (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (scalarMollification φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed (hf.locallyIntegrable (by norm_num))

/-- The elementary variance inequality for the actual normalized convolution. -/
theorem scalarMollification_sq_le (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) (x : Space) :
    scalarMollification φ f x ^ 2 ≤ scalarMollification φ (fun y => f y ^ 2) x := by
  let m := scalarMollification φ f x
  have hi : Integrable (fun y => φ.normed volume y * f (x-y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous (hf.locallyIntegrable (by norm_num)) x
  have hf2 : Integrable (fun y => f y ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hi2 : Integrable (fun y => φ.normed volume y * f (x-y)^2) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous hf2.locallyIntegrable x
  have hi0 := φ.integrable_normed (μ := (volume : Measure Space))
  have H : (∫ y, (2*m) * (φ.normed volume y * f (x-y)) -
      m^2 * φ.normed volume y) ≤ ∫ y, φ.normed volume y * f (x-y)^2 := by
    apply integral_mono ((hi.const_mul (2*m)).sub (hi0.const_mul (m^2))) hi2
    intro y
    change (2*m) * (φ.normed volume y * f (x-y)) -
      m^2 * φ.normed volume y ≤ φ.normed volume y * f (x-y)^2
    have h := mul_nonneg (φ.nonneg_normed (μ := (volume : Measure Space)) y)
      (sq_nonneg (f (x-y)-m))
    nlinarith
  rw [integral_sub (hi.const_mul (2*m)) (hi0.const_mul (m^2)),
    integral_const_mul, integral_const_mul, φ.integral_normed] at H
  have hm : (∫ y, φ.normed volume y * f (x-y)) = m := rfl
  rw [hm] at H
  change m^2 ≤ ∫ y, φ.normed volume y * f (x-y)^2
  nlinarith

theorem scalarMollification_sq_integrable (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) :
    Integrable (fun x => scalarMollification φ f x ^ 2) volume := by
  have hf2 : Integrable (fun y => f y ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  have hc : Integrable (scalarMollification φ (fun y => f y ^ 2)) volume :=
    φ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf2
  apply hc.mono' ((scalarMollification_smooth φ f hf).continuous.pow 2).aestronglyMeasurable
  filter_upwards [] with x
  change ‖scalarMollification φ f x ^ 2‖ ≤ _
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (scalarMollification φ f x))] using
    scalarMollification_sq_le φ f hf x

theorem scalarMollification_memLp (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) :
    MemLp (scalarMollification φ f) 2 volume :=
  (memLp_two_iff_integrable_sq
    (scalarMollification_smooth φ f hf).continuous.aestronglyMeasurable).2
    (scalarMollification_sq_integrable φ f hf)

theorem scalarMollification_energy_le (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) :
    lpNorm (scalarMollification φ f) 2 volume ^ 2 ≤ lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_sq _ (scalarMollification_memLp φ f hf),
    lpNorm_sq_eq_integral_sq _ hf]
  have hf2 : Integrable (fun y => f y ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  calc
    _ ≤ ∫ x, scalarMollification φ (fun y => f y ^ 2) x :=
      integral_mono (scalarMollification_sq_integrable φ f hf)
        (φ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf2)
        (scalarMollification_sq_le φ f hf)
    _ = _ := by
      rw [scalarMollification, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        φ.integrable_normed hf2, φ.integral_normed]
      simp only [ContinuousLinearMap.lsmul_apply, one_smul]

theorem scalarMollification_norm_le (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume) :
    lpNorm (scalarMollification φ f) 2 volume ≤ lpNorm f 2 volume :=
  (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).1 (scalarMollification_energy_le φ f hf)

end EulerMeanHarmonic
end
end EulerChunkUnit


