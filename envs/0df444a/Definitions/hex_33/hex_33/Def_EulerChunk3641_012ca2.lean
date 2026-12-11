-- Prove2me | Definitions.hex_33.hex_33.Def_EulerChunk3641_012ca2
-- name    : EulerChunk3641_012ca2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:09:03.024056+00:00
-- url     : https://prove2.me/theorems/333384b8-6e09-5182-9b74-5d95ebe00f1f
-- title:
--   EulerChunk3641_012ca2
-- statement:
--   EulerChunk3641_012ca2 following staged handoff handoffs/euler/012ca2/chunk_012ca2.lean (gate run156 restage of EulerChunk3641_012ca). Euler chunk 012ca2 continuing the EulerChunk3641 sequence; predecessor EulerChunk3641_012bb2 is now published (job 45ea29cd PUBLISHED tid a1199b91-cd2a-556c-80b6-71dd961d31a2, published module Definitions.Def_EulerChunk3641_012bb2, run156 GET-once). The staged 012ca file imported the never-published Def_EulerChunk3641_012bb; gate156 re-pointed only that import line to Def_EulerChunk3641_012bb2, remaining imports and body byte-identical. Sandbox-validated under Lean v4.33.1 (lake build EXIT0).
-- source:
--   Local v4.33.1 port; see handoffs/euler/012ca2/chunk_012ca2.lean (gate run156).

import Definitions.hex_a1.hex_19.Def_EulerChunk3641_012bb2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.MeanValue

section EulerChunkUnit

/-! Factorial bounds for actual spatial derivatives of the localized Newtonian operator family. -/

noncomputable section


namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  EulerMeanCutoffCurl EulerGevrey Finset
open scoped ContDiff

theorem majorant_four_radius (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 0 n ≤ majorant (4*R) 0 n := by
  unfold majorant
  simp only [Nat.add_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (by linarith) n) (sq_nonneg _)

/-- One extra derivative costs a fixed factor in the Gevrey radius, not a factorial shift. -/
theorem majorant_next_four_radius (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    majorant R 0 (n+1) ≤ R * majorant (4*R) 0 n := by
  have hs : ((n : ℝ)+1)^2 ≤ (4 : ℝ)^n := by
    calc
      _ ≤ ((2 : ℝ)^n)^2 := pow_le_pow_left₀ (by positivity)
        (EulerPacketUniformScaleSums.stage_count_le_two_pow n) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
  have H := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (mul_nonneg hR (pow_nonneg hR n)) (sq_nonneg (n.factorial : ℝ)))
  unfold majorant
  simp only [Nat.add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ, mul_pow]
  nlinarith only [H]

def cutoffGevreyAmplitude (supportRadius coefficientRadius coefficientSize : ℝ) : ℝ :=
  3 * cutoffCurlConstant * coefficientSize *
    (1 + coefficientRadius *
      (volume (Metric.closedBall (0 : Space) supportRadius)).toReal ^ (1/3 : ℝ))

theorem cutoffGevreyAmplitude_nonneg (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) :
    0 ≤ cutoffGevreyAmplitude R Rc C := by
  unfold cutoffGevreyAmplitude
  have h := cutoffCurlConstant_pos.le
  positivity

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoffOperation_gevrey (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ)
    (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => L (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n := by
  have H := cutoffOperation_iteratedFDeriv_bound L hadd hsmul hsub hbound n χ R
    (C * majorant Rc 0 n) (C * majorant Rc 0 (n+1))
    (mul_nonneg hC (majorant_nonneg Rc hRc _ _))
    (mul_nonneg hC (majorant_nonneg Rc hRc _ _)) hs (hb n) (hb (n+1)) a
  have hV : 0 ≤ (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ) := by positivity
  have hinner := add_le_add
    (mul_le_mul_of_nonneg_left (majorant_four_radius Rc hRc n) hC)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (majorant_next_four_radius Rc hRc n) hC) hV)
  apply H.trans
  calc
    _ ≤ 3 * cutoffCurlConstant *
        (C * majorant (4*Rc) 0 n + C * (Rc * majorant (4*Rc) 0 n) *
          (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)
    _ = _ := by unfold cutoffGevreyAmplitude; ring

end LinearCutoffOperation

theorem cutoffCurl_gevrey (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => cutoffCurl (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n :=
  cutoffOperation_gevrey cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ R Rc C hRc hC hs hb n a

theorem weakPotential_gevrey (χ : Cutoff) (R Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hs : tsupport χ.field ⊆ Metric.closedBall (0 : Space) R)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => weakPotential (χ.translate b)) a‖ ≤
      cutoffGevreyAmplitude R Rc C * majorant (4*Rc) 0 n :=
  cutoffOperation_gevrey weakPotential weakPotential_add weakPotential_scale weakPotential_sub
    weakPotential_operatorNorm_le χ R Rc C hRc hC hs hb n a

/-- The true derivatives split between the two cutoff positions by the bilinear derivative rule. -/
theorem mixedBoundaryOperator_iteratedFDeriv_le (χ ψ : Cutoff) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n
      (fun b : Space => mixedBoundaryOperator (χ.translate b) (ψ.translate b)) a‖ ≤
      ∑ k ∈ range (n+1), (n.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (fun b : Space => cutoffCurl (χ.translate b)) a‖ *
        ‖iteratedFDeriv ℝ (n-k) (fun b : Space => weakPotential (ψ.translate b)) a‖ := by
  have h :=
    (ContinuousLinearMap.compL ℝ L2 homogeneousSpace L2).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (f := fun b : Space => cutoffCurl (χ.translate b))
      (g := fun b : Space => weakPotential (ψ.translate b))
      (cutoffCurl_contDiff χ) (weakPotential_contDiff ψ) a (n := n) ENat.LEInfty.out
      (by
        convert ContinuousLinearMap.norm_compL_le ℝ L2 homogeneousSpace L2 using 1)
  exact h

/-- Factorial estimates follow from the genuine operator family, at every order and parameter. -/
theorem mixedBoundaryOperator_gevrey (χ ψ : Cutoff) (Rχ Rψ Rc Cχ Cψ : ℝ)
    (hRc : 0 ≤ Rc) (hCχ : 0 ≤ Cχ) (hCψ : 0 ≤ Cψ)
    (hsχ : tsupport χ.field ⊆ Metric.closedBall (0 : Space) Rχ)
    (hsψ : tsupport ψ.field ⊆ Metric.closedBall (0 : Space) Rψ)
    (hbχ : ∀ n x, ‖iteratedFDeriv ℝ n χ.field x‖ ≤ Cχ * majorant Rc 0 n)
    (hbψ : ∀ n x, ‖iteratedFDeriv ℝ n ψ.field x‖ ≤ Cψ * majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n
      (fun b : Space => mixedBoundaryOperator (χ.translate b) (ψ.translate b)) a‖ ≤
      3 * cutoffGevreyAmplitude Rχ Rc Cχ * cutoffGevreyAmplitude Rψ Rc Cψ *
        majorant (4*Rc) 0 n := by
  have H := sequence_product_majorant (4*Rc)
    (cutoffGevreyAmplitude Rχ Rc Cχ) (cutoffGevreyAmplitude Rψ Rc Cψ)
    (mul_nonneg (by norm_num) hRc)
    (cutoffGevreyAmplitude_nonneg Rχ Rc Cχ hRc hCχ)
    (cutoffGevreyAmplitude_nonneg Rψ Rc Cψ hRc hCψ) 0 0
    (fun k => ‖iteratedFDeriv ℝ k (fun b : Space => cutoffCurl (χ.translate b)) a‖)
    (fun k => ‖iteratedFDeriv ℝ k (fun b : Space => weakPotential (ψ.translate b)) a‖)
    (fun k => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact cutoffCurl_gevrey χ Rχ Rc Cχ hRc hCχ hsχ hbχ k a)
    (fun k => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact weakPotential_gevrey ψ Rψ Rc Cψ hRc hCψ hsψ hbψ k a) n
  exact (mixedBoundaryOperator_iteratedFDeriv_le χ ψ n a).trans ((le_abs_self _).trans H)

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-! The source boundary operator has uniform Gevrey bounds under physical cutoff rescaling. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest
  EulerMeanCutoffCurl EulerGevrey
open scoped ContDiff

def cutoffUnitBallFactor : ℝ := (Real.pi * 4 / 3) ^ (1/3 : ℝ)

theorem cutoffUnitBallFactor_nonneg : 0 ≤ cutoffUnitBallFactor := by
  unfold cutoffUnitBallFactor
  positivity

theorem closedBall_volume_oneThird (R : ℝ) (hR : 0 ≤ R) :
    (volume (Metric.closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ) = R * cutoffUnitBallFactor := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity),
    Real.mul_rpow (pow_nonneg hR 3) (by positivity), ← Real.rpow_natCast_mul hR]
  norm_num [cutoffUnitBallFactor]

def scaledCutoffGevreySize : ℝ := (9 * (1 + 3 / EulerGevreyCutoff.bumpMass)^2)^3

theorem scaledCutoffGevreySize_nonneg : 0 ≤ scaledCutoffGevreySize := by
  unfold scaledCutoffGevreySize
  positivity

/-- The exact scaling factor is retained, so the L³ derivative term will cancel the support radius. -/
theorem scaledCutoff_scaledRadiusGevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (scaledCutoff ℓ hℓ).field x‖ ≤
      scaledCutoffGevreySize * majorant (256*ℓ) 0 n := by
  change ‖iteratedFDeriv ℝ n (fun y => EulerSpatialCutoffs.outerCutoff (ℓ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul ℓ
    (EulerSpatialCutoffs.outerCutoff_contDiff.of_le ENat.LEInfty.out), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hℓ.le n)]
  have H := mul_le_mul_of_nonneg_left (EulerSpatialCutoffs.outerCutoff_gevrey n (ℓ • x))
    (pow_nonneg hℓ.le n)
  apply H.trans_eq
  unfold scaledCutoffGevreySize majorant
  simp only [Nat.add_zero, mul_pow]
  ring

theorem scaledCutoff_support_ball (ℓ : ℝ) (hℓ : 0 < ℓ) :
    tsupport (scaledCutoff ℓ hℓ).field ⊆ Metric.closedBall (0 : Space) (2*ℓ⁻¹) := by
  intro x hx
  have H := scaledCutoff_support ℓ hℓ hx
  change ‖ℓ • x‖ ≤ 2 at H
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ] at H
  have H' := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hℓ.le)
  simp only [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] at H'
  simpa only [Metric.mem_closedBall, dist_zero_right, mul_comm] using H'

/-- This is one fixed dimensional constant, independent of the physical scale. -/
def scaledCutoffOperatorAmplitude : ℝ :=
  3 * cutoffCurlConstant * scaledCutoffGevreySize * (1 + 512 * cutoffUnitBallFactor)

theorem scaledCutoffOperatorAmplitude_nonneg : 0 ≤ scaledCutoffOperatorAmplitude := by
  unfold scaledCutoffOperatorAmplitude
  have h₁ := cutoffCurlConstant_pos.le
  have h₂ := scaledCutoffGevreySize_nonneg
  have h₃ := cutoffUnitBallFactor_nonneg
  positivity

theorem scaledCutoff_amplitude (ℓ : ℝ) (hℓ : 0 < ℓ) :
    cutoffGevreyAmplitude (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize =
      scaledCutoffOperatorAmplitude := by
  unfold cutoffGevreyAmplitude scaledCutoffOperatorAmplitude
  rw [closedBall_volume_oneThird (2*ℓ⁻¹) (by positivity)]
  rw [show (256*ℓ) * (2*ℓ⁻¹ * cutoffUnitBallFactor) =
    512 * (ℓ*ℓ⁻¹) * cutoffUnitBallFactor by ring, mul_inv_cancel₀ hℓ.ne', mul_one]

theorem scaled_majorant_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) :
    majorant (4*(256*ℓ)) 0 n ≤ majorant 1024 0 n := by
  unfold majorant
  simp only [Nat.add_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by linarith) n

theorem scaledCutoffCurl_gevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n
      (fun b : Space => cutoffCurl ((scaledCutoff ℓ hℓ).translate b)) a‖ ≤
      scaledCutoffOperatorAmplitude * majorant 1024 0 n := by
  have H := cutoffCurl_gevrey (scaledCutoff ℓ hℓ) (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize
    (by positivity) scaledCutoffGevreySize_nonneg (scaledCutoff_support_ball ℓ hℓ)
    (scaledCutoff_scaledRadiusGevrey ℓ hℓ) n a
  rw [scaledCutoff_amplitude ℓ hℓ] at H
  exact H.trans (mul_le_mul_of_nonneg_left (scaled_majorant_le ℓ hℓ.le hℓ1 n)
    scaledCutoffOperatorAmplitude_nonneg)

theorem scaledWeakPotential_gevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n
      (fun b : Space => weakPotential ((scaledCutoff ℓ hℓ).translate b)) a‖ ≤
      scaledCutoffOperatorAmplitude * majorant 1024 0 n := by
  have H := weakPotential_gevrey (scaledCutoff ℓ hℓ) (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize
    (by positivity) scaledCutoffGevreySize_nonneg (scaledCutoff_support_ball ℓ hℓ)
    (scaledCutoff_scaledRadiusGevrey ℓ hℓ) n a
  rw [scaledCutoff_amplitude ℓ hℓ] at H
  exact H.trans (mul_le_mul_of_nonneg_left (scaled_majorant_le ℓ hℓ.le hℓ1 n)
    scaledCutoffOperatorAmplitude_nonneg)

def scaledBoundaryOperatorAmplitude : ℝ := 3 * scaledCutoffOperatorAmplitude^2

theorem scaledBoundaryOperatorAmplitude_nonneg : 0 ≤ scaledBoundaryOperatorAmplitude := by
  unfold scaledBoundaryOperatorAmplitude
  positivity

/-- The source operator is genuinely smooth in the entire spatial translation parameter. -/
theorem scaledBoundaryOperator_contDiff (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (fun a : Space => boundaryOperator ((scaledCutoff ℓ hℓ).translate a)) :=
  mixedBoundaryOperator_contDiff (scaledCutoff ℓ hℓ) (scaledCutoff ℓ hℓ)

/-- All actual operator derivatives have an unshifted Gevrey-two bound, uniformly for 0 < ℓ ≤ 1. -/
theorem scaledBoundaryOperator_gevrey (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n
      (fun b : Space => boundaryOperator ((scaledCutoff ℓ hℓ).translate b)) a‖ ≤
      scaledBoundaryOperatorAmplitude * majorant 1024 0 n := by
  have H := mixedBoundaryOperator_gevrey (scaledCutoff ℓ hℓ) (scaledCutoff ℓ hℓ)
    (2*ℓ⁻¹) (2*ℓ⁻¹) (256*ℓ) scaledCutoffGevreySize scaledCutoffGevreySize
    (by positivity) scaledCutoffGevreySize_nonneg scaledCutoffGevreySize_nonneg
    (scaledCutoff_support_ball ℓ hℓ) (scaledCutoff_support_ball ℓ hℓ)
    (scaledCutoff_scaledRadiusGevrey ℓ hℓ) (scaledCutoff_scaledRadiusGevrey ℓ hℓ) n a
  rw [scaledCutoff_amplitude ℓ hℓ] at H
  have Hb := H.trans (mul_le_mul_of_nonneg_left (scaled_majorant_le ℓ hℓ.le hℓ1 n)
    (mul_nonneg (mul_nonneg (by norm_num) scaledCutoffOperatorAmplitude_nonneg)
      scaledCutoffOperatorAmplitude_nonneg))
  simpa only [mixedBoundaryOperator_diagonal, scaledBoundaryOperatorAmplitude, pow_two, mul_assoc] using Hb

end EulerMeanBoundary
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual source mean coordinate inverse has Gevrey spatial bounds

The spatial lower bound, operator smoothness, cutoff derivatives, fixed-space
transport, and inverse recurrence are all supplied by proved constructions.
The remaining quantitative inputs are literal spatial derivatives of the given
matrix coefficients and the actual translation derivatives of the forcing.
-/

noncomputable section

namespace EulerMeanSourceGevrey

open MeasureTheory Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanCoefficients EulerMeanBoundary EulerMeanHarmonic EulerMeanSourceInverse
  EulerMeanVariationalInverse EulerMeanFixedSpaceInverse EulerMeanSourceFixedInverse
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTranslatedGevrey
  EulerTimeLp EulerCoerciveProjection EulerGevrey EulerOperatorGevreyCalculus
open scoped NNReal ContDiff

/-- True spatial coefficient bounds become bounds for the conjugated operator path. -/
theorem translatedPath_bound (T : ℝ)
    (F : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbound : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → Space →L[ℝ] Space) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b (operatorPath T F.field)) a‖ ≤ C*majorant R 0 n := by
  simpa only [translatePath_operatorPath] using
    norm_iteratedFDeriv_operatorPathTranslation_le T F n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hbound n) a

/-- The initial matrix multiplier has the same literal spatial derivative bounds. -/
theorem translatedMultiplier_bound
    (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbound : ∀ n x, ‖iteratedFDeriv ℝ n (M0.field : Space → Space →L[ℝ] Space) x‖ ≤ C*majorant R 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => translateOperator b (multiplier M0.field)) a‖ ≤ C*majorant R 0 n := by
  simpa only [translateOperator_multiplier] using
    norm_iteratedFDeriv_multiplierTranslation_le M0 n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hbound n) a

variable (T : ℝ) (hT : 0 ≤ T) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
  (F F₁ H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
  (hL : boundaryLocalizationC1*Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
  (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v : Space, -Be*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v : Space, -Bc*‖v‖^2 ≤ ⟪M0.field x v,v⟫_ℝ)
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (operatorPath T F.field t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (EulerVolterraConvolution.extendPath T hT (operatorPath T F.field))
      (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hF0 : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t x v, ⟪H.field t x v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2)+Be*T+boundaryLocalizationC2*Bc*r^3*T ≤ 1/2)

include hℓ1 in
/-- The source coordinate solver obeys all-order genuine spatial estimates.
Its coercivity and cutoff assumptions have already been discharged. -/
theorem sourceCoordinateSolver_translation_gevrey
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f))
    (Rc R M CF CF₁ CH CM Cf : ℝ) (hRc : 1024 ≤ Rc)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM) (hCf : 0 ≤ Cf)
    (hM : 1 ≤ M)
    (hMC : (sourceFixedCoercivity T F F₁ FInv)⁻¹*
      operatorAmplitude T CF CF₁ CH CM scaledBoundaryOperatorAmplitude L ≤ M)
    (hMD : (sourceFixedCoercivity T F F₁ FInv)⁻¹*forcingAmplitude T CF CF₁ Cf ≤ M)
    (hR : 2*M*(Rc+1) ≤ R)
    (hFb : ∀ n t x, ‖iteratedFDeriv ℝ n (F.field t : Space → Space →L[ℝ] Space) x‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n t x, ‖iteratedFDeriv ℝ n (F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ CF₁*majorant Rc 0 n)
    (hHb : ∀ n t x, ‖iteratedFDeriv ℝ n (H.field t : Space → Space →L[ℝ] Space) x‖ ≤ CH*majorant Rc 0 n)
    (hMb : ∀ n x, ‖iteratedFDeriv ℝ n (M0.field : Space → Space →L[ℝ] Space) x‖ ≤ CM*majorant Rc 0 n)
    (d : ℕ) (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => timeTranslation T b f) a‖ ≤ Cf*majorant R d n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (fun b : Space => timeSolenoidalTranslation T b
      (sourceCoordinateSolver T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
        hext hcore hInv hF K hK hF0 hH hsmall f)) a‖ ≤ majorant R (d+1) n := by
  have hRc0 : 0 ≤ Rc := (by norm_num : (0 : ℝ) ≤ 1024).trans hRc
  have hFr : ContDiff ℝ ∞ (fun b : Space => translatePath T b (operatorPath T F.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F
  have hF₁r : ContDiff ℝ ∞ (fun b : Space => translatePath T b (operatorPath T F₁.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T F₁
  have hHr : ContDiff ℝ ∞ (fun b : Space => translatePath T b (operatorPath T H.field)) := by
    simpa only [translatePath_operatorPath] using operatorPathTranslation_contDiff T H
  have hMr : ContDiff ℝ ∞ (fun b : Space => translateOperator b (multiplier M0.field)) := by
    simpa only [translateOperator_multiplier] using multiplierTranslation_contDiff M0
  have hAr : ContDiff ℝ ∞ (fun b : Space => translateOperator b (boundaryOperator (scaledCutoff ℓ hℓ))) := by
    simpa only [translateOperator_boundary] using scaledBoundaryOperator_contDiff ℓ hℓ
  have hAb (k b) : ‖iteratedFDeriv ℝ k
      (fun y : Space => translateOperator y (boundaryOperator (scaledCutoff ℓ hℓ))) b‖ ≤
      scaledBoundaryOperatorAmplitude*majorant Rc 0 k := by
    have h := scaledBoundaryOperator_gevrey ℓ hℓ hℓ1 k b
    apply (show ‖iteratedFDeriv ℝ k
      (fun y : Space => translateOperator y (boundaryOperator (scaledCutoff ℓ hℓ))) b‖ ≤
      scaledBoundaryOperatorAmplitude*majorant 1024 0 k by
        simpa only [translateOperator_boundary] using h).trans
    exact mul_le_mul_of_nonneg_left (majorant_radius_mono 1024 Rc (by norm_num) hRc 0 k)
      scaledBoundaryOperatorAmplitude_nonneg
  exact solution_translation_gevrey T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator (scaledCutoff ℓ hℓ)) L
    (sourceFixedCoercivity T F F₁ FInv) (sourceFixedCoercivity_pos T hT F F₁ FInv)
    (sourceFixedForm_coercive T hT ℓ hℓ F F₁ H M0 FInv Be Bc L r hBe hBc hL hr hrquarter
      hext hcore hInv hF K hK hF0 hH hsmall)
    hFr hF₁r hHr hMr hAr f hf Rc R M CF CF₁ CH CM scaledBoundaryOperatorAmplitude Cf
    hRc0 hCF hCF₁ hCH hCM scaledBoundaryOperatorAmplitude_nonneg hCf hM hMC hMD hR
    (translatedPath_bound T F Rc CF hRc0 hCF hFb)
    (translatedPath_bound T F₁ Rc CF₁ hRc0 hCF₁ hF₁b)
    (translatedPath_bound T H Rc CH hRc0 hCH hHb)
    (translatedMultiplier_bound M0 Rc CM hRc0 hCM hMb) hAb d hfb n a

end EulerMeanSourceGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Identification of the strong mean velocity with the fixed derivative variable

The actual AC label has its actual L² velocity as derivative and zero terminal
trace. Terminal-primitive uniqueness therefore identifies every strong
realization with the same fixed-coordinate derivative field. Spatial estimates
for the fixed inverse consequently apply to the constructed physical velocity.
-/

noncomputable section

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open MeasureTheory Set ContinuousLinearMap EulerTimeLp EulerTerminalTimePrimitive
  EulerMeanSolenoidal EulerVolterraConvolution EulerTimeH1OperatorProduct

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The actual strong label is exactly the terminal primitive of its L² velocity. -/
theorem terminalPrimitive_velocityLp (t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT s.velocityLp t = s.label t := by
  have hd : ∀ᵐ r ∂timeMeasure T, HasDerivAt s.label (s.velocityLp r) r := by
    filter_upwards [s.label_derivative, s.velocity_ae] with r hdr hvr
    exact hdr.congr_deriv hvr.symm
  exact (eq_realPrimitive_of_ac_hasDerivAt_ae T hT s.velocityLp s.label
    s.label_ac hd s.terminal t t.property).symm

/-- Differentiating the reconstructed displacement gives the original genuine
variational derivative field. -/
theorem productDerivative_velocityLp
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁) s.velocityLp = u := by
  apply terminalPrimitive_injective T hT
  apply ContinuousMap.ext
  intro t
  have hp := terminalPrimitive_productDerivative T hT (solenoidalFrame T F)
    (solenoidalFrame T F₁) (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) s.velocityLp t
  have hlabel := (congrArg (F t) (s.label_eq t)).trans (hRight t (realPrimitive T u t))
  exact hp.trans ((congrArg (solenoidalFrame T F t) (s.terminalPrimitive_velocityLp t)).trans hlabel)

end EulerMeanVariationalInverse.StrongMeanEvolution

namespace EulerMeanVariationalInverse

open MeasureTheory Set ContinuousLinearMap EulerTimeLp EulerMeanSolenoidal EulerVolterraConvolution

/-- The strong velocity is exactly the canonical fixed-coordinate derivative,
not merely another solution of a similar equation. -/
theorem StrongMeanEvolution.velocityLp_eq_meanBackward
    (T : ℝ) (hT : 0 ≤ T) (FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (A : L2 →L[ℝ] L2) (L : ℝ) (u : meanDerivatives T hT FInv) (f : TimeLp T L2)
    (s : StrongMeanEvolution T hT FInv F F₁ A L (u : TimeLp T L2) f)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) :
    s.velocityLp = meanBackward T hT FInv F F₁ hInv u := by
  have hforward : meanTestMap T hT FInv F F₁ hF hInv s.velocityLp = u :=
    Subtype.ext (s.productDerivative_velocityLp hF hRight)
  exact (meanBackward_forward T hT FInv F F₁ hInv hF s.velocityLp).symm.trans
    (congrArg (meanBackward T hT FInv F F₁ hInv) hforward)

end EulerMeanVariationalInverse
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Translation covariance of the actual mean acceleration

The Gram inverse on the fixed solenoidal time space is the genuine coercive
inverse. Its translated family has the same lower bound, and its application
is the spatial orbit of the original acceleration. The final identification
uses the already proved strong equation of the actual variational solution.
-/

noncomputable section

open EulerMeanSolenoidal EulerTimeLp

-- Reuse the nested Hilbert-space instances throughout both namespaces.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

namespace EulerMeanGramTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanFixedTranslation EulerMeanVariationalInverse EulerTimeLp
  EulerVolterraConvolution EulerTimeLpGramInverse EulerCoerciveProjection
  EulerTransverseGramInverse EulerTransverseStrongEstimates

variable (T : ℝ) (hT : 0 ≤ T)

/-- The actual spatially translated frame retains its original lower bound. -/
theorem translatedFrame_lower (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (c : ℝ)
    (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (a : Space) (t : Icc (0 : ℝ) T) (v : solenoidalSpace) :
    c*‖v‖^2 ≤ ‖solenoidalFrame T (translatePath T a F) t v‖^2 := by
  have h := hF t (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤
    ‖F t (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F t (translation (-a) (v : L2)))‖^2
  simpa only [LinearIsometry.norm_map] using h

/-- The adjoint frame multiplier transforms by ordinary spatial translation. -/
theorem frameMultiplier_adjoint_translate (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (f : TimeLp T L2) :
    (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
        (timeTranslation T a f) =
      timeSolenoidalTranslation T a ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T (translatePath T a F)))
      (timeSolenoidalTranslation T a v) (timeTranslation T a f)).trans
    ((congrArg (fun z : TimeLp T L2 => ⟪timeTranslation T a f,z⟫_ℝ)
        (frameMultiplier_translate T hT a F v)).trans
      (((timeTranslation T a).inner_map_map f (timeMultiplier T hT (solenoidalFrame T F) v)).trans
        ((adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T F)) v f).symm.trans
          ((timeSolenoidalTranslation T a).inner_map_map
            ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) v).symm)))

/-- Spatial translation conjugates the actual time Gram operator. -/
theorem gramOperator_translate (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (u : TimeLp T solenoidalSpace) :
    gramOperator T hT (solenoidalFrame T (translatePath T a F))
        (timeSolenoidalTranslation T a u) =
      timeSolenoidalTranslation T a (gramOperator T hT (solenoidalFrame T F) u) :=
  (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
    (frameMultiplier_translate T hT a F u)).trans
      (frameMultiplier_adjoint_translate T hT a F (timeMultiplier T hT (solenoidalFrame T F) u))

/-- The actual coercive Gram inverse is covariant; no regularity of an inverse
or of the unknown solution is assumed. -/
theorem gramSolver_translate (a : Space)
    (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (c : ℝ) (hc : 0 < c)
    (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (g : TimeLp T solenoidalSpace) :
    gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
        (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a g) =
      timeSolenoidalTranslation T a (gramSolver T hT (solenoidalFrame T F) c hc hF g) := by
  apply (coerciveEquiv (gramOperator T hT (solenoidalFrame T (translatePath T a F))) c hc
    (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
      (translatedFrame_lower T F c hF a))).injective
  simp only [coerciveEquiv_apply]
  have hl := operator_inverse_apply (gramOperator T hT (solenoidalFrame T (translatePath T a F)))
    c hc (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
      (translatedFrame_lower T F c hF a)) (timeSolenoidalTranslation T a g)
  have hr := (gramOperator_translate T hT a F (gramSolver T hT (solenoidalFrame T F) c hc hF g)).trans
    (congrArg (timeSolenoidalTranslation T a)
      (operator_inverse_apply (gramOperator T hT (solenoidalFrame T F)) c hc
        (gramOperator_coercive T hT (solenoidalFrame T F) c hF) g))
  exact hl.trans hr.symm

/-- The genuine fixed-coordinate acceleration recovered from velocity and forcing. -/
def meanAcceleration (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2) : TimeLp T solenoidalSpace :=
  gramSolver T hT (solenoidalFrame T F) c hc hF
    ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
      (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))

/-- The translated acceleration is obtained by the actual translated coefficients. -/
theorem meanAcceleration_translate (a : Space)
    (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2) :
    meanAcceleration T hT (translatePath T a F) (translatePath T a F₁) c hc
        (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a v) (timeTranslation T a f) =
      timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hF v f) := by
  have hr := congrArg (fun z : TimeLp T L2 => timeTranslation T a f-(2 : ℝ) • z)
    (frameMultiplier_translate T hT a F₁ v)
  have hr' : timeTranslation T a f-(2 : ℝ) •
      timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁))
        (timeSolenoidalTranslation T a v) =
      timeTranslation T a (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v) :=
    hr.trans (by simp only [map_sub, map_smul])
  have hg := (congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
      hr').trans
    (frameMultiplier_adjoint_translate T hT a F
      (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))
  exact (congrArg (gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
      (translatedFrame_lower T F c hF a)) hg).trans
    (gramSolver_translate T hT a F c hc hF
      ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
        (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v)))

end EulerMeanGramTranslation

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerVolterraConvolution
  EulerMeanSolenoidal EulerTransverseGramInverse EulerTransverseStrongEstimates
  EulerTimeLpGramInverse EulerMeanGramTranslation

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The acceleration already constructed from the strong weak-solution theorem
is exactly the coercive Gram solve used for the spatial estimates. -/
theorem acceleration_eq_meanAcceleration (c : ℝ) (hc : 0 < c)
    (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2) :
    s.acceleration = meanAcceleration T hT F F₁ c hc hF s.velocityLp f := by
  have heq : ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) := by
    filter_upwards [s.equation, s.velocity_ae] with t ht hv
    have hh := congrArg (fun v : solenoidalSpace =>
      solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv
    exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
      (f t) (s.acceleration t) (s.velocityLp t) (ht.trans hh.symm)
  exact (EulerTransverseStrongEstimates.acceleration_eq_inverse T (solenoidalFrame T F)
    (solenoidalFrame T F₁) c hc hF hT s.velocityLp s.acceleration f heq).trans
      (congrArg (fun G : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace =>
        G ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
          (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp)))
        (gramSolver_eq_multiplier T hT (solenoidalFrame T F) c hc hF)).symm

end EulerMeanVariationalInverse.StrongMeanEvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual forcing in the projected acceleration equation

Both the mean and transverse strong equations use `Q* (f - 2 Q₁ v)`.
This module gives its genuine parameter regularity and factorial estimate,
with the explicit amplitude needed by the actual Gram inverse.
-/

noncomputable section

open scoped ContDiff

namespace EulerTimeLpAccelerationForcing

open Set ContinuousLinearMap EulerTimeLp EulerVolterraConvolution
  EulerTransverseGramInverse EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey
  EulerOperatorGevreyCalculus EulerGevrey

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The literal right side of the projected strong acceleration equation. -/
def forcing (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U) (x : P) : TimeLp T U :=
  (timeMultiplier T hT (Q x)).adjoint
    (f x - (2 : ℝ) • timeMultiplier T hT (Q₁ x) (v x))

/-- The actual strong forcing is smoothly parameterized whenever its inputs are. -/
theorem forcing_contDiff (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U) {n : ℕ∞ω}
    (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (forcing T hT Q Q₁ f v) :=
  ((realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp
    (contDiff_timeMultiplier T hT Q hQ)).clm_apply
    (hf.sub (((contDiff_timeMultiplier T hT Q₁ hQ₁).clm_apply hv).const_smul (2 : ℝ)))

/-- One fixed polynomial amplitude controls all genuine forcing derivatives. -/
theorem forcing_bound (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → TimeLp T E) (v : P → TimeLp T U)
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (R C₀ C₁ F V : ℝ) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hF : 0 ≤ F) (hV : 0 ≤ V) (d : ℕ)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant R 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant R 0 n)
    (hbf : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ F*majorant R d n)
    (hbv : ∀ n x, ‖iteratedFDeriv ℝ n v x‖ ≤ V*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (forcing T hT Q Q₁ f v) x‖ ≤
      (3*C₀*(F+6*C₁*V))*majorant R d n := by
  let w := fun y => timeMultiplier T hT (Q₁ y) (v y)
  have hw : ContDiff ℝ ∞ w := (contDiff_timeMultiplier T hT Q₁ hQ₁).clm_apply hv
  have hbw (j : ℕ) (y : P) : ‖iteratedFDeriv ℝ j w y‖ ≤ (3*C₁*V)*majorant R d j := by
    simpa only [Nat.zero_add] using clm_apply_bound
      (fun z => timeMultiplier T hT (Q₁ z)) v (contDiff_timeMultiplier T hT Q₁ hQ₁) hv
      R C₁ V hR hC₁ hV 0 d (timeMultiplier_bound T hT Q₁ hQ₁ R C₁ hR hC₁ 0 hbQ₁) hbv j y
  have hb2w (j : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ j (fun z => (2 : ℝ) • w z) y‖ ≤ (6*C₁*V)*majorant R d j := by
    rw [iteratedFDeriv_const_smul_apply' (hw.contDiffAt.of_le ENat.LEInfty.out), norm_smul]
    norm_num only [Real.norm_ofNat]
    nlinarith [hbw j y]
  let r := fun y => f y - (2 : ℝ) • w y
  have hr : ContDiff ℝ ∞ r := hf.sub (hw.const_smul (2 : ℝ))
  have hbr := sub_bound f (fun y => (2 : ℝ) • w y) hf (hw.const_smul (2 : ℝ))
    R F (6*C₁*V) d hbf hb2w
  have hAdj : ContDiff ℝ ∞ (fun y => (timeMultiplier T hT (Q y)).adjoint) :=
    (realAdjoint (U := TimeLp T U) (E := TimeLp T E)).contDiff.comp (contDiff_timeMultiplier T hT Q hQ)
  have h := clm_apply_bound
    (fun y => (timeMultiplier T hT (Q y)).adjoint) r hAdj hr R C₀ (F+6*C₁*V)
    hR hC₀ (by positivity) 0 d
    (adjoint_bound (fun y => timeMultiplier T hT (Q y)) (contDiff_timeMultiplier T hT Q hQ)
      R C₀ hR hC₀ 0 (timeMultiplier_bound T hT Q hQ R C₀ hR hC₀ 0 hbQ)) hbr n x
  simp only [Nat.zero_add] at h
  convert h using 1
  rfl

end EulerTimeLpAccelerationForcing
end
end EulerChunkUnit


