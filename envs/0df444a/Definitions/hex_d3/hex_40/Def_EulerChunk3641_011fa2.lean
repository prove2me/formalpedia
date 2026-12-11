-- Prove2me | Definitions.hex_d3.hex_40.Def_EulerChunk3641_011fa2
-- name    : EulerChunk3641_011fa2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:21:55.874706+00:00
-- url     : https://prove2.me/theorems/d3402dbd-1ccd-551b-8f6e-e0ac5ff386bb
-- title:
--   EulerChunk3641_011fa2
-- statement:
--   EulerChunk3641_011fa2 following restaged handoff handoffs/euler/011fa2/chunk_011fa2.lean. Euler chunk 011fa restaged with L1 import Definitions.Def_EulerChunk3641_011eb2 (predecessor published as 011eb2, job 2f027a4b PUBLISHED tid e7509900-ab02-5616-8923-93f8fab820fd); body byte-identical to staged 011fa after the import block, replacing the never-published Def_EulerChunk3641_011eb import. Remaining 18 Mathlib imports verbatim. Verified by gate rebuild EXIT0 against the 011eb2 olean in sandbox.
-- source:
--   Local v4.33.1 port; see handoffs/euler/011fa2/chunk_011fa2.lean (gate run142 restage).

import Definitions.hex_e7.hex_50.Def_EulerChunk3641_011eb2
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

/-! Scaling the actual Laplacian and harmonic interior estimates on R³. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open scoped ContDiff

theorem laplacian_comp_const_smul (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x : Space) : Δ (fun y => f (a • y)) x = a^2 * Δ f (a • x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  rw [iteratedFDeriv_comp_const_smul a (hf.of_le ENat.LEInfty.out)]
  simp only [smul_apply, smul_eq_mul, Finset.mul_sum]

def halfScale (f : Space → ℝ) : Space → ℝ := fun x => f ((1/2 : ℝ) • x)

theorem halfScale_smooth (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (halfScale f) := by
  exact hf.comp (contDiff_id.const_smul (1/2 : ℝ))

theorem halfScale_memLp (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) : MemLp (halfScale f) 2 volume := by
  apply (memLp_two_iff_integrable_sq (halfScale_smooth f hf).continuous.aestronglyMeasurable).2
  exact ((memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp).comp_smul
    (R := (1/2 : ℝ)) (by norm_num)

theorem halfScale_energy (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) :
    lpNorm (halfScale f) 2 volume ^ 2 = 8 * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_sq _ (halfScale_memLp f hf hLp),
    lpNorm_sq_eq_integral_sq _ hLp]
  change (∫ x, f ((1/2 : ℝ) • x) ^ 2) = _
  rw [Measure.integral_comp_smul volume (fun x => f x ^ 2) (1/2 : ℝ)]
  norm_num [Space, smul_eq_mul]

theorem halfScale_harmonic (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hharmonic : ∀ x ∈ Metric.ball 0 (1/2 : ℝ), Δ f x = 0) :
    ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ (halfScale f) x = 0 := by
  intro x hx
  change Δ (fun y => f ((1/2 : ℝ) • y)) x = 0
  rw [laplacian_comp_const_smul f hf]
  have hx' : (1/2 : ℝ) • x ∈ Metric.ball (0 : Space) (1/2 : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    linarith
  rw [hharmonic _ hx', mul_zero]

def harmonicQuarterBallConstant : ℝ := 8 * harmonicInteriorConstant ^ 2

theorem harmonicQuarterBallConstant_nonneg : 0 ≤ harmonicQuarterBallConstant := by
  unfold harmonicQuarterBallConstant
  positivity

/-- A squared pointwise bound with room for a compact mollifier near the boundary. -/
theorem harmonic_pointwise_quarterBall_sq (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1/2 : ℝ), Δ f x = 0)
    (x : Space) (hx : x ∈ Metric.closedBall 0 (1/4 : ℝ)) :
    f x ^ 2 ≤ harmonicQuarterBallConstant * lpNorm f 2 volume ^ 2 := by
  have hx' : (2 : ℝ) • x ∈ Metric.closedBall (0 : Space) (1/2 : ℝ) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith
  have H := harmonic_pointwise_halfBall (halfScale f) (halfScale_smooth f hf)
    (halfScale_memLp f hf hLp) (halfScale_harmonic f hf hharmonic) ((2 : ℝ) • x) hx'
  have heval : halfScale f ((2 : ℝ) • x) = f x := by
    simp [halfScale, smul_smul]
  rw [heval] at H
  have H2 := pow_le_pow_left₀ (abs_nonneg (f x)) H 2
  rw [sq_abs, mul_pow, halfScale_energy f hf hLp] at H2
  unfold harmonicQuarterBallConstant
  nlinarith

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! A fixed shrinking compact mollifier and distributional scalar harmonicity. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerNoncompactTransport
open scoped ContDiff Convolution Topology

/-- Harmonicity tested against genuine smooth compactly supported scalar functions. -/
def ScalarWeakHarmonicOn (U : Set Space) (f : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
    (∫ x, f x * Δ φ x) = 0

def interiorMollifier (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := (1/16 : ℝ) * cutoffScale n
  rOut := (1/8 : ℝ) * cutoffScale n
  rIn_pos := mul_pos (by norm_num) (cutoffScale_pos n)
  rIn_lt_rOut := by
    have hc := cutoffScale_pos n
    nlinarith

theorem interiorMollifier_rOut_le (n : ℕ) : (interiorMollifier n).rOut ≤ 1/4 := by
  change (1/8 : ℝ) * cutoffScale n ≤ 1/4
  have hc := cutoffScale_le_one n
  linarith

theorem interiorMollifier_rOut_tendsto :
    Filter.Tendsto (fun n => (interiorMollifier n).rOut) Filter.atTop (𝓝 (0 : ℝ)) := by
  simpa only [interiorMollifier, mul_zero] using cutoffScale_tendsto.const_mul (1/8 : ℝ)

theorem interiorMollifier_shape (n : ℕ) :
    (interiorMollifier n).rOut ≤ 2 * (interiorMollifier n).rIn := by
  change (1/8 : ℝ) * cutoffScale n ≤ 2 * ((1/16 : ℝ) * cutoffScale n)
  ring_nf
  exact le_rfl

/-- The classical smooth convolutions recover every scalar L² function almost everywhere. -/
theorem scalarMollification_ae_tendsto (f : Space → ℝ) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Filter.Tendsto (fun n => scalarMollification (interiorMollifier n) f x)
      Filter.atTop (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    interiorMollifier_rOut_tendsto (Filter.Eventually.of_forall interiorMollifier_shape)
    (hf.locallyIntegrable (by norm_num))

/-- A uniform squared pointwise bound passes from these genuine mollifiers to f. -/
theorem ae_bound_of_scalarMollification_bound (f : Space → ℝ) (hf : MemLp f 2 volume)
    (U : Set Space) (C : ℝ)
    (hbound : ∀ n x, x ∈ U → scalarMollification (interiorMollifier n) f x ^ 2 ≤ C) :
    ∀ᵐ x ∂volume, x ∈ U → f x ^ 2 ≤ C := by
  filter_upwards [scalarMollification_ae_tendsto f hf] with x hx
  intro hxU
  exact le_of_tendsto (hx.pow 2) (Filter.Eventually.of_forall fun n => hbound n x hxU)

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Differentiating an actual compact mollifier transfers the distributional Laplacian to the kernel. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff Convolution

theorem partialDerivative_convolution_right (f g : Space → ℝ)
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (i : Fin 3) :
    partialDerivative (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) i =
      f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialDerivative g i := by
  funext x
  unfold partialDerivative
  rw [(hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (hg.of_le ENat.LEInfty.out) x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hf (hgc.fderiv ℝ)
    (hg.fderiv_right (m := ∞) (by simp)).continuous x (EuclideanSpace.single i 1)

/-- Two genuine differentiations under the compact-kernel convolution integral. -/
theorem laplacian_convolution_right (f g : Space → ℝ)
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Δ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ g := by
  have hc : ContDiff ℝ ∞ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hgc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
  have hd (i : Fin 3) : ContDiff ℝ ∞ (partialDerivative g i) :=
    contDiff_partialDerivative g hg i
  have hdc (i : Fin 3) : HasCompactSupport (partialDerivative g i) :=
    hgc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  funext x
  rw [laplacian_eq_coordinate_sum _ hc]
  simp_rw [partialDerivative_convolution_right f g hf hg hgc,
    partialDerivative_convolution_right f _ hf (hd _) (hdc _)]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simp_rw [laplacian_eq_coordinate_sum g hg, Finset.mul_sum]
  have hi (i : Fin 3) : Integrable
      (fun y => f y * partialDerivative (partialDerivative g i) i (x-y)) volume :=
    ((hdc i).fderiv_apply ℝ (EuclideanSpace.single i 1)).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf (contDiff_partialDerivative _ (hd i) i).continuous x
  exact (integral_finsetSum Finset.univ (fun i _ => hi i)).symm

theorem laplacian_comp_add_left (g : Space → ℝ) (a x : Space) :
    Δ (fun y => g (a+y)) x = Δ g (a+x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_comp_add_left]

/-- Reflection contributes two minus signs to the scalar Laplacian. -/
theorem laplacian_comp_const_sub (g : Space → ℝ) (hg : ContDiff ℝ ∞ g) (a x : Space) :
    Δ (fun y => g (a-y)) x = Δ g (a-x) := by
  have h := laplacian_comp_const_smul (fun y => g (a+y))
    (hg.comp (contDiff_const.add contDiff_id)) (-1) x
  rw [laplacian_comp_add_left] at h
  simpa only [neg_one_smul, neg_one_sq, one_mul, sub_eq_add_neg] using h

/-- A compact kernel contained in the weak-harmonic region produces a classical harmonic value. -/
theorem convolution_harmonic_at (U : Set Space) (f g : Space → ℝ)
    (hf : LocallyIntegrable f volume) (hh : ScalarWeakHarmonicOn U f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : Space)
    (hsupport : tsupport (fun y => g (x-y)) ⊆ U) :
    Δ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
  rw [laplacian_convolution_right f g hf hg hgc, convolution_def]
  change (∫ y, f y * Δ g (x-y)) = 0
  have hc : HasCompactSupport (fun y => g (x-y)) :=
    hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hs : ContDiff ℝ ∞ (fun y => g (x-y)) :=
    hg.comp (contDiff_const.sub contDiff_id)
  have H := hh (fun y => g (x-y)) hc hs hsupport
  simpa only [laplacian_comp_const_sub g hg] using H

theorem normed_reflected_support (φ : ContDiffBump (0 : Space)) (x : Space) :
    tsupport (fun y => φ.normed volume (x-y)) ⊆ Metric.closedBall x φ.rOut := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hnorm : ‖x-y‖ < φ.rOut := by
    have hy' : x-y ∈ Function.support (φ.normed (volume : Measure Space)) := hy
    simpa only [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] using hy'
  change ‖y-x‖ ≤ φ.rOut
  rw [norm_sub_rev]
  exact hnorm.le

/-- Actual compact mollification turns weak harmonicity into classical harmonicity in the interior. -/
theorem scalarMollification_harmonic (φ : ContDiffBump (0 : Space))
    (f : Space → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) f)
    (hr : φ.rOut ≤ 1/4) :
    ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ), Δ (scalarMollification φ f) x = 0 := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  have heq := convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure Space)) (f := f) (g := φ.normed volume)
  rw [hflip] at heq
  change ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ),
    Δ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = 0
  rw [heq]
  intro x hx
  apply convolution_harmonic_at (Metric.ball (0 : Space) 1) f (φ.normed volume)
    (hf.locallyIntegrable (by norm_num)) hh φ.contDiff_normed φ.hasCompactSupport_normed x
  intro y hy
  have hd := normed_reflected_support φ x hy
  have htriangle := dist_triangle y x (0 : Space)
  simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right] at hx hd htriangle ⊢
  linarith

theorem interiorMollifier_harmonic (f : Space → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) f) (n : ℕ) :
    ∀ x ∈ Metric.ball (0 : Space) (1/2 : ℝ),
      Δ (scalarMollification (interiorMollifier n) f) x = 0 :=
  scalarMollification_harmonic (interiorMollifier n) f hf hh (interiorMollifier_rOut_le n)

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Scalar test functions and component energies for actual R³ vector fields. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit
open scoped ContDiff

theorem scalar_component_memLp (u : Space → Space) (hu : MemLp u 2 volume)
    (i : Fin 3) : MemLp (fun x => u x i) 2 volume :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' hu

theorem laplacian_scalar_smul_vector (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (v : Space) (x : Space) :
    Δ (fun y => φ y • v) x = Δ φ x • v := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  exact ((hφ.of_le ENat.LEInfty.out).contDiffAt).laplacian_CLM_comp_left (l := L)

/-- Testing a vector distribution along each fixed coordinate gives scalar weak harmonicity. -/
theorem scalarWeakHarmonicOn_of_vector_tests (U : Set Space) (u : Space → Space)
    (hu : ∀ φ : Space → Space, HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ x, ⟪u x, Δ φ x⟫_ℝ) = 0) (i : Fin 3) :
    ScalarWeakHarmonicOn U (fun x => u x i) := by
  intro φ hc hs ht
  let e : Space := EuclideanSpace.single i 1
  have hcs : HasCompactSupport (fun x => φ x • e) := hc.smul_right (f' := fun _ => e)
  have hss : ContDiff ℝ ∞ (fun x => φ x • e) := hs.smul contDiff_const
  have hts : tsupport (fun x => φ x • e) ⊆ U :=
    (tsupport_smul_subset_left φ (fun _ => e)).trans ht
  have H := hu (fun x => φ x • e) hcs hss hts
  calc
    _ = ∫ x, ⟪u x, Δ (fun y => φ y • e) x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [laplacian_scalar_smul_vector φ hs e x]
      simp only [inner_smul_right, e, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real]
      ring
    _ = 0 := H

theorem sum_component_energy (u : Space → Space) (hu : MemLp u 2 volume) :
    (∑ i : Fin 3, lpNorm (fun x => u x i) 2 volume ^ 2) = lpNorm u 2 volume ^ 2 := by
  simp_rw [lpNorm_sq_eq_integral_sq _ (scalar_component_memLp u hu _)]
  rw [lpNorm_sq_eq_integral_norm_sq u hu,
    ← integral_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq
      (scalar_component_memLp u hu i).aestronglyMeasurable).1 (scalar_component_memLp u hu i))]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (EuclideanSpace.real_norm_sq_eq (u x)).symm

/-- Uniform component bounds combine without a dimension-dependent loss in the energy. -/
theorem ae_vector_bound_of_component_bounds (u : Space → Space) (hu : MemLp u 2 volume)
    (U : Set Space) (C : ℝ)
    (hc : ∀ i : Fin 3, ∀ᵐ x ∂volume,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y => u y i) 2 volume ^ 2) :
    ∀ᵐ x ∂volume, x ∈ U → ‖u x‖ ^ 2 ≤ C * lpNorm u 2 volume ^ 2 := by
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y => u y i) 2 volume ^ 2 :=
    ae_all_iff.2 hc
  filter_upwards [hall] with x hx
  intro hxU
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_component_energy u hu, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hx i hxU)

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Local energies of actual L² fields, including the decomposition estimate. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal

def localL2Energy (s : Set Space) (u : L2) : ℝ := ∫ x in s, ‖u x‖ ^ 2

theorem lpNorm_coe_L2 (u : L2) : lpNorm (u : Space → Space) 2 volume = ‖u‖ := by
  rw [Lp.norm_def, toReal_eLpNorm (Lp.memLp u).aestronglyMeasurable]

theorem integrable_norm_sq_L2 (u : L2) : Integrable (fun x => ‖u x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq (Lp.memLp u).norm.aestronglyMeasurable).1 (Lp.memLp u).norm

theorem integral_norm_sq_L2 (u : L2) : (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [← lpNorm_sq_eq_integral_norm_sq _ (Lp.memLp u), lpNorm_coe_L2]

theorem localL2Energy_nonneg (s : Set Space) (u : L2) : 0 ≤ localL2Energy s u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem localL2Energy_le (s : Set Space) (u : L2) : localL2Energy s u ≤ ‖u‖ ^ 2 := by
  rw [← integral_norm_sq_L2]
  exact setIntegral_le_integral (integrable_norm_sq_L2 u)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem norm_add_sq_le_twice (a b : Space) :
    ‖a+b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab := norm_nonneg (a+b)
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem localL2Energy_add_le (s : Set Space) (u v : L2) :
    localL2Energy s (u+v) ≤ 2 * localL2Energy s u + 2 * localL2Energy s v := by
  have hu := (integrable_norm_sq_L2 u).integrableOn (s := s)
  have hv := (integrable_norm_sq_L2 v).integrableOn (s := s)
  calc
    _ ≤ ∫ x in s, 2 * ‖u x‖^2 + 2 * ‖v x‖^2 := by
      apply integral_mono_ae (integrable_norm_sq_L2 (u+v)).integrableOn
        ((hu.const_mul 2).add (hv.const_mul 2))
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u v)] with x hx
      rw [hx]
      exact norm_add_sq_le_twice (u x) (v x)
    _ = _ := by
      rw [integral_add (hu.const_mul 2) (hv.const_mul 2), integral_const_mul, integral_const_mul]
      rfl

theorem localL2Energy_le_of_decomposition (s : Set Space) (z w : L2) :
    localL2Energy s z ≤ 2 * localL2Energy s (z-w) + 2 * ‖w‖^2 := by
  have H := localL2Energy_add_le s (z-w) w
  rw [sub_add_cancel] at H
  have hw := localL2Energy_le s w
  linarith

theorem localL2Energy_ball_le_of_ae_bound (u : L2) (C r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Space) r → ‖u x‖^2 ≤ C) :
    localL2Energy (Metric.ball (0 : Space) r) u ≤ (Real.pi * 4 / 3) * r^3 * C := by
  calc
    _ ≤ ∫ _x in Metric.ball (0 : Space) r, C := by
      apply integral_mono_ae (integrable_norm_sq_L2 u).integrableOn
        (integrableOn_const (measure_ball_lt_top.ne))
      exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 hbound
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      change (volume (Metric.ball (0 : Space) r)).toReal * C = _
      rw [volume_ball_toReal r hr]
      ring

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! The proved harmonic interior bound for the actual weak L² solution. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal

/-- A scalar distributionally harmonic L² field has a uniform a.e. interior bound. -/
theorem weakScalarHarmonic_pointwise (f : Space → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : Space) 1) f) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : Space) (1/4 : ℝ) →
      f x ^ 2 ≤ harmonicQuarterBallConstant * lpNorm f 2 volume ^ 2 := by
  apply ae_bound_of_scalarMollification_bound f hf
  intro n x hx
  calc
    _ ≤ harmonicQuarterBallConstant *
        lpNorm (scalarMollification (interiorMollifier n) f) 2 volume ^ 2 :=
      harmonic_pointwise_quarterBall_sq _
        (scalarMollification_smooth (interiorMollifier n) f hf)
        (scalarMollification_memLp (interiorMollifier n) f hf)
        (interiorMollifier_harmonic f hf hh n) x hx
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scalarMollification_energy_le (interiorMollifier n) f hf)
      harmonicQuarterBallConstant_nonneg

/-- The same bound for an actual vector L² field, without assuming a smooth representative. -/
theorem weakHarmonic_pointwise (u : L2) (hu : WeakHarmonicOn (Metric.ball (0 : Space) 1) u) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : Space) (1/4 : ℝ) →
      ‖u x‖ ^ 2 ≤ harmonicQuarterBallConstant * ‖u‖ ^ 2 := by
  have H := ae_vector_bound_of_component_bounds (u : Space → Space) (Lp.memLp u)
    (Metric.closedBall (0 : Space) (1/4 : ℝ)) harmonicQuarterBallConstant
    (fun i => weakScalarHarmonic_pointwise (fun x => u x i)
      (scalar_component_memLp u (Lp.memLp u) i)
      (scalarWeakHarmonicOn_of_vector_tests _ u hu i))
  simpa only [lpNorm_coe_L2] using H

def weakHarmonicSmallBallConstant : ℝ := (Real.pi * 4 / 3) * harmonicQuarterBallConstant

theorem weakHarmonicSmallBallConstant_nonneg : 0 ≤ weakHarmonicSmallBallConstant := by
  unfold weakHarmonicSmallBallConstant
  exact mul_nonneg (by positivity) harmonicQuarterBallConstant_nonneg

/-- Source localization for weakly harmonic fields: the radius enters with the genuine power 3. -/
theorem weakHarmonic_smallBall_energy (u : L2)
    (hu : WeakHarmonicOn (Metric.ball (0 : Space) 1) u)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (Metric.ball (0 : Space) r) u ≤
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := by
  have hb : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Space) r →
      ‖u x‖^2 ≤ harmonicQuarterBallConstant * ‖u‖^2 := by
    filter_upwards [weakHarmonic_pointwise u hu] with x hx
    intro hxball
    exact hx ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hrquarter)) hxball)
  have H := localL2Energy_ball_le_of_ae_bound u
    (harmonicQuarterBallConstant * ‖u‖^2) r hr hb
  unfold weakHarmonicSmallBallConstant
  convert H using 1
  ring

end EulerMeanHarmonic
end
end EulerChunkUnit


