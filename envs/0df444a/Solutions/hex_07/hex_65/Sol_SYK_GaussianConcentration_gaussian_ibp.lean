-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussian_ibp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:32.071727+00:00
-- url     : https://prove2.me/submissions/085d99f2-9cab-458a-9880-8e0d5e75ba60

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Theorems.hex_12.hex_53.Thm_SYK_GaussianConcentration_gaussian_ibp_coord
public import Theorems.hex_fb.hex_bc.Thm_SYK_GaussianConcentration_gaussian_ibp_integrable


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι) (hg : ContDiff ℝ 1 g)
    (C c : ℝ) (hgb : ∀ w, |g w| ≤ C * Real.exp (c * ‖w‖))
    (hgradb : ∀ w, ‖gradient g w‖ ≤ C * Real.exp (c * ‖w‖)) :
    ∫ w, (inner ℝ v w) * g w ∂(standardGaussianMeasureOnEuclidean ι)
      = ∫ w, (inner ℝ v (gradient g w)) ∂(standardGaussianMeasureOnEuclidean ι) := by
  have hcoord := fun i => gaussian_ibp_coord g i hg C c hgb hgradb
  have hint := fun i => gaussian_ibp_integrable g i hg C c hgb hgradb
  -- `⟪v, w⟫ = ∑ i, v i * w i` and `⟪v, ∇g w⟫ = ∑ i, v i * (∇g w) i`; use linearity of the
  -- integral and the per-coordinate identity.
  simp only [inner]
  simp only [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum, MeasureTheory.integral_finsetSum]
  · simp_all only [star_trivial, RCLike.mul_re, RCLike.re_to_real, RCLike.im_to_real,
      mul_zero, sub_zero, mul_assoc]
    exact Finset.sum_congr rfl fun i _ =>
      by
        rw [show (fun w => w.ofLp i * (v.ofLp i * g w)) = fun w => v.ofLp i * (w.ofLp i * g
          w) by
          ext
          ring , show (fun w => (gradient g w).ofLp i * v.ofLp i) = fun w => v.ofLp i *
            (gradient g w).ofLp i by
            ext
            ring, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hcoord i]
  · simp_all only [Finset.mem_univ, star_trivial, RCLike.mul_re, RCLike.re_to_real,
      RCLike.im_to_real, mul_zero, sub_zero, forall_const]
    exact fun i => (‹∀ i, Integrable (fun w => w.ofLp i * g w)
      (standardGaussianMeasureOnEuclidean ι) ∧ Integrable (fun w => (gradient g w).ofLp i)
      (standardGaussianMeasureOnEuclidean ι) › i).2.mul_const _
  · simp only [Finset.mem_univ, star_trivial, RCLike.mul_re, RCLike.re_to_real,
      RCLike.im_to_real, mul_zero, sub_zero, mul_assoc, forall_const]
    exact fun i =>
      by
        simpa only [mul_left_comm, mul_assoc] using (‹∀ i,
          Integrable (fun w => w.ofLp i * g w) (standardGaussianMeasureOnEuclidean ι) ∧
          Integrable (fun w => (gradient g w).ofLp i) (standardGaussianMeasureOnEuclidean ι) ›
          i |>.1).const_mul (v.ofLp i)
end SYK.GaussianConcentration
