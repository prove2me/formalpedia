-- Prove2me | solution 1 for SYK.GaussianConcentration.gradient_toLp_coord_eq_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:37.762608+00:00
-- url     : https://prove2.me/submissions/7059c893-58fe-48dd-acc8-f4a0681c2b54

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (hg : Differentiable ℝ g) (y : ι → ℝ) (i : ι) :
    (gradient g (WithLp.toLp 2 y)) i
      = fderiv ℝ (fun z => g (WithLp.toLp 2 z)) y (Pi.single i 1) := by
  rw [gradient]
  rw [show (fun z => g (WithLp.toLp 2 z)) = g ∘ (WithLp.toLp 2) from rfl,
    fderiv_comp] <;> norm_num [hg.differentiableAt, WithLp.ofLp]
  · rw [fderiv]
    rw [fderiv]
    rw [fderivWithin_univ, fderivWithin_univ, show (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ
      ι) = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm from rfl,
      ContinuousLinearEquiv.fderiv]
    norm_num
    rw [← InnerProductSpace.toDual_symm_apply]
    rw [EuclideanSpace.inner_single_right]
    norm_num
  · refine ⟨?_, hasFDerivAt_iff_tendsto.mpr ?_⟩
    · exact (ContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearEquiv.symm
        (EuclideanSpace.equiv ι ℝ)))
    · simp
end SYK.GaussianConcentration
