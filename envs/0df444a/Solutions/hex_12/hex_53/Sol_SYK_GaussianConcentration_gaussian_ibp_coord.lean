-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussian_ibp_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:29.980318+00:00
-- url     : https://prove2.me/submissions/25db8db4-f225-497a-ac36-17742c07740a

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Theorems.hex_fb.hex_bc.Thm_SYK_GaussianConcentration_gaussian_ibp_integrable
public import Theorems.hex_02.hex_3f.Thm_SYK_GaussianConcentration_gradient_toLp_coord_eq_fderiv
public import Theorems.hex_e5.hex_a3.Thm_SYK_GaussianConcentration_pi_gaussian_stein_coord


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ) (i : ι)
    (hg : ContDiff ℝ 1 g)
    (C c : ℝ) (hgb : ∀ w, |g w| ≤ C * Real.exp (c * ‖w‖))
    (hgradb : ∀ w, ‖gradient g w‖ ≤ C * Real.exp (c * ‖w‖)) :
    ∫ w, w i * g w ∂(standardGaussianMeasureOnEuclidean ι)
      = ∫ w, (gradient g w) i ∂(standardGaussianMeasureOnEuclidean ι) := by
  classical
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  obtain ⟨hI1, hI2⟩ := gaussian_ibp_integrable g i hg C c hgb hgradb
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    WithLp.measurable_toLp 2 _
  have hC : 0 ≤ C := le_trans (abs_nonneg (g 0)) (by simpa using hgb 0)
  have hcd : ContDiff ℝ 1 (fun z : ι → ℝ => g (WithLp.toLp 2 z)) :=
    hg.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff
  have hnorm : ∀ y : ι → ℝ, ‖WithLp.toLp 2 y‖ ≤ ∑ j, |y j| := by
    intro y
    rw [EuclideanSpace.norm_eq]
    have hsum_nonneg : (0:ℝ) ≤ ∑ j, |y j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : ∑ j, ‖(WithLp.toLp 2 y) j‖ ^ 2 = ∑ j, |y j| ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs]
    have hle : ∑ j, ‖(WithLp.toLp 2 y) j‖ ^ 2 ≤ (∑ j, |y j|) ^ 2 := by
      rw [h1]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    calc Real.sqrt (∑ j, ‖(WithLp.toLp 2 y) j‖ ^ 2)
        ≤ Real.sqrt ((∑ j, |y j|) ^ 2) := Real.sqrt_le_sqrt hle
      _ = ∑ j, |y j| := Real.sqrt_sq hsum_nonneg
  have hexpmono : ∀ y : ι → ℝ, c * ‖WithLp.toLp 2 y‖ ≤ |c| * ∑ j, |y j| := fun y =>
    (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hnorm y) (abs_nonneg c))
  have hcoord : ∀ (x : EuclideanSpace ℝ ι) (j : ι), |x j| ≤ ‖x‖ := by
    intro x j
    rw [EuclideanSpace.norm_eq,
        show |x j| = Real.sqrt (|x j|^2) from (Real.sqrt_sq (abs_nonneg _)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [show |x j|^2 = ‖x j‖^2 by rw [Real.norm_eq_abs]]
    exact Finset.single_le_sum (f := fun k => ‖x k‖^2) (fun k _ => by positivity) (Finset.mem_univ
      j)
  have hhb' : ∀ y : ι → ℝ, |g (WithLp.toLp 2 y)| ≤ C * Real.exp (|c| * ∑ j, |y j|) := fun y =>
    (hgb _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexpmono y)) hC)
  have hdb' : ∀ (y : ι → ℝ) (j : ι),
      |fderiv ℝ (fun z => g (WithLp.toLp 2 z)) y (Pi.single j 1)|
        ≤ C * Real.exp (|c| * ∑ k, |y k|) := by
    intro y j
    rw [← gradient_toLp_coord_eq_fderiv g hgd y j]
    exact (hcoord _ j).trans ((hgradb _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexpmono y)) hC))
  have eq3 := pi_gaussian_stein_coord
    (fun z => g (WithLp.toLp 2 z)) i hcd C |c| hhb'
    (fun y => hdb' y i)
  have hμ : standardGaussianMeasureOnEuclidean ι
      = (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2) := rfl
  rw [hμ, integral_map hmeas.aemeasurable (by
    rw [← hμ]
    exact hI1.aestronglyMeasurable), integral_map hmeas.aemeasurable (by
    rw [← hμ]
    exact hI2.aestronglyMeasurable)]
  simp only [gradient_toLp_coord_eq_fderiv g hgd]
  exact eq3
end SYK.GaussianConcentration
