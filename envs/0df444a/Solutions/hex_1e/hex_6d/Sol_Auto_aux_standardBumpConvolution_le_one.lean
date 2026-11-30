-- Prove2me | solution 1 for Auto.aux_standardBumpConvolution_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:16:27.518779+00:00
-- url     : https://prove2.me/submissions/c81c3529-19a9-4cff-960d-1dc873964056

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hfInt : Integrable f) (hgInt : Integrable g)
    (hfnonneg : ∀ x, 0 ≤ f x) (hfle : ∀ x, f x ≤ 1)
    (hgnonneg : ∀ x, 0 ≤ g x) (hgint : ∫ x : ℝ, g x = 1) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x ≤ 1 := by
  rw [MeasureTheory.convolution_mul_swap]
  have hleftInt : Integrable (fun t : ℝ => f (x - t) * g t) := by
    refine hgInt.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (hfInt.comp_sub_left x).aestronglyMeasurable.mul hgInt.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hfnonneg _) (hgnonneg _))]
      exact mul_le_of_le_one_left (hgnonneg _) (hfle _)
  calc
    ∫ t : ℝ, f (x - t) * g t ≤ ∫ t : ℝ, 1 * g t :=
      integral_mono hleftInt (by simpa using hgInt) (fun t =>
        mul_le_mul_of_nonneg_right (hfle _) (hgnonneg _))
    _ = 1 := by simpa using hgint
end Auto
