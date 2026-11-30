-- Prove2me | solution 1 for Auto.aux_standardBumpConvolution_eq_one_on
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:54.775054+00:00
-- url     : https://prove2.me/submissions/531c3d2f-1174-4611-af41-e92cd1c30507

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
theorem _root_.solution (f u : ℝ → ℝ) (a b r x : ℝ)
    (huSupp : Function.support u ⊆ Set.Icc (-r) r)
    (huMass : ∫ t : ℝ, u t = 1)
    (hfOne : ∀ z ∈ Set.Icc a b, f z = 1)
    (hx : x ∈ Set.Icc (a + r) (b - r)) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x = 1 := by
  rw [MeasureTheory.convolution_mul_swap]
  calc
    ∫ t : ℝ, f (x - t) * u t = ∫ t : ℝ, u t := by
      apply integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t ∈ Function.support u
      · have htI := huSupp ht
        have hxt : x - t ∈ Set.Icc a b := by
          constructor <;> linarith [hx.1, hx.2, htI.1, htI.2]
        rw [hfOne _ hxt, one_mul]
      · have hut : u t = 0 := Function.notMem_support.mp ht
        rw [hut, mul_zero]
    _ = 1 := huMass
end Auto
