-- Prove2me | solution 1 for Auto.aux_continuousAt_standardBumpIntervalDensity_offBoundary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:13.67639+00:00
-- url     : https://prove2.me/submissions/27849cd4-e50f-42ad-81a6-cd02f21afc66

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
theorem _root_.solution (r z : ℝ)
    (hlo : z ≠ -r) (hhi : z ≠ r) :
    ContinuousAt (aux_standardBumpIntervalDensity r) z := by
  unfold aux_standardBumpIntervalDensity
  by_cases hz : z ∈ Set.Icc (-r) r
  · have hzl : -r < z := lt_of_le_of_ne hz.1 (Ne.symm hlo)
    have hzr : z < r := lt_of_le_of_ne hz.2 hhi
    apply (show (fun y : ℝ => (2 * r)⁻¹ *
        Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) y) =ᶠ[nhds z]
        fun _ => (2 * r)⁻¹ from ?_).continuousAt
    filter_upwards [eventually_gt_nhds hzl, eventually_lt_nhds hzr] with y hyl hyr
    simp [hyl.le, hyr.le]
  · by_cases hzl : z < -r
    · apply (show (fun y : ℝ => (2 * r)⁻¹ *
          Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) y) =ᶠ[nhds z]
          fun _ => 0 from ?_).continuousAt
      filter_upwards [eventually_lt_nhds hzl] with y hy
      simp [not_le.mpr hy]
    · have hlow : -r ≤ z := le_of_not_gt hzl
      have hzr : r < z := by
        by_contra h
        exact hz ⟨hlow, le_of_not_gt h⟩
      apply (show (fun y : ℝ => (2 * r)⁻¹ *
          Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) y) =ᶠ[nhds z]
          fun _ => 0 from ?_).continuousAt
      filter_upwards [eventually_gt_nhds hzr] with y hy
      simp [not_le.mpr hy]
end Auto
