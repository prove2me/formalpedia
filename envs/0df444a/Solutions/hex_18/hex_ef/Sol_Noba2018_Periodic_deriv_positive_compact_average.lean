-- Prove2me | solution 1 for Noba2018.Periodic.deriv_positive_compact_average
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:46.890972+00:00
-- url     : https://prove2.me/submissions/ab1aed64-2537-4487-90be-b5ef24e64d4c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- A positive translation of a compactly supported probability sees only
the continuous part of the test; no regularity is asked outside (0,∞). -/
private theorem integrable_shifted_of_positive_compact_support
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) :
    Integrable (fun s => f (x+s)) μ := by
  let g := (Ioi (0 : ℝ)).piecewise f (fun _ => 0)
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have he : (fun s => f (x+s)) =ᵐ[μ] (fun s => g (x+s)) := by
    filter_upwards [hμ] with s hs
    have H : 0 < x+s := hx.trans_le (add_le_add_right hs.1 x)
    simp [g,H]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (x+a) (x+b) ⊆ Ioi (0 : ℝ) from fun s hs => hx.trans_le hs.1))
  apply Integrable.of_bound ((hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable.congr he.symm) C
  filter_upwards [hμ] with s hs
  exact hC _ ⟨add_le_add_right hs.1 x,add_le_add_right hs.2 x⟩

/-- Derivative commutes with the compact probability average as long as all
shifted points stay strictly positive. Works with C¹ only and can be iterated
in the C² case. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    deriv (fun y => ∫ s, f (y+s) ∂μ) x = ∫ s, deriv f (x+s) ∂μ := by
  let δ := (x+a)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have H (y : ℝ) (hy : y ∈ Metric.ball x δ) (s : ℝ) (hs : s ∈ Icc a b) :
      y+s ∈ Icc (x-δ+a) (x+δ+b) := by
    have h := abs_lt.1 (by simpa only [Metric.mem_ball, Real.dist_eq] using hy : |y-x| < δ)
    exact ⟨by linarith [hs.1,h.1],by linarith [hs.2,h.2]⟩
  have hpos : 0 < x-δ+a := by dsimp [δ]; linarith
  have hf' := hf.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.mono (show Icc (x-δ+a) (x+δ+b) ⊆ Ioi (0 : ℝ) from fun s hs => hpos.trans_le hs.1))
  have hi := integrable_shifted_of_positive_compact_support μ a b x hμ hx f hf.continuousOn
  have hi' := integrable_shifted_of_positive_compact_support μ a b x hμ hx (deriv f) hf'
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun s => f (y+s)) μ := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have he : 0 < y+a := by
      have hy' := abs_lt.1 (by simpa only [Metric.mem_ball, Real.dist_eq] using hy : |y-x| < δ)
      linarith [hy'.1]
    exact (integrable_shifted_of_positive_compact_support μ a b y hμ he f hf.continuousOn).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂μ, ∀ y ∈ Metric.ball x δ, ‖deriv f (y+s)‖ ≤ C := by
    filter_upwards [hμ] with s hs using fun y hy => hC _ (H y hy s hs)
  have hd : ∀ᵐ s ∂μ, ∀ y ∈ Metric.ball x δ, HasDerivAt (fun z => f (z+s)) (deriv f (y+s)) y := by
    filter_upwards [hμ] with s hs
    intro y hy
    have hys : y+s ∈ Ioi (0 : ℝ) := hpos.trans_le (H y hy s hs).1
    have hh := hf.contDiffAt (isOpen_Ioi.mem_nhds hys)
    have hdf := (hh.differentiableAt (by norm_num)).hasDerivAt
    exact hdf.comp_add_const y s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hδ)
    hm hi hi'.aestronglyMeasurable hbound (integrable_const C) hd).2.deriv
