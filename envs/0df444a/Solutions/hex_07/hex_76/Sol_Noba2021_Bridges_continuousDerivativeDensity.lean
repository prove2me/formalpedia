-- Prove2me | solution 1 for Noba2021.Bridges.continuousDerivativeDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:46:29.003854+00:00
-- url     : https://prove2.me/submissions/1272fe9a-56e4-4b7c-bccc-a5a35193eb37

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a : ℝ) (hf : ContDiffOn ℝ 1 f (Ioo 0 a)) :
    ∃ d : ℝ → ℝ, DensityOn f d (Ioo 0 a) ∧ ∀ x ∈ Ioo 0 a, ContinuousAt d x := by
  have hcont : ContinuousOn (deriv f) (Ioo 0 a) := hf.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hder : ∀ x ∈ Ioo 0 a, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt
  set d := (Ioo 0 a).indicator (deriv f) with hd_def
  have hdeq : ∀ x ∈ Ioo 0 a, d =ᶠ[𝓝 x] deriv f := fun x hx => by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [d, indicator_of_mem hy]
  have hdc : ∀ x ∈ Ioo 0 a, ContinuousAt d x := fun x hx =>
    ((hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2))).congr (hdeq x hx).symm
  refine ⟨d, ⟨?_, ?_, ?_⟩, hdc⟩
  · exact (measurable_deriv f).indicator measurableSet_Ioo
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hdc x hx) 1 one_pos
    refine ⟨ε, |d x| + 1, hε, fun y hy => ?_⟩
    have h1 : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2.1, hy.2.2]
    have h2 := hball h1
    rw [Real.dist_eq] at h2
    have := abs_sub_abs_le_abs_sub (d y) (d x)
    linarith
  · intro x hx y hy hxy
    have hsub : uIcc x y ⊆ Ioo 0 a := by
      rw [uIcc_of_le hxy]; exact Icc_subset_Ioo hx.1 hy.2
    have hdc' : ContinuousOn d (uIcc x y) := fun z hz => (hdc z (hsub hz)).continuousWithinAt
    have hii : IntervalIntegrable d MeasureTheory.volume x y := hdc'.intervalIntegrable
    refine ⟨hii, ?_⟩
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hii
    intro z hz
    have := hder z (hsub hz)
    rwa [show d z = deriv f z by simp [d, indicator_of_mem (hsub hz)]]
