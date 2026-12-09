-- Prove2me | solution 1 for zerosRectD_zetaF_zero_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T16:24:14.008455+00:00
-- url     : https://prove2.me/submissions/af4b3a41-a577-4e6a-84c7-b50c8360c7d6

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Theorems.hex_c5.hex_ff.Thm_Helfgott_zetaF_func_eq_book

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real Topology
open Helfgott

theorem differentiable_zetaF_fact : Differentiable ℂ zetaF := zetaF_func_eq_book.2.1

theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩

theorem eq_zero_of_mem_zerosIn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
    (hu : u ∈ zerosIn f c R r) : f u = 0 := by
  by_contra hfu
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ closedBall c R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

theorem solution :
    ∀ (T : ℝ) (u : ℂ), u ∈ zerosRectD zetaF T → zetaF u = 0 := by
  intro T u hu
  rw [zerosRectD, Finset.mem_filter] at hu
  exact eq_zero_of_mem_zerosIn differentiable_zetaF_fact hu.1
