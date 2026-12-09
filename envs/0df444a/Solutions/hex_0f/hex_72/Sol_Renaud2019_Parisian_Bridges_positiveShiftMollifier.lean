-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveShiftMollifier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:51:22.975563+00:00
-- url     : https://prove2.me/submissions/fa8e009b-8d99-44e0-a68e-228a2ff95b32

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      (∀ t, 0 ≤ ρ t) ∧ (∀ t ∉ Ioo (0:ℝ) ε, ρ t = 0) ∧
      Integrable ρ volume ∧ (∫ t in Ioo (0:ℝ) ε, ρ t) = 1 := by
  let c := ε/2
  let g : ContDiffBump c := ⟨ε/8,ε/4,by linarith,by linarith⟩
  let ρ := g.normed volume
  have hS : Function.support ρ ⊆ Ioo (0:ℝ) ε := by
    intro t ht
    have H : t ∈ ball c (ε/4) := by
      change t ∈ Function.support (g.normed volume) at ht
      rwa [g.support_normed_eq (μ := volume)] at ht
    have Ho : |t-c| < ε/4 := by simpa [Metric.mem_ball,Real.dist_eq] using H
    rcases abs_lt.mp Ho with ⟨h₁,h₂⟩
    change 0 < t ∧ t < ε
    dsimp [c] at *
    exact ⟨by linarith,by linarith⟩
  have hz (t : ℝ) (ht : t ∉ Ioo (0:ℝ) ε) : ρ t = 0 :=
    Function.notMem_support.mp (fun h => ht (hS h))
  have hi : Integrable ρ volume := g.integrable_normed
  refine ⟨ρ,g.contDiff_normed (n := ⊤),(fun t => g.nonneg_normed (μ := volume) t),hz,hi,?_⟩
  rw [← integral_indicator measurableSet_Ioo]
  have H : (Ioo (0:ℝ) ε).indicator ρ = ρ := by
    funext t
    by_cases ht : t ∈ Ioo (0:ℝ) ε
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht,hz t ht]
  rw [H]
  exact g.integral_normed
