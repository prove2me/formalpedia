-- Prove2me | solution 1 for Mata2024.Bridges.densityFromContinuousDerivativeOnConvex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:33:41.043696+00:00
-- url     : https://prove2.me/submissions/92a2b1c9-efb0-4929-91a4-16aa0c80f071

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d : ℝ→ℝ) (S : Set ℝ) (hS : Convex ℝ S)
    (hf : ContinuousOn f S) (hd : Measurable d) (hdC : ContinuousOn d S)
    (hD : ∀ x∈S,HasDerivAt f (d x) x) :
    DensityOn f d S := by
  refine ⟨hd, ?_, ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hdC x hx) 1 one_pos
    refine ⟨δ, |d x| + 1, hδ, ?_⟩
    rintro y ⟨hyS, hy1, hy2⟩
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have := h hyS hdist
    rw [Real.dist_eq] at this
    calc |d y| = |d x + (d y - d x)| := by ring_nf
      _ ≤ |d x| + |d y - d x| := abs_add_le _ _
      _ ≤ |d x| + 1 := by linarith
  · intro x hx y hy hxy
    have hsub : Set.uIcc x y ⊆ S := by
      rw [Set.uIcc_of_le hxy]; exact hS.ordConnected.out hx hy
    have hint : IntervalIntegrable d volume x y :=
      (hdC.mono hsub).intervalIntegrable
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hD t (hsub ht)) hint]
