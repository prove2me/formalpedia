-- Prove2me | solution 1 for MindUpload.ShiftedIntegration.shortestWindowPath_minimax
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:28:30.479565+00:00
-- url     : https://prove2.me/submissions/a260b63c-272d-4976-850f-973273f20c12

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators

theorem solution {V : Type*} (E : V → V → Prop) (d w : V → V → ℝ)
    (hdw : ∀ a b, E a b → d a b ≤ w a b)
    (hzero : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (s t : V) (p : ℕ → V) (n : ℕ)
    (hstart : p 0 = s) (hend : p n = t)
    (hedge : ∀ i < n, E (p i) (p (i + 1)))
    (hpath : (∑ i ∈ Finset.range n, w (p i) (p (i + 1))) = d s t) :
    (∀ (x : V → ℝ) (y : V → V → ℝ),
      (∀ a b, E a b → |(x b - x a) - y a b| ≤ w a b) →
      |(x t - x s) - (∑ i ∈ Finset.range n, y (p i) (p (i + 1)))| ≤ d s t) ∧
    (∀ z : ℝ, ∃ x : V → ℝ,
      (∀ a b, E a b → |x b - x a| ≤ w a b) ∧
      d s t ≤ |(x t - x s) - z|) := by
  -- `d s t` is nonnegative
  have hdt : 0 ≤ d s t := by
    have h1 : d s s ≤ d s t + d t s := htri s t s
    rw [hzero s, hsymm t s] at h1
    linarith
  constructor
  · -- upper bound: telescope the per-edge errors
    intro x y hxy
    have htele : (∑ i ∈ Finset.range n, (x (p (i + 1)) - x (p i))) = x t - x s := by
      rw [Finset.sum_range_sub (fun i => x (p i)), hstart, hend]
    have hdelta : ∀ i, i < n →
        |y (p i) (p (i + 1)) - (x (p (i + 1)) - x (p i))| ≤ w (p i) (p (i + 1)) := by
      intro i hi
      have h := hxy (p i) (p (i + 1)) (hedge i hi)
      rwa [abs_sub_comm] at h
    have hneg : (x t - x s) - (∑ i ∈ Finset.range n, y (p i) (p (i + 1))) =
        -(∑ i ∈ Finset.range n,
          (y (p i) (p (i + 1)) - (x (p (i + 1)) - x (p i)))) := by
      rw [Finset.sum_sub_distrib, htele]
      ring
    rw [hneg, abs_neg]
    calc |∑ i ∈ Finset.range n,
          (y (p i) (p (i + 1)) - (x (p (i + 1)) - x (p i)))|
        ≤ ∑ i ∈ Finset.range n,
          |y (p i) (p (i + 1)) - (x (p (i + 1)) - x (p i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, w (p i) (p (i + 1)) :=
          Finset.sum_le_sum (fun i hi => hdelta i (Finset.mem_range.mp hi))
      _ = d s t := hpath
  · -- lower bound: probe the distance function itself
    have hlip : ∀ a b, E a b → |d s b - d s a| ≤ w a b := by
      intro a b hab
      have h1 : d s b ≤ d s a + d a b := htri s a b
      have h2 : d s a ≤ d s b + d b a := htri s b a
      rw [hsymm b a] at h2
      have habs : |d s b - d s a| ≤ d a b := abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (hdw a b hab)
    intro z
    by_cases hz : 0 ≤ z
    · refine ⟨fun v => -d s v, ?_, ?_⟩
      · intro a b hab
        have h := hlip a b hab
        rw [show (fun v => -d s v) b - (fun v => -d s v) a = -(d s b - d s a) by
          simp only []
          ring]
        rw [abs_neg]
        exact h
      · have hxt : (fun v => -d s v) t - (fun v => -d s v) s = -d s t := by
          show -d s t - (-d s s) = -d s t
          rw [hzero s]
          ring
        rw [hxt]
        have hneg : -d s t - z ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        linarith
    · have hz' : z < 0 := lt_of_not_ge hz
      refine ⟨fun v => d s v, ?_, ?_⟩
      · intro a b hab
        simpa using hlip a b hab
      · have hxt : (fun v => d s v) t - (fun v => d s v) s = d s t := by
          show d s t - d s s = d s t
          rw [hzero s]
          ring
        rw [hxt]
        have hpos : 0 ≤ d s t - z := by linarith
        rw [abs_of_nonneg hpos]
        linarith
