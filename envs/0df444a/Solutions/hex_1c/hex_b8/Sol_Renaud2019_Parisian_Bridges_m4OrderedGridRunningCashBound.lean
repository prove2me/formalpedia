-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4OrderedGridRunningCashBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:04:56.657373+00:00
-- url     : https://prove2.me/submissions/faa35e07-3a03-40d5-b30e-6bee00a4b839

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic

open scoped NNReal BigOperators
set_option autoImplicit false

/-- Cash accumulated strictly before a calendar time is bounded by the
original request whenever each completed grid prefix is bounded by the
request after every one of its last nodes. -/
theorem solution (g : ℕ → ℝ≥0) (hg : StrictMono g) (d : ℕ → ℝ) (N : ℕ)
    (t : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hBound : ∀ j < N, g j < t → (∑ i ∈ Finset.range (j+1), d i) ≤ a) :
    (∑ j : Fin N, if g j < t then d j else 0) ≤ a := by
  let K := (Finset.range N).filter (fun j => g j < t)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if g j < t then d j else 0),←Finset.sum_filter]
  change (∑ j ∈ K,d j) ≤ a
  by_cases h : K.Nonempty
  · let j := K.max' h
    have hj : j ∈ K := Finset.max'_mem K h
    have hj' : j < N ∧ g j < t := by simpa [K] using hj
    have he : K = Finset.range (j+1) := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' K i hi))
      · intro hi
        have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans_lt hj'.1),
          ((hg.monotone hij).trans_lt hj'.2)⟩
    rw [he]
    exact hBound j hj'.1 hj'.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact ha
