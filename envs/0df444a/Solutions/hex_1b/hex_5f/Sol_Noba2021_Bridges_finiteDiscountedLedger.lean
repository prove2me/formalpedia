-- Prove2me | solution 1 for Noba2021.Bridges.finiteDiscountedLedger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:26:27.862808+00:00
-- url     : https://prove2.me/submissions/0616ff52-f4d4-4509-8704-899ab6b72165

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators
set_option autoImplicit false

theorem solution (R₀ L₀ base terminal : ℝ) (N : ℕ)
    (w L R error : ℕ → ℝ)
    (hinitial : w 0 ≤ base-L₀+R₀)
    (hterminal : terminal ≤ w N)
    (hstep : ∀ n < N, w (n+1)-w n ≤ -L n+R n+error n) :
    L₀ + (∑ n ∈ Finset.range N, L n) -
      (R₀ + (∑ n ∈ Finset.range N, R n)) + terminal ≤
      base + ∑ n ∈ Finset.range N, error n := by
  have H := Finset.sum_le_sum (s:=Finset.range N)
    (fun n hn => hstep n (Finset.mem_range.mp hn))
  rw [Finset.sum_range_sub] at H
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib] at H
  linarith
