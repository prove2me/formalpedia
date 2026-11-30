-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Greedy.unchanged_sources_in_X
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:01:47.348458+00:00
-- url     : https://prove2.me/submissions/87921dc5-ebc7-4054-99e8-593b3406e0e7

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {ι E : Type} [DecidableEq E] (entering : Finset E) (c : E → ℝ)
    (hc : ∀ e ∈ entering, 0 ≤ c e) (L : ℝ) (hL : 0 < L) (d : ℕ) (hd : 1 ≤ d)
    (srcs : Finset ι) (A : ι → Finset E) (hA : ∀ i ∈ srcs, A i ⊆ entering)
    (hdisj : ∀ i ∈ srcs, ∀ j ∈ srcs, i ≠ j → Disjoint (A i) (A j))
    (hw : ∀ i ∈ srcs, 3 * L / (4 * d) ≤ (A i).sum c) :
    (srcs.card : ℝ) ≤ 4 * d * entering.sum c / (3 * L) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (srcs.card : ℝ) * (3 * L / (4 * d)) ≤ srcs.sum fun i => (A i).sum c := by
    have := sum_le_sum hw
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have h2 : (srcs.sum fun i => (A i).sum c) = (srcs.biUnion A).sum c := by
    rw [sum_biUnion]
    intro i hi j hj hij; exact hdisj i hi j hj hij
  have h3 : (srcs.biUnion A).sum c ≤ entering.sum c :=
    sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hA) fun e he _ => hc e he
  rw [le_div_iff₀ (by positivity)]
  have : (srcs.card : ℝ) * (3 * L / (4 * d)) * (4 * d) = (srcs.card : ℝ) * (3 * L) := by
    field_simp
  nlinarith
