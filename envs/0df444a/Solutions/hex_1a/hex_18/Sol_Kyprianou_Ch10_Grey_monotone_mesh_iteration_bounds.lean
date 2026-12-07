-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.monotone_mesh_iteration_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:48:10.012491+00:00
-- url     : https://prove2.me/submissions/541c8494-c1fe-4586-a872-182a10512086

import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open Function
open scoped NNReal

theorem solution (F : ℝ≥0 → ℝ≥0) (hF : Monotone F)
    (a b c : ℝ≥0) (hFB : F b ≤ b) (hA : ∀ z ≤ a, z+c ≤ F z) :
    ∀ n : ℕ, min a ((n : ℝ≥0)*c) ≤ (F^[n]) 0 ∧ (F^[n]) 0 ≤ b := by
  have hm : Monotone (fun n : ℕ => (F^[n]) 0) := hF.monotone_iterate_of_le_map zero_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_,(hF ih.2).trans hFB⟩
    by_cases hz : a ≤ (F^[n]) 0
    · exact (min_le_left _ _).trans (hz.trans (by simpa [Function.iterate_succ_apply'] using hm (Nat.le_succ n)))
    · have H := hA _ (le_of_lt (lt_of_not_ge hz))
      have hn : (n : ℝ≥0)*c < a := by
        by_contra! hh
        rw [min_eq_left hh] at ih
        exact hz ih.1
      rw [min_eq_right hn.le] at ih
      exact (min_le_right _ _).trans (by
        rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add ih.1 le_rfl).trans H)
