-- Prove2me | solution 1 for LefebvreLemmas.geo_convex_sequence_le_chord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:19:05.32149+00:00
-- url     : https://prove2.me/submissions/066f1d91-9ebf-43fa-af47-f25a4e44022e

import Mathlib

set_option autoImplicit false
theorem solution (a : ℕ → ℝ) (ha : ∀ k, a (k + 1) - a k ≤ a (k + 2) - a (k + 1)) (n k : ℕ)
    (hk : k ≤ n) : (n : ℝ) * a k ≤ ((n : ℝ) - k) * a 0 + k * a n := by
  let t := a (k+1) - a k
  have hm : Monotone (fun j => a (j+1) - a j) := monotone_nat_of_le_succ ha
  have left (j : ℕ) (hj : j ≤ k) : a j ≤ a 0 + (j : ℝ)*t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hm (show j ≤ k by omega)
      change a (j+1) - a j ≤ t at h
      have h' := ih (by omega)
      push_cast
      linarith
  have right (j : ℕ) (hj : k ≤ j) : a k + ((j : ℝ) - k)*t ≤ a j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have h := hm hj
      change t ≤ a (j+1) - a j at h
      push_cast
      linarith
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  linear_combination ((n : ℝ)-k)*(left k le_rfl) + (k : ℝ)*(right n hk)
