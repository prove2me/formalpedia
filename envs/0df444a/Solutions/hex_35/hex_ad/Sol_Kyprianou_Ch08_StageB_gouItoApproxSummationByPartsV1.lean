-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouItoApproxSummationByPartsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:13:38.664933+00:00
-- url     : https://prove2.me/submissions/97ead98e-fad0-40d9-979c-0ca05ad547e8

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Ring

open scoped NNReal BigOperators
open Kyprianou.Ch08
set_option autoImplicit false

private theorem mesh_subtraction_by_parts (g f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, g k * (f (k + 1) - f k)) =
      g n * f n - g 0 * f 0 -
        ∑ k ∈ Finset.range n, (g (k + 1) - g k) * f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih]
    ring

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (c : ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    let grid : ℕ → ℝ≥0 := fun k => t * ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
    let h : ℕ → ℝ := fun k => Real.exp (c * (t : ℝ) * ((k : ℝ) / (n + 1)))
    gouItoApprox X c n t ω =
      Real.exp (c * (t : ℝ)) * X t ω - X 0 ω -
        ∑ k ∈ Finset.range (n + 1), (h (k + 1) - h k) * X (grid (k + 1)) ω := by
  dsimp only
  let grid : ℕ → ℝ≥0 := fun k => t * ((k : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
  let g : ℕ → ℝ := fun k => Real.exp (c * (t : ℝ) * ((k : ℝ) / (n + 1)))
  let f : ℕ → ℝ := fun k => X (grid k) ω
  have hg0 : g 0 = 1 := by simp [g]
  have hf0 : f 0 = X 0 ω := by simp [f, grid]
  have hne : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have hnr : (n : ℝ) + 1 ≠ 0 := by positivity
  have hgn : g (n + 1) = Real.exp (c * (t : ℝ)) := by
    simp [g, div_self hnr]
  have hfn : f (n + 1) = X t ω := by
    simp [f, grid, div_self hne]
  calc
    gouItoApprox X c n t ω = ∑ k ∈ Finset.range (n + 1), g k * (f (k + 1) - f k) := by
      simp [gouItoApprox, g, f, grid]
    _ = g (n + 1) * f (n + 1) - g 0 * f 0 -
          ∑ k ∈ Finset.range (n + 1), (g (k + 1) - g k) * f (k + 1) :=
      mesh_subtraction_by_parts g f (n + 1)
    _ = _ := by rw [hg0, hf0, hgn, hfn, one_mul]
