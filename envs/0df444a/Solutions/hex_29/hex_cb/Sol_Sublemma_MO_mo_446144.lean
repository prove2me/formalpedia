-- Prove2me | solution 1 for Sublemma.MO.mo_446144
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:20.420915+00:00
-- url     : https://prove2.me/submissions/da8ae9f2-0888-4f60-8aed-9146af4111e3

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ (R : Type*) [Ring R] (f g : R → ℝ),
    let IsRingNorm (N : R → ℝ) : Prop :=
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
      (∀ x y, N (x + y) ≤ N x + N y) ∧ (∀ x y, N (x * y) ≤ N x * N y)
    IsRingNorm f → IsRingNorm g →
    IsRingNorm (fun x => f x + g x) := by
  intro R _ f g IsRingNorm hf hg
  obtain ⟨f0, f1, f2, f3⟩ := hf
  obtain ⟨g0, g1, g2, g3⟩ := hg
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · have hx : f x = 0 := le_antisymm (by linarith [g0 x]) (f0 x)
    exact (f1 x).mp hx
  · simp only
    rw [(f1 x).mpr h, (g1 x).mpr h]
    simp
  · simp only
    linarith [f2 x y, g2 x y]
  · simp only
    nlinarith [f3 x y, g3 x y, mul_nonneg (f0 x) (g0 y), mul_nonneg (g0 x) (f0 y)]
