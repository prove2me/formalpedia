-- Prove2me | solution 1 for FourBlockIP.Cor8.bound_tightening
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:11.961227+00:00
-- url     : https://prove2.me/submissions/c05d9a01-6293-423e-83e1-51a2ebc43689

import Mathlib

theorem solution {N : ℕ} (l u x : Fin N → ℤ) (y : Fin N → ℝ) (B : ℝ)
    (hx : ∀ j, l j ≤ x j ∧ x j ≤ u j) (hB : ∀ j, |(x j : ℝ) - y j| ≤ B) :
    (∀ j, max (l j) ⌈y j - B⌉ ≤ x j ∧ x j ≤ min (u j) ⌊y j + B⌋) ∧
    ∀ j, ((min (u j) ⌊y j + B⌋ - max (l j) ⌈y j - B⌉ : ℤ) : ℝ) ≤ 2 * B := by
  have h1 : ∀ j, ⌈y j - B⌉ ≤ x j := fun j => by
    rw [Int.ceil_le]; have := (abs_le.1 (hB j)).1; linarith
  have h2 : ∀ j, x j ≤ ⌊y j + B⌋ := fun j => by
    rw [Int.le_floor]; have := (abs_le.1 (hB j)).2; linarith
  refine ⟨fun j => ⟨max_le (hx j).1 (h1 j), le_min (hx j).2 (h2 j)⟩, fun j => ?_⟩
  have a : ((min (u j) ⌊y j + B⌋ : ℤ) : ℝ) ≤ y j + B :=
    (Int.cast_le.2 (min_le_right _ _)).trans (Int.floor_le _)
  have b : y j - B ≤ ((max (l j) ⌈y j - B⌉ : ℤ) : ℝ) :=
    (Int.le_ceil _).trans (Int.cast_le.2 (le_max_right _ _))
  rw [Int.cast_sub]
  linarith
