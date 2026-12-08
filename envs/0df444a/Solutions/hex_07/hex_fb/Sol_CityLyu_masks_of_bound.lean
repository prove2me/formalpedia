-- Prove2me | solution 1 for CityLyu.masks_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:20.41383+00:00
-- url     : https://prove2.me/submissions/00c2d988-e0e8-40ce-9737-13c49356f97e

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

open Finset

theorem solution {m k : ℕ} (d κ : ℕ) (S : Matrix (Fin m) (Fin k) ℤ)
    (hS : ∀ i j, |S i j| ≤ (d : ℤ)) :
    CityLyu.Masks S κ ((d : ℤ) * κ) := by
  intro c hc i
  simp only [CityLyu.chal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
  obtain ⟨_, hsum⟩ := hc
  calc |S.mulVec c i| = |∑ j, S i j * c j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |S i j * c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (d : ℤ) * |c j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hS i j) (abs_nonneg _)
    _ = (d : ℤ) * ∑ j, |c j| := by rw [Finset.mul_sum]
    _ ≤ (d : ℤ) * κ := mul_le_mul_of_nonneg_left hsum (by positivity)
