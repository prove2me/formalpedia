-- Prove2me | solution 1 for Erdos128.Slab.c5_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:42.123531+00:00
-- url     : https://prove2.me/submissions/186b10d7-7230-4f48-91de-b3da56a2419c

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
theorem solution (m0 m1 m2 m3 m4 : ℝ) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3)
    (h4 : 0 ≤ m4) (hs : m0 + m1 + m2 + m3 + m4 = 1)
    (hP1 : m1 + m3 ≤ m0 + m2) (hP4 : m4 + m1 ≤ m0 + m2) :
    ∃ z0 z1 z2 z3 z4 : ℝ, (0 ≤ z0 ∧ z0 ≤ m0) ∧ (0 ≤ z1 ∧ z1 ≤ m1) ∧ (0 ≤ z2 ∧ z2 ≤ m2) ∧
      (0 ≤ z3 ∧ z3 ≤ m3) ∧ (0 ≤ z4 ∧ z4 ≤ m4) ∧ z0 + z1 + z2 + z3 + z4 = 1 / 2 ∧
      z0 * z1 + z1 * z2 + z2 * z3 + z3 * z4 + z4 * z0 ≤
        max 0 (1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5)) := by
  by_cases hP : 1 / 2 ≤ m0 + m2
  · by_cases h : 1 / 2 ≤ m0
    · refine ⟨1 / 2, 0, 0, 0, 0, ⟨by norm_num, h⟩, ⟨le_rfl, h1⟩, ⟨le_rfl, h2⟩, ⟨le_rfl, h3⟩,
        ⟨le_rfl, h4⟩, by norm_num, ?_⟩
      simp
    · refine ⟨m0, 0, 1 / 2 - m0, 0, 0, ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨by linarith, by linarith⟩,
        ⟨le_rfl, h3⟩, ⟨le_rfl, h4⟩, by ring, ?_⟩
      simp
  · push Not at hP
    have key : (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) ≤ 1 / 50 - 3 / 20 * (m0 + m2 - 2 / 5) := by
      nlinarith [sq_nonneg (m0 + m2 - 2 / 5)]
    by_cases hle : m0 ≤ m2
    · refine ⟨m0, 0, m2, 0, 1 / 2 - (m0 + m2), ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨h2, le_rfl⟩,
        ⟨le_rfl, h3⟩, ⟨by linarith, by linarith⟩, by ring, ?_⟩
      refine le_trans ?_ (le_max_right _ _)
      have : (1 / 2 - (m0 + m2)) * m0 ≤ (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · push Not at hle
      refine ⟨m0, 0, m2, 1 / 2 - (m0 + m2), 0, ⟨h0, le_rfl⟩, ⟨le_rfl, h1⟩, ⟨h2, le_rfl⟩,
        ⟨by linarith, by linarith⟩, ⟨le_rfl, h4⟩, by ring, ?_⟩
      refine le_trans ?_ (le_max_right _ _)
      have : (1 / 2 - (m0 + m2)) * m2 ≤ (1 / 2 - (m0 + m2)) * ((m0 + m2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
