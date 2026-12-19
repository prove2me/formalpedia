-- Prove2me | solution 1 for Gabric2026.leaf_bounds
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:15.273467+00:00
-- url     : https://prove2.me/submissions/57ae9484-0269-47f3-8bdb-0f8f15cdf840

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

private theorem tree_estimate (m f a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ham : a ≤ m) (hbm : b ≤ m) (hf : m < a + b + f) :
    a * b * leavesAux f m (a, b) ≤ m ^ 2 ∧
    m ^ 2 + 3 * a * b ≤ 5 * a * b * leavesAux f m (a, b) + a ^ 2 + b ^ 2 := by
  induction f generalizing a b with
  | zero =>
    rw [leavesAux, mul_one, mul_one]
    constructor
    · simpa [sq] using Nat.mul_le_mul ham hbm
    · nlinarith [Nat.pow_le_pow_left (show m ≤ a + b by omega) 2]
  | succ f ih =>
    rw [leavesAux]
    by_cases hs : m < a + b
    · rw [if_pos hs, mul_one, mul_one]
      constructor
      · simpa [sq] using Nat.mul_le_mul ham hbm
      · nlinarith [Nat.pow_le_pow_left hs.le 2]
    rw [if_neg hs, child, child]
    obtain ⟨lu, ll⟩ := ih a (a + b) ha (by omega) ham (by omega) (by omega)
    obtain ⟨ru, rl⟩ := ih (a + b) b (by omega) hb (by omega) hbm (by omega)
    constructor <;> apply Nat.le_of_mul_le_mul_left _ (show 0 < a + b by omega)
    · linarith only [Nat.mul_le_mul_left b lu, Nat.mul_le_mul_left a ru]
    · linarith only [Nat.mul_le_mul_left b ll, Nat.mul_le_mul_left a rl]

theorem solution (ms : ℕ) (hms : 2 ≤ ms) :
    leafCount ms ≤ ms ^ 2 ∧ (ms / 2) ^ 2 + 4 ≤ 4 * leafCount ms := by
  by_cases h : ms = 2
  · subst ms
    decide
  obtain ⟨hu, hl⟩ := tree_estimate ms ms 1 1 (by decide) (by decide) (by omega) (by omega) (by omega)
  unfold leafCount
  refine ⟨by simpa using hu, ?_⟩
  nlinarith [Nat.pow_le_pow_left (show 2 * (ms / 2) ≤ ms by omega) 2,
    Nat.pow_le_pow_left (show 3 ≤ ms by omega) 2]
