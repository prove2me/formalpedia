-- Prove2me | solution 1 for LovaszTriangleFree.binary_kloosterman_exceeds_three_for_k_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:42:30.864209+00:00
-- url     : https://prove2.me/submissions/67758540-4014-41d7-a83e-d4fad4be73e3

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (k : Nat) (hk : 2 ≤ k) :
    3 * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h : 4 ≤ 2 ^ (j + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := j); omega
  rw [pow_succ]
  generalize 2 ^ (j + 2) = x at *
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 4 := ⟨x - 4, by omega⟩
  have e : (y + 4) * 2 - 1 = 2 * y + 7 := by omega
  rw [e]
  nlinarith