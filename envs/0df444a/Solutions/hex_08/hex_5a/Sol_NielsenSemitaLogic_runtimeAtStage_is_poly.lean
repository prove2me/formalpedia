-- Prove2me | solution 1 for NielsenSemitaLogic.runtimeAtStage_is_poly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:17:44.799385+00:00
-- url     : https://prove2.me/submissions/a59095b1-f221-4361-8340-8dff31398b4a

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF

open NielsenSemitaLogic

theorem solution (K : ℕ) : IsPolyBound (runtimeAtStage K) := by
  refine ⟨K * 2 ^ K, K, fun n => ?_⟩
  unfold runtimeAtStage
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2 := Nat.mul_le_mul_left K (Nat.one_le_two_pow (n := K))
    simp
    nlinarith [h2, Nat.zero_le (K * 2 ^ K * 0 ^ K)]
  · have h1 : (n + 1) ^ K ≤ (2 * n) ^ K := Nat.pow_le_pow_left (by omega) K
    rw [mul_pow] at h1
    calc K * (n + 1) ^ K ≤ K * (2 ^ K * n ^ K) := Nat.mul_le_mul_left K h1
      _ = K * 2 ^ K * n ^ K := by ring
      _ ≤ K * 2 ^ K * n ^ K + K * 2 ^ K := Nat.le_add_right _ _
