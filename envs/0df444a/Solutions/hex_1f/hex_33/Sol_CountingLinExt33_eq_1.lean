-- Prove2me | solution 1 for CountingLinExt33.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:16:00.590819+00:00
-- url     : https://prove2.me/submissions/7b2e3fa2-b7d1-4b67-8e0e-d04bddc75f12

import Mathlib

theorem solution (l : ℕ) (hl : 1 ≤ l) :
    ((l : ℝ) + 1 ≤ 2 ^ l * (3 / 4 : ℝ) ^ (l - 1)) ∧
    (l = 1 ∨ l = 2 → (l : ℝ) + 1 = 2 ^ l * (3 / 4 : ℝ) ^ (l - 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    induction m with
    | zero => norm_num
    | succ k ih =>
      have hk : 1 ≤ 1 + k := by omega
      specialize ih hk
      have hsub1 : 1 + (k + 1) - 1 = k + 1 := by omega
      have hsub0 : 1 + k - 1 = k := by omega
      rw [hsub1]
      rw [hsub0] at ih
      have hpow : (2 : ℝ) ^ (1 + (k + 1)) * (3 / 4 : ℝ) ^ (k + 1) =
          (3 / 2 : ℝ) * ((2 : ℝ) ^ (1 + k) * (3 / 4 : ℝ) ^ k) := by
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ, pow_succ]
        ring
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at ih ⊢
      nlinarith
  · rintro (rfl | rfl) <;> norm_num
