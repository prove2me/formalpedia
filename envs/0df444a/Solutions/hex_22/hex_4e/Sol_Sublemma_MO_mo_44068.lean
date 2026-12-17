-- Prove2me | solution 1 for Sublemma.MO.mo_44068
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:26.791484+00:00
-- url     : https://prove2.me/submissions/dcb7e7df-d338-4bca-943c-2113d29974ab

import Mathlib

set_option autoImplicit false

theorem solution : let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0 := by
  dsimp only
  have h2 : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ 2 = !![1, 1; 1, 0] + 1 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n hn
  rw [pow_add, h2, mul_add, mul_one, ← pow_succ, Matrix.add_apply]
