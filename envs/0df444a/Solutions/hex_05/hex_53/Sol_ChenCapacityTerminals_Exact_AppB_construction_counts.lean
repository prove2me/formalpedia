-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.construction_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:17.349111+00:00
-- url     : https://prove2.me/submissions/659e1b6f-e997-42f4-9565-b5586fd6109b

import Mathlib.Tactic

set_option autoImplicit false

theorem solution (h : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = 3) (hcs : ∀ i, c (i + 1) = c i + (c i + 1) + 1) :
    (∀ i, c i + 2 = 5 * 2 ^ i) ∧
    (∀ i, 1 ≤ i → i ≤ h → c (i - 1) + 1 < 2 ^ (h + 2)) ∧
    (2 ^ (h + 2) - 2) + h * 2 ^ (h + 2) = (h + 1) * 2 ^ (h + 2) - 2 ∧
    ∀ k j : ℤ, 2 * j + 3 * j * (k - j) - 2 * k = (k - j) * (3 * j - 2) := by
  have hsz : ∀ i, c i + 2 = 5 * 2 ^ i := by
    intro i
    induction i with
    | zero => simp [hc0]
    | succ i ih => rw [hcs, pow_succ]; omega
  refine ⟨hsz, ?_, ?_, fun k j => by ring⟩
  · intro i hi hih
    have h1 := hsz (i - 1)
    have h2 : 2 ^ (i - 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (h + 2) = 8 * 2 ^ (h - 1) := by
      rw [show h + 2 = 3 + (h - 1) by omega, pow_add]; norm_num
    omega
  · have : 4 ≤ 2 ^ (h + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [add_mul, one_mul]; omega
