-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.label_preimage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:31:16.359648+00:00
-- url     : https://prove2.me/submissions/fe10a7d1-8905-4839-bdd2-c4a296333146

import Mathlib
set_option autoImplicit false
theorem solution (p j : ℕ) (hj : j < p) :
    (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} ∧
    ((Finset.range (2 * p)).filter (fun x => x % p = j)).card = 2 := by
  have hp : 0 < p := by omega
  have heq : (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hm⟩
      have hd := Nat.div_add_mod x p
      have hq : x / p < 2 := by
        rw [Nat.div_lt_iff_lt_mul hp]; linarith
      interval_cases h : x / p
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.mod_eq_of_lt hj⟩
      · refine ⟨by omega, ?_⟩
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_pair (by omega)]
