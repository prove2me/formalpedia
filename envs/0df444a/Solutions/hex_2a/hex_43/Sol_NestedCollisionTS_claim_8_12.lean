-- Prove2me | solution 1 for NestedCollisionTS.claim_8_12
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:18:59.637256+00:00
-- url     : https://prove2.me/submissions/0d39d6cb-75a9-42ea-9d39-9896d55a1914

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

theorem solution (l S : ℕ) (hl : 1 ≤ l) (hS : 1 ≤ S) (Ksol : ℝ) (h0 : 0 ≤ Ksol)
    (hroot : fSol l (2 * S ^ (2 * l)) (fun i => S ^ (l + i)) Ksol = 0) :
    (S : ℝ) / 2 ≤ Ksol ∧ (l = 1 → (S : ℝ) ≤ Ksol) := by
  have hS' : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  unfold fSol at hroot
  push_cast at hroot
  rw [sub_eq_zero] at hroot
  constructor
  · by_contra! hsmall
    have hp (i : ℕ) : Ksol ^ i ≤ (S : ℝ) ^ i * (1 / 2 : ℝ) ^ i := by
      rw [← mul_pow, ← div_eq_mul_one_div]
      exact pow_le_pow_left₀ h0 hsmall.le i
    have hlead : Ksol ^ l ≤ (S : ℝ) ^ (2 * l) * (1 / 2 : ℝ) ^ l :=
      (hp l).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hS' (by omega)) (by positivity))
    have hsum : ∑ i ∈ Finset.range l, (S : ℝ) ^ (l + (l - i)) * Ksol ^ i ≤
        ∑ i ∈ Finset.range l, (S : ℝ) ^ (2 * l) * (1 / 2 : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      refine (mul_le_mul_of_nonneg_left (hp i) (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← pow_add, show l + (l - i) + i = 2 * l by omega]
    have hgeom : ∑ i ∈ Finset.range (l + 1), (1 / 2 : ℝ) ^ i < 2 := by
      linarith only [geom_sum_mul_neg (1 / 2 : ℝ) (l + 1),
        pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (l + 1)]
    have hbound := add_le_add hsum hlead
    rw [add_comm, hroot, ← Finset.sum_range_succ, ← Finset.mul_sum] at hbound
    exact (not_lt_of_ge hbound) (by
      rw [mul_comm (2 : ℝ)]
      exact mul_lt_mul_of_pos_left hgeom (by positivity))
  · intro hl'
    subst l
    norm_num at hroot
    linarith only [hroot, le_self_pow₀ hS' (show (2 : ℕ) ≠ 0 by decide)]
