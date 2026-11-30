-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.batching_depth_charge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:35.565915+00:00
-- url     : https://prove2.me/submissions/284244f8-d7bb-448a-9e26-45931f970b13

import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (s : ℕ → ℕ) (hs0 : s 0 ≤ k)
    (hstep : ∀ l, s (l + 1) ≤ (s l + 1) / 2)
    {ι : Type} (calls : Finset ι) (j : ι → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hJ : calls.sum j ≤ k) (hC : calls.card ≤ k) :
    (∀ l, s l ≤ (k + 2 ^ l - 1) / 2 ^ l) ∧ s (Nat.clog 2 k) ≤ 1 ∧
    2 * (calls.sum fun C => (1 + a * j C)) ≤ 2 * k * (1 + a) := by
  have hbound : ∀ l, s l ≤ (k + 2 ^ l - 1) / 2 ^ l := by
    intro l
    induction l with
    | zero => simpa using hs0
    | succ l ih =>
      have hp : 0 < 2 ^ l := by positivity
      calc s (l + 1) ≤ (s l + 1) / 2 := hstep l
        _ ≤ ((k + 2 ^ l - 1) / 2 ^ l + 1) / 2 := Nat.div_le_div_right (by omega)
        _ = ((k + 2 ^ l - 1 + 2 ^ l) / 2 ^ l) / 2 := by
            rw [Nat.add_div_right _ hp]
        _ = (k + 2 ^ (l + 1) - 1) / 2 ^ (l + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ]
            congr 1; omega
  refine ⟨hbound, ?_, ?_⟩
  · have h := hbound (Nat.clog 2 k)
    have hle : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
    have hp : 0 < 2 ^ Nat.clog 2 k := by positivity
    calc s (Nat.clog 2 k) ≤ (k + 2 ^ Nat.clog 2 k - 1) / 2 ^ Nat.clog 2 k := h
      _ ≤ (2 ^ Nat.clog 2 k + 2 ^ Nat.clog 2 k - 1) / 2 ^ Nat.clog 2 k :=
          Nat.div_le_div_right (by omega)
      _ ≤ 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred hp]; omega
  · rw [sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have h1 : (calls.card : ℝ) ≤ k := by exact_mod_cast hC
    have h2 : ((calls.sum j : ℕ) : ℝ) ≤ k := by exact_mod_cast hJ
    push_cast at h2
    nlinarith
