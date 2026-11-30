-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.normalized_masses
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:01:19.691524+00:00
-- url     : https://prove2.me/submissions/4435412b-3229-4106-9bdb-7e8cf0190d8b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (r : V) (deg : V → ℕ)
    (hn : 1 ≤ Fintype.card V) :
    let n : ℕ := Fintype.card V
    let M : ℕ := (univ.sum deg) + n
    let a : V → ℕ := fun v => if v = r then 1 else 1 + ⌈(n : ℝ) * deg v / M⌉₊
    -- total normalized mass is at most 3n
    (univ.sum a ≤ 3 * n) ∧
    -- a restriction to B: vertex count plus scaled arc count (arcs counted at their heads)
    (∀ B : Finset V, r ∉ B →
      (B.card : ℝ) + (n : ℝ) / M * (B.sum fun v => (deg v : ℝ)) ≤ (B.sum a : ℕ)) ∧
    -- every temporary sink arc costs n / M ≤ 1
    (n : ℝ) / M ≤ 1 := by
  intro n M a
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMpos : (0 : ℝ) < M := by
    have : (1 : ℕ) ≤ M := by simp only [M, n]; omega
    exact_mod_cast (by omega : 0 < M)
  have hMge : (n : ℝ) ≤ M := by
    have : n ≤ M := by simp only [M]; omega
    exact_mod_cast this
  -- pointwise bounds
  have up : ∀ v, (a v : ℝ) ≤ 2 + (n : ℝ) * deg v / M := by
    intro v
    simp only [a]
    split_ifs
    · have : (0 : ℝ) ≤ (n : ℝ) * deg v / M := by positivity
      push_cast; linarith
    · have h0 : (0 : ℝ) ≤ (n : ℝ) * deg v / M := by positivity
      have := Nat.ceil_lt_add_one h0
      push_cast; linarith
  have lo : ∀ v, v ≠ r → 1 + (n : ℝ) * deg v / M ≤ (a v : ℝ) := by
    intro v hv
    simp only [a, if_neg hv]
    push_cast
    linarith [Nat.le_ceil ((n : ℝ) * deg v / M)]
  refine ⟨?_, ?_, ?_⟩
  · have hsum : ((univ.sum a : ℕ) : ℝ) ≤ 2 * n + (n : ℝ) / M * (univ.sum deg : ℕ) := by
      push_cast
      calc (univ.sum fun v => (a v : ℝ)) ≤ univ.sum fun v => (2 + (n : ℝ) * deg v / M) :=
            sum_le_sum fun v _ => up v
        _ = 2 * n + (n : ℝ) / M * (univ.sum fun v => (deg v : ℝ)) := by
            rw [sum_add_distrib, sum_const, card_univ, mul_sum]
            simp only [n, nsmul_eq_mul]
            congr 1
            · ring
            · apply sum_congr rfl; intro v _; ring
    have hm : (n : ℝ) / M * (univ.sum deg : ℕ) ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
      have : ((univ.sum deg : ℕ) : ℝ) ≤ M := by
        have : univ.sum deg ≤ M := by simp only [M]; omega
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have : ((univ.sum a : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast this
  · intro B hB
    push_cast
    calc (B.card : ℝ) + (n : ℝ) / M * (B.sum fun v => (deg v : ℝ))
        = B.sum fun v => (1 + (n : ℝ) * deg v / M) := by
          rw [sum_add_distrib, mul_sum]
          simp only [sum_const, nsmul_eq_mul, mul_one]
          congr 1
          apply sum_congr rfl; intro v _; ring
      _ ≤ B.sum fun v => (a v : ℝ) := by
          apply sum_le_sum
          intro v hv
          exact lo v (fun h => hB (h ▸ hv))
  · rw [div_le_one hMpos]; exact hMge
