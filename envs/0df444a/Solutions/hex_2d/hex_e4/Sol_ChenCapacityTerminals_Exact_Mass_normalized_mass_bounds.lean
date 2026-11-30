-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Mass.normalized_mass_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:32.09162+00:00
-- url     : https://prove2.me/submissions/0cd35afe-abc8-4e72-ae94-bb24fa8fefea

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {α : Type} [DecidableEq α] (V : Finset α) (r : α) (deg : α → ℕ) (m : ℕ)
    (hdeg : V.sum deg ≤ m) (hn : 1 ≤ V.card) :
    ((V.sum fun v => if v = r then 1 else 1 + ⌈(V.card * deg v : ℝ) / (m + V.card)⌉₊ : ℕ) : ℝ)
        ≤ 3 * V.card ∧
    ∀ (B : Finset α) (e : ℕ), B ⊆ V → r ∉ B → e ≤ B.sum deg →
      ((B.card + 1 : ℕ) : ℝ) + (V.card / (m + V.card) : ℝ) * e ≤
        1 + ((B.sum fun v => if v = r then 1 else 1 + ⌈(V.card * deg v : ℝ) / (m + V.card)⌉₊ : ℕ) : ℝ) := by
  set n := V.card with hnd
  have hM : (0:ℝ) < m + n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                                positivity
  have hceil : ∀ v, ((⌈(n * deg v : ℝ) / (m + n)⌉₊ : ℕ) : ℝ) < (n * deg v : ℝ) / (m + n) + 1 :=
    fun v => Nat.ceil_lt_add_one (by positivity)
  have hceil' : ∀ v, (n * deg v : ℝ) / (m + n) ≤ ((⌈(n * deg v : ℝ) / (m + n)⌉₊ : ℕ) : ℝ) :=
    fun v => Nat.le_ceil _
  have hx : ∀ S : Finset α, (S.sum fun v => (n * deg v : ℝ) / (m + n)) =
      (n : ℝ) / (m + n) * ((S.sum deg : ℕ) : ℝ) := by
    intro S; rw [← sum_div, ← mul_sum]; push_cast; ring
  constructor
  · have h1 : ∀ v ∈ V, (((if v = r then 1 else 1 + ⌈(n * deg v : ℝ) / (m + n)⌉₊ : ℕ)) : ℝ) ≤
        2 + (n * deg v : ℝ) / (m + n) := by
      intro v _
      have : (0:ℝ) ≤ (n * deg v : ℝ) / (m + n) := by positivity
      have := hceil v
      split_ifs
      · push_cast; linarith
      · push_cast; linarith
    rw [Nat.cast_sum]
    have hs := sum_le_sum h1
    rw [sum_add_distrib, hx] at hs
    simp only [sum_const, nsmul_eq_mul, ← hnd] at hs
    have hd : ((V.sum deg : ℕ) : ℝ) ≤ m := by exact_mod_cast hdeg
    have h3 : (n : ℝ) / (m + n) * ((V.sum deg : ℕ) : ℝ) ≤ n := by
      calc (n : ℝ) / (m + n) * ((V.sum deg : ℕ) : ℝ) ≤ (n : ℝ) / (m + n) * m := by gcongr
        _ ≤ n := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  · intro B e hB hr he
    have h2 : ∀ v ∈ B, 1 + (n * deg v : ℝ) / (m + n) ≤
        (((if v = r then 1 else 1 + ⌈(n * deg v : ℝ) / (m + n)⌉₊ : ℕ)) : ℝ) := by
      intro v hv
      have hvr : v ≠ r := fun h => hr (h ▸ hv)
      rw [if_neg hvr]; push_cast
      linarith [hceil' v]
    have hsum := sum_le_sum h2
    rw [sum_add_distrib, hx] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    have he' : (n : ℝ) / (m + n) * e ≤ (n : ℝ) / (m + n) * ((B.sum deg : ℕ) : ℝ) := by
      gcongr
    rw [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
    linarith
