-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.padding_and_marks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:34.300619+00:00
-- url     : https://prove2.me/submissions/35d4d41d-4ec9-416d-ba1d-7a6b4d4445e8

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (d s N g n : ℕ) (hs : s < d) (hg : g = N / (d - s) + 1) (hn : n = N + g * s) :
    -- the padding count forces more than n/d sources
    n < g * d ∧
    -- a block piece (W_i and its d - |W_i| private leaves) has indegree-plus-one mass ≤ 3d
    (∀ w : ℕ, 1 ≤ w → w ≤ d → d + w + 2 * (d - w) + 1 = 3 * d - w + 1 ∧ 3 * d - w + 1 ≤ 3 * d) ∧
    -- a bridge leaf: one unit, its heavy parent arc, and 32 circulant arcs
    1 + 1 + 32 = 34 ∧
    -- with 18 n < M < 60 n the weighted threshold t = ⌈M d / n⌉ lies in (18 d, 60 d],
    -- so a block piece (≤ 3d) stays below t and 10 d bridge leaves of mass 34 exceed it
    (∀ M : ℕ, 0 < n → 18 * n < M → M < 60 * n →
      18 * d < ⌈(M : ℝ) * d / n⌉₊ ∧ ⌈(M : ℝ) * d / n⌉₊ ≤ 60 * d ∧
      3 * d < ⌈(M : ℝ) * d / n⌉₊ ∧ ⌈(M : ℝ) * d / n⌉₊ < 10 * d * 34) := by
  have hds : 0 < d - s := by omega
  refine ⟨?_, ?_, rfl, ?_⟩
  · -- g (d - s) > N, i.e. g d > N + g s = n
    have h1 : N < (N / (d - s) + 1) * (d - s) := by
      have := Nat.lt_div_mul_add (a := N) hds
      rw [add_mul, one_mul]; linarith
    rw [hn, hg]
    have h2 : (N / (d - s) + 1) * (d - s) + (N / (d - s) + 1) * s = (N / (d - s) + 1) * d := by
      rw [← mul_add]; congr 1; omega
    omega
  · intro w hw1 hwd
    constructor <;> omega
  · intro M hn0 hM1 hM2
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hd0 : 0 < d := by omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hM1R : (18 : ℝ) * n < M := by exact_mod_cast hM1
    have hM2R : (M : ℝ) < 60 * n := by exact_mod_cast hM2
    have lo : ((18 * d : ℕ) : ℝ) < (M : ℝ) * d / n := by
      rw [lt_div_iff₀ hnR]; push_cast; nlinarith
    have hi : (M : ℝ) * d / n ≤ ((60 * d : ℕ) : ℝ) := by
      rw [div_le_iff₀ hnR]; push_cast; nlinarith
    have a := Nat.lt_ceil.mpr lo
    have b := Nat.ceil_le.mpr hi
    refine ⟨a, b, by omega, by omega⟩
