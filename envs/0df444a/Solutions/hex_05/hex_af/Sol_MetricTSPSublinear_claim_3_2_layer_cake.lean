-- Prove2me | solution 1 for MetricTSPSublinear.claim_3_2_layer_cake
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:05:33.103793+00:00
-- url     : https://prove2.me/submissions/f5e56cdc-97ae-4612-ba6e-eb3a6da74426

import Mathlib

open Finset

theorem solution {E : Type} [Fintype E] (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (k : E → ℕ)
    (hk : ∀ e, k e ≤ N) (x : E → ℝ) :
    ∑ e, t (k e) * x e =
      ∑ i ∈ Finset.range N, (t (i + 1) - t i) * ∑ e ∈ Finset.univ.filter (fun e => i + 1 ≤ k e), x e := by
  classical
  have htel : ∀ e, t (k e) = ∑ i ∈ range N, if i + 1 ≤ k e then t (i + 1) - t i else 0 := by
    intro e
    rw [← sum_filter]
    have hf : (range N).filter (fun i => i + 1 ≤ k e) = range (k e) := by
      ext i; simp only [mem_filter, mem_range]; constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨by have := hk e; omega, by omega⟩
    rw [hf, sum_range_sub (fun i => t i), ht0, sub_zero]
  calc ∑ e, t (k e) * x e
      = ∑ e, ∑ i ∈ range N, (if i + 1 ≤ k e then (t (i + 1) - t i) * x e else 0) := by
        apply sum_congr rfl; intro e _
        rw [htel e, sum_mul]; apply sum_congr rfl; intro i _; split_ifs <;> ring
    _ = ∑ i ∈ range N, ∑ e, (if i + 1 ≤ k e then (t (i + 1) - t i) * x e else 0) := sum_comm
    _ = _ := by
        apply sum_congr rfl; intro i _
        rw [← sum_filter, mul_sum]
