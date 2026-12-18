-- Prove2me | solution 1 for AutobidInapprox.clause_welfare_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:14:47.200007+00:00
-- url     : https://prove2.me/submissions/fe80a243-3abb-4a75-b6c4-f0718775e91b

import Mathlib

theorem solution {C : Type} [Fintype C] (ε δ M : ℝ) (xbar h : C → ℝ)
    (hε : -1 ≤ ε) (hM : 0 < M) (hx1 : ∀ c, xbar c ≤ 1)
    (h19 : ∀ c, 1 - h c - δ ≤ xbar c) :
    ∑ c, ((1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M)) ≤
      Fintype.card C * (1 + ε + δ + (1 + ε) / M) + ∑ c, h c := by
  have hk : 0 ≤ (1 + ε) / M := div_nonneg (by linarith) hM.le
  have hterm : ∀ c, (1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M) ≤
      (1 + ε + δ + (1 + ε) / M) + h c := by
    intro c
    have := mul_le_mul_of_nonneg_right (hx1 c) hk
    linarith [h19 c]
  calc ∑ c, ((1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M))
      ≤ ∑ c, ((1 + ε + δ + (1 + ε) / M) + h c) := Finset.sum_le_sum fun c _ => hterm c
    _ = Fintype.card C * (1 + ε + δ + (1 + ε) / M) + ∑ c, h c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
