-- Prove2me | solution 1 for ChoresWMMS.large_jobs_rounding_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:59:42.284825+00:00
-- url     : https://prove2.me/submissions/25ea042e-11ab-44f6-ba72-7eb5162ebb88

import Mathlib

open Finset

theorem solution {M : Type} (S : Finset M) (p : M → ℝ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hcard : (S.card : ℝ) * ε ≤ 1) (hpC : ∀ e ∈ S, p e ≤ C) :
    (∑ e ∈ S, p e ≤ ∑ e ∈ S, ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + ε * C) ∧
    (∀ e ∈ S, ⌊p e / (ε ^ 2 * C)⌋₊ ≤ ⌊1 / ε ^ 2⌋₊) := by
  have hu : 0 < ε ^ 2 * C := by positivity
  have hround : ∀ e ∈ S, p e ≤ ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + ε ^ 2 * C := by
    intro e he
    have h := Nat.lt_floor_add_one (p e / (ε ^ 2 * C))
    rw [div_lt_iff₀ hu] at h
    nlinarith
  refine ⟨?_, fun e he => ?_⟩
  · calc ∑ e ∈ S, p e ≤ ∑ e ∈ S, (ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + ε ^ 2 * C) :=
          sum_le_sum hround
      _ = ∑ e ∈ S, ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + S.card * (ε ^ 2 * C) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S, ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + ε * C := by
          have : (S.card : ℝ) * (ε ^ 2 * C) = ((S.card : ℝ) * ε) * (ε * C) := by ring
          rw [this]
          have hεC : 0 ≤ ε * C := by positivity
          nlinarith
  · apply Nat.floor_le_floor
    rw [div_le_div_iff₀ hu (by positivity)]
    nlinarith [hpC e he]
