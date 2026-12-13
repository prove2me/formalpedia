-- Prove2me | solution 1 for LaborWelfare.PoolSize.eq_8_9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T02:48:59.573233+00:00
-- url     : https://prove2.me/submissions/c2067d32-3152-45a7-91ea-0984919746a4

import Mathlib
import Definitions.hex_5e.hex_45.Def_LaborWelfare_PoolSize_Setting
open LaborWelfare.PoolSize MeasureTheory Filter Topology

theorem solution (M : Model) (hM : M.Std) (hh : 0 < M.h) (N : ℝ) (hN : 0 < N) (o : Outcome)
    (ho : IsFeasible M N o) :
    o.p = priceDS M o.D o.S ∧ o.w = 2 * o.S ^ 2 / (o.D * N * Einv M) ∧
      profit o = PiDS M N o.D o.S := by
  obtain ⟨hv, hL, -, -, -, -, -, -⟩ := hM
  obtain ⟨hp, hw, hD, hS, hlt, hSe, hDe⟩ := ho
  have hx : 0 < o.w * o.D * N * Einv M / 2 := by
    by_contra hc
    have hc' : o.w * o.D * N * Einv M / 2 ≤ 0 := not_lt.mp hc
    rw [Real.sqrt_eq_zero_of_nonpos hc'] at hSe
    linarith
  have hS2 : o.S ^ 2 = o.w * o.D * N * Einv M / 2 := by
    rw [hSe]; exact Real.sq_sqrt hx.le
  have hne : o.D * N * Einv M ≠ 0 := by
    intro h0
    have : o.w * o.D * N * Einv M = o.w * (o.D * N * Einv M) := by ring
    rw [this, h0] at hx; simp at hx
  have hSD : 0 < o.S - o.D := by
    rw [if_neg hh.ne'] at hlt
    linarith
  have hdel : 0 ≤ delay M o.D o.S := by
    unfold delay
    have : 0 ≤ o.D / o.S := by positivity
    positivity
  have hq : 0 ≤ o.p + M.h * delay M o.D o.S := by positivity
  have hG : G M (o.p + M.h * delay M o.D o.S) = (o.p + M.h * delay M o.D o.S) / M.vbar := by
    have h1 : G M (o.p + M.h * delay M o.D o.S) < 1 := by
      have : 0 < 1 - G M (o.p + M.h * delay M o.D o.S) := by
        by_contra hc
        have : M.Lam * (1 - G M (o.p + M.h * delay M o.D o.S)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hL.le (not_lt.mp hc)
        linarith
      linarith
    unfold G at h1 ⊢
    have h0 : 0 ≤ (o.p + M.h * delay M o.D o.S) / M.vbar := by positivity
    have h2 : (o.p + M.h * delay M o.D o.S) / M.vbar < 1 := by
      by_contra hc
      have : 1 ≤ (o.p + M.h * delay M o.D o.S) / M.vbar := not_lt.mp hc
      rw [min_eq_left this, max_eq_right zero_le_one] at h1
      exact lt_irrefl _ h1
    rw [min_eq_right h2.le, max_eq_right h0]
  have hpp : o.p = priceDS M o.D o.S := by
    unfold priceDS
    rw [hG] at hDe
    field_simp at hDe ⊢
    nlinarith [hDe]
  have hww : o.w = 2 * o.S ^ 2 / (o.D * N * Einv M) := by
    rw [eq_div_iff hne, hS2]; ring
  refine ⟨hpp, hww, ?_⟩
  unfold profit PiDS
  have : o.w * o.D = 2 * o.S ^ 2 / (N * Einv M) := by
    have hne2 : N * Einv M ≠ 0 := fun h => hne (by rw [mul_assoc, h, mul_zero])
    rw [hww]; field_simp
  rw [← hpp]; linarith [this]
