-- Prove2me | solution 1 for AutobidInapprox.poly_gap_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:52.760779+00:00
-- url     : https://prove2.me/submissions/573418cf-7207-489f-8c27-e5e3c84de65e

import Mathlib

theorem solution (E C s N c a : ℝ) (hE : 1 ≤ E) (hC : 0 < C) (hc : 0 < c) (ha : 0 ≤ a)
    (hs : 0 < s) (hsig : s ≤ E ^ (a * c)) (hN0 : 0 ≤ N) (hN : N ≤ (C * E * s) ^ 2) :
    (N / C ^ 2) ^ (c / (2 * (1 + a * c))) ≤ E ^ c ∧ 1 / (3 * E ^ (-c)) = E ^ c / 3 := by
  have hE0 : 0 < E := by linarith
  have hC2 : 0 < C ^ 2 := by positivity
  have hk : 0 < 2 * (1 + a * c) := by nlinarith
  -- N / C² ≤ E^{2(1+ac)}
  have hEs : E * s ≤ E ^ (1 + a * c) := by
    rw [Real.rpow_add hE0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hsig hE0.le
  have hb : N / C ^ 2 ≤ E ^ (2 * (1 + a * c)) := by
    rw [div_le_iff₀ hC2]
    have h1 : (C * E * s) ^ 2 = (E * s) ^ 2 * C ^ 2 := by ring
    have h2 : (E * s) ^ 2 ≤ (E ^ (1 + a * c)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEs 2
    have h3 : (E ^ (1 + a * c)) ^ 2 = E ^ (2 * (1 + a * c)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le]; ring_nf
    nlinarith [h1, h2, h3]
  refine ⟨?_, ?_⟩
  · have hp : 0 ≤ c / (2 * (1 + a * c)) := div_nonneg hc.le hk.le
    calc (N / C ^ 2) ^ (c / (2 * (1 + a * c)))
        ≤ (E ^ (2 * (1 + a * c))) ^ (c / (2 * (1 + a * c))) :=
          Real.rpow_le_rpow (div_nonneg hN0 hC2.le) hb hp
      _ = E ^ c := by
          rw [← Real.rpow_mul hE0.le]; congr 1; field_simp
  · rw [Real.rpow_neg hE0.le]
    have : 0 < E ^ c := Real.rpow_pos_of_pos hE0 c
    field_simp
