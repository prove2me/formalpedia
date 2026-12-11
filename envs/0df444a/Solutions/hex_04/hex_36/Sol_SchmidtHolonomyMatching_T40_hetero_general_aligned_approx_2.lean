-- Prove2me | solution 2 for SchmidtHolonomyMatching.T40_hetero_general_aligned_approx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:41:50.436213+00:00
-- url     : https://prove2.me/submissions/8341ab88-d6a0-45c9-9fc2-45654634abbf

import Mathlib

theorem solution (kmin kmax q W nu E1 E2 : Int)
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hq : kmax ≤ q)
    (_hW : 0 ≤ W) (_hnu : 0 ≤ nu) (hE1 : kmin * W ≤ q * E1) (hE2 : nu ≤ E2) :
    kmin * (kmax * W + (q - kmax) * nu) ≤ (kmax * q + kmin * (q - kmax)) * E1 ∨
    kmin * (kmax * W + (q - kmax) * nu) ≤ (kmax * q + kmin * (q - kmax)) * E2 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have hk0 : 0 < kmax := by linarith
  have hD : 0 ≤ kmax * q + kmin * (q - kmax) := by nlinarith [mul_nonneg hkmin.le (sub_nonneg.2 hq)]
  -- second: kmin*kmax*W > nu*kmax*q
  have h3 : kmax * (nu * q) < kmax * (kmin * W) := by
    nlinarith [mul_le_mul_of_nonneg_left hE2 hD]
  have h4 : nu * q < kmin * W := lt_of_mul_lt_mul_left h3 hk0.le
  -- first
  have h5 : q * (kmin * (kmax * W + (q - kmax) * nu)) > q * ((kmax * q + kmin * (q - kmax)) * E1) := by
    have : 0 < q := by linarith
    exact mul_lt_mul_of_pos_left h1 this
  have h6 : (kmax * q + kmin * (q - kmax)) * (kmin * W) ≤ (kmax * q + kmin * (q - kmax)) * (q * E1) :=
    mul_le_mul_of_nonneg_left hE1 hD
  have h7 : 0 ≤ kmin * ((q - kmax) * (kmin * W - nu * q)) := mul_nonneg hkmin.le (mul_nonneg (sub_nonneg.2 hq) (by linarith))
  nlinarith
