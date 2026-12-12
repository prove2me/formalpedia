-- Prove2me | solution 1 for ChiralCurvatureRectification.c3_monochromatic_ceiling_sharp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:27:32.24262+00:00
-- url     : https://prove2.me/submissions/bc7078d7-bb65-4e8c-94ae-ee9528344412

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (p q : Int) (hq : q > 0) (hp1 : q ≤ p) (hp2 : p ≤ 2 * q)
    (hc4 : 27 * (p * (p - q)) ^ 2 * q ^ 2 ≤ 2 * (p * (p - q) + q * q) ^ 3) (w : Int) :
    ((2 * p - q) ^ 2 ≤ 3 * q ^ 2) ∧
    (w ^ 3 - 6 * w - 4 = (w + 2) * (w ^ 2 - 2 * w - 2)) := by
  refine ⟨?_, by ring⟩
  set t := p * (p - q) with ht
  have t0 : 0 ≤ t := mul_nonneg (by linarith) (by linarith)
  have t2 : t ≤ 2 * q ^ 2 := by
    rw [ht]; nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hp2)]
  have key : 2 * t ≤ q ^ 2 := by
    by_contra hc
    push_neg at hc
    have q2 : 0 < q ^ 2 := by positivity
    have a : 0 < 2 * t - q ^ 2 := by linarith
    have b : t ^ 2 - 10 * t * q ^ 2 - 2 * q ^ 4 < 0 := by
      nlinarith [mul_nonneg t0 q2.le, sq_nonneg (q^2)]
    have := mul_neg_of_pos_of_neg a b
    nlinarith [this]
  have : (2 * p - q) ^ 2 = 4 * t + q ^ 2 := by rw [ht]; ring
  rw [this]; linarith
