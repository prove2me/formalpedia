-- Prove2me | solution 1 for ParityEntropyCodeV3.gap_vs_coordinate_test_exact_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:17:49.146038+00:00
-- url     : https://prove2.me/submissions/58909d29-e96e-4c0f-abbc-4de3c042da28

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3
theorem solution (R m q p : Int)
    (hm : 0 < m) (hR : 2 * m ≤ R) (hp0 : 0 < p * p) (hpq : p * p < q * q) :
    let uNum := R * (q * q) - 2 * m * (q * q - p * p)
    let lNum := R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)
    let discQ := R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)
    (0 < uNum) ∧
    (0 < lNum) ∧
    (uNum * uNum < (q * q) * discQ) ∧
    (R * R * (q * q) * discQ < lNum * lNum) := by
  intro uNum lNum discQ
  simp only [uNum, lNum, discQ]
  generalize q * q = Q at *
  generalize p * p = P at *
  have hD : 0 < Q - P := by linarith
  have hRm : 0 < R - m := by linarith
  have hy : 0 < 2 * m * (R - m) := by positivity
  have hu : 0 < R * Q - 2 * m * (Q - P) := by
    have : 0 ≤ (R - 2 * m) * Q := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_pos hm hp0]
  have hl : 0 < R * R * Q - 2 * m * (R - m) * (Q - P) := by
    have h1 : 0 < R * R - 2 * m * (R - m) := by nlinarith
    have : 0 < (R * R - 2 * m * (R - m)) * Q := mul_pos h1 (by linarith)
    nlinarith [mul_pos hy hp0]
  refine ⟨hu, hl, ?_, ?_⟩
  · have e : Q * (R * R * Q - 4 * m * (R - m) * (Q - P)) - (R * Q - 2 * m * (Q - P)) * (R * Q - 2 * m * (Q - P)) = (2 * m) ^ 2 * (Q - P) * P := by
      ring
    have : 0 < (2 * m) ^ 2 * (Q - P) * P := by positivity
    nlinarith
  · have e : (R * R * Q - 2 * m * (R - m) * (Q - P)) * (R * R * Q - 2 * m * (R - m) * (Q - P)) - R * R * Q * (R * R * Q - 4 * m * (R - m) * (Q - P)) = (2 * m * (R - m)) ^ 2 * (Q - P) ^ 2 := by
      ring
    have : 0 < (2 * m * (R - m)) ^ 2 * (Q - P) ^ 2 := by positivity
    nlinarith
