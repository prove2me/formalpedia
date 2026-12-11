-- Prove2me | solution 2 for ParityEntropyCodeV3.gap_vs_coordinate_test_exact_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:40:03.230622+00:00
-- url     : https://prove2.me/submissions/88675869-492e-4d2e-b8ad-ddac0b698078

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
  have hq2_pos : 0 < q * q := by omega
  have hqp_pos : 0 < q * q - p * p := by omega
  have hRm_pos : 0 < R - m := by omega
  have hR_pos : 0 < R := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 < 2 * m * (p * p) := Int.mul_pos (by omega) hp0
    have h2 : 0 ≤ (R - 2 * m) * (q * q) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have h1 : 0 < 2 * m * (R - m) * (p * p) := Int.mul_pos (Int.mul_pos (by omega) hRm_pos) hp0
    have h2 : 0 ≤ (R * R - 2 * m * (R - m)) * (q * q) := by
      have hRR : 2 * m * (R - m) ≤ R * R := by
        have : 0 ≤ (R - m) * (R - m) + m * m := by
          have a := Int.mul_nonneg (by omega : 0 ≤ R - m) (by omega : 0 ≤ R - m)
          have b := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m)
          omega
        grind
      exact Int.mul_nonneg (by omega) (by omega)
    grind
  · have hid : (q * q) * (R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)) -
        (R * (q * q) - 2 * m * (q * q - p * p)) * (R * (q * q) - 2 * m * (q * q - p * p)) =
        4 * (m * m) * (p * p) * (q * q - p * p) := by grind
    have hpos : 0 < 4 * (m * m) * (p * p) * (q * q - p * p) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hm hm)) hp0) hqp_pos
    grind
  · have hid : (R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)) *
        (R * R * (q * q) - 2 * m * (R - m) * (q * q - p * p)) -
        R * R * (q * q) * (R * R * (q * q) - 4 * m * (R - m) * (q * q - p * p)) =
        (2 * m * (R - m) * (q * q - p * p)) * (2 * m * (R - m) * (q * q - p * p)) := by grind
    have hbase : 0 < 2 * m * (R - m) * (q * q - p * p) :=
      Int.mul_pos (Int.mul_pos (by omega) hRm_pos) hqp_pos
    have hpos : 0 < (2 * m * (R - m) * (q * q - p * p)) * (2 * m * (R - m) * (q * q - p * p)) :=
      Int.mul_pos hbase hbase
    grind
