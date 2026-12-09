-- Prove2me | solution 1 for PauliWeylQuantumRicci.bloch_c2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:24:00.912797+00:00
-- url     : https://prove2.me/submissions/1f28bee1-0ca9-4921-b011-bee928418680

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg

open PauliWeylQuantumRicci

theorem solution (d1 d2 w3 r1 r2 r3 : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hw3 : 0 ≤ w3) :
    0 ≤ blochC2 d1 d2 w3 r1 r2 r3 := by
  unfold blochC2
  have a11 := Int.mul_nonneg hd1 hd1
  have a12 := Int.mul_nonneg hd1 hd2
  have a13 := Int.mul_nonneg hd1 hw3
  have a22 := Int.mul_nonneg hd2 hd2
  have a23 := Int.mul_nonneg hd2 hw3
  have a33 := Int.mul_nonneg hw3 hw3
  have h1 : 0 ≤ 2 * d1 * d2 + 6 * d1 * w3 + 2 * d2 * d2 + 6 * d2 * w3 + 4 * w3 * w3 := by grind
  have h2 : 0 ≤ 2 * d1 * d1 + 2 * d1 * d2 + 4 * d1 * w3 := by grind
  have h3 : 0 ≤ 2 * d1 * d1 + 2 * d1 * d2 + 4 * d1 * w3 + 4 * d2 * w3 + 4 * w3 * w3 := by grind
  have t1 := Int.mul_nonneg (int_sq_nonneg r1) h1
  have t2 := Int.mul_nonneg (int_sq_nonneg r2) h2
  have t3 := Int.mul_nonneg (int_sq_nonneg r3) h3
  omega
