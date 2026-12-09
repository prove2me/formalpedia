-- Prove2me | solution 1 for PauliWeylQuantumRicci.bloch_D0_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:10:29.130946+00:00
-- url     : https://prove2.me/submissions/ec1ce8c2-e118-447d-a4e8-18a178777792

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_39.hex_19.Thm_PauliWeylQuantumRicci_bloch_D0_six_square_identity
import Theorems.hex_7c.hex_f6.Thm_PauliWeylQuantumRicci_bloch_c1_nonneg
import Theorems.hex_3b.hex_66.Thm_PauliWeylQuantumRicci_bloch_c2_nonneg
import Theorems.hex_1a.hex_6f.Thm_PauliWeylQuantumRicci_bloch_c3_nonneg
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg

open PauliWeylQuantumRicci

theorem solution (d1 d2 w3 r1 r2 r3 v1 v2 v3 : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hw3 : 0 ≤ w3) :
    0 ≤ blochQ0Twice d1 d2 w3 r1 r2 r3 v1 v2 v3 := by
  rw [bloch_D0_six_square_identity]
  unfold blochSOSTwice
  dsimp only
  have hw2 : 0 ≤ w3 + d2 := by omega
  have hw1 : 0 ≤ w3 + d2 + d1 := by omega
  have hg1 : 0 ≤ 2 * (w3 + d2 + w3) := by omega
  have s1 := Int.mul_nonneg hw3 (int_sq_nonneg (r1 * v1 + r2 * v2))
  have s2 := Int.mul_nonneg hw2 (int_sq_nonneg (r1 * v1 + r3 * v3))
  have s3 := Int.mul_nonneg hw1 (int_sq_nonneg (r2 * v2 + r3 * v3))
  have hs := Int.mul_nonneg hg1 (by omega : 0 ≤ w3 * ((r1 * v1 + r2 * v2) * (r1 * v1 + r2 * v2)) +
      (w3 + d2) * ((r1 * v1 + r3 * v3) * (r1 * v1 + r3 * v3)) +
      (w3 + d2 + d1) * ((r2 * v2 + r3 * v3) * (r2 * v2 + r3 * v3)))
  have hc1 := Int.mul_nonneg (bloch_c1_nonneg d1 d2 w3 r2 r3 hd1 hd2 hw3) (int_sq_nonneg v1)
  have hc2 := Int.mul_nonneg (bloch_c2_nonneg d1 d2 w3 r1 r2 r3 hd1 hd2 hw3) (int_sq_nonneg v2)
  have hc3 := Int.mul_nonneg (bloch_c3_nonneg d1 d2 w3 r1 r2 r3 hd1 hd2 hw3) (int_sq_nonneg v3)
  omega
