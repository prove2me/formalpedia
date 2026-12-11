-- Prove2me | solution 1 for DephasingAugmentedBsm.thm17_qn_uniform_O1_healing_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:08:31.159269+00:00
-- url     : https://prove2.me/submissions/359aa3db-5dbf-4071-887e-fab6f2355e09

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (N2 n a b : Int)
    (hN2 : 8 ≤ N2) (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) :
    -- Evaluate cleared `4*(a+3b)^2 * qnCartanQuad(N2, n, a, b, b*(b-a)/(2*(a+3b)))`:
    let D := 2 * (a + 3 * b)
    let G := b * (b - a)
    let val := (N2 + 2) * (a + 3 * b) * G ^ 2
             + 2 * N2 * n * a * (a + 3 * b) * G * D
             - n * a * b * ((N2 - 4) * b - N2 * a) * D ^ 2
    0 < val := by
  have hrew :
      (N2 + 2) * (a + 3 * b) * (b * (b - a)) ^ 2
      + 2 * N2 * n * a * (a + 3 * b) * (b * (b - a)) * (2 * (a + 3 * b))
      - n * a * b * ((N2 - 4) * b - N2 * a) * (2 * (a + 3 * b)) ^ 2
    = (N2 + 2) * (a + 3 * b) * (b * (b - a)) ^ 2
      + 16 * n * a * b ^ 2 * (a + 3 * b) ^ 2 := by grind
  have hb : 0 < b := by omega
  have hba : 0 < b - a := by omega
  have h3b : 0 < a + 3 * b := by omega
  have hG : 0 < b * (b - a) := int_mul_pos hb hba
  have hG2 : 0 < (b * (b - a)) ^ 2 := by
    have := int_mul_pos hG hG; grind
  have ht1 : 0 < (N2 + 2) * (a + 3 * b) * (b * (b - a)) ^ 2 :=
    int_mul_pos (int_mul_pos (by omega) h3b) hG2
  have hb2 : 0 < b ^ 2 := by have := int_mul_pos hb hb; grind
  have h3b2 : 0 < (a + 3 * b) ^ 2 := by have := int_mul_pos h3b h3b; grind
  have ht2 : 0 < 16 * n * a * b ^ 2 * (a + 3 * b) ^ 2 :=
    int_mul_pos (int_mul_pos (int_mul_pos (by omega) ha) hb2) h3b2
  omega
