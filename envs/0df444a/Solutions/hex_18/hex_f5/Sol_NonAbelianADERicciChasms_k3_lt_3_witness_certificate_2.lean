-- Prove2me | solution 2 for NonAbelianADERicciChasms.k3_lt_3_witness_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:51:09.072423+00:00
-- url     : https://prove2.me/submissions/d4e3fe1e-8b2d-44dc-bf13-e0a14d4b29b4

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (L2_num L2_den : Int) (hd : 0 < L2_den)
    (hL : 9 * L2_den ≤ 13 * L2_num) :
    0 < 4 * (L2_num * L2_num) + 6 * (L2_num * L2_den) - 5 * (L2_den * L2_den) := by
  have h_nn : 0 ≤ 13 * L2_num - 9 * L2_den := by omega
  have h_pos_sum : 0 ≤ 13 * L2_num + 9 * L2_den := by omega
  have h_prod : 0 ≤ (13 * L2_num - 9 * L2_den) * (13 * L2_num + 9 * L2_den) :=
    Int.mul_nonneg h_nn h_pos_sum
  have h_sq : 81 * (L2_den * L2_den) ≤ 169 * (L2_num * L2_num) := by
    have heq : (13 * L2_num - 9 * L2_den) * (13 * L2_num + 9 * L2_den)
        = 169 * (L2_num * L2_num) - 81 * (L2_den * L2_den) := by grind
    omega
  have h_lin : 117 * (L2_den * L2_den) ≤ 169 * (L2_num * L2_den) := by
    have hmul : (9 * L2_den) * (13 * L2_den) ≤ (13 * L2_num) * (13 * L2_den) :=
      Int.mul_le_mul_of_nonneg_right hL (by omega)
    have e1 : (9 * L2_den) * (13 * L2_den) = 117 * (L2_den * L2_den) := by grind
    have e2 : (13 * L2_num) * (13 * L2_den) = 169 * (L2_num * L2_den) := by grind
    omega
  have hd2 : 0 < L2_den * L2_den := Int.mul_pos hd hd
  omega
