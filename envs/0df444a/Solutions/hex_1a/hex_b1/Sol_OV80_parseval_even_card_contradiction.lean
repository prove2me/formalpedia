-- Prove2me | solution 1 for OV80.parseval_even_card_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:21:16.203918+00:00
-- url     : https://prove2.me/submissions/4f2580f1-e619-45a6-9d5d-12a391ee778f

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_61.hex_69.Thm_OV80_pow2_lt_of_lt

open OV80

theorem solution (m : Nat) (hm : m ≥ 2) :
    2 ^ (m - 1) * (2 ^ (2 * m) - 2 ^ (m - 1)) < (2 ^ (2 * m) - 1) * 2 ^ (2 * m - 2) := by
  have h1 : 2 ^ (m - 1) * 2 ^ (m - 1) = 2 ^ (2 * m - 2) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have h2 : 2 ^ (m - 1) * 2 ^ (2 * m) = 2 ^ (3 * m - 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have h3 : 2 ^ (2 * m) * 2 ^ (2 * m - 2) = 2 ^ (4 * m - 2) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hlt : 2 ^ (3 * m - 1) < 2 ^ (4 * m - 2) := pow2_lt_of_lt (by omega)
  have hsub1 : 2 ^ (m - 1) * (2 ^ (2 * m) - 2 ^ (m - 1)) =
      2 ^ (m - 1) * 2 ^ (2 * m) - 2 ^ (m - 1) * 2 ^ (m - 1) :=
    Nat.mul_sub_left_distrib _ _ _
  have hsub2 : (2 ^ (2 * m) - 1) * 2 ^ (2 * m - 2) =
      2 ^ (2 * m) * 2 ^ (2 * m - 2) - 1 * 2 ^ (2 * m - 2) :=
    Nat.mul_sub_right_distrib _ _ _
  rw [hsub1, hsub2, h1, h2, h3, Nat.one_mul]
  have hge : 2 ^ (2 * m - 2) ≤ 2 ^ (3 * m - 1) :=
    Nat.le_of_dvd (Nat.two_pow_pos (3 * m - 1)) (Nat.pow_dvd_pow 2 (by omega))
  omega
