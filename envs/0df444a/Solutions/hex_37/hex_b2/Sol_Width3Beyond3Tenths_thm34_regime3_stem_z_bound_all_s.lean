-- Prove2me | solution 1 for Width3Beyond3Tenths.thm34_regime3_stem_z_bound_all_s
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:28:55.987005+00:00
-- url     : https://prove2.me/submissions/0de2eb58-c7f0-4be0-a45d-81bf34ff8729

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right

open Width3Beyond3Tenths

theorem solution
    (s Z q : Int) (hs : 1 ≤ s) (hZ : 0 ≤ Z) (hsz : s * Z ≤ q) :
    Z ≤ q := by
  have h1 : 1 * Z ≤ s * Z := int_mul_le_mul_nonneg_right hZ hs
  rw [Int.one_mul] at h1
  omega
