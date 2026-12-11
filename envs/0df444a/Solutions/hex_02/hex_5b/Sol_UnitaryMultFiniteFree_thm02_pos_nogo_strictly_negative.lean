-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm02_pos_nogo_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:14:18.453078+00:00
-- url     : https://prove2.me/submissions/8c00fede-b925-4317-8a30-d4524d389529

import Theorems.hex_62.hex_f6.Thm_UnitaryMultFiniteFree_int_mul_pos
import Theorems.hex_4f.hex_3a.Thm_UnitaryMultFiniteFree_thm01_pos_nogo_identity

open UnitaryMultFiniteFree

theorem solution (n a1 a2 b1 b2 : Int)
    (hn : 2 ≤ n) (ha : a2 < a1 * a1) (hb : b2 < b1 * b1) :
    n * (n - 1) * ((a1 * a1 * (b1 * b1) - a2 * b2)
      - b1 * b1 * (a1 * a1 - a2)
      - a1 * a1 * (b1 * b1 - b2)) < 0 := by
  rw [thm01_pos_nogo_identity]
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  have hda : 0 < a1 * a1 - a2 := by omega
  have hdb : 0 < b1 * b1 - b2 := by omega
  have hprod : 0 < n * (n - 1) * ((a1 * a1 - a2) * (b1 * b1 - b2)) :=
    int_mul_pos (int_mul_pos hn0 hn1) (int_mul_pos hda hdb)
  omega
