-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm20_two_column_content_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:37:15.149889+00:00
-- url     : https://prove2.me/submissions/53b4875b-ee7e-4041-95a8-15b8058cb343

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (a b : Nat) (ha : 1 ≤ a) :
    0 < (a : Int) * ((a : Int) + (b : Int) + 1) := by
  have h1 : (0 : Int) < (a : Int) := by omega
  have h2 : (0 : Int) < (a : Int) + (b : Int) + 1 := by omega
  exact Int.mul_pos h1 h2
