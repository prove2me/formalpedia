-- Prove2me | solution 1 for BinaryTrinomials.T16_lcm_six_collapses_when_div6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:44:59.074928+00:00
-- url     : https://prove2.me/submissions/2db84dce-0637-4f69-a6c1-c3d7f30aea54

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
open BinaryTrinomials

theorem solution (o : Nat) (h6 : o % 6 = 0) : Nat.lcm o 6 = o := by
  exact Nat.lcm_eq_left (by omega)
