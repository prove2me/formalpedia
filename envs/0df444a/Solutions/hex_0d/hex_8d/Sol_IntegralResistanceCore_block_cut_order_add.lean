-- Prove2me | solution 1 for IntegralResistanceCore.block_cut_order_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:57.616999+00:00
-- url     : https://prove2.me/submissions/8dc4f4b0-0cb1-48af-a280-0369770f5343

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (N1 N2 : Nat) (h1 : 1 ≤ N1) (h2 : 1 ≤ N2) :
    (N1 + N2 - 1) - 1 = (N1 - 1) + (N2 - 1) := by
  omega
