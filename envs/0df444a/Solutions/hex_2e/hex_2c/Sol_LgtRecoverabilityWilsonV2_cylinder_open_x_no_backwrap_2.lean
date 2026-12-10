-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:59:59.563921+00:00
-- url     : https://prove2.me/submissions/2cd174da-a3c1-468a-95a4-0e8770a117e7

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx w : Nat) (hLx : 5 ≤ Lx) (hw1 : 1 ≤ w) (hw3 : w ≤ 3) :
    0 < 1 ∧ 1 + w < Lx ∧ (1 + w) + 1 ≤ Lx := by
  omega
