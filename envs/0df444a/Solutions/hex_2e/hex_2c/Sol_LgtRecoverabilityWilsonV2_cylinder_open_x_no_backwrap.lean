-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:43.72398+00:00
-- url     : https://prove2.me/submissions/b87b3b41-c2c2-4ca0-b035-c4abbea9518d

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx w : Nat) (hLx : 5 ≤ Lx) (hw1 : 1 ≤ w) (hw3 : w ≤ 3) :
    0 < 1 ∧ 1 + w < Lx ∧ (1 + w) + 1 ≤ Lx := by
  omega
