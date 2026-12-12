-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.ceil_half_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:47:12.442258+00:00
-- url     : https://prove2.me/submissions/1a655e03-4b2d-44b9-821a-0349a1a18664

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (x : Nat) : (x + 2) / 2 - 1 = x / 2 := by
  omega
