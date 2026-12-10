-- Prove2me | solution 1 for YmBhanotCreutz.mul_zero_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:43:09.670191+00:00
-- url     : https://prove2.me/submissions/433ce0bd-ab89-4a03-9965-fb247fc55fb3

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution (a : Nat) : a * 0 = 0 := rfl
