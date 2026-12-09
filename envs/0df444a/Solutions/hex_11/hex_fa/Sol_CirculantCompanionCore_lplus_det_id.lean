-- Prove2me | solution 1 for CirculantCompanionCore.lplus_det_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:43:15.062993+00:00
-- url     : https://prove2.me/submissions/f6ed1220-58bf-4d1e-8f25-d4b1ae16ec31

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n F : Nat) :
    Nat.gcd n F * (n / Nat.gcd n F) = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left n F)
