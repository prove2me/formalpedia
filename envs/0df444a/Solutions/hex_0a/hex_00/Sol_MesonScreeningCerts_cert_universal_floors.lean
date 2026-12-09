-- Prove2me | solution 1 for MesonScreeningCerts.cert_universal_floors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:02:42.19749+00:00
-- url     : https://prove2.me/submissions/7f57906e-279c-4383-9060-4ea51a1bcc29

import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts

theorem solution :
    ile 1762747000000 floor_m1_lo && ile floor_m1_hi 1762748000000 &&
    ile 962423000000 floor_mh_lo && ile floor_mh_hi 962424000000 = true := by rfl
