-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d4_su2_nt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:07:53.759716+00:00
-- url     : https://prove2.me/submissions/2919e87c-f05c-4fd7-ad3b-e7431d4464ba

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 3 583918 1 51476 3263 = true := by decide
