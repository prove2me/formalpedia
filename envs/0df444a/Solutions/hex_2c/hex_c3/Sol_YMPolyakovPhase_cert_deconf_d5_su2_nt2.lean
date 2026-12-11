-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d5_su2_nt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:08:38.36089+00:00
-- url     : https://prove2.me/submissions/70342b5d-3263-4afd-8473-47897d0cb770

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 4 673503 1 43563 4027 = true := by decide
