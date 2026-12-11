-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.cert_c08_cd2_deuteration_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:27:33.682392+00:00
-- url     : https://prove2.me/submissions/fc529ecc-e152-438b-bbc4-469709e9ffd1

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution :
    Q3_factored (583 * 583) 865 627 658 78 99 < 0 /\
    0 < Q3_factored (584 * 584) 865 627 658 78 99 /\
    0 < Q3_factored (642 * 642) 865 627 658 78 99 /\
    Q3_factored (643 * 643) 865 627 658 78 99 < 0 /\
    Q3_factored (951 * 951) 865 627 658 78 99 < 0 /\
    0 < Q3_factored (952 * 952) 865 627 658 78 99 /\
    658 < 750 /\ 584 + 100 < 710 := by
  decide
