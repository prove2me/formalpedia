-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M9
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:38:42.855624+00:00
-- url     : https://prove2.me/submissions/c9ee1bf7-9c1e-4bff-959c-a880fb06553a

import Definitions.hex_49.hex_09.Def_QStab_Cert_Pair_Cell_M9

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell9 :=
  QStab.Cert.Pair.pairBoxCert_M9
