-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:38:39.970688+00:00
-- url     : https://prove2.me/submissions/e9500a42-4f29-4816-bd87-a1f282d2dabb

import Definitions.hex_b5.hex_f3.Def_QStab_Cert_Pair_Cell_M3

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell3 :=
  QStab.Cert.Pair.pairBoxCert_M3
