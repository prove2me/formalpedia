-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:45:59.172389+00:00
-- url     : https://prove2.me/submissions/c6c53ac9-7fb0-45a5-a2e6-2e3891813732

import Definitions.hex_9a.hex_56.Def_QStab_Cert_Pair_Cell_M7

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell7 :=
  QStab.Cert.Pair.pairBoxCert_M7
