-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M6
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:45:57.942794+00:00
-- url     : https://prove2.me/submissions/c9bfb4c3-0775-4116-b3bc-216d19cc392b

import Definitions.hex_cb.hex_ed.Def_QStab_Cert_Pair_Cell_M6

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell6 :=
  QStab.Cert.Pair.pairBoxCert_M6
