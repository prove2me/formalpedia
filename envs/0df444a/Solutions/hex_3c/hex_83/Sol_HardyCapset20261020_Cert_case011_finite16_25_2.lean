-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_25
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:46.190647+00:00
-- url     : https://prove2.me/submissions/71dc1036-5dad-4765-984b-cbfbd352ab7c

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 400+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[400+j.val]! else true) &&
    (if 400+j.val < certificate011.pool.size then localCoverB certificate011 (400+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
