-- Prove2me | solution 2 for HardyCapset20261020.Cert.case016_finite32_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:05.592321+00:00
-- url     : https://prove2.me/submissions/9c213378-55f9-49cd-b798-67c67ea72961

import Definitions.hex_5d.hex_39.Def_HardyCapsetCertificate01620261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 352+j.val < certificate016.rows.size then rowB certificate016 certificate016.rows[352+j.val]! else true) &&
    (if 352+j.val < certificate016.pool.size then localCoverB certificate016 (352+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
