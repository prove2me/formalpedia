-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:19.688759+00:00
-- url     : https://prove2.me/submissions/6d78e636-0920-45b4-9301-23cf17503972

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 384+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate149.pool.size then localCoverB certificate149 (384+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
