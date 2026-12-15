-- Prove2me | solution 2 for HardyCapset20261020.Cert.case149_finite32_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:28.396905+00:00
-- url     : https://prove2.me/submissions/63f31e5f-de54-4686-87a5-bdc6a7401d56

import Definitions.hex_c5.hex_66.Def_HardyCapsetCertificate14920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 96+j.val < certificate149.rows.size then rowB certificate149 certificate149.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate149.pool.size then localCoverB certificate149 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
