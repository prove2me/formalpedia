-- Prove2me | solution 2 for HardyCapset20261020.Cert.case145_finite32_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:28.713928+00:00
-- url     : https://prove2.me/submissions/cc4baa04-be8a-4945-b15e-7e5971a6252e

import Definitions.hex_f6.hex_b6.Def_HardyCapsetCertificate14520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 192+j.val < certificate145.rows.size then rowB certificate145 certificate145.rows[192+j.val]! else true) &&
    (if 192+j.val < certificate145.pool.size then localCoverB certificate145 (192+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
