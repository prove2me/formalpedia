-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite32_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:57.622886+00:00
-- url     : https://prove2.me/submissions/bd7869c5-50a9-4468-b3a9-2b15caa44dd4

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 256+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate023.pool.size then localCoverB certificate023 (256+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
