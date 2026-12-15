-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite16_18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:34.481356+00:00
-- url     : https://prove2.me/submissions/3601d006-0160-4b80-b3d9-e47e4faedc74

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 288+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[288+j.val]! else true) &&
    (if 288+j.val < certificate023.pool.size then localCoverB certificate023 (288+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
