-- Prove2me | Definitions.hex_3c.hex_87.Def_Mavis_Probe_BE_C
-- name    : Mavis_Probe_BE_C
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:14:29.946622+00:00
-- url     : https://prove2.me/theorems/3c87ad3c-e4c7-582e-aa6e-07dca3acb5d5
-- title:
--   probe Mavis_Probe_BE_C
-- statement:
--   Probe isolating the Base97Eval namespace failure.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
import Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

def probeNat : Nat := 0

end YuQ9.Cert.Base97Eval


