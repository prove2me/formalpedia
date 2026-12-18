-- Prove2me | Definitions.hex_52.hex_f1.Def_Mavis_Probe_BE_B
-- name    : Mavis_Probe_BE_B
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:14:31.251115+00:00
-- url     : https://prove2.me/theorems/52f1daff-2ca6-5b53-b2b9-4c996f5edffa
-- title:
--   probe Mavis_Probe_BE_B
-- statement:
--   Probe isolating the Base97Eval namespace failure.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
import Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
import Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails

set_option autoImplicit false

namespace YuQ9.Cert.Base97Eval

open YuHalf.Cert

def probeNat : Nat := 0

end YuQ9.Cert.Base97Eval


