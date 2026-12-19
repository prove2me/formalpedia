-- Prove2me | Definitions.hex_9d.hex_be.Def_YuQ9_Probe_NewCCos
-- name    : YuQ9_Probe_NewCCos
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:54:52.413818+00:00
-- url     : https://prove2.me/theorems/9dbe3afc-b027-5953-8f11-1968e2568758
-- title:
--   Probe: co-importing NewC and Cos (no shared private names)
-- statement:
--   Diagnostic control probe: NewC and Cos share no private helper names, so this should behave differently from the NewC+S4 probe.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_7c.hex_2b.Def_YuQ9_Cert_FourierSoundNewC
import Definitions.hex_e1.hex_8d.Def_YuQ9_Cert_FourierSoundCos
theorem probe_newc_cos : True := trivial


