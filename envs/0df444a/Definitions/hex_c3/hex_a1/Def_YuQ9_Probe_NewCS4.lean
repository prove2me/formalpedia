-- Prove2me | Definitions.hex_c3.hex_a1.Def_YuQ9_Probe_NewCS4
-- name    : YuQ9_Probe_NewCS4
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:58:26.397597+00:00
-- url     : https://prove2.me/theorems/c3a1b28b-cbb1-5ee4-bb7a-287e5ba957c4
-- title:
--   Probe: co-importing NewC and S4 (15 shared private helper names)
-- statement:
--   Diagnostic probe: NewC and S4 both declare 15 private helper names in namespace YuQ9.Cert.FourierSound; this checks whether co-importing them collapses the environment.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_7c.hex_2b.Def_YuQ9_Cert_FourierSoundNewC
import Definitions.hex_a3.hex_80.Def_YuQ9_Cert_FourierSoundS4
theorem probe_newc_s4 : True := trivial


