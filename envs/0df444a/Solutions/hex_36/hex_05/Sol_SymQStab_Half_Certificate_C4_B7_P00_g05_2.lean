-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B7_P00_g05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.2542+00:00
-- url     : https://prove2.me/submissions/6138baa3-6884-4c9d-bde4-0a4efebcf9e8

import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data
theorem solution :
    (evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 55094655 95305906) (.lf 55094655 95305906)) (.spC (.lf 54987154 94607144) (.lf 54987154 94607144))) (.spC (.lf 54933612 93749435) (.lf 54933612 93481205))) (.spC (.spC (.lf 54987154 92838080) (.lf 54987154 92838080)) (.spC (.lf 55148406 92193069) (.lf 55202262 92085358)))) (.spC (.spC (.spC (.spC (.lf 55307669 91866743) (.lf 55307669 91866743)) (.spC (.lf 55415797 91650486) (.lf 55415797 91650486))) (.spC (.spC (.lf 55578255 91515088) (.lf 55578255 91515088)) (.spC (.lf 55686912 91379266) (.lf 55686912 91379266)))) (.spC (.spC (.spC (.lf 55850223 91270286) (.lf 55850223 91270286)) (.spC (.lf 56014167 91188314) (.lf 56014167 91188314))) (.spC (.spC (.lf 56178432 91106021) (.lf 56178432 91106021)) (.spC (.lf 56343339 91078536) (.spT (.lf 48026730 77392046) (.lf 56398362 91051025))))))) = true) := by
  first | rfl | decide
