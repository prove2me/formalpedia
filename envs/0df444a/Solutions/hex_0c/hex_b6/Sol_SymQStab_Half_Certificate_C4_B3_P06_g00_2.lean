-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B3_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.122554+00:00
-- url     : https://prove2.me/submissions/2c837c95-2d79-4662-84da-e0dfb1de5dfc

import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1444883781 1541643326) (.lf 1710396613 1844204459)) (.spT (.lf 1441796423 1474021765) (.lf 1716571330 1758058748))) (.spC (.spT (.lf 1966839921 2134135813) (.spC (.lf 2201230170 2405213232) (.lf 2201230170 2405213232))) (.spT (.lf 1976167808 2029389470) (.lf 2220367153 2281797196)))) = true) := by
  first | rfl | decide
