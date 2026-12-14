-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B0c_P09_g04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.246026+00:00
-- url     : https://prove2.me/submissions/8ce9102d-a40f-47b5-b07f-68c575f7f8c5

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368789281 389108899) (.lf 368789281 389108899)) (.lf 445090512 474947783)) (.spT (.spC (.lf 373512691 392972510) (.lf 373512691 392972510)) (.lf 450791179 479105824))) (.spC (.spT (.lf 521652240 559236647) (.lf 558757211 601798231)) (.spT (.lf 528320361 564186766) (.lf 565899634 607292402)))) (.spT (.spC (.spT (.lf 379102545 396971164) (.lf 457537554 484393518)) (.spT (.lf 384231062 402868557) (.lf 464728714 490835064))) (.spC (.spT (.lf 535759591 570547221) (.lf 575071092 614351464)) (.spT (.lf 546125717 578855922) (.lf 584971479 622271774))))) = true) := by
  first | rfl | decide
