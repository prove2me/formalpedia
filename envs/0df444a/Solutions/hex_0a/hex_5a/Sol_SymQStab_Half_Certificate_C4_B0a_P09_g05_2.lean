-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B0a_P09_g05
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:50.385844+00:00
-- url     : https://prove2.me/submissions/b44fca3d-704a-4114-bc8c-8b54a7fbb94b

import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12027497 12027497) (.lf 14530434 14530434)) (.spT (.lf 12018775 12018775) (.lf 14522128 14522128))) (.spC (.spT (.lf 17033371 17033371) (.lf 18219371 18349689)) (.spT (.lf 17025481 17025481) (.lf 18210466 18340784)))) (.spT (.spC (.spT (.lf 12010078 12010078) (.lf 14513848 14513848)) (.spT (.lf 12001405 12001405) (.lf 14505594 14505594))) (.spC (.spT (.lf 17017619 17017619) (.lf 18201614 18331905)) (.spT (.lf 17009784 17009784) (.lf 18192718 18323009))))) (.spC (.spT (.lf 23287285 23287285) (.lf 28293575 28293575)) (.spT (.lf 23273647 23273647) (.lf 28281607 28281607)))) (.spT (.spC (.spT (.spC (.spT (.lf 11992756 11992756) (.lf 14497366 14497366)) (.spT (.lf 11984132 11984132) (.lf 14489164 14489164))) (.spC (.spT (.lf 17001976 17001976) (.lf 18192731 18319696)) (.spT (.lf 16994195 16994195) (.lf 18183843 18310808)))) (.spT (.spC (.spT (.lf 11975532 11975532) (.lf 14480987 14480987)) (.spT (.lf 11966957 11966957) (.lf 14472836 14472836))) (.spC (.spT (.lf 16986442 16986442) (.lf 18174990 18301938)) (.spT (.lf 16978715 16978715) (.lf 18166111 18293059))))) (.spC (.spT (.lf 23260133 23260133) (.lf 28269774 28269774)) (.spT (.lf 23246742 23246742) (.lf 28258075 28258075))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11958405 11958405) (.lf 14464710 14464710)) (.spT (.lf 11949878 11949878) (.lf 14456610 14456610))) (.spC (.spT (.lf 16971016 16971016) (.lf 18157233 18284232)) (.spT (.lf 16963343 16963343) (.lf 18148362 18275362)))) (.spT (.spC (.spT (.lf 11941374 11941374) (.lf 14448536 14448536)) (.spT (.lf 11932894 11932894) (.lf 14440486 14440486))) (.spC (.spT (.lf 16955697 16955697) (.lf 18148380 18275362)) (.spT (.lf 16948078 16948078) (.lf 18139518 18266500))))) (.spC (.spT (.lf 23233473 23233473) (.lf 28246510 28246510)) (.spT (.lf 23220325 23220325) (.lf 28235077 28235077)))) (.spT (.spC (.spT (.spC (.spT (.lf 11924438 11924438) (.lf 14432461 14432461)) (.spT (.lf 11916006 11916006) (.lf 14424462 14424462))) (.spC (.spT (.lf 16940485 16940485) (.lf 18130657 18257680)) (.spT (.lf 16932918 16932918) (.lf 18121804 18248827)))) (.spT (.spC (.spT (.lf 11907597 11907597) (.lf 14416488 14416488)) (.spT (.lf 11899212 11899212) (.lf 14408538 14408538))) (.spC (.spT (.lf 16925378 16925378) (.lf 18112960 18239966)) (.spT (.lf 16917864 16917864) (.lf 18104115 18231122))))) (.spC (.spT (.lf 23207297 23207297) (.lf 28223776 28223776)) (.spT (.lf 23194389 23194389) (.lf 28212605 28212605)))))) = true) := by
  first | rfl | decide
