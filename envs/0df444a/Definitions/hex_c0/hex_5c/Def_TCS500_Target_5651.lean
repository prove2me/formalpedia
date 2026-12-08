-- Prove2me | Definitions.hex_c0.hex_5c.Def_TCS500_Target_5651
-- name    : TCS500_Target_5651
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:01:02.100298+00:00
-- url     : https://prove2.me/theorems/c05cd34e-133e-5786-aade-f16c61b54797
-- title:
--   Polynomial-space recognition of good-for-MDP Büchi automata · formal model (TCS-5651)
-- statement:
--   Formal definitions for the TCS-5651 problem on Polynomial-space recognition of good-for-MDP Büchi automata. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-5651. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-5651

import Definitions.hex_58.hex_7e.Def_TCS500_A_Concurrency

set_option autoImplicit true

namespace AtlasA
noncomputable section
open Classical
open scoped BigOperators
def goodForMDPInPSpace : Prop := PSpace buchiRecognition
end
end AtlasA

noncomputable def TCS500_Target_5651 : Prop := AtlasA.goodForMDPInPSpace


