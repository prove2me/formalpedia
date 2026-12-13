-- Prove2me | solution 1 for Q783.ChN.canRead_rwN_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:04.704037+00:00
-- url     : https://prove2.me/submissions/889d0ec6-a6ee-4205-acb5-ee9d02fac72c

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bc.hex_a5.Thm_Q772_canRead_rw_q809l

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem canRead_rwN_q809l_oai {m : Memory} {a : BitVec 64} {len : Nat} (h : RwN m a len) :
    m.canRead a len = true := canRead_rw_q809l h

end

end Q783.ChN
end

theorem solution : type_of% @Q783.ChN.canRead_rwN_q809l_oai := @Q783.ChN.canRead_rwN_q809l_oai
