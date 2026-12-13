-- Prove2me | solution 1 for Q783.ChN.Cx.fadd_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:39.710619+00:00
-- url     : https://prove2.me/submissions/8858caa6-e440-4ece-a223-d9fa91af8997

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.fadd_q809l_oai (c d : Nat) (F : BitVec 64) :
    F + BitVec.ofNat 64 c + BitVec.ofNat 64 d = F + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end Q783.ChN
end

theorem solution : type_of% @Q783.ChN.Cx.fadd_q809l_oai := @Q783.ChN.Cx.fadd_q809l_oai
