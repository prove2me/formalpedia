-- Prove2me | solution 1 for Q794N.ushr2_v_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:11.488822+00:00
-- url     : https://prove2.me/submissions/fef4d20b-f862-4dee-882f-333d9fd60e60

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q794N.Exit512
/-!
# q794n: leaving the 512-byte loop (`0x100aadc ..`)

`adds x2, #0x200`; `d8..d15` reloaded (zero-extended); the stack rows wiped; then the epilogue
(no bytes left), the 256-byte loop (at least 192 left) or the scalar block loop. The runs after the
`ldp d` are taken from `zx8 E`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem ushr2_v_q809l_oai : MI.vops ushr2 = [.shr 0 31 2] := by decide +kernel

end Q794N
end

theorem solution : type_of% @Q794N.ushr2_v_q809l_oai := @Q794N.ushr2_v_q809l_oai
