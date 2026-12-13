-- Prove2me | solution 1 for Q794N.RaOutN.seg_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:46.280928+00:00
-- url     : https://prove2.me/submissions/117c2b62-a9e0-4e04-bdc5-008dce8d294e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l

section
-- module Solutions.Q809L.Q794N.Round256
/-!
# q794n: the ten double rounds of the 256-byte loop (`0x1009438 .. 0x100976c`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem RaOutN.seg_q809l_oai (h : RaOutN s₀) (pc : BitVec 64) (len : Nat) (h1 : 0x1009360 ≤ pc.toNat)
    (h2 : pc.toNat + 4 * len ≤ 0x100ab58) :
    ∀ b n, n < len → pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
  intro b n hn
  have e := toNat_add_of_q809l pc (4 * n) (by omega)
  exact h _ (by omega) (by omega) b

end Q794N
end

theorem solution : type_of% @Q794N.RaOutN.seg_q809l_oai := @Q794N.RaOutN.seg_q809l_oai
