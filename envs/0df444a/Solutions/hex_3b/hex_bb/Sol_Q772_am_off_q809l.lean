-- Prove2me | solution 1 for Q772.am_off_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:12.20933+00:00
-- url     : https://prove2.me/submissions/6b5f5de9-3920-4b30-8eb6-f403de5d83df

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

theorem am_off_q809l_oai (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.Offset (.gpr n) off) = (Rr.read n + off, wbO none) := by
  simp only [evalAddrMode, evalAddrMode_st_q809l _ _ _ _ _ _ _ hn, wbO]

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

theorem solution : type_of% @Q772.am_off_q809l_oai := @Q772.am_off_q809l_oai
