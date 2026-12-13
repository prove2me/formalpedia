-- Prove2me | solution 1 for Q783.rd_w_ne_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:12.685386+00:00
-- url     : https://prove2.me/submissions/8d899684-93c2-4164-9949-1887309eee95

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Theorems.hex_b3.hex_7f.Thm_Q772_read_write_q809l

section
-- module Solutions.Q809L.Q783.ChWrapExit
/-!
# q783: the epilogue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem rd_w_ne_q809l_oai {r : RegFile} {i j : BitVec 5} {v : BitVec 64} (h : i.toNat ≠ j.toNat) :
    (r.write j v).read i = r.read i := by
  rw [read_write_q809l, if_neg (fun e => h (congrArg BitVec.toNat e))]

end Q783
end

theorem solution : type_of% @Q783.rd_w_ne_q809l_oai := @Q783.rd_w_ne_q809l_oai
