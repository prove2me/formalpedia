-- Prove2me | solution 1 for Q783.apart_sp_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:42.559395+00:00
-- url     : https://prove2.me/submissions/ab812154-bb8d-437e-9fcd-5da0677a8c57

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_66.hex_c6.Thm_Q783_toNat_sub_add_q809l

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub' (x : BitVec 64) (c : Nat) (hc : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  have := toNat_sub_add_q809l x c 0 hc (Nat.zero_le _)
  rwa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at this

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem apart_sp_q809l_oai {x : BitVec 64} (c1 k c2 n : Nat) (hx : 0x70 ≤ x.toNat) (h1 : k ≤ c1)
    (hc1 : c1 ≤ 0x70) (hc2 : c2 ≤ 0x70) (hn : n ≤ c2) (hd : c2 + k ≤ c1 ∨ c1 + n ≤ c2) :
    Apart (x - BitVec.ofNat 64 c1) k (x - BitVec.ofNat 64 c2) n := by
  intro i hi
  unfold Off
  rw [BitVec.toNat_sub, toNat_sub_add_q809l x c1 i (by omega) (by omega), toNat_sub' x c2 (by omega)]
  omega

end Q783
end

theorem solution : type_of% @Q783.apart_sp_q809l_oai := @Q783.apart_sp_q809l_oai
