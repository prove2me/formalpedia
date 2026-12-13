-- Prove2me | solution 1 for Q772.Poly.inR_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:15.707483+00:00
-- url     : https://prove2.me/submissions/5ba1052f-0b61-47bd-97d1-7a27d898eca8

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_a9.hex_ae.Thm_Q772_Poly_at_add_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l

section
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem inRange_add (x : BitVec 64) (n i : Nat) (h : x.toNat + n < 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of_q809l x i (by omega)]
  omega

/-! ## `frame` and `bound` -/


end Q772
end

section
-- module Solutions.Q809L.Q772.PolyBlocks
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

/-! ## Instructions -/

/-! ## Memory -/

/-! ## The loop -/

theorem toNat_at (B : BitVec 64) (c : Nat) (h : B.toNat + c < 2 ^ 64) :
    (at_ B c).toNat = B.toNat + c := toNat_add_of_q809l B c h

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Copies into the buffer -/

theorem inR_q809l_oai (B : BitVec 64) (hb : B.toNat + 96 < 2 ^ 64) (c n j : Nat) (h : c + n ≤ 96)
    (hj : j < n) : InRange (at_ B c) n (at_ B (c + j)) := by
  have e : at_ B (c + j) = at_ B c + BitVec.ofNat 64 j := (at_add_q809l B c j).symm
  rw [e]
  refine inRange_add _ n j ?_ hj
  rw [toNat_at B c (by omega)]; omega

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.inR_q809l_oai := @Q772.Poly.inR_q809l_oai
