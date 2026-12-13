-- Prove2me | solution 1 for Q794N.gal_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:52.366965+00:00
-- url     : https://prove2.me/submissions/449414e6-d327-4a5a-bc71-5040bebd60b3

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q794N.Inv512
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem gal_q809l_oai (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) :
    ((F - 128#64) &&& 0b1111#64) = 0#64 := by
  have := (align_iff F).mp X.fal
  rw [align_iff, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

end

end Q794N
end

theorem solution : type_of% @Q794N.gal_q809l_oai := @Q794N.gal_q809l_oai
