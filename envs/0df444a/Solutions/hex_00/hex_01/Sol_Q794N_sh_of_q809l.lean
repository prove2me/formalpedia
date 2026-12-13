-- Prove2me | solution 1 for Q794N.sh_of_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:04.109557+00:00
-- url     : https://prove2.me/submissions/fa33387d-191f-4d4f-8a04-848d4570aa1f

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_c0.hex_77.Thm_Q794N_rv_r_q809l
import Theorems.hex_bb.hex_10.Thm_Q794N_shv_r_q809l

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

/-- `Sh` at the virtual view from its memory facts. -/
theorem sh_of_q809l_oai {E : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {j : Nat} {m : Memory}
    (w : Wrote (Ar F lo out n) E.mem m) (sv : ∀ q, q < 12 → m.read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav E q)
    (lt : 64 * j < n) (plen : P.length = n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (outm : readBytes m out (64 * j) = (chacha20Encrypt key ctr nonce P).take (64 * j))
    (inm : readBytes m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) = P.drop (64 * j)) :
    Sh E F lo out inp n key nonce P ctr j (shv out inp (rv E F) j m) := by
  have := rv_r_q809l E F
  exact ⟨⟨(shv_r_q809l ..).2.2.1.trans this.1, this.2.2.1, sv, (shv_r_q809l ..).2.2.2.trans this.2.1,
    fun j _ _ => this.2.2.2 j, w⟩, (shv_r_q809l ..).1, (shv_r_q809l ..).2.1, lt, plen, nw, outm, inm⟩

end Q794N
end

theorem solution : type_of% @Q794N.sh_of_q809l_oai := @Q794N.sh_of_q809l_oai
