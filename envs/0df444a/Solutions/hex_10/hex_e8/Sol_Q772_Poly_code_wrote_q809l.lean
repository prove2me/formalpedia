-- Prove2me | solution 1 for Q772.Poly.code_wrote_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:47.449348+00:00
-- url     : https://prove2.me/submissions/456d2640-1017-4e37-8102-51c6ae7a43d9

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem code_wrote_q809l_oai {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hrw : ∀ x, A x → IsRw m x) : Code m' := by
  intro i hi
  have h := hc i hi
  have na : ¬ A (0x1001000#64 + BitVec.ofNat 64 i) := by
    intro ha
    have := (hrw _ ha).1
    rw [h.1] at this
    exact absurd this (by decide)
  rw [w.perm, w.rd _ na]
  exact h

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.code_wrote_q809l_oai := @Q772.Poly.code_wrote_q809l_oai
