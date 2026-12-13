-- Prove2me | solution 1 for Q772.Poly.ex_cmpi_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:42.216351+00:00
-- url     : https://prove2.me/submissions/7a00a0e9-e9cb-4848-bed9-17be45793216

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_cmpi_q809l_oai (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (imm : BitVec 12)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
      = mk E (setPs V (cmpf (V.r n) (imm.zeroExtend 64))) (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  rfl

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.ex_cmpi_q809l_oai := @Q772.Poly.ex_cmpi_q809l_oai
