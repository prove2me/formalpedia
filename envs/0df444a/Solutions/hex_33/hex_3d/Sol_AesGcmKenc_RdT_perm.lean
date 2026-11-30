-- Prove2me | solution 1 for AesGcmKenc.RdT.perm
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:56.809619+00:00
-- url     : https://prove2.me/submissions/6ebd0a7f-6189-4062-8793-4d49ba5e5ac4

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section
-- module Solutions.AesGcmKencC128.Kenc_LoopChain
/-! # `chainBody` / `chainTail` with the table readable only at `[x3 + 32, x3 + 224)`

The contract owns `Xi` (16 bytes) and the table from `Xi + 32`; the 16 bytes between are not
owned, and neither segment reads them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem RdT.perm_oai {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2


end AesGcmKenc
end

theorem solution : type_of% @AesGcmKenc.RdT.perm_oai := @AesGcmKenc.RdT.perm_oai
