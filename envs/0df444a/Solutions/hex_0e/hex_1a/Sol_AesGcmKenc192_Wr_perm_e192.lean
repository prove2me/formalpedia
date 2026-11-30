-- Prove2me | solution 1 for AesGcmKenc192.Wr.perm_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:59.935128+00:00
-- url     : https://prove2.me/submissions/a633f951-ac1e-4506-9421-ec5a1dfb66e7

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section
-- module Solutions.AesGcmKencC192.Kenc192_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Wr.perm_e192_oai {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

end AesGcmKenc192
end

theorem solution : type_of% @AesGcmKenc192.Wr.perm_e192_oai := @AesGcmKenc192.Wr.perm_e192_oai
