-- Prove2me | solution 1 for AesGcmKenc192.rel_self_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:27.137946+00:00
-- url     : https://prove2.me/submissions/55a9634c-cd54-4c48-8197-79de10d9fcfb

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

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem rel_self_e192_oai (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

end AesGcmKenc192
end

theorem solution : type_of% @AesGcmKenc192.rel_self_e192_oai := @AesGcmKenc192.rel_self_e192_oai
