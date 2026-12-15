-- Prove2me | solution 1 for Q812L2.SV.cast_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:24.480796+00:00
-- url     : https://prove2.me/submissions/787fdd29-c375-4995-8c84-0594f0e1c27f

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR upd)

theorem SV.regs_eq {E u : State} {X SP : BitVec 64} {m : Memory} {v v' : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (hv : ∀ j, v j = v' j) :
    SV E u X SP m v' ps O :=
  ⟨h.pc, h.sp, h.mem, fun j => (h.regs j).trans (hv j), h.fl, h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩

/-! ## The generic step -/

/-! ## Step shapes -/

/-! ## Instruction semantics -/

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

theorem SV.cast_q837l_oai {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

/-! ## Stack windows -/

end Q812L2
end

theorem solution : type_of% @Q812L2.SV.cast_q837l_oai := @Q812L2.SV.cast_q837l_oai
