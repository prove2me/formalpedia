-- Prove2me | solution 1 for Q783.ex_stp32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:11.538821+00:00
-- url     : https://prove2.me/submissions/858d07f6-9265-4fba-8db5-fbff3f1edd63

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

theorem ex_stp32_q809l_oai (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState)
    (r1 r2 : Reg) (addr : AddrMode) (ea : BitVec 64) (v1 v2 : BitVec 32)
    (hal : checkAddrSPAligned (st e R V M pc ps) addr = true)
    (hea : evalAddrMode (st e R V M pc ps) addr = (ea, none))
    (hw1 : M.canWrite ea 4 = true) (hw2 : M.canWrite (ea + 4#64) 4 = true)
    (hv1 : ((st e R V M pc ps).readReg64 r1).truncate 32 = v1)
    (hv2 : ((st e R V M pc ps).readReg64 r2).truncate 32 = v2) :
    execInstPure (.stp .W32 r1 r2 addr) (st e R V M pc ps)
      = st e R V ((M.write32 ea v1).write32 (ea + 4#64) v2) (pc + 4#64) ps := by
  have hm : (st e R V M pc ps).mem = M := rfl
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, hm, hw1, hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, hv1, hv2, CpuState.setMem,
    CpuState.advancePC]
  rfl

end Q783
end

theorem solution : type_of% @Q783.ex_stp32_q809l_oai := @Q783.ex_stp32_q809l_oai
