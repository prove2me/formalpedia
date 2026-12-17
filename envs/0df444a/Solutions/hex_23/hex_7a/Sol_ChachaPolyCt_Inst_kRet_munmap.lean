-- Prove2me | solution 1 for ChachaPolyCt.Inst.kRet_munmap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:00.926552+00:00
-- url     : https://prove2.me/submissions/912f78c1-87c9-4ef9-869c-b93c328550ab

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

theorem h_kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem h_kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem h_status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem kRet_munmap_dev (s : State) (hr : (execMunmap s).status = .Running) :
    KRet s (execMunmap s) := by
  revert hr
  unfold execMunmap
  simp only
  split
  · intro _; exact h_kret_x _ _
  split
  · intro hr; exact absurd (h_status_setStatus _ _ hr) (by intro h; cases h)
  · intro _; exact h_kret_mp _ _ _ _

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution (s : State) (hr : (execMunmap s).status = .Running) :
    KRet s (execMunmap s) := by
  apply ChachaPolyCt.Inst.kRet_munmap_dev <;> assumption

end
