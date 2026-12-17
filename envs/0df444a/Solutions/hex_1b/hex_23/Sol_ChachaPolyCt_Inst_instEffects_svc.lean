-- Prove2me | solution 1 for ChachaPolyCt.Inst.instEffects_svc
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:38.763578+00:00
-- url     : https://prove2.me/submissions/291e0eca-14b2-4961-911c-7f6339f6fe2f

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

theorem instEffects_svc_dev (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  apply ChachaPolyCt.Inst.instEffects_svc_dev <;> assumption

end
