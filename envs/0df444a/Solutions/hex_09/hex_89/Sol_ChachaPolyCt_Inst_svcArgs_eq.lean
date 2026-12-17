-- Prove2me | solution 1 for ChachaPolyCt.Inst.svcArgs_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:42.359495+00:00
-- url     : https://prove2.me/submissions/adcc92fc-63c1-48e4-87df-1843c6663db2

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

theorem svcArgs_eq_dev {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  unfold svcArgs
  rw [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), hr]

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  apply ChachaPolyCt.Inst.svcArgs_eq_dev <;> assumption

end
