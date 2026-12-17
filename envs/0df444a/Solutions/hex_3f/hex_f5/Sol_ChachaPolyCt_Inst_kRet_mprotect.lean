-- Prove2me | solution 1 for ChachaPolyCt.Inst.kRet_mprotect
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:04.201392+00:00
-- url     : https://prove2.me/submissions/7dfe3107-3c41-45da-96e3-322a736a4ce5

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

theorem h_kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem h_kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem h_status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem h_ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem h_kret_tac_mprotect {s s' : State} (h : s' = execMprotect s) (hr : s'.status = .Running) :
    KRet s s' := by
  unfold execMprotect at h
  simp only at h
  repeat' (first
    | (refine Or.elim (h_ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (subst h
       first
        | exact h_kret_x _ _
        | exact h_kret_m _ _ _
        | exact h_kret_mp _ _ _ _
        | exact absurd (h_status_setStatus _ _ hr) (by intro h; cases h)))

theorem kRet_mprotect_dev (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) :=
  h_kret_tac_mprotect rfl hr

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) := by
  apply ChachaPolyCt.Inst.kRet_mprotect_dev <;> assumption

end
