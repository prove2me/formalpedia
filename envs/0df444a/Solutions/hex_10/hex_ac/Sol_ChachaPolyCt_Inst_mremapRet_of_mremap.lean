-- Prove2me | solution 1 for ChachaPolyCt.Inst.mremapRet_of_mremap
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:09.423105+00:00
-- url     : https://prove2.me/submissions/05e26d0c-f4bd-4845-8eba-33d86dc97754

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

theorem h_status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem h_ite_or {c : Prop} [Decidable c] {a b : Prop} (h : if c then a else b) : a ∨ b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem h_ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem h_mret_adv (s : State) (x : BitVec 64) : MremapRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.physMemAvail, x, rfl⟩

theorem h_mret_full (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    MremapRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, n, x, rfl⟩

theorem mremapRet_of_mremap_dev {s s' : State} (h : execMremapRel s s')
    (hr : s'.status = .Running) : MremapRet s s' := by
  unfold execMremapRel at h
  simp only at h
  repeat' (first
    | (refine Or.elim (h_ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (h_ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact h_mret_adv _ _
        | exact h_mret_full _ _ _ _
        | exact absurd (h_status_setStatus _ _ hr) (by intro h; cases h)))

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem solution {s s' : State} (h : execMremapRel s s')
    (hr : s'.status = .Running) : MremapRet s s' := by
  apply ChachaPolyCt.Inst.mremapRet_of_mremap_dev <;> assumption

end
