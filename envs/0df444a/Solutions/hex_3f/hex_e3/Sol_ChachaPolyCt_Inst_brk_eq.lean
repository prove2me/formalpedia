-- Prove2me | solution 1 for ChachaPolyCt.Inst.brk_eq
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:14.366555+00:00
-- url     : https://prove2.me/submissions/ca1ff725-61c4-4612-b37b-f9404c22bdd3

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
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

theorem h_readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

theorem h_allPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, h_allPerm_congr hp p n]

theorem h_countPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.countPerm p a n = m₂.countPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.countPerm
    rw [hp a, h_countPerm_congr hp p n]

theorem h_rr64_eq {s₁ s₂ : State} (h : ArgEq s₁ s₂) (i : BitVec 5) (hi : i.toNat ≤ 5 ∨ i.toNat = 8)
    (h31 : i ≠ 31#5) : s₂.readReg64 (.gpr i) = s₁.readReg64 (.gpr i) := by
  rw [h_readReg64_gpr _ _ h31, h_readReg64_gpr _ _ h31, h i hi]

def H_RetEq (x y : State) : Prop := x.regs.read 0 = y.regs.read 0 ∧ x.status = y.status

theorem h_retEq_ite {c : Prop} [Decidable c] {a₁ b₁ a₂ b₂ : State} (h₁ : c → H_RetEq a₁ a₂)
    (h₂ : ¬ c → H_RetEq b₁ b₂) : H_RetEq (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h₁ hc
  · rw [if_neg hc, if_neg hc]; exact h₂ hc

theorem brk_eq_dev {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) (hb : s₁.os.brk = s₂.os.brk)
    (hbs : s₁.os.brkStart = s₂.os.brkStart) :
    (execBrk s₁).regs.read 0 = (execBrk s₂).regs.read 0 ∧
      (execBrk s₁).status = (execBrk s₂).status := by
  obtain ⟨hr, hp, hv, hph, hst⟩ := h
  have r0 := h_rr64_eq hr 0#5 (by decide) (by decide)
  have ha := h_allPerm_congr hp
  have hc : ∀ p n a, s₂.mem.countPerm p a n = s₁.mem.countPerm p a n :=
    fun p n a => (h_countPerm_congr hp p n a).symm
  have hph' : CpuState.physMemAvail s₂ = CpuState.physMemAvail s₁ := hph.symm
  have hb' : CpuState.brk s₂ = CpuState.brk s₁ := hb.symm
  have hbs' : CpuState.brkStart s₂ = CpuState.brkStart s₁ := hbs.symm
  show H_RetEq _ _
  unfold execBrk
  simp only [show Reg.x0 = .gpr 0#5 from rfl, r0, Mem.canMap, Mem.countRw, ← ha, hc, hph', hb', hbs']
  repeat' (first
    | (refine h_retEq_ite (fun _ => ?_) (fun _ => ?_))
    | exact ⟨rfl, hst⟩
    | exact ⟨hr 0 (by decide), rfl⟩
    | exact ⟨rfl, rfl⟩)

/-! ## One `svc #0` in lockstep -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) (hb : s₁.os.brk = s₂.os.brk)
    (hbs : s₁.os.brkStart = s₂.os.brkStart) :
    (execBrk s₁).regs.read 0 = (execBrk s₂).regs.read 0 ∧
      (execBrk s₁).status = (execBrk s₂).status := by
  apply ChachaPolyCt.Inst.brk_eq_dev <;> assumption

end
