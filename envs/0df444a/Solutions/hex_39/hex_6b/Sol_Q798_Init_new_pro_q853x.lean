-- Prove2me | solution 1 for Q798.Init.new_pro_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:17:56.360485+00:00
-- url     : https://prove2.me/submissions/07615338-68a0-442d-ad30-1c63d410720e

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000
import Theorems.hex_20.hex_6c.Thm_Q789_SealErr_Wrote_refl_q853x
import Theorems.hex_65.hex_94.Thm_Q789_SealErr_Wrote_rwN_q853x
import Theorems.hex_b1.hex_90.Thm_Q789_SealErr_Wrote_then64_q853x
import Theorems.hex_8e.hex_f0.Thm_Q789_SealErr_aligned_of_q853x
import Theorems.hex_13.hex_df.Thm_Q789_SealErr_code_wrote_q853x
import Theorems.hex_0d.hex_23.Thm_Q789_SealErr_exec_addfromsp_q853x
import Theorems.hex_6b.hex_6d.Thm_Q789_SealErr_exec_bl_q853x
import Theorems.hex_73.hex_f2.Thm_Q789_SealErr_exec_movz32_q853x
import Theorems.hex_b4.hex_d7.Thm_Q789_SealErr_rd_write_q853x
import Theorems.hex_b7.hex_ec.Thm_Q789_SealErr_toNat_add_of_q853x
import Theorems.hex_6c.hex_47.Thm_Q789_code_of_loaded_q853x
import Theorems.hex_af.hex_52.Thm_Q789_stepA_q853x
import Theorems.hex_72.hex_2a.Thm_Q789_stepStpPre_q853x
import Theorems.hex_fc.hex_32.Thm_Q789_stepStp_q853x
import Theorems.hex_4c.hex_e3.Thm_Q789_stepStr_q853x
import Theorems.hex_eb.hex_ab.Thm_Q791_Ctx_exec_movr0_q853x
import Theorems.hex_de.hex_73.Thm_Q798_Init_new_args_q853x
import Theorems.hex_d6.hex_fe.Thm_Q798_Init_returnSites_ctxNew_q853x

section
-- module Solutions.Q853X.Q791.CtxCleanup
/-!
# M16 `CtxOk.cleanup`: `EVP_AEAD_CTX_cleanup`

```
1005340 ldr x8, [x0]             ; ctx->aead (aeadWord p, the same in both runs)
1005344 cbz x8, 100536c          ; cleared context: return
1005348 stp x29, x30, [sp, #-32]!
100534c ldr x8, [x8, #24]        ; aead->cleanup = 0x1003b00 (.rodata)
1005350 str x19, [sp, #16]
1005354 mov x29, sp
1005358 mov x19, x0
100535c blr x8                   ; 0x1003b00: ret
1005360 str xzr, [x19]           ; ctx->aead = NULL
1005364 ldr x19, [sp, #16]
1005368 ldp x29, x30, [sp], #32
100536c ret
```
Writes only the 32-byte frame below the entry `sp` and the object (`RegFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q853x _ h

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q798.NewPro1
/-!
# q798 `new`: the prologue, up to `bl OPENSSL_malloc`

```
1005174 stp x29, x30, [sp, #-64]!; stp x22, x21, [sp, #32]; mov x22, x0; mov w0, #576
1005184 str x23, [sp, #16]; mov x29, sp; mov x21, x1; stp x20, x19, [sp, #48]
1005194 mov x19, x3; mov x20, x2
100519c bl OPENSSL_malloc
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem new_pro_q853x_oai {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxNewAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, NewPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (h : ∀ S, AtMalloc p (pair s₁ s₂) S → Reach k (pair s₁ s₂) S Q) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) Q := by
  have hg : Good (pair s₁ s₂) := fun b => ⟨code_of_loaded_q853x (hil b), hrun b, (hpre b).2.1⟩
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001bcc#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxNew_q853x] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have harg := fun b => new_args_q853x (hA b)
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hlsp := hlow.2.2.2.2.2.2.2.1
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 64#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 64 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsp : ∀ b, (pair s₁ s₂ b).sp = B + 64#64 := by
    intro b
    have e0 : (pair s₁ s₂ false).sp = B + 64#64 := by subst hB; bv_omega
    cases b
    · exact e0
    · exact hlsp.symm.trans e0
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q853x _ hal
  have hstkB : ∀ b o, o < 64 → stackBelow p.stackLo (pair s₁ s₂ b).sp (B + BitVec.ofNat 64 o) := by
    intro b o ho
    unfold stackBelow; rw [toNat_add_of_q853x _ _ (by omega), hsp b, toNat_add_of_q853x _ _ (by omega)]
    unfold ctxStackNeed at hsp0; omega
  have hrwS : ∀ b o n, o + n ≤ 64 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ((hstkOk b).2.2 _ (hstkB b (o + i) (by omega))).1
  have hcode := fun b => code_of_loaded_q853x (hil b)
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hWimg : ∀ a, W a → ¬ InImage a := fun a h => env.others_offImage a (hstk false a h)
  have hIn : ∀ o, o + 8 ≤ 64 → InSet W (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstkB false (o + i) (by omega)
  have eB0 : B = B + BitVec.ofNat 64 0 := by simp
  have e8 : B + 8#64 = B + BitVec.ofNat 64 8 := rfl
  have e16 : B + 0x10#64 = B + BitVec.ofNat 64 16 := rfl
  have e32 : B + 0x20#64 = B + BitVec.ofNat 64 32 := rfl
  have e40 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 40 := by bv_omega
  have e48 : B + 0x30#64 = B + BitVec.ofNat 64 48 := rfl
  have e56 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 56 := by bv_omega
  have wF : ∀ b, Wrote W (pair s₁ s₂ b).mem (frameMem (pair s₁ s₂ b).mem B
      ((pair s₁ s₂ b).regs.read 29#5) ((pair s₁ s₂ b).regs.read 30#5)
      ((pair s₁ s₂ b).regs.read 22#5) ((pair s₁ s₂ b).regs.read 21#5)
      ((pair s₁ s₂ b).regs.read 23#5) ((pair s₁ s₂ b).regs.read 20#5)
      ((pair s₁ s₂ b).regs.read 19#5)) := by
    intro b
    unfold frameMem
    rw [e40, e56, e16, e32, e48, e8]
    have i0 : InSet W B 8 := by simpa using hIn 0 (by omega)
    have r0 : RwN (pair s₁ s₂ b).mem B 8 := by simpa using hrwS b 0 8 (by omega)
    exact (((((((Wrote.refl_q853x W _).then64_q853x _ i0 r0).then64_q853x _
      (hIn 8 (by omega)) (hrwS b 8 8 (by omega))).then64_q853x _ (hIn 32 (by omega))
      (hrwS b 32 8 (by omega))).then64_q853x _ (hIn 40 (by omega)) (hrwS b 40 8 (by omega))).then64_q853x _
      (hIn 16 (by omega)) (hrwS b 16 8 (by omega))).then64_q853x _ (hIn 48 (by omega))
      (hrwS b 48 8 (by omega))).then64_q853x _ (hIn 56 (by omega)) (hrwS b 56 8 (by omega))
  -- stp x29, x30, [sp, #-64]!
  have eBm : B + 64#64 + 0xffffffffffffffc0#64 = B := by bv_omega
  refine stepStpPre_q853x 0x1005174#64 0x4174 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffc0#64
    (B + 64#64) (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg hpc
    (fun b => hra b _ (by decide)) (fun b => hsp b)
    (fun b => spAligned_of' (by show (pair s₁ s₂ b).sp.toNat % 16 = 0; exact (hpre b).2.2.1))
    (fun b => by rw [eBm]; simpa using hrwS b 0 8 (by omega))
    (fun b => by rw [eBm]; exact hrwS b 8 8 (by omega))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x])
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x]) ?_
    (by
      have t64 : (B + 64#64).toNat = B.toNat + 64 := toNat_add_of_q853x _ 64 (by omega)
      rw [eBm, t64]; unfold ctxStackNeed at hsp0; omega)
  rw [eBm]
  have i0 : InSet W B 8 := by simpa using hIn 0 (by omega)
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  let m1 := fun b => ((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
    (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)
  let m2 := fun b => ((m1 b).write64 (B + 0x20#64) ((pair s₁ s₂ b).regs.read 22#5)).write64
    (B + 0x20#64 + 8#64) ((pair s₁ s₂ b).regs.read 21#5)
  let m3 := fun b => (m2 b).write64 (B + 0x10#64) ((pair s₁ s₂ b).regs.read 23#5)
  have w1 : ∀ b, Wrote W (pair s₁ s₂ b).mem (m1 b) := fun b =>
    ((Wrote.refl_q853x W _).then64_q853x _ i0 (r0 b)).then64_q853x _ (hIn 8 (by omega)) (hrwS b 8 8 (by omega))
  have w2 : ∀ b, Wrote W (pair s₁ s₂ b).mem (m2 b) := fun b => by
    show Wrote W _ (((m1 b).write64 (B + 0x20#64) _).write64 (B + 0x20#64 + 8#64) _)
    rw [e40, e32]
    exact ((w1 b).then64_q853x _ (hIn 32 (by omega)) (hrwS b 32 8 (by omega))).then64_q853x _
      (hIn 40 (by omega)) (hrwS b 40 8 (by omega))
  have w3 : ∀ b, Wrote W (pair s₁ s₂ b).mem (m3 b) := fun b => by
    show Wrote W _ ((m2 b).write64 (B + 0x10#64) _)
    rw [e16]
    exact (w2 b).then64_q853x _ (hIn 16 (by omega)) (hrwS b 16 8 (by omega))
  have g1 : ∀ b, Code (m1 b) := fun b => code_wrote_q853x (hcode b) (w1 b) hWimg
  have g2 : ∀ b, Code (m2 b) := fun b => code_wrote_q853x (hcode b) (w2 b) hWimg
  have g3 : ∀ b, Code (m3 b) := fun b => code_wrote_q853x (hcode b) (w3 b) hWimg
  -- stp x22, x21, [sp, #32]
  refine stepStp_q853x 0x1005178#64 0x4178 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x20#64) (B + 0x20#64)
    (fun b => (pair s₁ s₂ b).regs.read 22#5) (fun b => (pair s₁ s₂ b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => spAligned_of' hal) (fun b => rfl)
    (fun b => (w1 b).rwN_q853x (hrwS b 32 8 (by omega)))
    (fun b => by rw [e40]; exact (w1 b).rwN_q853x (hrwS b 40 8 (by omega)))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x])
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x]) ?_
  -- mov x22, x0
  refine stepA_q853x 0x100517c#64 0x417c (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g2 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- mov w0, #576
  refine stepA_q853x 0x1005180#64 0x4180 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0240#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0240#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g2 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q853x _ _ _ rfl) ?_
  -- str x23, [sp, #16]
  refine stepStr_q853x 0x1005184#64 0x4184 .X64 (.gpr 23#5) (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 23#5) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨g2 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (w2 b).rwN_q853x (hrwS b 16 8 (by omega)))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x]) ?_
  -- mov x29, sp
  refine stepA_q853x 0x1005188#64 0x4188 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g3 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_addfromsp_q853x _ _ _ rfl) ?_
  -- mov x21, x1
  refine stepA_q853x 0x100518c#64 0x418c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g3 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- stp x20, x19, [sp, #48]
  refine stepStp_q853x 0x1005190#64 0x4190 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x30#64) (B + 0x30#64)
    (fun b => (pair s₁ s₂ b).regs.read 20#5) (fun b => (pair s₁ s₂ b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g3 b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => spAligned_of' hal) (fun b => rfl)
    (fun b => (w3 b).rwN_q853x (hrwS b 48 8 (by omega)))
    (fun b => by rw [e56]; exact (w3 b).rwN_q853x (hrwS b 56 8 (by omega)))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x])
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q853x]) ?_
  have hF : ∀ b, Code (frameMem (pair s₁ s₂ b).mem B
      ((pair s₁ s₂ b).regs.read 29#5) ((pair s₁ s₂ b).regs.read 30#5)
      ((pair s₁ s₂ b).regs.read 22#5) ((pair s₁ s₂ b).regs.read 21#5)
      ((pair s₁ s₂ b).regs.read 23#5) ((pair s₁ s₂ b).regs.read 20#5)
      ((pair s₁ s₂ b).regs.read 19#5)) := fun b => code_wrote_q853x (hcode b) (wF b) hWimg
  -- mov x19, x3
  refine stepA_q853x 0x1005194#64 0x4194 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hF b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- mov x20, x2
  refine stepA_q853x 0x1005198#64 0x4198 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hF b, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q853x _ _ _ rfl rfl) ?_
  -- bl OPENSSL_malloc
  refine stepA_q853x 0x100519c#64 0x419c (.bl 0xf84#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xf84#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hF b, hrun b, hdit b⟩) (fun b => rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q853x _ _) ?_
  refine h _ ⟨fun b => rfl, hrun, hdit, fun b => by rw [hB]; try rfl, fun b => by rw [hB]; try rfl,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b i hi => ?_, fun b => rfl, fun b => rfl,
    fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl⟩
  all_goals (simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte])
  all_goals (try simp only [(harg b).1, (harg b).2.1, (harg b).2.2.1, (harg b).2.2.2.1])
  all_goals (try rfl)
  · rw [← hB]; bv_omega
  · have h30 : i ≠ 30#5 := by rintro rfl; simp at hi
    have h29 : i ≠ 29#5 := by rintro rfl; simp at hi
    have h22 : i ≠ 22#5 := by rintro rfl; simp at hi
    have h21 : i ≠ 21#5 := by rintro rfl; simp at hi
    have h20 : i ≠ 20#5 := by rintro rfl; simp at hi
    have h19 : i ≠ 19#5 := by rintro rfl; simp at hi
    have h0 : i ≠ 0#5 := by rintro rfl; simp at hi
    simp only [h30, h29, h22, h21, h20, h19, h0, if_false]

end Q798.Init
end

theorem solution : type_of% @Q798.Init.new_pro_q853x_oai := @Q798.Init.new_pro_q853x_oai
