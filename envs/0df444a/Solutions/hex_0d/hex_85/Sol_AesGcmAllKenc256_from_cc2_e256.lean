-- Prove2me | solution 1 for AesGcmAllKenc256.from_cc2_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:56:50.622616+00:00
-- url     : https://prove2.me/submissions/2d35f3e9-998f-46f4-9e30-1abb00f541ae

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_6d.hex_d5.Thm_AesGcmAllKenc256_Sim_cons_e256
import Theorems.hex_e1.hex_b5.Thm_AesGcmAllKenc256_Sim_nil_e256
import Theorems.hex_51.hex_e4.Thm_AesGcmAllKenc256_from_cc3_e256
import Theorems.hex_6e.hex_4b.Thm_AesGcmAllKenc256_one_pure_e256
import Theorems.hex_8f.hex_5e.Thm_AesGcmAllKenc256_rel_self_e256
import Theorems.hex_ca.hex_1f.Thm_AesGcmAllKenc256_run_s3_e256
import Theorems.hex_a5.hex_e0.Thm_AesGcmAllKenc256_sim_chain_e256

section
-- module Solutions.AesGcmKencD256.AllFw_MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 79792 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Branches
/-! Generated by `gen/branches.py`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sl_c64 : Slice 52316 [1409287852#32] := by unfold Slice; decide +kernel
theorem br_c64 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52316)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 52528 else 52320) } Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_c64 (i := .bCond (Arm64.CondCode.GT) 0x00000000000000d4#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x00000000000000d4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 52528 else 52320) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 52316 + 0x00000000000000d4#64 = pl.base + BitVec.ofNat 64 52528 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 52316 + 0x00000000000000d4#64 = BitVec.ofNat 64 52528 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sCasc2 : Slice 52288 wCasc2 := by unfold Slice wCasc2; decide +kernel
theorem dCasc2 : wCasc2.map decode = iCasc2.map some := by decide +kernel
theorem gCasc2 : ∀ i ∈ iCasc2, Good i := by
  unfold iCasc2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmAllKenc256.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xf60 to 0xf7c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Casc2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

theorem sym_ok : (T.run iCasc2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iCasc2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iCasc2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v1 : sym.v 1#5 = (.v 1#5) := by decide +kernel
theorem out_v1 (s : State) : (runI iCasc2 s).vregs.regs 1#5 =
    (s.vregs.regs 1#5) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.or (.v 1#5) (.v 1#5)) := by decide +kernel
theorem out_v3 (s : State) : (runI iCasc2 s).vregs.regs 3#5 =
    ((s.vregs.regs 1#5) ||| (s.vregs.regs 1#5)) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.or (.v 3#5) (.v 3#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iCasc2 s).vregs.regs 4#5 =
    ((s.vregs.regs 3#5) ||| (s.vregs.regs 3#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.or (.v 4#5) (.v 4#5)) := by decide +kernel
theorem out_v5 (s : State) : (runI iCasc2 s).vregs.regs 5#5 =
    ((s.vregs.regs 4#5) ||| (s.vregs.regs 4#5)) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.or (.v 5#5) (.v 5#5)) := by decide +kernel
theorem out_v6 (s : State) : (runI iCasc2 s).vregs.regs 6#5 =
    ((s.vregs.regs 5#5) ||| (s.vregs.regs 5#5)) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.or (.v 6#5) (.v 6#5)) := by decide +kernel
theorem out_v7 (s : State) : (runI iCasc2 s).vregs.regs 7#5 =
    ((s.vregs.regs 6#5) ||| (s.vregs.regs 6#5)) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.v 9#5) := by decide +kernel
theorem out_v9 (s : State) : (runI iCasc2 s).vregs.regs 9#5 =
    (s.vregs.regs 9#5) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iCasc2 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.v 17#5) := by decide +kernel
theorem out_v17 (s : State) : (runI iCasc2 s).vregs.regs 17#5 =
    (s.vregs.regs 17#5) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.v 18#5) := by decide +kernel
theorem out_v18 (s : State) : (runI iCasc2 s).vregs.regs 18#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iCasc2 s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iCasc2 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iCasc2 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iCasc2 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iCasc2 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iCasc2 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iCasc2 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iCasc2 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.sub4s (.v 30#5) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iCasc2 s).vregs.regs 30#5 =
    (sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iCasc2 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iCasc2 s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iCasc2 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iCasc2 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iCasc2 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x050#12).zeroExtend 64)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x050#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iCasc2 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x050#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmAllKenc256.Casc2Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmAllKencMath.addTop b (AesGcmAllKencMath.addTop a w) = AesGcmAllKencMath.addTop (a + b) w := by
  have h1 : (AesGcmAllKencMath.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmAllKencMath.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

/-! ## The cipher -/

/-! ## The table -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlChainA
/-! Generated by `gen_tl/chains.py`: `chain<Seg>T`/`reach<Seg>T`, the tail segments'
chain theorems with the table readable only at `[x3 + 32, x3 + 224)` (`RdT`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainCasc2T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc2 s) → d 3#5 = 0 → Q (runI iCasc2 s)) :
    chain Q iCasc2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iCasc2 (fun _ => 0) d acc ∧ (d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iCasc2
      exact
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil_e256 _ _)))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hH.perm (by decide) (by decide)
  exact sim_chain_e256 _ _ _ _ s hsim hperm (rel_self_e256 _ s hal)
    (fun r => h d r hd)

theorem reachCasc2T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52288) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iCasc2 s).status = .Running →
      (runI iCasc2 s).pc = pl.base + BitVec.ofNat 64 52316 →
      (P pl ex).CodeLoaded (runI iCasc2 s).mem → (runI iCasc2 s).sp = s.sp →
      Mono s.mem (runI iCasc2 s).mem → (runI iCasc2 s).spAligned = true → Reach cpu (P pl ex) (runI iCasc2 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sCasc2 dCasc2 gCasc2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainCasc2T s _ hal hH (fun _ r _ => fun a b c => h a b c r.sp r.mono r.al)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

theorem sub4s_lanes (a b : BitVec 128) : sub4s a b =
    (a.extractLsb' 96 32 - b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 - b.extractLsb' 64 32) ++
    (a.extractLsb' 32 32 - b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 - b.extractLsb' 0 32) := by
  have r : sub4s a b = 0#128 |||
      ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
      ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
      ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
      ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
    simp [sub4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.range']
  have lane : ∀ (x : BitVec 128) (s : Nat),
      ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
    intro x s
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
  have sub : ∀ x y : BitVec 32,
      (x.setWidth 128 - y.setWidth 128) &&& 4294967295#128 = (x - y).setWidth 128 := by
    intro x y
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := x.isLt; have := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
    omega
  rw [r]
  simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, lane, sub]
  generalize a.extractLsb' 0 32 - b.extractLsb' 0 32 = w0
  generalize a.extractLsb' 32 32 - b.extractLsb' 32 32 = w1
  generalize a.extractLsb' 64 32 - b.extractLsb' 64 32 = w2
  generalize a.extractLsb' 96 32 - b.extractLsb' 96 32 = w3
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem sub4s_oneTop (v : BitVec 128) : sub4s v oneTop = AesGcmAllKencMath.addTop (-1#32) v := by
  rw [sub4s_lanes]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.sub_zero, AesGcmAllKencMath.addTop, BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem sub4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    sub4s (rawCtr c0 (j + 1)) oneTop = rawCtr c0 j := by
  rw [sub4s_oneTop, rawCtr, addTop_addTop, rawCtr, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 32 1 + -1#32 = 0#32 by decide, BitVec.add_zero]

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

/-! ## Memory -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlXregs
/-! Generated by `gen_tl/xregs.py`: general registers kept by the tail segments. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256
open Arm64 AesGcmAllFw

theorem Casc2_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iCasc2 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Casc2Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Casc2Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlInv
/-! # Invariants of the tail

With `k` blocks done on entry and `r = N - k` tail blocks:
* `CC k c s` — after `TStart` and `Casc1 … Casc(c-1)` (`1 ≤ c ≤ 8`), so `r ≤ 9 - c`: the first tail
  block is computed (`v9`), the counter registers are shifted down by `c - 1`, `v30` counts back.
* `SI k q i s` — at the entry of `Stage i` (`i ≤ 7`) or of `Fin` (`i = 8`), `q = i + r - 9` tail
  blocks stored and hashed into the Karatsuba sums `v17`/`v18`/`v19`, block `k + q` pending in `v9`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem TB.x3 {s : State} {ivP : BitVec 64} {R : BitVec 5 → BitVec 64} (B : TB pl ex g m0 s)
    (E : REnv g ivP R) : s.regs.regs 3#5 = g.xiP :=
  (B.xo _ (by decide) (by decide) (by decide)).trans E.r3

/-- **The cascade reaches a stage**: when `r = 9 - c`, the state after `Casc(c-1)` is the entry
of `Stage c`. -/
theorem si_of_cc {k c : Nat} {s : State} (C : CC pl ex g m0 k c s) (hr : g.N - k = 9 - c)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (stPc c)) : SI pl ex g m0 k 0 c s where
  B := C.B
  pc := hpc
  hq := by have := C.hc; omega
  hi := C.hc
  hk := C.hk
  hr := by have := C.hc; omega
  x0 := C.x0
  x2 := C.x2
  v9 := C.v9
  v16 := by rw [if_pos rfl]; exact C.v16
  acc := fun h => by
    obtain ⟨a, b, c⟩ := C.acc h
    exact ⟨a, b, c⟩
  ks := fun j h1 h2 => by have := C.ks j h1 h2; simpa using this
  v30 := by rw [C.v30]; congr 1; have := C.hc; omega
  hA := fun h => C.hA (by omega)
  hB := fun h => C.hB (by omega)
  hC := C.hC
  mem := C.mem

/-- `CC` does not depend on `pc`. -/
theorem CC.setpc {k c : Nat} {s : State} (C : CC pl ex g m0 k c s) (x : BitVec 64) :
    CC pl ex g m0 k c { s with pc := x } :=
  { B := { run := C.B.run, code := C.B.code, al := C.B.al, sp := C.B.sp, xo := C.B.xo, v29 := C.B.v29 }
    hc := C.hc, hk := C.hk, x0 := C.x0, x2 := C.x2, x5 := C.x5, v9 := C.v9, v16 := C.v16,
    acc := C.acc, ks := C.ks, ks1 := C.ks1, v30 := C.v30, v31 := C.v31, hA := fun h =>
      { v20 := (C.hA h).v20, v21 := (C.hA h).v21, v22 := (C.hA h).v22, v23 := (C.hA h).v23,
        v24 := (C.hA h).v24, v25 := (C.hA h).v25 }
    hB := C.hB, hC := C.hC, mem := C.mem }

theorem toInt_ofNat_small (n : Nat) (h : n < 2 ^ 62) : (BitVec.ofNat 64 n).toInt = n := by
  have : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [toInt_small _ (by omega), this]

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlCasc
/-! Generated by `gen_tl/casc.py`: the cascade `Casc1 … Casc7` (`CC c → CC (c+1)`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Casc2**: shift the counter registers, count `v30` back. -/
theorem casc2_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State} (C : CC pl ex g m0 k 2 s)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52288)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 3 t ∧ t.pc = pl.base + BitVec.ofNat 64 52316 ∧
      t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x050#12).zeroExtend 64)) true).2) := by
  have hk := C.hk
  have e3 := C.B.x3 E
  refine reachCasc2T hP s _ C.B.run C.B.code hpc C.B.al ?_ ?_
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (C.mem.mono _ _).1 (Ly.tabR a len h1 h2)
  intro hrun hpc' hCL hsp hmono hal
  refine Reach.done ⟨⟨⟨hrun, hCL, hal, by rw [hsp]; exact C.B.sp, fun r h0 h2 h5 => by
      rw [Casc2_x s r h0 h2 h5]; exact C.B.xo r h0 h2 h5, by rw [Casc2Seg.out_v29]; exact C.B.v29⟩,
    by omega, hk, by rw [Casc2Seg.out_x0]; exact C.x0, by rw [Casc2Seg.out_x2]; exact C.x2,
    by rw [Casc2Seg.out_x5]; exact C.x5, by rw [Casc2Seg.out_v9]; exact C.v9,
    by rw [Casc2Seg.out_v16]; exact C.v16, ?_, ?_, by rw [Casc2Seg.out_v1]; exact C.ks1, ?_,
    by rw [Casc2Seg.out_v31]; exact C.v31, ?_, ?_, ?_, by rw [Casc2Seg.out_mem]; exact C.mem⟩, hpc', ?_⟩
  · intro _
    obtain ⟨a1, a2, a3⟩ := C.acc (by decide)
    exact ⟨by rw [Casc2Seg.out_v17]; exact a1, by rw [Casc2Seg.out_v18]; exact a2, by rw [Casc2Seg.out_v19]; exact a3⟩
  · intro j h1 h2
    obtain rfl | rfl | rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Casc2Seg.out_v3, BitVec.or_self]; exact C.ks1
    · rw [Casc2Seg.out_v4, BitVec.or_self]; exact C.ks 3 (by decide) (by decide)
    · rw [Casc2Seg.out_v5, BitVec.or_self]; exact C.ks 4 (by decide) (by decide)
    · rw [Casc2Seg.out_v6, BitVec.or_self]; exact C.ks 5 (by decide) (by decide)
    · rw [Casc2Seg.out_v7, BitVec.or_self]; exact C.ks 6 (by decide) (by decide)
  · rw [Casc2Seg.out_v30, C.v30, C.v31, show k + 9 - 2 = (k + 9 - 3) + 1 by omega, sub4s_rawCtr]
  · intro _
    have hA := C.hA (by decide)
    exact ⟨by rw [Casc2Seg.out_v20]; exact hA.v20, by rw [Casc2Seg.out_v21]; exact hA.v21,
      by rw [Casc2Seg.out_v22]; exact hA.v22, by rw [Casc2Seg.out_v23]; exact hA.v23,
      by rw [Casc2Seg.out_v24]; exact hA.v24, by rw [Casc2Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega
  · rw [Casc2Seg.out_flags, C.x5]

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlRun
/-! # The tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel (`tail_run`)

Generated by `gen_tl/run.py`. Path for `r = N - k` tail blocks: `TStart`; `Casc1 … Casc(8-r)`
(each followed by its branch); `Stage(9-r) … Stage7`; `Fin`.

**Port note (256).** Theorem and offset names are those of the 128-bit proof (`+0xbe0` here is
the 256-bit tail start `+0xef8`, and so on). In this kernel `Fin` loads `H` (`Xi + 32`) before any
store, so `hivT` is not used (kept for the shape of the 128-bit statement); the reduction constant
is read after the counter store (`hivC` needed) and the last output block is loaded before it is
written (`houtR` needed). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem from_cc2_e256_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k : Nat} {s : State} (C : CC pl ex g m0 k 2 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 52288)
    (hr : g.N - k ≤ 6)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  refine Reach.trans (casc2_step hP L E C hpc) fun t h => ?_
  obtain ⟨C', hpc', hf⟩ := h
  refine br_c64 hP t _ C'.B.run C'.B.code hpc' _ _ hf ?_
  have hk := C.hk
  have hb := L.bound
  have e1 : (((0x050#12).zeroExtend 64 : BitVec 64)).toInt = 80 := by decide
  rw [e1, toInt_ofNat_small _ (by omega)]
  split
  · rename_i h
    exact run_s3_e256 hP L M E hivT hivC houtR (si_of_cc (C'.setpc _) (by omega) rfl)
  · rename_i h
    exact from_cc3_e256 hP L M E hivT hivC houtR (C'.setpc _) rfl (by omega)

end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.from_cc2_e256_oai := @AesGcmAllKenc256.from_cc2_e256_oai
