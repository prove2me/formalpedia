-- Prove2me | solution 1 for AeadNoLeaksBoringssl.kseal_I5_loop
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:24:59.170939+00:00
-- url     : https://prove2.me/submissions/b93df7ce-50b8-4ce8-a076-89f418e0f005

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2

section
-- module Solutions.ChachaPoly2KsealC.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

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
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK9Tr.trace_exec _ _ _ hg.2.2), hq⟩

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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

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
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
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

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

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
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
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
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64

theorem gl32 (x : BitVec 32) (n : Nat) (h : 32 ≤ n) : x.getLsbD n = false :=
  BitVec.getLsbD_of_ge x n h

theorem getLsbD_v4 (a b c d : BitVec 32) (i : Nat) :
    (v4 a b c d).getLsbD i =
      if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32)
      else if i < 96 then c.getLsbD (i - 64) else d.getLsbD (i - 96) := by
  unfold v4
  simp only [BitVec.getLsbD_append, Nat.sub_sub]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show i - (32+32) < 32 by omega]
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show ¬ i - (32+32) < 32 by omega]

@[simp] theorem lane32_v4_0 (a b c d : BitVec 32) : lane32 0 (v4 a b c d) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_1 (a b c d : BitVec 32) : lane32 1 (v4 a b c d) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
    -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_2 (a b c d : BitVec 32) : lane32 2 (v4 a b c d) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega,
    show 64 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_3 (a b c d : BitVec 32) : lane32 3 (v4 a b c d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega,
    show ¬ 96 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]

/-! ## Bitwise operations -/

theorem v4_xor (a b c d e f g h : BitVec 32) :
    v4 a b c d ^^^ v4 e f g h = v4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_v4]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

theorem M32_eq : M32 = 4294967295#128 := by decide

theorem lane_low (x : BitVec 128) (s : Nat) :
    ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
  rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]

/-- Four masked lanes `y j` (each below `2^32`) shifted into place form `v4`. -/
theorem or4_eq (y0 y1 y2 y3 : BitVec 32) :
    0#128 ||| (y0.setWidth 128 <<< 0) ||| (y1.setWidth 128 <<< 32) ||| (y2.setWidth 128 <<< 64) |||
      (y3.setWidth 128 <<< 96) = v4 y0 y1 y2 y3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_v4,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.false_or]
  by_cases h1 : i < 32
  · simp [h1, gl32, show i < 64 by omega, show i < 96 by omega, show i < 128 by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, gl32, show i < 96 by omega, show ¬ i - 32 ≥ 32 by omega]
    rw [gl32 _ _ (by omega)]; simp; omega
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i < 32 by omega]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega)]; simp; omega
  · simp [h1, h2, h3]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega), gl32 y2 _ (by omega)]; simp; omega

theorem setWidth_and_M (z : BitVec 128) :
    z &&& 4294967295#128 = (z.setWidth 32).setWidth 128 := by
  have := lane_low z 0
  simp only [BitVec.ushiftRight_zero] at this
  rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']

/-- `zipSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem zip32_eq (x y : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 x y f =
      v4 ((f ((lane32 0 x).setWidth 128) ((lane32 0 y).setWidth 128)).setWidth 32)
        ((f ((lane32 1 x).setWidth 128) ((lane32 1 y).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128) ((lane32 2 y).setWidth 128)).setWidth 32)
        ((f ((lane32 3 x).setWidth 128) ((lane32 3 y).setWidth 128)).setWidth 32) := by
  have r : zipSimdLanes true 32 x y f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) ((y >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) ((y >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) ((y >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) ((y >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

/-- `mapSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem map32_eq (x : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 32 x f =
      v4 ((f ((lane32 0 x).setWidth 128)).setWidth 32) ((f ((lane32 1 x).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128)).setWidth 32) ((f ((lane32 3 x).setWidth 128)).setWidth 32) := by
  have r : mapSimdLanes true 32 x f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

theorem sw_add (a b : BitVec 32) : (a.setWidth 128 + b.setWidth 128).setWidth 32 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := a.toNat + b.toNat) (by omega)]

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
theorem add4s_v4 (a b c d e f g h : BitVec 32) :
    add4s (v4 a b c d) (v4 e f g h) = v4 (a + e) (b + f) (c + g) (d + h) := by
  unfold add4s; rw [zip32_eq]; simp [sw_add]

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

theorem rotl16_eq (w : BitVec 32) :
    ((w &&& 65535#32) <<< 16 ||| w >>> 16 &&& 65535#32) = w.rotateLeft 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (65535#32) = BitVec.ofNat 32 (2^16-1) by decide]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_rotateLeft, hi]
  by_cases h : i < 16
  · simp [h, show (16 % 32) = 16 by rfl]
  · simp [h, show (16 % 32) = 16 by rfl, show i - 16 < 16 by omega]
    intro _; omega

theorem rev32h_eq (v : BitVec 128) :
    rev32h v = v4 ((lane32 0 v).rotateLeft 16) ((lane32 1 v).rotateLeft 16)
      ((lane32 2 v).rotateLeft 16) ((lane32 3 v).rotateLeft 16) := by
  simp [rev32h, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    rotl16_eq]
  rfl

theorem rev32h_v4 (a b c d : BitVec 32) :
    rev32h (v4 a b c d) = v4 (a.rotateLeft 16) (b.rotateLeft 16) (c.rotateLeft 16) (d.rotateLeft 16) := by
  rw [rev32h_eq]; simp

theorem tbl_rol8 (v : BitVec 128) :
    tbl1 v rol8C = v4 ((lane32 0 v).rotateLeft 8) ((lane32 1 v).rotateLeft 8)
      ((lane32 2 v).rotateLeft 8) ((lane32 3 v).rotateLeft 8) := by
  simp [tbl1, rol8C, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4, lane32, BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem tbl_rol8_v4 (a b c d : BitVec 32) :
    tbl1 (v4 a b c d) rol8C = v4 (a.rotateLeft 8) (b.rotateLeft 8) (c.rotateLeft 8) (d.rotateLeft 8) := by
  rw [tbl_rol8]; simp

theorem sw_ushr (a : BitVec 32) (k : Nat) : (a.setWidth 128 >>> k).setWidth 32 = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : k + i < 32
  · simp [h, show k + i < 128 by omega]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]; simp

theorem ushr4s_v4 (k : Nat) (a b c d : BitVec 32) :
    ushr4s k (v4 a b c d) = v4 (a >>> k) (b >>> k) (c >>> k) (d >>> k) := by
  unfold ushr4s; rw [map32_eq]; simp [sw_ushr]

/-- The lane function of `SLI #k` at 32 bits. -/
theorem sw_sli (a e : BitVec 32) (k : Nat) (hk : k < 32) :
    ((e.setWidth 128 &&& ~~~((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128))) |||
      ((a.setWidth 128 <<< k &&& ((1#128 <<< 32) - 1#128)) &&&
        ((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128)))).setWidth 32 =
      (e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) := by
  rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 4294967295#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (4294967295#128) = BitVec.ofNat 128 (2^32-1) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, show i < 128 by omega]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega, show i - k < 128 by omega]

theorem sli4s_v4 (k : Nat) (hk : k < 32) (a b c d e f g h : BitVec 32) :
    sli4s k (v4 a b c d) (v4 e f g h) =
      v4 ((e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k))
        ((f &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (b <<< k))
        ((g &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (c <<< k))
        ((h &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (d <<< k)) := by
  unfold sli4s; rw [zip32_eq]; simp only [lane32_v4_0, lane32_v4_1, lane32_v4_2, lane32_v4_3]
  rw [sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk]

/-- `USHR t, x, #(32-k)` then `SLI t, x, #k` rotates each lane left by `k`. -/
theorem rot_of_sli (a : BitVec 32) (k : Nat) (hk : 0 < k ∧ k < 32) :
    ((a >>> (32 - k)) &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_rotateLeft, hi,
    decide_true, Bool.true_and, Nat.mod_eq_of_lt hk.2]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega]

theorem rot12_v4 (a b c d : BitVec 32) :
    sli4s 12 (v4 a b c d) (ushr4s 20 (v4 a b c d)) =
      v4 (a.rotateLeft 12) (b.rotateLeft 12) (c.rotateLeft 12) (d.rotateLeft 12) := by
  rw [ushr4s_v4, sli4s_v4 12 (by omega)]
  simp only [show (20 : Nat) = 32 - 12 from rfl, rot_of_sli _ 12 ⟨by omega, by omega⟩]

theorem rot7_v4 (a b c d : BitVec 32) :
    sli4s 7 (v4 a b c d) (ushr4s 25 (v4 a b c d)) =
      v4 (a.rotateLeft 7) (b.rotateLeft 7) (c.rotateLeft 7) (d.rotateLeft 7) := by
  rw [ushr4s_v4, sli4s_v4 7 (by omega)]
  simp only [show (25 : Nat) = 32 - 7 from rfl, rot_of_sli _ 7 ⟨by omega, by omega⟩]

/-! ## `EXT` of a register with itself: lane rotations -/

theorem ext16_4 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 4 = v4 b c d a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_8 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 8 = v4 c d a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_12 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 12 = v4 d a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- `inner_block` on sixteen named words: the four column rounds, then the four diagonal rounds. -/
theorem innerBlock_16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    innerBlock [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] =
     (let c0 := quarterRound x0 x4 x8 x12
      let c1 := quarterRound x1 x5 x9 x13
      let c2 := quarterRound x2 x6 x10 x14
      let c3 := quarterRound x3 x7 x11 x15
      let d0 := quarterRound c0.1 c1.2.1 c2.2.2.1 c3.2.2.2
      let d1 := quarterRound c1.1 c2.2.1 c3.2.2.1 c0.2.2.2
      let d2 := quarterRound c2.1 c3.2.1 c0.2.2.1 c1.2.2.2
      let d3 := quarterRound c3.1 c0.2.1 c1.2.2.1 c2.2.2.2
      [d0.1, d1.1, d2.1, d3.1, d3.2.1, d0.2.1, d1.2.1, d2.2.1, d2.2.2.1, d3.2.2.1, d0.2.2.1,
       d1.2.2.1, d1.2.2.2, d2.2.2.2, d3.2.2.2, d0.2.2.2]) := by
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

/-- A list of sixteen words, by its entries. -/
theorem list16_eta (l : List (BitVec 32)) (h : l.length = 16) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[10]!, l[11]!,
      l[12]!, l[13]!, l[14]!, l[15]!] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) : (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem rounds_length (k : Nat) (st : List (BitVec 32)) : (rounds k st).length = st.length := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [rounds, Function.iterate_succ_apply] at *; rw [ih, innerBlock_length]

theorem rounds_succ (k : Nat) (st : List (BitVec 32)) : rounds (k + 1) st = innerBlock (rounds k st) := by
  simp only [rounds]; exact Function.iterate_succ_apply' innerBlock k st

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

theorem qrH_v4 (sb sd : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    qrH sb sd (v4 a0 a1 a2 a3) (v4 b0 b1 b2 b3) (v4 c0 c1 c2 c3) (v4 d0 d1 d2 d3) =
      (let q0 := quarterRound a0 b0 c0 d0
       let q1 := quarterRound a1 b1 c1 d1
       let q2 := quarterRound a2 b2 c2 d2
       let q3 := quarterRound a3 b3 c3 d3
       let B := v4 q0.2.1 q1.2.1 q2.2.1 q3.2.1
       let C := v4 q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1
       let D := v4 q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2
       (v4 q0.1 q1.1 q2.1 q3.1, ext16 B B sb, ext16 C C 8, ext16 D D sd)) := by
  simp only [qrH, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4]

theorem dbl_h (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    (let r := qrH 4 12 (v4 x0 x1 x2 x3) (v4 x4 x5 x6 x7) (v4 x8 x9 x10 x11) (v4 x12 x13 x14 x15)
     qrH 12 4 r.1 r.2.1 r.2.2.1 r.2.2.2) =
    (let y := innerBlock [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15]
     (v4 y[0]! y[1]! y[2]! y[3]!, v4 y[4]! y[5]! y[6]! y[7]!, v4 y[8]! y[9]! y[10]! y[11]!,
      v4 y[12]! y[13]! y[14]! y[15]!)) := by
  simp only [qrH_v4, ext16_4, ext16_8, ext16_12]
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

theorem vdbl_ok (x0_0 x0_1 x0_2 x0_3 x0_4 x0_5 x0_6 x0_7 x0_8 x0_9 x0_10 x0_11 x0_12 x0_13 x0_14 x0_15 x1_0 x1_1 x1_2 x1_3 x1_4 x1_5 x1_6 x1_7 x1_8 x1_9 x1_10 x1_11 x1_12 x1_13 x1_14 x1_15 x2_0 x2_1 x2_2 x2_3 x2_4 x2_5 x2_6 x2_7 x2_8 x2_9 x2_10 x2_11 x2_12 x2_13 x2_14 x2_15 x3_0 x3_1 x3_2 x3_3 x3_4 x3_5 x3_6 x3_7 x3_8 x3_9 x3_10 x3_11 x3_12 x3_13 x3_14 x3_15 : BitVec 32) :
   vdbl [v4 x0_0 x1_0 x2_0 x3_0, v4 x0_1 x1_1 x2_1 x3_1, v4 x0_2 x1_2 x2_2 x3_2, v4 x0_3 x1_3 x2_3 x3_3, v4 x0_4 x1_4 x2_4 x3_4, v4 x0_5 x1_5 x2_5 x3_5, v4 x0_6 x1_6 x2_6 x3_6, v4 x0_7 x1_7 x2_7 x3_7, v4 x0_8 x1_8 x2_8 x3_8, v4 x0_9 x1_9 x2_9 x3_9, v4 x0_10 x1_10 x2_10 x3_10, v4 x0_11 x1_11 x2_11 x3_11, v4 x0_12 x1_12 x2_12 x3_12, v4 x0_13 x1_13 x2_13 x3_13, v4 x0_14 x1_14 x2_14 x3_14, v4 x0_15 x1_15 x2_15 x3_15] =
     (List.range 16).map (fun i => v4 (innerBlock [x0_0, x0_1, x0_2, x0_3, x0_4, x0_5, x0_6, x0_7, x0_8, x0_9, x0_10, x0_11, x0_12, x0_13, x0_14, x0_15])[i]! (innerBlock [x1_0, x1_1, x1_2, x1_3, x1_4, x1_5, x1_6, x1_7, x1_8, x1_9, x1_10, x1_11, x1_12, x1_13, x1_14, x1_15])[i]! (innerBlock [x2_0, x2_1, x2_2, x2_3, x2_4, x2_5, x2_6, x2_7, x2_8, x2_9, x2_10, x2_11, x2_12, x2_13, x2_14, x2_15])[i]! (innerBlock [x3_0, x3_1, x3_2, x3_3, x3_4, x3_5, x3_6, x3_7, x3_8, x3_9, x3_10, x3_11, x3_12, x3_13, x3_14, x3_15])[i]!) := by
  simp only [innerBlock_16]
  simp [vdbl, qr4, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4, List.range, List.range.loop]

theorem dblH_rows (st : List (BitVec 32)) (h : st.length = 16) : dblH (rows st) = rows (innerBlock st) := by
  rw [list16_eta st h]
  exact dbl_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem vdbl_cols (s0 s1 s2 s3 : List (BitVec 32)) (h0 : s0.length = 16) (h1 : s1.length = 16)
    (h2 : s2.length = 16) (h3 : s3.length = 16) :
    vdbl (cols s0 s1 s2 s3) = cols (innerBlock s0) (innerBlock s1) (innerBlock s2) (innerBlock s3) := by
  rw [list16_eta s0 h0, list16_eta s1 h1, list16_eta s2 h2, list16_eta s3 h3]
  simp only [cols, List.range, List.range.loop, List.map_cons, List.map_nil, List.getElem!_cons_succ,
    List.getElem!_cons_zero]
  have := vdbl_ok s0[0]! s0[1]! s0[2]! s0[3]! s0[4]! s0[5]! s0[6]! s0[7]! s0[8]! s0[9]! s0[10]! s0[11]!
    s0[12]! s0[13]! s0[14]! s0[15]! s1[0]! s1[1]! s1[2]! s1[3]! s1[4]! s1[5]! s1[6]! s1[7]! s1[8]! s1[9]!
    s1[10]! s1[11]! s1[12]! s1[13]! s1[14]! s1[15]! s2[0]! s2[1]! s2[2]! s2[3]! s2[4]! s2[5]! s2[6]!
    s2[7]! s2[8]! s2[9]! s2[10]! s2[11]! s2[12]! s2[13]! s2[14]! s2[15]! s3[0]! s3[1]! s3[2]! s3[3]!
    s3[4]! s3[5]! s3[6]! s3[7]! s3[8]! s3[9]! s3[10]! s3[11]! s3[12]! s3[13]! s3[14]! s3[15]!
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil] at this
  exact this

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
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
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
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

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Seal.Init5Chain
/-! Generated by `gen.py`: segment `Init5`, function offsets 0x80 to 0x2c8 of
`chacha20_poly1305_seal` (text offsets 0x3040 to 0x3288). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sInit5 : Slice 12352 wInit5 := by unfold Slice wInit5; decide +kernel
theorem dInit5 : wInit5.map decode = iInit5.map some := by decide +kernel
theorem gInit5 : ∀ i ∈ iInit5, Good i := by
  unfold iInit5
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainInit5 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iInit5 s) → Q (runI iInit5 s)) :
    chain Q iInit5 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iInit5 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iInit5
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachInit5 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12352) (hal : s.spAligned = true)
    (h : (runI iInit5 s).status = .Running →
      (runI iInit5 s).pc = pl.base + BitVec.ofNat 64 12936 →
      (P pl ex).CodeLoaded (runI iInit5 s).mem → (runI iInit5 s).sp = s.sp →
      Mono s.mem (runI iInit5 s).mem → Reach cpu (P pl ex) (runI iInit5 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sInit5 dInit5 gInit5 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainInit5 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw

/-! ## Operations not in `Ops.lean` -/

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK9Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5SubChain
/-! Generated by `gen.py`: segment `I5Sub`, function offsets 0x2c8 to 0x2cc of
`chacha20_poly1305_seal` (text offsets 0x3288 to 0x328c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5Sub : Slice 12936 wI5Sub := by unfold Slice wI5Sub; decide +kernel
theorem dI5Sub : wI5Sub.map decode = iI5Sub.map some := by decide +kernel
theorem gI5Sub : ∀ i ∈ iI5Sub, Good i := by
  unfold iI5Sub
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5Sub (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5Sub s) → Q (runI iI5Sub s)) :
    chain Q iI5Sub s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5Sub (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5Sub
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5Sub {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12936) (hal : s.spAligned = true)
    (h : (runI iI5Sub s).status = .Running →
      (runI iI5Sub s).pc = pl.base + BitVec.ofNat 64 12940 →
      (P pl ex).CodeLoaded (runI iI5Sub s).mem → (runI iI5Sub s).sp = s.sp →
      Mono s.mem (runI iI5Sub s).mem → Reach cpu (P pl ex) (runI iI5Sub s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5Sub dI5Sub gI5Sub (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5Sub s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5SubRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5Sub`
(function offsets 0x2c8 to 0x2cc of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5SubSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5Sub T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5Sub) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5Sub s) sym := T.run_agree run_eq.1 s

theorem out_x6 (s : State) : (runI iI5Sub s).regs.regs 6#5 =
    ((s.regs.regs 6#5) - ((0x001#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5] : List (BitVec 5))) :
    (runI iI5Sub s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5Sub s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5Sub s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iI5Sub s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5SubSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV1`
(function offsets 0x480 to 0x5a4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV1Seg.P<k>` (`iMainV1P<k>`, function offsets 0x480, 0x598); `MainV1Seg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

theorem iMainV1_parts : iMainV1 = iMainV1P1 ++ iMainV1P2 := by decide +kernel

theorem MainV1Seg.runI_parts (s : State) : runI iMainV1 s = runI iMainV1P2 (runI iMainV1P1 s) := by
  rw [iMainV1_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV1Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV1P1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV1P1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV1P1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainV1P1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iMainV1P1 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iMainV1P1 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iMainV1P1 s).vregs.regs 3#5 =
    (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v4 (s : State) : (runI iMainV1P1 s).vregs.regs 4#5 =
    (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainV1P1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iMainV1P1 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iMainV1P1 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iMainV1P1 s).vregs.regs 8#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v9 (s : State) : (runI iMainV1P1 s).vregs.regs 9#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainV1P1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iMainV1P1 s).vregs.regs 11#5 =
    (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iMainV1P1 s).vregs.regs 12#5 =
    (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iMainV1P1 s).vregs.regs 13#5 =
    (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV1P1 s).vregs.regs 14#5 =
    (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainV1P1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iMainV1P1 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))) (.add4s (.add4s (.v 1#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 1#5) (.v 6#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iMainV1P1 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))) (.add4s (.add4s (.v 2#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 2#5) (.v 7#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iMainV1P1 s).vregs.regs 18#5 =
    (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))) (.add4s (.add4s (.v 3#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 3#5) (.v 8#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV1P1 s).vregs.regs 19#5 =
    (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV1P1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5))) :
    (runI iMainV1P1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV1P1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV1Seg.P1

namespace AeadNoLeaksK9Kern.MainV1Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV1P2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV1P2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV1P2 s) sym := T.run_agree run_eq.1 s

theorem out_v9 (s : State) : (runI iMainV1P2 s).vregs.regs 9#5 =
    (ext16 (s.vregs.regs 9#5) (s.vregs.regs 9#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.ext16 (.v 9#5) (.v 9#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV1P2 s).vregs.regs 14#5 =
    (ext16 (s.vregs.regs 14#5) (s.vregs.regs 14#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.ext16 (.v 14#5) (.v 14#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV1P2 s).vregs.regs 19#5 =
    (ext16 (s.vregs.regs 19#5) (s.vregs.regs 19#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.ext16 (.v 19#5) (.v 19#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV1P2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[9#5, 14#5, 19#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([9#5, 14#5, 19#5] : List (BitVec 5))) :
    (runI iMainV1P2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV1P2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV1Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.MainV2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainV2`
(function offsets 0x61c to 0x740 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 2 parts `MainV2Seg.P<k>` (`iMainV2P<k>`, function offsets 0x61c, 0x734); `MainV2Seg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw

theorem iMainV2_parts : iMainV2 = iMainV2P1 ++ iMainV2P2 := by decide +kernel

theorem MainV2Seg.runI_parts (s : State) : runI iMainV2 s = runI iMainV2P2 (runI iMainV2P1 s) := by
  rw [iMainV2_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK9Kern

namespace AeadNoLeaksK9Kern.MainV2Seg.P1
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV2P1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV2P1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV2P1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainV2P1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iMainV2P1 s).vregs.regs 1#5 =
    (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iMainV2P1 s).vregs.regs 2#5 =
    (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iMainV2P1 s).vregs.regs 3#5 =
    (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v4 (s : State) : (runI iMainV2P1 s).vregs.regs 4#5 =
    (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainV2P1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))) (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iMainV2P1 s).vregs.regs 6#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))) (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iMainV2P1 s).vregs.regs 7#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))) (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iMainV2P1 s).vregs.regs 8#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v9 (s : State) : (runI iMainV2P1 s).vregs.regs 9#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))) (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainV2P1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5))))) (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iMainV2P1 s).vregs.regs 11#5 =
    (add4s (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iMainV2P1 s).vregs.regs 12#5 =
    (add4s (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5))))) (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iMainV2P1 s).vregs.regs 13#5 =
    (add4s (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV2P1 s).vregs.regs 14#5 =
    (add4s (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5))))) (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainV2P1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))) ^^^ (add4s (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)) (sli4s 12 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))) (ushr4s 20 ((s.vregs.regs 7#5) ^^^ (add4s (s.vregs.regs 13#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 1#5) (s.vregs.regs 7#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))) (.add4s (.add4s (.v 1#5) (.v 7#5)) (.sli4s 12 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))) (.ushr4s 20 (.xor (.v 7#5) (.add4s (.v 13#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 1#5) (.v 7#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iMainV2P1 s).vregs.regs 16#5 =
    (tbl1 ((rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))) ^^^ (add4s (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)) (sli4s 12 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))) (ushr4s 20 ((s.vregs.regs 8#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 16#5) ^^^ (add4s (s.vregs.regs 2#5) (s.vregs.regs 8#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))) (.add4s (.add4s (.v 2#5) (.v 8#5)) (.sli4s 12 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))) (.ushr4s 20 (.xor (.v 8#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 16#5) (.add4s (.v 2#5) (.v 8#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iMainV2P1 s).vregs.regs 17#5 =
    (tbl1 ((rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 11#5) (rev32h ((s.vregs.regs 17#5) ^^^ (add4s (s.vregs.regs 3#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))) (.add4s (.add4s (.v 3#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 11#5) (.rev32h (.xor (.v 17#5) (.add4s (.v 3#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iMainV2P1 s).vregs.regs 18#5 =
    (tbl1 ((rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)) (sli4s 12 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))) (ushr4s 20 ((s.vregs.regs 6#5) ^^^ (add4s (s.vregs.regs 12#5) (rev32h ((s.vregs.regs 18#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 6#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))) (.add4s (.add4s (.v 0#5) (.v 6#5)) (.sli4s 12 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))) (.ushr4s 20 (.xor (.v 6#5) (.add4s (.v 12#5) (.rev32h (.xor (.v 18#5) (.add4s (.v 0#5) (.v 6#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV2P1 s).vregs.regs 19#5 =
    (tbl1 ((rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))) ^^^ (add4s (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)) (sli4s 12 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))) (ushr4s 20 ((s.vregs.regs 9#5) ^^^ (add4s (s.vregs.regs 14#5) (rev32h ((s.vregs.regs 19#5) ^^^ (add4s (s.vregs.regs 4#5) (s.vregs.regs 9#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))) (.add4s (.add4s (.v 4#5) (.v 9#5)) (.sli4s 12 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))) (.ushr4s 20 (.xor (.v 9#5) (.add4s (.v 14#5) (.rev32h (.xor (.v 19#5) (.add4s (.v 4#5) (.v 9#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV2P1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5))) :
    (runI iMainV2P1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV2P1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV2Seg.P1

namespace AeadNoLeaksK9Kern.MainV2Seg.P2
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iMainV2P2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainV2P2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainV2P2 s) sym := T.run_agree run_eq.1 s

theorem out_v9 (s : State) : (runI iMainV2P2 s).vregs.regs 9#5 =
    (ext16 (s.vregs.regs 9#5) (s.vregs.regs 9#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.ext16 (.v 9#5) (.v 9#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainV2P2 s).vregs.regs 14#5 =
    (ext16 (s.vregs.regs 14#5) (s.vregs.regs 14#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.ext16 (.v 14#5) (.v 14#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainV2P2 s).vregs.regs 19#5 =
    (ext16 (s.vregs.regs 19#5) (s.vregs.regs 19#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.ext16 (.v 19#5) (.v 19#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainV2P2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[9#5, 14#5, 19#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([9#5, 14#5, 19#5] : List (BitVec 5))) :
    (runI iMainV2P2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainV2P2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.MainV2Seg.P2
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainRound
/-! # The seal main loop's double round on five blocks (offsets 0x480–0x5a4 and 0x61c–0x740)

The column half `MainV1` and the diagonal half `MainV2` (a Poly1305 block runs between them, on
general registers only): the four vertical blocks get `vdbl`, the horizontal fifth block `dblH`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem mainRound (s t : State) (h26 : s.vregs.regs 26#5 = rol8C)
    (ht : t.vregs = (runI iMainV1 s).vregs) :
    vlist (runI iMainV2 t) = vdbl (vlist s) ∧ hrow (runI iMainV2 t) = dblH (hrow s) := by
  have tv : ∀ k, t.vregs.regs k = (runI iMainV1 s).vregs.regs k := fun k => by rw [ht]
  have a26 : (runI iMainV1P1 s).vregs.regs 26#5 = s.vregs.regs 26#5 := MainV1Seg.P1.v_keep s _ (by decide)
  have b26 : (runI iMainV2P1 t).vregs.regs 26#5 = t.vregs.regs 26#5 := MainV2Seg.P1.v_keep t _ (by decide)
  have a2 : ∀ k, k ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      (runI iMainV1P2 (runI iMainV1P1 s)).vregs.regs k = (runI iMainV1P1 s).vregs.regs k :=
    fun k hk => MainV1Seg.P2.v_keep _ k hk
  have b2 : ∀ k, k ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) →
      (runI iMainV2P2 (runI iMainV2P1 t)).vregs.regs k = (runI iMainV2P1 t).vregs.regs k :=
    fun k hk => MainV2Seg.P2.v_keep _ k hk
  have t26 : t.vregs.regs 26#5 = rol8C := by
    rw [tv, MainV1Seg.runI_parts, a2 _ (by decide), a26, h26]
  simp only [vlist, hrow, MainV2Seg.runI_parts, MainV2Seg.P2.out_v9, MainV2Seg.P2.out_v14, MainV2Seg.P2.out_v19,
    b2 0#5 (by decide), b2 1#5 (by decide), b2 2#5 (by decide), b2 3#5 (by decide), b2 4#5 (by decide),
    b2 5#5 (by decide), b2 6#5 (by decide), b2 7#5 (by decide), b2 8#5 (by decide),
    b2 10#5 (by decide), b2 11#5 (by decide), b2 12#5 (by decide), b2 13#5 (by decide),
    b2 15#5 (by decide), b2 16#5 (by decide), b2 17#5 (by decide), b2 18#5 (by decide),
    MainV2Seg.P1.out_v0, MainV2Seg.P1.out_v1, MainV2Seg.P1.out_v2, MainV2Seg.P1.out_v3, MainV2Seg.P1.out_v4,
    MainV2Seg.P1.out_v5, MainV2Seg.P1.out_v6, MainV2Seg.P1.out_v7, MainV2Seg.P1.out_v8, MainV2Seg.P1.out_v9,
    MainV2Seg.P1.out_v10, MainV2Seg.P1.out_v11, MainV2Seg.P1.out_v12, MainV2Seg.P1.out_v13, MainV2Seg.P1.out_v14,
    MainV2Seg.P1.out_v15, MainV2Seg.P1.out_v16, MainV2Seg.P1.out_v17, MainV2Seg.P1.out_v18, MainV2Seg.P1.out_v19,
    t26, tv, MainV1Seg.runI_parts, MainV1Seg.P2.out_v9, MainV1Seg.P2.out_v14, MainV1Seg.P2.out_v19,
    a2 0#5 (by decide), a2 1#5 (by decide), a2 2#5 (by decide), a2 3#5 (by decide), a2 4#5 (by decide),
    a2 5#5 (by decide), a2 6#5 (by decide), a2 7#5 (by decide), a2 8#5 (by decide),
    a2 10#5 (by decide), a2 11#5 (by decide), a2 12#5 (by decide), a2 13#5 (by decide),
    a2 15#5 (by decide), a2 16#5 (by decide), a2 17#5 (by decide), a2 18#5 (by decide),
    MainV1Seg.P1.out_v0, MainV1Seg.P1.out_v1, MainV1Seg.P1.out_v2, MainV1Seg.P1.out_v3, MainV1Seg.P1.out_v4,
    MainV1Seg.P1.out_v5, MainV1Seg.P1.out_v6, MainV1Seg.P1.out_v7, MainV1Seg.P1.out_v8, MainV1Seg.P1.out_v9,
    MainV1Seg.P1.out_v10, MainV1Seg.P1.out_v11, MainV1Seg.P1.out_v12, MainV1Seg.P1.out_v13, MainV1Seg.P1.out_v14,
    MainV1Seg.P1.out_v15, MainV1Seg.P1.out_v16, MainV1Seg.P1.out_v17, MainV1Seg.P1.out_v18, MainV1Seg.P1.out_v19,
    h26]
  simp only [vdbl, qr4, dblH, qrH, List.getElem!_cons_succ, List.getElem!_cons_zero]
  all_goals first | trivial | rfl | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨trivial, trivial⟩ | exact ⟨rfl, rfl⟩

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailLib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the seal kernel

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.TB

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

end hyp

/-! ## Permissions -/

/-! ## Values -/

/-! ## The ciphertext 16 bytes at a time -/

/-! ## One Poly1305 block on the registers -/

/-! ## `poly_mul` fetched at a text offset -/

/-! ## Memory at the labels -/

/-! ## Chained Poly1305 blocks and `poly_mul` as a step -/

/-! ## 64 bytes at a time -/

end AeadNoLeaksK9S.TB
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainMath
/-! # Seal main loop: the ChaCha20 states of the five blocks, row vectors, keystream slots

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem stB_eq (c : Ctx) (b : Nat) :
    stB c b = [C0, C1, C2, C3, kw c 0, kw c 1, kw c 2, kw c 3, kw c 4, kw c 5, kw c 6, kw c 7,
      BitVec.ofNat 32 b, nw c 0, nw c 1, nw c 2] := by
  simp [stB, initState, constants, leWords, List.range, List.range.loop, kw, nw, C0, C1, C2, C3]

theorem stB_length (c : Ctx) (b : Nat) : (stB c b).length = 16 := by rw [stB_eq]; rfl

/-! ## Rows as four lanes -/

/-! ## Slots -/

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainLoop
/-! # Seal main loop: the rounds loop (`0x480–0x7c4`)

One pass of `0x480–0x744`: the column half (`MainV1`), a Poly1305 block (`MainPA`, `poly_mul`), the
diagonal half (`MainV2`), `subs x6, x6, #1; b.ge 0x480` (signed); on fall-through one more block
(`MainPB`, `poly_mul`) and `subs x7, x7, #1; b.gt 0x480`. By induction on the remaining double rounds
`Bod e6 e7`, the loop reaches `0x7c8` with ten double rounds done and the pass's `H` blocks hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem hi_notin (i : BitVec 5) (h : 21 ≤ i.toNat) :
    i ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5,
      18#5, 19#5, 20#5] : List (BitVec 5)) := by
  have : ∀ j : BitVec 5, 21 ≤ j.toNat → j ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5,
      12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5] : List (BitVec 5)) := by decide
  exact this i h

theorem notin3 (i : BitVec 5) (h : 21 ≤ i.toNat) : i ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) := by
  have : ∀ j : BitVec 5, 21 ≤ j.toNat → j ∉ ([9#5, 14#5, 19#5] : List (BitVec 5)) := by decide
  exact this i h

theorem v1_x (s : State) (i : BitVec 5) : (runI iMainV1 s).regs.regs i = s.regs.regs i := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.x_keep _ _ (by simp), MainV1Seg.P1.x_keep _ _ (by simp)]
theorem v1_v (s : State) (i : BitVec 5) (h : 21 ≤ i.toNat) :
    (runI iMainV1 s).vregs.regs i = s.vregs.regs i := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.v_keep _ _ (notin3 i h), MainV1Seg.P1.v_keep _ _ (hi_notin i h)]
theorem v1_m (s : State) : (runI iMainV1 s).mem = s.mem := by
  rw [MainV1Seg.runI_parts, MainV1Seg.P2.out_mem, MainV1Seg.P1.out_mem]
theorem v2_x (s : State) (i : BitVec 5) : (runI iMainV2 s).regs.regs i = s.regs.regs i := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.x_keep _ _ (by simp), MainV2Seg.P1.x_keep _ _ (by simp)]
theorem v2_v (s : State) (i : BitVec 5) (h : 21 ≤ i.toNat) :
    (runI iMainV2 s).vregs.regs i = s.vregs.regs i := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.v_keep _ _ (notin3 i h), MainV2Seg.P1.v_keep _ _ (hi_notin i h)]
theorem v2_m (s : State) : (runI iMainV2 s).mem = s.mem := by
  rw [MainV2Seg.runI_parts, MainV2Seg.P2.out_mem, MainV2Seg.P1.out_mem]

theorem vlist_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : vlist s' = vlist s := by
  simp only [vlist, h]
theorem hrow_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : hrow s' = hrow s := by
  simp only [hrow, h]

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.T16Lib
/-! # Helpers for the last partial block of the seal kernel (`0xc4c–0xd4c`)

Byte lanes of `ext #15` (rotate up), `ins b[0]`, `ext #1` (rotate down), `and`, `umov w, b[0]`,
`ldrb` as byte lists (copied from the open kernel's `T16Math`), the gather step, the masked
keystream, the last ciphertext bytes, branch fetches and conditions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.S16

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Byte lanes -/

/-! ## The gather step and the mask -/

/-! ## The keystream and the last ciphertext bytes -/

/-! ## Branches and conditions -/

theorem sub1_ofNat (a : Nat) (ha : 1 ≤ a) (ha' : a < 2 ^ 38) :
    BitVec.ofNat 64 a - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide]
  omega

/-! ## Frame facts -/

end AeadNoLeaksK9S.S16
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Loop
/-! # The ≤128-byte path's rounds loop (`0xf8c–0x1128`, `b.hi 0xf8c`)

Ten passes of `Ks128R` (a double round on each of the three horizontal blocks and
`subs x6, x6, #1`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem pcq (b : BitVec 64) (a a' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 a + off = BitVec.ofNat 64 a') :
    b + BitVec.ofNat 64 a + off = b + BitVec.ofNat 64 a' := by rw [BitVec.add_assoc, h]

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5Loop
/-! # The >128-byte set-up path: the rounds loop (`0x80–0x2cc`, `b.hi 0x80`)

Ten passes of `Init5` (one double round on the four vertical blocks 1–4 and on the horizontal
block 0; the same instructions as the main loop's `MainV1 ++ MainV2`) and `subs x6, x6, #1`
(`I5Sub`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)
open AeadNoLeaksK9S.ML (vlist hrow stB stB_length)

theorem init5_eq : iInit5 = iMainV1 ++ iMainV2 := by decide +kernel

theorem runI_append (a b : List Instr) (s : State) : runI (a ++ b) s = runI b (runI a s) := by
  unfold runI; rw [List.foldl_append]

theorem round5 (s : State) (h26 : s.vregs.regs 26#5 = rol8C) :
    vlist (runI iInit5 s) = vdbl (vlist s) ∧ hrow (runI iInit5 s) = dblH (hrow s) := by
  rw [init5_eq, runI_append]
  exact ML.mainRound s (runI iMainV1 s) h26 rfl

theorem i5_x (s : State) (i : BitVec 5) : (runI iInit5 s).regs.regs i = s.regs.regs i := by
  rw [init5_eq, runI_append, ML.v2_x, ML.v1_x]

theorem i5_v (s : State) (i : BitVec 5) (h : 21 ≤ i.toNat) : (runI iInit5 s).vregs.regs i = s.vregs.regs i := by
  rw [init5_eq, runI_append, ML.v2_v _ _ h, ML.v1_v _ _ h]

theorem i5_m (s : State) : (runI iInit5 s).mem = s.mem := by
  rw [init5_eq, runI_append, ML.v2_m, ML.v1_m]

theorem sBrHi : Slice 12940 [0x54ffeda8#32] := by unfold Slice; decide +kernel

theorem fBrHi {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 12940) = some (.bCond .HI 0xfffffffffffffdb4#64) :=
  fetch1 hP sBrHi (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem rstep (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, LInv c s1 0x2d0 10 s → Reach c.cpu c.p s Q) (d : Nat) (s : State) (hd : d < 10)
    (hi : LInv c s1 0x80 d s)
    (ih : d + 1 < 10 → ∀ s', LInv c s1 0x80 (d + 1) s' → Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p s Q := by
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have hals : s.spAligned = true := by
    have : s.spAligned = s1.spAligned := by simp [State.spAligned, hi.sp]
    rw [this]; exact hal
  refine reachInit5 hP s _ hi.run hi.cl (by rw [hi.pc]; rfl) hals ?_
  intro hrun hpc hcl hsp _
  have h26' : s.vregs.regs 26#5 = rol8C := by rw [hi.vk _ (by decide)]; exact h26
  obtain ⟨e1, e2⟩ := round5 s h26'
  have l := fun b => stB_length c b
  have vl1 : vlist (runI iInit5 s) = cols (rounds (d + 1) (stB c 1)) (rounds (d + 1) (stB c 2))
      (rounds (d + 1) (stB c 3)) (rounds (d + 1) (stB c 4)) := by
    rw [e1, hi.vl, vdbl_cols _ _ _ _ (by rw [rounds_length, l 1]) (by rw [rounds_length, l 2])
      (by rw [rounds_length, l 3]) (by rw [rounds_length, l 4]), rounds_succ, rounds_succ, rounds_succ,
      rounds_succ]
  have hr1 : hrow (runI iInit5 s) = rows (rounds (d + 1) (stB c 0)) := by
    rw [e2, hi.hr, dblH_rows _ (by rw [rounds_length, l 0]), rounds_succ]
  have als : (runI iInit5 s).spAligned = true := by
    have : (runI iInit5 s).spAligned = s.spAligned := by simp [State.spAligned, hsp]
    rw [this]; exact hals
  generalize ht0 : runI iInit5 s = t0 at hrun hpc hcl hsp vl1 hr1 als
  have t0x : ∀ i, t0.regs.regs i = s.regs.regs i := fun i => by rw [← ht0, i5_x]
  have t0v : ∀ i : BitVec 5, 21 ≤ i.toNat → t0.vregs.regs i = s.vregs.regs i := fun i h => by
    rw [← ht0, i5_v _ _ h]
  have t0m : t0.mem = s.mem := by rw [← ht0, i5_m]
  refine reachI5Sub hP t0 _ hrun hcl hpc als ?_
  intro hrun' hpc' hcl' hsp' _
  have hx6 : (runI iI5Sub t0).regs.regs 6#5 = BitVec.ofNat 64 (10 - (d + 1)) := by
    rw [I5SubSeg.out_x6, t0x, hi.x6, S16.sub1_ofNat _ (by omega) (by omega)]; congr 1
  have hcond : ConditionHolds .HI (runI iI5Sub t0).pstate = decide (d + 1 < 10) := by
    rw [I5SubSeg.out_flags, t0x, hi.x6, hi_cmp]
    simp only [BitVec.toNat_ofNat]
    rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_decide]; omega
  have kx : ∀ i : BitVec 5, i ≠ 6#5 → (runI iI5Sub t0).regs.regs i = s1.regs.regs i :=
    fun i h => by
      rw [I5SubSeg.x_keep _ _ (by simpa using h), t0x]; exact hi.xk i h
  have kv : ∀ i : BitVec 5, 21 ≤ i.toNat → (runI iI5Sub t0).vregs.regs i = s1.vregs.regs i :=
    fun i h => by rw [I5SubSeg.v_keep _ _ (by simp), t0v _ h]; exact hi.vk i h
  have kvl : vlist (runI iI5Sub t0) = vlist t0 :=
    ML.vlist_congr fun i => I5SubSeg.v_keep _ _ (by simp)
  have khr : hrow (runI iI5Sub t0) = hrow t0 :=
    ML.hrow_congr fun i => I5SubSeg.v_keep _ _ (by simp)
  have km : (runI iI5Sub t0).mem = s1.mem := by rw [I5SubSeg.out_mem, t0m]; exact hi.mem
  have ksp : (runI iI5Sub t0).sp = s1.sp := by rw [hsp', hsp]; exact hi.sp
  refine reach_bcond hrun' (by rw [hpc']; exact fBrHi hP hcl') ?_
  rw [hcond]
  rw [← kvl] at vl1
  rw [← khr] at hr1
  generalize runI iI5Sub t0 = t at *
  have mk : ∀ (o : Nat) (q : BitVec 64), q = c.pcAt o → LInv c s1 o (d + 1) { t with pc := q } :=
    fun o q hq => ⟨hrun', hcl', hq, ksp, hx6, kx, kv, km, vl1, hr1⟩
  by_cases hlt : d + 1 < 10
  · rw [decide_eq_true hlt, if_pos rfl]
    exact ih hlt _ (mk 0x80 (t.pc + 0xfffffffffffffdb4#64) (by rw [hpc']; exact Q128.pcq _ _ _ _ (by decide)))
  · rw [decide_eq_false hlt]
    simp only [Bool.false_eq_true, if_false]
    have h10 : d + 1 = 10 := by omega
    have := mk 0x2d0 (t.pc + 4#64) (by rw [hpc']; exact Q128.pcq _ _ _ _ (by decide))
    rw [h10] at this
    exact hx _ this

theorem loop_oai (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, LInv c s1 0x2d0 10 s → Reach c.cpu c.p s Q) :
    ∀ s, LInv c s1 0x80 0 s → Reach c.cpu c.p s Q := by
  have main : ∀ e d s, 10 - d ≤ e + 1 → d < 10 → LInv c s1 0x80 d s → Reach c.cpu c.p s Q := by
    intro e
    induction e with
    | zero => intro d s he hd hi; exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h => absurd h (by omega))
    | succ e ih =>
      intro d s he hd hi
      exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h s' hi' => ih (d + 1) s' (by omega) h hi')
  intro s hi
  exact main 9 0 s (by omega) (by omega) hi

end AeadNoLeaksK9S.I5
end

theorem solution : type_of% @AeadNoLeaksK9S.I5.loop_oai := @AeadNoLeaksK9S.I5.loop_oai
