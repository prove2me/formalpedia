-- Prove2me | solution 1 for AesGcmDebianAll.Bs.KC.body_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:46.644891+00:00
-- url     : https://prove2.me/submissions/6f90786c-5caa-4f0d-9730-a1adb0d6a5c4

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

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

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

/-- A store to writable memory keeps the code loaded. -/
theorem codeLoaded_of {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hc : ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a) : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1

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
-- module Solutions.AesGcmDebianAllBsC.Fw.Reloc
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

/-! ## GOT accesses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Vec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_st1_4_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 64 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 4 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 64#64)) sp ps
        ((((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))).write128
          (r n + 16#64 + 16#64) (v (t + 1#5 + 1#5))).write128 (r n + 16#64 + 16#64 + 16#64)
          (v (t + 1#5 + 1#5 + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Ops
/-! # `_bsaes_encrypt8_alt`: the vector instructions compute `VOp.run`

`lift V` is the register file `V : Nat → BitVec 128` as the machine's `BitVec 5 → BitVec 128`.
`tr i` translates a decoded vector instruction of the bit-sliced code into a `VOp`; `ex_tr` says
the instruction's execution is `VOp.run` on the lifted register file, with `pc + 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Lane computations -/


/-! ## Execution of each shape -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (v n ^^^ v m')) := by
  simp [execInstWithSvc]

theorem ex_tbl (rm rn rd : BitVec 5) :
    execInstWithSvc svc (.simdTbl true rm 0#2 false rn rd) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v rd (vtbl (v rn) (v rm))) := by
  simp only [execInstWithSvc, mkS_readV, mkS_writeV, mkS_advancePC]
  congr 3
  simp only [if_true, Bool.false_eq_true, if_false, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add,
    Nat.mul_one]
  congr 2
  funext i acc
  congr 3
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h]; simp
  · rfl

end exec


end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Seg
/-! # `_bsaes_encrypt8_alt`: the segments as `Reach` steps -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## The scalar and load instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1]

end exec

theorem Rd.at {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (k len : Nat) (hk : k + len ≤ n) :
    m.canRead (b + BitVec.ofNat 64 k) len = true := h k len hk

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Loop
/-! # `_bsaes_encrypt8_alt`: the round loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Arithmetic and flags -/

theorem sub1 (a : Nat) (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : a - 1 < 2 ^ 64)]
  omega

/-! ## Environments -/

/-! ## The model's states at the loop's exit test -/

/-! ## The loop -/

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCOps
/-! # `_bsaes_key_convert`: step lemmas for the instruction shapes `_bsaes_encrypt8_alt` lacks

`REV32 Vd.16B` (`rv32`), `CMTST Vd.16B` (`vcmtst`), `STR Qt, [Xn], #off` and `CBNZ Xt`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## `REV32` -/

/-! ## `CMTST` -/

set_option maxHeartbeats 4000000 in
/-- `zipSimdLanes` on bytes assembles the low bytes of the lane results. -/
theorem zip8 (x y : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 8 x y f = vOfBytes ((List.range 16).map fun k =>
      (f ((x >>> (k * 8)) &&& 255#128) ((y >>> (k * 8)) &&& 255#128) &&& 255#128).setWidth 8) := by
  simp [zipSimdLanes, List.range', vOfBytes, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp

theorem low8_eq (x : BitVec 128) (k : Nat) :
    (x >>> (k * 8)) &&& 255#128 = (x.extractLsb' (8 * k) 8).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : (255#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := by decide
  rw [e]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb']
  by_cases h : i < 8
  · simp [h, Nat.mul_comm, Nat.add_comm, Bool.and_comm]
  · simp [h]

theorem cmtst_byte (x y : BitVec 128) (k : Nat) :
    ((if (x >>> (k * 8)) &&& 255#128 &&& ((y >>> (k * 8)) &&& 255#128) = 0#128 then 0#128
      else 255#128) &&& 255#128).setWidth 8 =
      if (x.extractLsb' (8 * k) 8 &&& y.extractLsb' (8 * k) 8) = 0#8 then 0#8 else 0xff#8 := by
  rw [low8_eq, low8_eq, ← BitVec.setWidth_and]
  generalize x.extractLsb' (8 * k) 8 &&& y.extractLsb' (8 * k) 8 = z
  by_cases hz : z = 0#8
  · subst hz; decide
  · have : z.setWidth 128 ≠ 0#128 := by
      intro e; apply hz
      have := congrArg (BitVec.setWidth 8) e
      simpa using this
    rw [if_neg this, if_neg hz]; decide

theorem cmtst_eq (x y : BitVec 128) :
    zipSimdLanes true 8 x y (fun a b => if a &&& b = 0#128 then 0#128 else 255#128) = vcmtst x y := by
  rw [zip8, vcmtst]
  congr 1
  apply List.map_congr_left
  intro k _
  exact cmtst_byte x y k

/-! ## Execution -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmtst (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 m' 0x11#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vcmtst (v n) (v m'))) := by
  simp [execInstWithSvc]
  rw [cmtst_eq]

end exec

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCCode
/-! # `_bsaes_key_convert`: the code (text offset 0x125a0 = 75168, 39 words) and its relocations

The function is `libcrypto-lib-bsaes-armv8.o` offsets 0xca0-0xd38; that object's text sits at
0x11900 of the library's text block, so the entry is `pl.base + 75168`. Instruction `k` is at
`A pl k`. Words 0-1 (`adrp x11; add x11`, `.rodata+0x70`) and 36-37 (`.rodata+0x60`) are
relocated against `_bsaes_consts`, the bit-sliced code's `.rodata` (`bsRo pl`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem words_length : words.length = 39 := by unfold words; rfl

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nrel1 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F + 8 ∨ F + 144 ≤ r.off)) = true := by decide +kernel

theorem nrel2 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F + 152 ∨ F + 156 ≤ r.off)) = true := by decide +kernel

theorem A4 {pl : Placement} (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : (2 ≤ k ∧ k ≤ 35) ∨ k = 38) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (A pl k) = some ins := by
  have hlen := words_length
  have hk' : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  have hr : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none := by
    rcases hk with hk | hk
    · exact relocAt_none_of_range (len := 136) (F := F + 8) (by simpa [Nat.add_assoc] using nrel1)
        (by omega) (by omega)
    · exact relocAt_none_of_range (len := 4) (F := F + 152) (by simpa [Nat.add_assoc] using nrel2)
        (by omega) (by omega)
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩ hr hd

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : (2 ≤ k ∧ k ≤ 35) ∨ k = 38)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m v) Q :=
  Reach.step hrun (ft hE hC k hk ins hd) he h hg

end

/-! ## The `adrp`/`add` pairs against `_bsaes_consts` -/

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Plain.PEnds
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

/-! ## Bytes -/

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]


/-! ## Entry -/

/-! ## Prologue -/

/-! ## Epilogue -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllBsC.Plain.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem wb_cells (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (∀ j, j < 16 * n → b ≠ a + BitVec.ofNat 64 j) →
      (writeBlocks m a f n).cells b = m.cells b
  | 0, _ => rfl
  | n + 1, h => by
    show (Memory.write128 _ _ _).cells b = _
    rw [w128_cells, wb_cells m a b f n (fun j hj => h j (by omega))]
    intro j hj
    rw [add_add_ofNat]; exact h _ (by omega)

theorem wb_perm (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (writeBlocks m a f n).perm b = m.perm b
  | 0 => rfl
  | n + 1 => by
    show (Memory.write128 _ _ _).perm b = _
    rw [w128_perm, wb_perm m a b f n]

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

theorem wb_in (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, 16 * n ≤ 2 ^ 64 → ∀ i j, i < n → j < 16 →
      (writeBlocks m a f n).read8 (a + BitVec.ofNat 64 (16 * i + j)) = (f i).extractLsb' (8 * j) 8 ∧
      (writeBlocks m a f n).isLazyFree (a + BitVec.ofNat 64 (16 * i + j)) = false
  | 0, _, _, _, hi', _ => by omega
  | n + 1, hn, i, j, hi', hj => by
    show (Memory.write128 _ _ _).read8 _ = _ ∧ (Memory.write128 _ _ _).isLazyFree _ = false
    by_cases h : i = n
    · subst h
      have := w128_in (writeBlocks m a f i) (a + BitVec.ofNat 64 (16 * i)) (f i) j hj
      rwa [add_add_ofNat] at this
    · have c : (Memory.write128 (writeBlocks m a f n) (a + BitVec.ofNat 64 (16 * n)) (f n)).cells
          (a + BitVec.ofNat 64 (16 * i + j)) =
          (writeBlocks m a f n).cells (a + BitVec.ofNat 64 (16 * i + j)) := by
        refine w128_cells _ _ _ _ fun t ht => ?_
        rw [add_add_ofNat]
        exact off_ne a (by omega) (by omega) (by omega)
      rw [read8_cells c, lazy_cells c]
      exact wb_in m a f n (by omega) i j (by omega) hj

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCMem
/-! # `_bsaes_key_convert`: memory facts and the read-only constants

* the stores of the function are `AesGcmPlain.writeBlocks` of consecutive 16-byte blocks;
* permissions, `lazyFree` bits and so `canRead`/`canWrite` are unchanged by them (the stored area
  is readable, so it was not `lazyFree`);
* the reads of `_bsaes_consts` (`bsRo pl`) that the function and its caller make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks wb_in wb_cells wb_perm ext_bytes16 lazy_cells read8_cells)

/-! ## Permissions -/

section
variable {m m' : Memory}

theorem allPerm_congr (hp : ∀ a, m'.perm a = m.perm a) (f : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m'.allPerm f a n = m.allPerm f a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Memory.allPerm, hp, allPerm_congr hp f n]

theorem allNoLazy_congr (hl : ∀ a, m'.isLazyFree a = m.isLazyFree a) :
    ∀ (n : Nat) (a : BitVec 64), m'.allNoLazyFree a n = m.allNoLazyFree a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Memory.allNoLazyFree, hl, allNoLazy_congr hl n]

theorem canRead_congr (hp : ∀ a, m'.perm a = m.perm a) (hl : ∀ a, m'.isLazyFree a = m.isLazyFree a)
    (a : BitVec 64) (n : Nat) : m'.canRead a n = m.canRead a n := by
  simp only [Memory.canRead, allPerm_congr hp, allNoLazy_congr hl]

theorem canWrite_congr (hp : ∀ a, m'.perm a = m.perm a) (a : BitVec 64) (n : Nat) :
    m'.canWrite a n = m.canWrite a n := by
  simp only [Memory.canWrite, allPerm_congr hp]

theorem lazy_of_canRead {a : BitVec 64} (h : m.canRead a 1 = true) : m.isLazyFree a = false := by
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  exact h.2.1

theorem not_rx_of_canWrite {a : BitVec 64} (h : m.canWrite a 1 = true) : m.perm a ≠ some Perm.rx := by
  intro e
  simp only [Memory.canWrite, Memory.allPerm, e, Bool.and_eq_true] at h
  exact absurd h.1 (by decide)

end

/-! ## Blocks of stores -/

theorem addr16 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 16#64 = a + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, pc_add]
  congr 2

theorem wb_four (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) (n : Nat) (b : BitVec 64)
    (hb : b = a + BitVec.ofNat 64 (16 * n)) :
    ((((writeBlocks m a f n).write128 b (f n)).write128 (b + 16#64) (f (n + 1))).write128
      (b + 16#64 + 16#64) (f (n + 2))).write128 (b + 16#64 + 16#64 + 16#64) (f (n + 3)) =
      writeBlocks m a f (n + 4) := by
  subst hb
  rw [addr16, addr16, addr16]
  rfl

/-- Cells outside the stored blocks are unchanged. -/
theorem wb_out (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) (n : Nat)
    (h : n * 16 ≤ (b - a).toNat) : (writeBlocks m a f n).cells b = m.cells b := by
  refine wb_cells m a b f n fun j hj e => ?_
  subst e
  have : (a + BitVec.ofNat 64 j - a).toNat = j % 2 ^ 64 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp
  rw [this] at h
  have : j < 2 ^ 64 ∨ 2 ^ 64 ≤ j := by omega
  rcases this with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have := Nat.mod_lt j (show 2 ^ 64 > 0 by omega)
    omega

theorem wb_lazy (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) (n : Nat) (hn : 16 * n ≤ 2 ^ 64)
    (hR : ∀ j, j < 16 * n → m.isLazyFree (a + BitVec.ofNat 64 j) = false) (b : BitVec 64) :
    (writeBlocks m a f n).isLazyFree b = m.isLazyFree b := by
  by_cases h : n * 16 ≤ (b - a).toNat
  · exact lazy_cells (wb_out m a b f n h)
  · have eb : b = a + BitVec.ofNat 64 (b - a).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hw := (wb_in m a f n hn ((b - a).toNat / 16) ((b - a).toNat % 16) (by omega) (by omega)).2
    rw [show 16 * ((b - a).toNat / 16) + (b - a).toNat % 16 = (b - a).toNat by omega, ← eb] at hw
    rw [hw, eb, hR _ (by omega)]

/-! ## `_bsaes_consts` -/

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCLoop
/-! # `_bsaes_key_convert`: the loop and the tail

The output area at `x17` is filled with 16-byte blocks: block `0` is `rv32 (C 0)`, block
`1 + 8 (i - 1) + j` is `kplane (C i) j` (`blk C`). After `k` passes of the loop the memory is
`writeBlocks m0 x17 (blk C) (1 + 8 k)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmPlain (writeBlocks wb_in wb_cells wb_perm ext_bytes16 lazy_cells read8_cells read128_congr)

theorem blk_pl (C : Nat → BitVec 128) (k j : Nat) (hj : j < 8) :
    blk C (1 + 8 * k + j) = kplane (C (k + 1)) j := by
  unfold blk
  rw [if_neg (by omega), show (1 + 8 * k + j - 1) / 8 = k by omega,
    show (1 + 8 * k + j - 1) % 8 = j by omega]

theorem upd_vk {v : BitVec 5 → BitVec 128} {j d : BitVec 5} (x : BitVec 128) (hj : vk j = true)
    (hd : vk d = false) : AesGcmAllFw.upd v d x j = v j :=
  upd_ne _ _ (fun e => by subst e; rw [hj] at hd; cases hd)

theorem upd_gk {r : BitVec 5 → BitVec 64} {j d : BitVec 5} (x : BitVec 64) (hj : gk j = true)
    (hd : gk d = false) : AesGcmAllFw.upd r d x j = r j :=
  upd_ne _ _ (fun e => by subst e; rw [hj] at hd; cases hd)

/-! ## The memory during the run -/

section mem
variable {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat} {C : Nat → BitVec 128}

theorem MI.perm (_h : MI m0 x9 x17 nr C) (n : Nat) (f : Nat → BitVec 128) (a : BitVec 64) :
    (writeBlocks m0 x17 f n).perm a = m0.perm a := wb_perm m0 x17 a f n

theorem MI.lazy (h : MI m0 x9 x17 nr C) (n : Nat) (hn : n ≤ 1 + 8 * (nr - 1)) (f : Nat → BitVec 128)
    (a : BitVec 64) : (writeBlocks m0 x17 f n).isLazyFree a = m0.isLazyFree a := by
  refine wb_lazy m0 x17 f n (by have := h.bound; omega) (fun j hj => ?_) a
  exact lazy_of_canRead (h.r17 j 1 (by omega))

theorem MI.canRead (h : MI m0 x9 x17 nr C) (n : Nat) (hn : n ≤ 1 + 8 * (nr - 1)) (f : Nat → BitVec 128)
    (a : BitVec 64) (len : Nat) :
    (writeBlocks m0 x17 f n).canRead a len = m0.canRead a len :=
  canRead_congr (h.perm n f) (h.lazy n hn f) a len

theorem MI.canWrite (h : MI m0 x9 x17 nr C) (n : Nat) (f : Nat → BitVec 128) (a : BitVec 64)
    (len : Nat) : (writeBlocks m0 x17 f n).canWrite a len = m0.canWrite a len :=
  canWrite_congr (h.perm n f) a len

theorem MI.keyRead (h : MI m0 x9 x17 nr C) (n : Nat) (hn : n ≤ 1 + 8 * (nr - 1))
    (f : Nat → BitVec 128) (i : Nat) (hi : i ≤ nr) :
    (writeBlocks m0 x17 f n).read128 (x9 + BitVec.ofNat 64 (16 * i)) = C i := by
  rw [← h.key i hi]
  refine read128_congr fun j hj => wb_cells m0 x17 _ f n fun t ht => ?_
  rw [add_add_ofNat]
  exact h.disj _ (by omega) t (by omega)

theorem MI.code (h : MI m0 x9 x17 nr C) {p : Program} (hC : p.CodeLoaded m0) (n : Nat)
    (hn : n ≤ 1 + 8 * (nr - 1)) (f : Nat → BitVec 128) : p.CodeLoaded (writeBlocks m0 x17 f n) := by
  refine codeLoaded_of hC fun a ha => wb_out m0 x17 a f n ?_
  by_contra hlt
  have hw := h.w17 (a - x17).toNat 1 (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hw
  exact not_rx_of_canWrite hw ha

end mem

theorem addr64 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 64#64 = a + BitVec.ofNat 64 (16 * (n + 4)) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, pc_add]
  congr 2

theorem addr128 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 128#64 = a + BitVec.ofNat 64 (16 * (n + 8)) := by
  rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, pc_add]
  congr 2

theorem sub1' (c : Nat) (h : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (c + 1) - (1#12).zeroExtend 64 = BitVec.ofNat 64 c := by
  rw [show (1#12).zeroExtend 64 = (1#64 : BitVec 64) from rfl, E8.sub1 (c + 1) (by omega) h]
  rfl

/-! ## The loop -/

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- The two `st1` of the loop: blocks `n … n + 7`. -/
theorem st8 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x17 : BitVec 64} {f : Nat → BitVec 128} {n : Nat}
    (hC : (P pl ex).CodeLoaded (writeBlocks m0 x17 f n))
    (hC' : (P pl ex).CodeLoaded (writeBlocks m0 x17 f (n + 4)))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (h17 : r 17#5 = x17 + BitVec.ofNat 64 (16 * n))
    (hw1 : (writeBlocks m0 x17 f n).canWrite (r 17#5) 64 = true)
    (hw2 : (writeBlocks m0 x17 f (n + 4)).canWrite (r 17#5 + 64#64) 64 = true)
    (hv0 : v 24#5 = f n) (hv1 : v 25#5 = f (n + 1)) (hv2 : v 26#5 = f (n + 2))
    (hv3 : v 27#5 = f (n + 3)) (hv4 : v 28#5 = f (n + 4)) (hv5 : v 29#5 = f (n + 5))
    (hv6 : v 30#5 = f (n + 6)) (hv7 : v 31#5 = f (n + 7))
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 34) (AesGcmAllFw.upd r 17#5 (r 17#5 + 128#64)) sp ps
      (writeBlocks m0 x17 f (n + 8)) v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 32) r sp ps (writeBlocks m0 x17 f n) v) Q := by
  refine go hE hrun hC (k := 32) (by omega) _ (by decide +kernel)
    (ex_st1_4_post 0#2 17#5 24#5 (by decide) hw1) ?_
  rw [A4]
  have e1 : (24#5 : BitVec 5) + 1#5 = 25#5 := rfl
  have e2 : (24#5 : BitVec 5) + 1#5 + 1#5 = 26#5 := rfl
  have e3 : (24#5 : BitVec 5) + 1#5 + 1#5 + 1#5 = 27#5 := rfl
  rw [e3, e2, e1, hv0, hv1, hv2, hv3, wb_four m0 x17 f n _ h17]
  refine go hE hrun hC' (k := 33) (by omega) _ (by decide +kernel)
    (ex_st1_4_post 0#2 17#5 28#5 (by decide) (by simp only [upd_apply, if_true]; exact hw2)) ?_
  rw [A4]
  have e4 : (28#5 : BitVec 5) + 1#5 = 29#5 := rfl
  have e5 : (28#5 : BitVec 5) + 1#5 + 1#5 = 30#5 := rfl
  have e6 : (28#5 : BitVec 5) + 1#5 + 1#5 + 1#5 = 31#5 := rfl
  simp only [upd_apply, if_true]
  rw [e6, e5, e4, hv4, hv5, hv6, hv7, wb_four m0 x17 f (n + 4) _ (by rw [h17, addr64]),
    upd_upd, BitVec.add_assoc]
  exact h

/-- One pass of the loop body, up to the `cbnz`. -/
theorem body_bs_oai (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas E8.fbits cpu) {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat}
    {C : Nat → BitVec 128} (hM : MI m0 x9 x17 nr C) (hC0 : (P pl ex).CodeLoaded m0)
    {sp : BitVec 64} {r0 : BitVec 5 → BitVec 64} {V0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (c k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (hk : k + c + 1 = nr - 1)
    (h9 : r 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 2))) (h10 : r 10#5 = BitVec.ofNat 64 (c + 1))
    (h17 : r 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * k)))
    (hr : ∀ j, gk j = true → r j = r0 j) (hv : VI V0 v (C (k + 1)))
    (hnext : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128),
      r' 9#5 = x9 + BitVec.ofNat 64 (16 * (k + 1 + 2)) → r' 10#5 = BitVec.ofNat 64 c →
      r' 17#5 = x17 + BitVec.ofNat 64 (16 * (1 + 8 * (k + 1))) →
      (∀ j, gk j = true → r' j = r0 j) → VI V0 v' (C (k + 1 + 1)) →
      Reach cpu (P pl ex) (mkS s0 (A pl 34) r' sp ps
        (writeBlocks m0 x17 (blk C) (1 + 8 * (k + 1))) v') Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 20) r sp ps (writeBlocks m0 x17 (blk C) (1 + 8 * k)) v) Q := by
  have hb := hM.bound
  have hn : 1 + 8 * k ≤ 1 + 8 * (nr - 1) := by omega
  have hC : (P pl ex).CodeLoaded (writeBlocks m0 x17 (blk C) (1 + 8 * k)) := hM.code hC0 _ hn _
  refine go hE hrun hC (k := 20) (by omega) _ (by decide +kernel) (E8.ex_tbl 1#5 15#5 0#5) ?_
  rw [A4]
  have hrd : (writeBlocks m0 x17 (blk C) (1 + 8 * k)).canRead (r 9#5) 16 = true := by
    rw [hM.canRead _ hn, h9]; exact hM.r9.at _ 16 (by omega)
  refine go hE hrun hC (k := 21) (by omega) _ (by decide +kernel)
    (E8.ex_ldrq_post 15#5 9#5 (by decide) 16#64 hrd) ?_
  rw [A4]
  refine go hE hrun hC (k := 22) (by omega) _ (by decide +kernel) (E8.ex_eor 7#5 0#5 0#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 23) (by omega) _ (by decide +kernel) (ex_cmtst 16#5 0#5 24#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 24) (by omega) _ (by decide +kernel) (ex_cmtst 17#5 0#5 25#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 25) (by omega) _ (by decide +kernel) (ex_cmtst 18#5 0#5 26#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 26) (by omega) _ (by decide +kernel) (ex_cmtst 19#5 0#5 27#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 27) (by omega) _ (by decide +kernel) (ex_cmtst 20#5 0#5 28#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 28) (by omega) _ (by decide +kernel) (ex_cmtst 21#5 0#5 29#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 29) (by omega) _ (by decide +kernel) (ex_cmtst 22#5 0#5 30#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 30) (by omega) _ (by decide +kernel) (ex_cmtst 23#5 0#5 31#5) ?_
  rw [A4]
  refine go hE hrun hC (k := 31) (by omega) _ (by decide +kernel)
    (ex_sub_imm 10#5 10#5 (by decide) (by decide) 1#12) ?_
  rw [A4]
  have hn4 : 1 + 8 * k + 4 ≤ 1 + 8 * (nr - 1) := by omega
  have hn8 : 1 + 8 * k + 8 ≤ 1 + 8 * (nr - 1) := by omega
  refine st8 hE hrun hcpu hC (hM.code hC0 _ hn4 _) (n := 1 + 8 * k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact h17
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [hM.canWrite, h17]
    exact hM.w17 _ 64 (by omega)
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [hM.canWrite, h17, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, pc_add]
    exact hM.w17 _ 64 (by omega)
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    show _ = blk C (1 + 8 * k + 0); rw [blk_pl C k 0 (by omega), hv.v15, hv.v1, hv.v7, hv.m0]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 1 (by omega), hv.v15, hv.v1, hv.v7, hv.m1]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 2 (by omega), hv.v15, hv.v1, hv.v7, hv.m2]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 3 (by omega), hv.v15, hv.v1, hv.v7, hv.m3]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 4 (by omega), hv.v15, hv.v1, hv.v7, hv.m4]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 5 (by omega), hv.v15, hv.v1, hv.v7, hv.m5]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 6 (by omega), hv.v15, hv.v1, hv.v7, hv.m6]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [blk_pl C k 7 (by omega), hv.v15, hv.v1, hv.v7, hv.m7]; rfl
  rw [show 1 + 8 * k + 8 = 1 + 8 * (k + 1) by omega]
  refine hnext _ _ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h9, addr16]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h10, sub1' c (by omega)]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [h17, addr128, show 1 + 8 * k + 8 = 1 + 8 * (k + 1) by omega]
  · intro j hj
    simp (disch := decide) only [upd_gk _ hj]
    exact hr j hj
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.v1
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.v7
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [h9, hM.keyRead _ hn _ (k + 2) (by omega)]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m0
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m1
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m2
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m3
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m4
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m5
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m6
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact hv.m7
  · intro j hj
    simp (disch := decide) only [upd_vk _ hj]
    exact hv.keep j hj

end

end AesGcmDebianAll.Bs.KC
end

theorem solution : type_of% @AesGcmDebianAll.Bs.KC.body_bs_oai := @AesGcmDebianAll.Bs.KC.body_bs_oai
