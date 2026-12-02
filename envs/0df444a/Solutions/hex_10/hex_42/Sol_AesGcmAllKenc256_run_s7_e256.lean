-- Prove2me | solution 1 for AesGcmAllKenc256.run_s7_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:57:12.379146+00:00
-- url     : https://prove2.me/submissions/38dda2c4-dcae-4bb2-aced-d971315bf9d6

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
import Theorems.hex_46.hex_e6.Thm_AesGcmAllKenc256_FinSeg_out_x0_e256
import Theorems.hex_da.hex_c8.Thm_AesGcmAllKenc256_Fin_x_e256
import Theorems.hex_30.hex_c1.Thm_AesGcmAllKenc256_Rd_perm_e256
import Theorems.hex_bc.hex_40.Thm_AesGcmAllKenc256_RdT_perm_e256
import Theorems.hex_6d.hex_d5.Thm_AesGcmAllKenc256_Sim_cons_e256
import Theorems.hex_e1.hex_b5.Thm_AesGcmAllKenc256_Sim_nil_e256
import Theorems.hex_fb.hex_31.Thm_AesGcmAllKenc256_Stage7Seg_out_mem_e256
import Theorems.hex_91.hex_fd.Thm_AesGcmAllKenc256_Stage7Seg_out_v16_e256
import Theorems.hex_0a.hex_82.Thm_AesGcmAllKenc256_Stage7Seg_out_v17_e256
import Theorems.hex_19.hex_9c.Thm_AesGcmAllKenc256_Stage7Seg_out_v18_e256
import Theorems.hex_fc.hex_d4.Thm_AesGcmAllKenc256_Stage7Seg_out_v19_e256
import Theorems.hex_b5.hex_b6.Thm_AesGcmAllKenc256_Stage7Seg_out_v21_e256
import Theorems.hex_76.hex_0f.Thm_AesGcmAllKenc256_Stage7Seg_out_v29_e256
import Theorems.hex_32.hex_dc.Thm_AesGcmAllKenc256_Stage7Seg_out_v30_e256
import Theorems.hex_65.hex_9f.Thm_AesGcmAllKenc256_Stage7Seg_out_v9_e256
import Theorems.hex_6a.hex_c6.Thm_AesGcmAllKenc256_Stage7Seg_out_x0_e256
import Theorems.hex_2e.hex_db.Thm_AesGcmAllKenc256_Stage7Seg_out_x2_e256
import Theorems.hex_96.hex_c2.Thm_AesGcmAllKenc256_Stage7_x_e256
import Theorems.hex_5b.hex_15.Thm_AesGcmAllKenc256_Wr_perm_e256
import Theorems.hex_17.hex_c2.Thm_AesGcmAllKenc256_acc_r_e256
import Theorems.hex_4b.hex_a7.Thm_AesGcmAllKenc256_ctrBlk_bytes_e256
import Theorems.hex_20.hex_2e.Thm_AesGcmAllKenc256_fin_mem_e256
import Theorems.hex_c6.hex_65.Thm_AesGcmAllKenc256_fin_tag_e256
import Theorems.hex_74.hex_ca.Thm_AesGcmAllKenc256_one_ldr_off_e256
import Theorems.hex_a4.hex_34.Thm_AesGcmAllKenc256_one_ldrd_off_e256
import Theorems.hex_6e.hex_4b.Thm_AesGcmAllKenc256_one_pure_e256
import Theorems.hex_8f.hex_5e.Thm_AesGcmAllKenc256_rel_self_e256
import Theorems.hex_a5.hex_e0.Thm_AesGcmAllKenc256_sim_chain_e256
import Theorems.hex_6a.hex_20.Thm_AesGcmAllKenc256_y_block_e256
import Theorems.hex_c2.hex_d2.Thm_AesGcmAllKenc256_y_length_e256

section
-- module Solutions.AesGcmKencD256.AllFw_Pieces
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

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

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
-- module Solutions.AesGcmKencD256.AllFw_Mem64
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64
end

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

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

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
-- module Solutions.AesGcmKencD256.AllFw_Mem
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

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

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

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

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
-- module Solutions.AesGcmKencD256.AllFw_Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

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

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmAllFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmAllFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_str_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.strSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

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

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sFin : Slice 52852 wFin := by unfold Slice wFin; decide +kernel
theorem dFin : wFin.map decode = iFin.map some := by decide +kernel
theorem gFin : ∀ i ∈ iFin, Good i := by
  unfold iFin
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
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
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

theorem revD_eq (d : BitVec 64) : AesGcmAllFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmAllFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmAllKencMath.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

theorem kara_eq (t : BitVec 128) : kara t = lo t ^^^ hi t := by
  rw [BitVec.xor_comm]; rfl

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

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

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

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

theorem wb_mono (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, Mono m (writeBlocks m a f n)
  | 0 => Mono.refl m
  | n + 1 => Mono.trans (wb_mono m a f n) (mono_write128 _ _ _)

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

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

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw

theorem WOk.refl (m : Memory) : WOk m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

theorem wok_writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, WOk m (writeBlocks m a f n)
  | 0 => WOk.refl m
  | n + 1 => (wok_writeBlocks m a f n).trans (wok_write128 _ _ _)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Loop
/-! # The main loop of the 256-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage7 : Slice 52780 wStage7 := by unfold Slice wStage7; decide +kernel
theorem dStage7 : wStage7.map decode = iStage7.map some := by decide +kernel
theorem gStage7 : ∀ i ∈ iStage7, Good i := by
  unfold iStage7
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

theorem vbif_eq (d n m : BitVec 128) : vbif d n m = (d &&& m) ||| (n &&& ~~~m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vbif, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases d.getLsbD i <;> cases n.getLsbD i <;> cases m.getLsbD i <;> rfl

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlChainB
/-! Generated by `gen_tl/chains.py`: `chain<Seg>T`/`reach<Seg>T`, the tail segments'
chain theorems with the table readable only at `[x3 + 32, x3 + 224)` (`RdT`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainStage7T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage7 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage7 s)) :
    chain Q iStage7 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage7 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage7
      exact
      (Sim.cons_e256 (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_ldr_off_e256 0x16#5 0x03#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_ldr_off_e256 0x15#5 0x03#5 0x0000000000000030#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil_e256 _ _))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm_e256 (by decide) | exact hO.perm_e256 (by decide) | exact hH.perm_e256 (by decide) (by decide)
  exact sim_chain_e256 _ _ _ _ s hsim hperm (rel_self_e256 _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage7T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52780) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage7 s).status = .Running →
      (runI iStage7 s).pc = pl.base + BitVec.ofNat 64 52852 →
      (P pl ex).CodeLoaded (runI iStage7 s).mem → (runI iStage7 s).sp = s.sp →
      Mono s.mem (runI iStage7 s).mem → (runI iStage7 s).spAligned = true → Reach cpu (P pl ex) (runI iStage7 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage7 dStage7 gStage7 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage7T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlChainC
/-! Generated by `gen_tl/chains.py`: `chain<Seg>T`/`reach<Seg>T`, the tail segments'
chain theorems with the table readable only at `[x3 + 32, x3 + 224)` (`RdT`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainFinT (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 2#5, 10#5, 3#5] s d (runI iFin s) → d 16#5 = 0 → d 2#5 = 0 → d 10#5 = 0 → d 3#5 = 0 → Q (runI iFin s)) :
    chain Q iFin s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [16#5, 2#5, 10#5, 3#5] iFin (fun _ => 0) d acc ∧ (d 16#5 = 0 ∧ d 2#5 = 0 ∧ d 10#5 = 0 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iFin
      exact
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_ldr_off_e256 0x14#5 0x03#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_ld1 0x0#2 0x00#5 0x1a#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_str_off 0x1e#5 0x10#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_st1 0x0#2 0x00#5 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_ldrd_off_e256 0x10#5 0x0a#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons_e256 (one_st1 0x0#2 0x00#5 0x13#5 0x03#5 (by decide) (by decide)) <|
      (Sim.cons_e256 (one_pure_e256 (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      Sim.nil_e256 _ _))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hIv.perm_e256 (by decide) | exact hOr.perm_e256 (by decide) | exact hO.perm_e256 (by decide) | exact hM.perm_e256 (by decide) | exact hH.perm_e256 (by decide) (by decide) | exact hXi.perm_e256 (by decide)
  exact sim_chain_e256 _ _ _ _ s hsim hperm (rel_self_e256 _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2.1 hd.2.2.2)

theorem reachFinT {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 52852) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iFin s).status = .Running →
      (runI iFin s).pc = pl.base + BitVec.ofNat 64 53020 →
      (P pl ex).CodeLoaded (runI iFin s).mem → (runI iFin s).sp = s.sp →
      Mono s.mem (runI iFin s).mem → (runI iFin s).spAligned = true → Reach cpu (P pl ex) (runI iFin s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sFin dFin gFin (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFinT s _ hal hIv hOr hO hM hH hXi (fun _ r _ _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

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

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, setLane, this, Nat.zero_mul, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  simp [hi', show i < 128 by omega]

theorem hi_setLane1 (d e : BitVec 128) : hi (setLane d 1 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [hi, lo, setLane, this, Nat.one_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft]
  simp [hi', show 64 + i < 128 by omega]
  all_goals (intros; omega)

theorem lo_lane1 (x : BitVec 128) : lo (getSimdLane x 64 1) = hi x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, hi, getSimdLane, this, Nat.one_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_ushiftRight]
  simp [hi', show i < 128 by omega]

theorem lo_lane0 (x : BitVec 128) : lo (getSimdLane x 64 0) = lo x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, getSimdLane, this, Nat.zero_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_ushiftRight]
  simp [hi', show i < 128 by omega]

theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega]

theorem lo_swap (x : BitVec 128) : lo (swap64 x) = hi x := lo_append _ _
theorem hi_swap (x : BitVec 128) : hi (swap64 x) = lo x := hi_append _ _

theorem swap_xor (a b : BitVec 128) : swap64 (a ^^^ b) = swap64 a ^^^ swap64 b := by
  unfold swap64; rw [lo_x, hi_x, app_x]

theorem swap_swap (a : BitVec 128) : swap64 (swap64 a) = a := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]

theorem ext8_self (a : BitVec 128) : ext8 a a = swap64 a := ext8_lohi a a

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

theorem tl_L (x T : BitVec 128) : pmull2 x (ext8 T T) = pm (lo (swap64 x)) (lo T) := by
  rw [pmull2_eq, ext8_self, lo_swap, hi_swap]
theorem tl_H (x T : BitVec 128) : pmull x (ext8 T T) = pm (hi (swap64 x)) (hi T) := by
  rw [pmull_eq, ext8_self, lo_swap, hi_swap]

theorem lo_midX (w x : BitVec 128) :
    lo (xor8 (setLane w 0 (getSimdLane x 64 1)) x) = lo (swap64 x) ^^^ hi (swap64 x) := by
  rw [lo_xor8, lo_setLane0, lo_lane1, lo_swap, hi_swap]

theorem tl_Mhi (w x K : BitVec 128) :
    pmull2 (setLane (xor8 (setLane w 0 (getSimdLane x 64 1)) x) 1
      (getSimdLane (xor8 (setLane w 0 (getSimdLane x 64 1)) x) 64 0)) K =
      pm (lo (swap64 x) ^^^ hi (swap64 x)) (hi K) := by
  rw [pmull2_eq, hi_setLane1, lo_lane0, lo_midX]

theorem lo_kk (a b : BitVec 128) : lo (kara a ++ kara b) = lo b ^^^ hi b := by
  rw [lo_append, kara_eq]
theorem hi_kk (a b : BitVec 128) : hi (kara a ++ kara b) = lo a ^^^ hi a := by
  rw [hi_append, kara_eq]

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

theorem swap_zero' : swap64 (0 : BitVec 128) = 0 := by decide

/-- The block entering a stage: `rev64 v9 ^ t0`, halves swapped. -/
theorem stage_c (v9 v16 Y : BitVec 128) (q : Nat)
    (h16 : v16 = if q = 0 then ext8 Y Y else 0) :
    swap64 (AesGcmAllFw.rev64 v9 ^^^ v16) =
      tblk Y (fun _ => blockOfBytes (leBytes 16 v9)) q := by
  rw [swap_xor, swap_rev64, h16, tblk, BitVec.xor_comm]
  by_cases h : q = 0
  · rw [if_pos h, if_pos h, ext8_self, swap_swap]
  · rw [if_neg h, if_neg h, swap_zero']

/-! ## Memory -/

section
variable {g : LG} {m0 : Memory}

/-- Writing output block `j` extends `MemAt` by one block. -/
theorem memAt_write1 (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j)
    (hj : j < g.N) (v : BitVec 128) (hv : leBytes 16 v = (g.y.drop (16 * j)).take 16) :
    MemAt g m0 (m.write128 (g.out + BitVec.ofNat 64 (16 * j)) v) (j + 1) := by
  have hb := L.bound
  have hw : m.write128 (g.out + BitVec.ofNat 64 (16 * j)) v =
      writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1 := by
    simp [writeBlocks]
  rw [hw]
  have keep : ∀ x, (∀ t, t < 16 → x ≠ g.out + BitVec.ofNat 64 (16 * j + t)) →
      (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).cells x = m.cells x := by
    intro x hx
    exact wb_cells _ _ _ _ 1 fun t ht => by rw [add_add_ofNat]; exact hx t ht
  have perm' : ∀ x, (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).perm x = m0.perm x := by
    intro x; rw [wb_perm]; exact M.perm x
  refine ⟨fun x hx => ?_, Mono.trans M.mono (wb_mono _ _ _ 1), perm', fun i hi => ?_,
    M.wok.trans (wok_writeBlocks _ _ _ 1)⟩
  · rw [keep x fun t ht => hx _ (by omega)]
    exact M.frame x fun i hi => hx i (by omega)
  · have hy := y_length_e256 L
    have hil : i < 16 * (j + 1) := by rw [List.length_take] at hi; omega
    have hr : ((writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).perm (g.out + BitVec.ofNat 64 i)).r = true := by
      rw [perm']; exact L.outR i (by omega)
    rw [List.getElem_take]
    by_cases h : i < 16 * j
    · have c : (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).cells (g.out + BitVec.ofNat 64 i) =
          m.cells (g.out + BitVec.ofNat 64 i) :=
        keep _ fun t ht => off_ne _ (by omega) (by omega) (by omega)
      have old := M.written i (by rw [List.length_take]; omega)
      rw [List.getElem_take] at old
      exact ⟨(read8_cells c).trans old.1, hr, (lazy_cells c).trans old.2.2⟩
    · obtain ⟨t, ht, rfl⟩ : ∃ t, t < 16 ∧ i = 16 * j + t :=
        ⟨i - 16 * j, by omega, by omega⟩
      have w := wb_in m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1 (by omega) 0 t (by omega) ht
      rw [show 16 * 0 + t = t by omega, add_add_ofNat] at w
      refine ⟨?_, hr, w.2⟩
      rw [w.1]
      have := congrArg (fun l => l[t]?) hv
      simp only [leBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some,
        List.getElem?_take_of_lt ht, List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197
open AesGcmAllKenc256.T

theorem fmaskOf_eq (x1 : BitVec 64) (v0 : BitVec 128) (h : x1 &&& 0x000000000000007f#64 = 0#64) :
    fmaskOf x1 v0 = BitVec.allOnes 128 := by
  unfold fmaskOf
  rw [h]
  have e1 : csel64 .LT (((0#64) - ((0#64) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))
      ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - ((0#64) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64) = BitVec.allOnes 64 := by
    decide
  have e2 : csel64 .LT (((0#64) - ((0#64) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))
      ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - ((0#64) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) = BitVec.allOnes 64 := by
    decide
  rw [e1, e2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [setLane, this, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.truncate_eq_setWidth]
  by_cases h1 : i < 64 <;> simp [h1, hi']; omega

theorem vbif_ones (d n : BitVec 128) : vbif d n (BitVec.allOnes 128) = d := by
  rw [vbif_eq, BitVec.and_allOnes, BitVec.not_allOnes, BitVec.and_zero, BitVec.or_zero]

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

/-- A table entry read in a memory that differs from `m0` only in output bytes. -/
theorem tab_read (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j) (hj : j ≤ g.N)
    (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
    m.read128 (g.xiP + BitVec.ofNat 64 o) = Tm g m0 o :=
  disj_read128 M hj fun t ht => L.tabD _ (by omega) (by omega)

/-- **The accumulator update of a stage** (power `n` of `H`). -/
theorem stage_acc (H : BitVec 128) (r q n : Nat) (c : Nat → BitVec 128) (x T : BitVec 128)
    (km : BitVec 64) (hc : swap64 x = c q) (hn : r - q = n) (hT : T = twist (hpow H n))
    (hk : km = lo (twist (hpow H n)) ^^^ hi (twist (hpow H n))) (L0 M0 H0 : BitVec 128)
    (hL : L0 = sL H r c q) (hM : M0 = sM H r c q) (hH : H0 = sH H r c q) :
    L0 ^^^ pmull2 x (ext8 T T) = sL H r c (q + 1) ∧
    H0 ^^^ pmull x (ext8 T T) = sH H r c (q + 1) ∧
    M0 ^^^ pm (lo (swap64 x) ^^^ hi (swap64 x)) km = sM H r c (q + 1) := by
  rw [tl_L, tl_H, hc, hT, hk, hL, hM, hH, sL, sH, sM, hn]
  exact ⟨rfl, rfl, rfl⟩

/-- The pending output block of a stage: input block `j` with the keystream of block `j`. -/
theorem stage_out (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j) (hj : j < g.N)
    (v w : BitVec 128) (hv : KS g m0 v j) (hw : w = K14 g m0) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ v ^^^ w) = yb g j := by
  rw [BitVec.xor_assoc, hw, hv _ hj, in_block L M j le_rfl hj, yb, y_block_e256 L j hj]

/-- The block a stage hashes. -/
theorem si_c {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
    swap64 (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q := by
  rw [stage_c _ _ (g.acc k) q I.v16, I.v9]
  rfl

theorem off16 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 0x0000000000000010#64 = a + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  congr 2

theorem off16' (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 16#64 = a + BitVec.ofNat 64 (16 * (n + 1)) := off16 a n

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlFin
/-! # The end of the tail (`less_than_1`, `+0xe7c … +0xf24`): `SI k q 8 → AtEnd`

256-bit kernel: `H` is read before any store (`hivT` unused); the reduction constant is read after
the counter store (`hivC`: `ivec` disjoint from `[cP, cP + 8)`); the last output block must be
readable in `m0` (`houtR`: the segment loads it before the masked store). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## Stores -/

theorem w8_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 8) : (m.write8 x v).cells b = (m'.write8 x v).cells b := by
  unfold Memory.write8
  dsimp only
  by_cases e : b = x
  · subst e; simp only [if_true, Memory.rawPerm, h]
  · simp only [e, if_false, h]

theorem w64_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 64) : (m.write64 x v).cells b = (m'.write64 x v).cells b := by
  unfold Memory.write64
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr h _ _)
    _ _) _ _) _ _) _ _) _ _) _ _) _ _

theorem w128_congr {m m' : Memory} {b : BitVec 64} (h : m.cells b = m'.cells b) (x : BitVec 64)
    (v : BitVec 128) : (m.write128 x v).cells b = (m'.write128 x v).cells b := by
  unfold Memory.write128
  dsimp only
  exact w64_congr (w64_congr h _ _) _ _

theorem readable_congr {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (hc : ∀ j, j < bs.length → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    Readable m' a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := h j hj
  have c := hc j hj
  refine ⟨(read8_cells c).trans h1, ?_, (lazy_cells c).trans h3⟩
  have : m'.perm (a + BitVec.ofNat 64 j) = m.perm (a + BitVec.ofNat 64 j) := by
    simp only [Memory.perm, c]
  rw [this]; exact h2

theorem readable_w128_self (m : Memory) (a : BitVec 64) (v : BitVec 128)
    (hr : ∀ j, j < 16 → (m.perm (a + BitVec.ofNat 64 j)).r = true) :
    Readable (m.write128 a v) a (leBytes 16 v) := by
  intro j hj
  have hj' : j < 16 := by simpa [leBytes] using hj
  obtain ⟨w1, w2⟩ := w128_in m a v j hj'
  refine ⟨?_, by rw [w128_perm]; exact hr j hj', w2⟩
  rw [w1, leBytes_getElem]

theorem rd_perm {m : Memory} {a : BitVec 64} {n : Nat} (h : Rd m a n) (j : Nat) (hj : j < n) :
    (m.perm (a + BitVec.ofNat 64 j)).r = true := by
  have := h j 1 (by omega)
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at this
  exact this.1

theorem and_7f (N : Nat) (h : 128 * N < 2 ^ 64) :
    BitVec.ofNat 64 (128 * N) &&& 0x000000000000007f#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x000000000000007f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **The end segment.** -/
theorem fin_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 8 s)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have hy := y_length_e256 L
  obtain rfl : q = g.N - k - 1 := by omega
  have eN : k + (g.N - k - 1) = g.N - 1 := by omega
  have e2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - 1)) := by rw [I.x2, eN]
  have e3 := I.B.x3 E
  have e16 : s.regs.regs 16#5 = ivP := (I.B.xo _ (by decide) (by decide) (by decide)).trans E.r16
  have e10 : s.regs.regs 10#5 = g.cP := (I.B.xo _ (by decide) (by decide) (by decide)).trans E.r10
  have e1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) :=
    (I.B.xo _ (by decide) (by decide) (by decide)).trans E.r1
  have e9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N) :=
    (I.B.xo _ (by decide) (by decide) (by decide)).trans E.r9
  have Mm := I.mem
  rw [eN] at Mm
  refine reachFinT hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show Wr s.mem (s.regs.regs 16#5) 16
    intro a len hl; rw [e16]; exact (Mm.mono _ _).2 (M.ivW a len hl)
  · show Rd s.mem (s.regs.regs 2#5) 16
    intro a len hl; rw [e2, add_add_ofNat]; exact (Mm.mono _ _).1 (houtR _ _ (by omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl; rw [e2, add_add_ofNat]; exact (Mm.mono _ _).2 (L.outW _ _ (by omega))
  · show Rd s.mem (s.regs.regs 10#5) 8
    intro a len hl; rw [e10]; exact (Mm.mono _ _).1 (L.cR a len hl)
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2; rw [e3]; exact (Mm.mono _ _).1 (L.tabR a len h1 h2)
  · show Wr s.mem (s.regs.regs 3#5) 16
    intro a len hl; rw [e3]; exact (Mm.mono _ _).2 (M.xiW a len hl)
  intro hrun hpc hCL hsp hmono hal
  -- the mask and the two first stores
  have hmask : fmask s = BitVec.allOnes 128 := fmaskOf_eq _ _ (by rw [e1]; exact and_7f _ (by omega))
  generalize hctr : ctrBlk g.c0 g.N = ctr
  generalize hv9 : s.vregs.regs 9#5 = v9
  have hm1 : fmem1 s = s.mem.write128 ivP ctr := by
    rw [fmem1, e16, BitVec.add_zero, I.v30, ← hctr]; rfl
  generalize ho : g.out + BitVec.ofNat 64 (16 * (g.N - 1)) = oL at e2
  have hm2 : fmem2 s = (s.mem.write128 ivP ctr).write128 oL v9 := by
    rw [fmem2, hmask, vbif_ones, BitVec.and_allOnes, hm1, e2, hv9]
  have hmem := fin_mem_e256 s
  rw [hm2, hmask, BitVec.and_allOnes, e3, e10, hv9] at hmem
  generalize hm2' : (s.mem.write128 ivP ctr).write128 oL v9 = m2 at hmem
  -- cells of `m2`
  have c2 : ∀ a, (∀ j, j < 16 → a ≠ ivP + BitVec.ofNat 64 j) →
      (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) → m2.cells a = m0.cells a := by
    intro a h1 h2
    rw [← hm2', w128_cells _ _ _ _ fun j hj => by
        rw [← ho, add_add_ofNat]; exact h2 _ (by omega),
      w128_cells _ _ _ _ h1]
    exact Mm.frame a fun j hj => h2 j (by omega)
  have hT : Memory.read128 s.mem (g.xiP + 0x0000000000000020#64) = Tm g m0 32 := by
    rw [show (0x0000000000000020#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl]
    exact tab_read L Mm (by omega) 32 (by omega) (by omega)
  have hcc : lo (Memory.readSimdSized m2 .D64 (g.cP + 0x0000000000000000#64)) = AesGcmGh.c64 := by
    rw [BitVec.add_zero]
    show lo ((m2.read64 g.cP).zeroExtend 128) = _
    rw [read64_congr (m := m0) fun t ht => c2 _ (fun j hj => hivC t j ht hj)
      (fun j hj => L.cD t ht j hj), L.cVal]
    decide
  rw [hT] at hmem
  -- the tag
  have htag : leBytes 16 (finRed v9 (s.vregs.regs 16#5) (s.vregs.regs 17#5) (s.vregs.regs 18#5)
      (s.vregs.regs 19#5) (Tm g m0 32) (s.vregs.regs 21#5)
      (Memory.readSimdSized m2 .D64 (g.cP + 0x0000000000000000#64))) =
      bytesOfBlock (g.acc g.N) := by
    obtain ⟨hL, hM, hH⟩ := I.acc (by decide)
    have hc := si_c I
    rw [hv9] at hc
    have hk12 : lo (s.vregs.regs 21#5) = lo (twist (hpow g.H 1)) ^^^ hi (twist (hpow g.H 1)) := by
      rw [I.hC rfl, show Tm g m0 48 = _ from L.tab.k12, lo_kk]
    rw [fin_tag_e256 g.H (g.acc k) (fun i => blockOfBytes (yb g (k + i))) (g.N - k) (by omega) _ _ _ _ _
      _ _ _ hc hL hH hM (show Tm g m0 32 = _ from L.tab.p1) hk12 hcc]
    have := acc_r_e256 L k (g.N - k) (by omega)
    rw [show k + (g.N - k) = g.N by omega] at this
    unfold yb
    rw [this]
  generalize hX : finRed v9 (s.vregs.regs 16#5) (s.vregs.regs 17#5) (s.vregs.regs 18#5)
      (s.vregs.regs 19#5) (Tm g m0 32) (s.vregs.regs 21#5)
      (Memory.readSimdSized m2 .D64 (g.cP + 0x0000000000000000#64)) = X at htag hmem
  -- the output block
  have hv : leBytes 16 v9 = (g.y.drop (16 * (g.N - 1))).take 16 := by rw [← hv9, I.v9, eN]; rfl
  have Mo := memAt_write1 L Mm (by omega) v9 hv
  rw [ho, show g.N - 1 + 1 = g.N by omega] at Mo
  refine Reach.done
    { pc := by rw [hpc]; rfl
      run := hrun, code := hCL, al := hal, sp := hsp.trans I.B.sp
      x0 := by rw [FinSeg.out_x0_e256, e9]
      hi := fun r hr19 => by
        rw [Fin_x_e256 s r hr19, I.B.xo r (fun e => by rw [e] at hr19; simp at hr19)
          (fun e => by rw [e] at hr19; simp at hr19) (fun e => by rw [e] at hr19; simp at hr19)]
        exact E.hi r hr19
      frame := fun a hO hX' hI => by
        rw [hmem, w128_cells _ _ _ _ fun j hj => hX' j hj]
        exact c2 a hI hO
      perm := fun a => by
        rw [hmem, w128_perm, ← hm2', w128_perm, w128_perm]; exact Mm.perm a
      wok := by
        rw [hmem, ← hm2']
        exact ((Mm.wok.trans (wok_write128 _ _ _)).trans (wok_write128 _ _ _)).trans
          (wok_write128 _ _ _)
      out := ?_
      xi := ?_
      iv := ?_ }
  · -- the output
    have W := Mo.written
    rw [List.take_of_length_le (by omega)] at W
    refine readable_congr W fun j hj => ?_
    rw [hy] at hj
    rw [hmem, w128_cells _ _ _ _ fun t ht => fun e => M.xiD t ht j hj e.symm, ← hm2', ← ho]
    exact w128_congr (w128_cells _ _ _ _ fun t ht => fun e => M.ivD t ht j hj e.symm) _ _
  · -- the tag
    rw [hmem, ← htag]
    refine readable_w128_self _ _ _ fun j hj => ?_
    rw [← hm2', w128_perm, w128_perm, Mm.perm]
    exact rd_perm M.xiR j hj
  · -- the counter
    have hcb : leBytes 16 ctr = bytesOfBlock (incN g.N (blockOfBytes g.ivb)) := by
      rw [← hctr, ctrBlk_bytes_e256, L.c0_iv]
    rw [← hcb]
    refine readable_congr (readable_w128_self s.mem ivP ctr fun j hj => ?_) fun j hj => ?_
    · rw [Mm.perm]; exact rd_perm M.ivR j hj
    · have hj' : j < 16 := by simpa [leBytes] using hj
      rw [hmem, w128_cells _ _ _ _ fun t ht => fun e => M.xiv t j ht hj' e.symm, ← hm2',
        w128_cells _ _ _ _ fun t ht => fun e => M.ivD j hj' (16 * (g.N - 1) + t) (by omega)
          (by rw [e, ← ho, add_add_ofNat])]

end

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlStB
/-! Generated by `gen_tl/stages.py`: the tail stages `SI k q i → SI k (q+1) (i+1)`. -/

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

/-- **Stage 7** (`more_than_1`): stores tail block `q`, hashes it with `H^2`, computes
the next output block from `v7`. -/
theorem stage7_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 7 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 8) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage7T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage7Seg.out_mem_e256 s
  rw [e2] at hm
  have hT : Tm g m0 64 = twist (hpow g.H 2) := L.tab.p2
  have hKt := L.tab.k12
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage7_x_e256 s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage7Seg.out_v29_e256]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage7Seg.out_v30_e256]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage7Seg.out_x0_e256, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage7Seg.out_x2_e256, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage7Seg.out_v9_e256, e2, e0]
    have := I.ks 7 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage7Seg.out_v16_e256, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 2 := by omega
    have hLMH := I.acc (by decide)
    have hk' : hi (Tm g m0 48) = lo (twist (hpow g.H 2)) ^^^ hi (twist (hpow g.H 2)) := by rw [show Tm g m0 48 = _ from hKt, hi_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 2 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 64)
      (hi (Tm g m0 48)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage7Seg.out_v17_e256, e2, e3, tab_read L M' (by omega) 64 (by omega) (by omega)]; exact a1
    · rw [Stage7Seg.out_v18_e256, e2, e3, tab_read L M' (by omega) 48 (by omega) (by omega), tl_Mhi]; exact a3
    · rw [Stage7Seg.out_v19_e256, e2, e3, tab_read L M' (by omega) 64 (by omega) (by omega)]; exact a2
  · intro j h1 h2
    omega
  · intro h; omega
  · intro h; omega
  · intro _; rw [Stage7Seg.out_v21_e256, e2, e3, tab_read L M' (by omega) 48 (by omega) (by omega)]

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

theorem run_s8 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 8 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  fin_step hP L M E hivT hivC houtR I

theorem run_s7_e256_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 7 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage7_step hP L E I) fun _ I' => run_s8 hP L M E hivT hivC houtR I'

end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.run_s7_e256_oai := @AesGcmAllKenc256.run_s7_e256_oai
