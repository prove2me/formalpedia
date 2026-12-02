-- Prove2me | solution 1 for Poly1305BoringsslV2.updateOk_rep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T11:50:20.834435+00:00
-- url     : https://prove2.me/submissions/35b95012-740f-45bb-bf9d-a99b8a376479

import Mathlib.Tactic.IntervalCases
import Definitions.hex_2d.hex_a3.Def_Poly1305BoringsslV2_Spec
import Mathlib.Tactic.Ring
import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_f9.hex_e6.Thm_Poly1305BoringsslV2_internalOk_poly1305_update_rw
import Theorems.hex_15.hex_ea.Thm_Poly1305BoringsslV2_internalOk_poly1305_update

section
/-! # Instruction fetch for the placed `boringsslPoly1305` text block -/

namespace Poly1305Boringssl.ProofV2

set_option maxRecDepth 100000

open Arm64 Arm64.Obj

/-- The placed program the goal talks about. -/
def prog (pl : Placement) : Program := Poly1305BoringsslV2.boringsslPoly1305Lib.program pl (fun _ => none) (fun _ => none)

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

set_option maxRecDepth 100000 in
theorem code_length : Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length = 1144 := by rfl

theorem patched_length (pl : Placement) : (Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).length = 1144 := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  simp only [length_bytesOfWordLE]
  show (List.map (fun _ => 4) (List.range (Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length / 4))).sum = 1144
  rw [code_length]; rfl

theorem hook_none (pl : Placement) (pc : BitVec 64) : (prog pl).externAt? pc = none := by
  simp [prog, Program.externAt?, Program.hookAtOff?, PlacedLib.program, Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text]

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {m : Memory} (hCL : (prog pl).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (prog pl).code.length = 1144 := patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (prog pl).base + BitVec.ofNat 64 (off + k) := by
    show _ = pl.base + _
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := Poly1305BoringsslV2.boringsslPoly1305Text) (pl := pl) hal
    (by rw [show Poly1305BoringsslV2.boringsslPoly1305Text.code = Poly1305BoringsslV2.boringsslPoly1305PlacedCode from rfl, code_length]; exact hlen)
  have e1 : (prog pl).code[off + k]'(by omega) =
      (((Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop]; rfl
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

theorem fetch_word {pl : Placement} {m : Memory} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    (hCL : (prog pl).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off) := by
  have hb4 : pl.base.toNat % 4 = 0 := by
    have := hP.text.base_aligned; simpa [Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text] using this
  have hnw : pl.base.toNat + 1144 ≤ 2 ^ 64 := by
    have := hP.text.no_wrap
    have hl : Poly1305BoringsslV2.boringsslPoly1305Text.code.length = 1144 := code_length
    rw [show Poly1305BoringsslV2.boringsslPoly1305Lib.text = Poly1305BoringsslV2.boringsslPoly1305Text from rfl, hl] at this
    exact this
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none, Option.isSome_none, Bool.false_eq_true, if_false, hpc,
    ne_eq, not_true_eq_false]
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

end Poly1305Boringssl.ProofV2
end

section
/-! # Abstract machine states and single-step plumbing

Every state reached by `poly1305_update` is `mkS s0 pc sp m ps r`: the entry state `s0` with
`pc`, `sp`, memory `m`, flags `ps` and the registers `x1..x18` (given by `r k` for `1 ≤ k ≤ 18`)
replaced. `x0`, `x19..x30` and everything else stay those of `s0`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-- Register `k ∈ [1, 18]` is a scratch register of the abstraction. -/
def Ok (i : BitVec 5) : Prop := 1 ≤ i.toNat ∧ i.toNat ≤ 18

instance (i : BitVec 5) : Decidable (Ok i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Update of the scratch register function. -/
def upd (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = k then v else r j

@[simp] theorem upd_same (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : upd r k v k = v := by
  simp [upd]

def mkRegs (rf : RegFile) (r : Nat → BitVec 64) : RegFile :=
  ⟨fun i => if 1 ≤ i.toNat ∧ i.toNat ≤ 18 then r i.toNat else rf.regs i⟩

/-- The abstract state. -/
def mkS (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64) : State :=
  { s0 with regs := mkRegs s0.regs r, pc := pc, sp := sp, mem := m, pstate := ps }

section lemmas
variable (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64)

@[simp] theorem mkS_mem : (mkS s0 pc sp m ps r).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc sp m ps r).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc sp m ps r).sp = sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc sp m ps r).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc sp m ps r).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc sp m ps r).vregs = s0.vregs := rfl

@[simp] theorem rd_xzr : (mkS s0 pc sp m ps r).readReg64 .xzr = 0#64 := rfl
@[simp] theorem rd_sp : (mkS s0 pc sp m ps r).readReg64 .sp = sp := rfl

@[simp] theorem wr_xzr (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .xzr v = mkS s0 pc sp m ps r := rfl
@[simp] theorem wr_sp (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .sp v = mkS s0 pc v m ps r := rfl
@[simp] theorem mkS_advancePC : (mkS s0 pc sp m ps r).advancePC = mkS s0 (pc + 4#64) sp m ps r := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc sp m ps r).setPC q = mkS s0 q sp m ps r := rfl
@[simp] theorem mkS_setPState (q : PState) : (mkS s0 pc sp m ps r).setPState q = mkS s0 pc sp m q r := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc sp m ps r).setMem q = mkS s0 pc sp q ps r := rfl

end lemmas

/-! ## Steps utilities -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Memory: byte writes, the written region, and the memory invariant `MemOk`

The routine writes only the accumulator bytes `[x0 + 36, x0 + 56)` and its stack frame
`[sp0 - 16, sp0)` (the region `W`). `MemOk s0 m`: every cell outside `W` is that of `s0.mem`, and
every byte of `W` is mapped read-write (not lazy-free, anonymity unchanged), as in `s0.mem`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section write8
variable (m : Memory) (a b : BitVec 64) (v : BitVec 8)

end write8

/-! ## Permission checks over ranges -/

/-! ## Code stays loaded -/

end Poly1305Boringssl.ProofV2
end

section
/-! # The instruction at each address of `poly1305_update` (block offsets 0x16c..0x340)

Generated from `decode (wordAt off)`; each lemma is `rfl` after `fetch_word` and
`patchedWord_plain` (no relocation lies inside the block). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

set_option maxRecDepth 100000

section
variable {pl : Placement} {s0 : State} {m : Memory}

end

end Poly1305Boringssl.ProofV2
end

section
/-! # One reachability lemma per instruction shape

`Reach pl Q s`: from `s` the placed program reaches a state satisfying `Q`. Each `r_*` lemma
reduces `Reach` at an abstract state to `Reach` at its successor. Register indices are generic
(`Ok` side conditions are discharged by `decide`). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section
variable (svc : State → State) (s : State)
end

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

/-! ## Arithmetic and logic -/

/-! ## Branches -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Reachability lemmas for the loads and stores of `poly1305_update` -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

end Poly1305Boringssl.ProofV2
end

section
/-! # Addresses of the state words, region membership, word reads over writes -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-! ## Words over writes -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Bytes, words and RFC 8439's block loop

`read32` as a sum of bytes, `leBytesToNum` as a positional sum, and the recursion of `accumulate`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-! ## RFC 8439's loop -/

theorem accumulate_nil (R a : Nat) : accumulate R a [] = a := rfl

theorem accumulate_short (R a : Nat) (L : List (BitVec 8)) (h0 : 0 < L.length) (h : L.length ≤ 16) :
    accumulate R a L = R * (a + leBytesToNum (L ++ [1#8])) % p1305 := by
  have : (L.length + 15) / 16 = 1 := by omega
  simp [accumulate, this, List.take_of_length_le h]

theorem accumulate_long (R a : Nat) (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    accumulate R a L = accumulate R (R * (a + leBytesToNum (L.take 16 ++ [1#8])) % p1305) (L.drop 16) := by
  have e : (L.length + 15) / 16 = ((L.drop 16).length + 15) / 16 + 1 := by simp; omega
  unfold accumulate
  rw [e, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  congr 1
  funext x y
  rw [List.drop_drop]
  rw [show 16 * y.succ = 16 + 16 * y by omega]

theorem accumulate_mod (R a a' : Nat) (L : List (BitVec 8)) (h : a % p1305 = a' % p1305) :
    accumulate R a L % p1305 = accumulate R a' L % p1305 := by
  by_cases h0 : L.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simpa [accumulate_nil] using h
  · have hpos : 0 < L.length := by omega
    have step : ∀ b, R * (a + b) % p1305 = R * (a' + b) % p1305 := by
      intro b; rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]
    by_cases hl : 16 ≤ L.length
    · rw [accumulate_long R a L hl, accumulate_long R a' L hl, step]
    · rw [accumulate_short R a L hpos (by omega), accumulate_short R a' L hpos (by omega), step]

end Poly1305Boringssl.ProofV2
end

section
set_option autoImplicit false


namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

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

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

theorem pointsToBytesRO_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    (a ↦ᵣ bs) = (a ↦ᵣ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ᵣ bs.drop n) := by
  have h := pointsToBytesRO_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

/-- The placed program of the goal (externs and overrides empty). -/
abbrev prog (pl : Placement) : Program := Poly1305Boringssl.ProofV2.prog pl

/-! ## Abstract states

Every state is `mkS s0 pc r sp ps m v`: `s0` with the program counter, all general registers
(`r i` for `i ≠ 31`), the stack pointer, the flags, the memory and the vector registers replaced.
After a call, rebase on the returned state with `mkS_self`. -/

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
theorem mkS_regs : (mkS s0 pc r sp ps m v).regs = ⟨r⟩ := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

end

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

/-! ## Running with the code loaded

`Run pl s Q`: if the code is loaded in `s`, execution reaches a state satisfying `Q`. The code
stays loaded along any execution (`Arm64Facts.steps_codeLoaded_v2`), so each step lemma hands the
continuation a `Run` goal again. -/

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

def Run (pl : Placement) (s : State) (Q : State → Prop) : Prop :=
  (prog pl).CodeLoaded s.mem → ∃ sf, Steps (prog pl) s sf ∧ Q sf

theorem Run.done {pl : Placement} {s : State} {Q : State → Prop} (h : Q s) : Run pl s Q :=
  fun _ => ⟨s, Steps.refl s, h⟩

theorem Run.steps {pl : Placement} {s s' : State} {Q : State → Prop} (h1 : Steps (prog pl) s s')
    (h : Run pl s' Q) : Run pl s Q := fun hCL => by
  obtain ⟨sf, hst, hq⟩ := h (Arm64Facts.steps_codeLoaded_v2 h1 hCL)
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Run.congr {pl : Placement} {s s' : State} {Q : State → Prop} (h : s' = s)
    (H : Run pl s' Q) : Run pl s Q := by subst h; exact H

/-- One instruction. -/
theorem Run.exec {pl : Placement} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : (prog pl).CodeLoaded s.mem → (prog pl).fetchMem s.mem s.pc = some i)
    (h : Run pl (execInstWithSvc (evalSvc (prog pl).svc) i s) Q) : Run pl s Q := fun hCL => by
  have hst : Step (prog pl) s (execInstWithSvc (evalSvc (prog pl).svc) i s) := Step.exec hrun (hf hCL)
  exact Run.steps (Steps.step hst (Steps.refl _)) h hCL

/-- One instruction at an abstract state. -/
theorem Run.mk {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some i)
    (h : Run pl (execInstWithSvc (evalSvc (prog pl).svc) i (mkS s0 pc r sp ps m v)) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf h

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Fetching from the placed text block (1144 bytes) -/

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = none) :
    Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off =
      Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-- Fetch at a plain (unrelocated) offset. The hypothesis `h` is closed by `decide`. -/
theorem fetch_at {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off : Nat} {inst : Instr}
    (h : (off % 4 = 0 ∧ off + 4 ≤ 1144) ∧ Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = none ∧
      decode (Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off) = some inst)
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) = some inst := by
  rw [Poly1305Boringssl.ProofV2.fetch_word hP hCL h.1.1 h.1.2, patchedWord_plain _ h.2.1]
  exact h.2.2

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_b_class (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide),
    beq_false_of_mask hK (C := 0x11000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12800000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13800000#32) (M := 0x7f800000#32) (by decide), hK]
  cases h : w.getLsbD 31 <;> simp [h]

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem lo_bits2 (D : BitVec 64) (h : D.toNat % 4 = 0) : ∀ i, i < 2 → D.getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize D.toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

/-- A relocated `BL` (template `0x94000000`) calls its target. -/
theorem decode_branchWord_bl {P T : BitVec 64} (hr : BranchInRange P T) :
    decode (branchWord 0x94000000#32 P T) = some (.bl (T - P)) := by
  have hm : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32))
      &&& 0x7c000000#32 = 0x14000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have h31 : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).getLsbD 31
      = true := by simp
  have hoff : ((((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).extractLsb' 0 26).signExtend 64)
      <<< 2 = T - P := by
    have hlo := lo_bits2 _ hr.1
    have hhi := hi_bits27 _ hr.2.1 hr.2.2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm | rfl
  rw [branchWord, decode_b_class _ hm, h31, if_pos rfl, hoff]

/-- The `bl sym` at offset `off` (a `call26` relocation to the block symbol `sym` at offset `tgt`):
fetched as `bl (base + tgt - (base + off))`. All hypotheses but `hCL` close by `decide`/`rfl`. -/
theorem fetch_bl {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off tgt : Nat} (sym : String)
    (hal : off % 4 = 0 ∧ off + 4 ≤ 1144)
    (hr : Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = some { off := off, kind := .call26, sym := sym })
    (hmem : ({ off := off, kind := .call26, sym := sym } : RelocEntry) ∈ Poly1305BoringsslV2.boringsslPoly1305Text.relocs)
    (hw : Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off = 0x94000000#32)
    (hlk : lookup sym Poly1305BoringsslV2.boringsslPoly1305Text.symbols = some tgt)
    (hb2b : Poly1305BoringsslV2.boringsslPoly1305Text.b2bNext? { off := off, kind := .call26, sym := sym } = none)
    (hrel1 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxableAt off = false)
    (hrel2 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxableAt (off - 4) = false)
    (hwk : Poly1305BoringsslV2.boringsslPoly1305Text.weakRefs = [])
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 tgt - (pl.base + BitVec.ofNat 64 off))) := by
  rw [Poly1305Boringssl.ProofV2.fetch_word hP hCL hal.1 hal.2]
  have htg : Poly1305BoringsslV2.boringsslPoly1305Text.target pl { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.target, CodeBlock.resolve]; simp only [hlk]
    simp [addSignedAddr]
  have hT : Poly1305BoringsslV2.boringsslPoly1305Text.relocTarget pl off { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.relocTarget, hb2b]
    split <;> simp_all
  have hpl : Poly1305BoringsslV2.boringsslPoly1305Text.Placeable pl := hP.text
  have hrange : BranchInRange (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have h := (hpl.relocs_ok _ hmem).2.2
    rw [hT] at h
    exact h
  have hpw : Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off =
      branchWord 0x94000000#32 (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have hr1 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxedAt pl off = false := by
      simp [CodeBlock.relaxedAt, hrel1]
    have hr2 : (decide (4 ≤ off) && Poly1305BoringsslV2.boringsslPoly1305Text.relaxedAt pl (off - 4)) = false := by
      simp [CodeBlock.relaxedAt, hrel2]
    have hu : Poly1305BoringsslV2.boringsslPoly1305Text.undefWeakBranch pl
        { off := off, kind := .call26, sym := sym } = false := by
      simp [CodeBlock.undefWeakBranch, hwk]
    rw [CodeBlock.patchedWord]
    simp only [hr, hr1, hr2, hw, hu, hT, Bool.false_eq_true, if_false]
    simp [RelocKind.isGotOrTlsIe, patchRelocWord]
  rw [hpw, decode_branchWord_bl hrange]

/-- The block routine's name and address. -/
abbrev blockName : String :=
  "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [boringssl_poly1305]"

/-- A `bl` to the block routine at text offset `off` (one of the three `call26` sites 268, 300, 876). -/
theorem fetch_bl_block {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off : Nat} (hoff : off = 268 ∨ off = 300 ∨ off = 876)
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 364 - (pl.base + BitVec.ofNat 64 off))) := by
  rcases hoff with rfl | rfl | rfl <;>
    exact fetch_bl hP blockName ⟨by decide, by decide⟩ (by rfl) (by decide) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) hCL

/-! ## Calling a function through its contract -/

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

theorem ex_bl {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  simp (config := { decide := true }) only [readGpr_unfold, mkS_regs, Reg.fp, if_false] at a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  all_goals first | exact a19 | exact a20 | exact a21 | exact a22 | exact a23 | exact a24 | exact a25 | exact a26 | exact a27 | exact a28 | exact a29

/-- **The call rule.** A `bl` at `pc` to a function with contract `spec` at `tgt` (panic, exit and
out-of-memory forbidden, as in the default `Spec`), with the caller's remaining heap as frame `F`:
it suffices to continue from every returned state `sf` (running, at `pc + 4`, same `sp`,
callee-saved registers and `d8..d15` as before, memory satisfying the callee's post with `F`).
Everything else about `sf` (`x0..x18`, `x30`, flags, other vector registers) is unknown. -/
theorem Run.call {α : Type} {pl : Placement} (spec : Spec α) {tgt : BitVec 64}
    (hOk : subroutine_ok (prog pl) tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (x : α) (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.bl (tgt - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp →
      KeptRegs sf r → calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ →
      (sf.mem ⊨ spec.post x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run pl sf Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (tgt - pc) = tgt := by bv_omega
  rw [epc]
  set s1 := mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v with hs1
  intro hCL
  obtain ⟨sf, hsteps, hout⟩ := hOk x F s1 rfl hrun hpre (by simp [hs1, hal]) hCL
  refine Run.steps hsteps ?_ hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  have hpc' : sf.pc = pc + 4#64 := by rw [hpcf]; simp [hs1, upd_apply]
  have hsp' : sf.sp = sp := by rw [hspf]; rfl
  refine hcont sf hrunf hpc' hsp' ?_ ?_ hpost
  · intro k hk1 hk2
    have := kept_of_cs hcs k hk1 hk2
    rw [this, upd_apply, if_neg]
    intro e; subst e; simp at hk2
  · have := hcs.2.2.2.2.2.2.2.2.2.2.2
    rw [this]; rfl

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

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

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Owned bytes are readable and writable. -/
theorem sat_bytes_canRW {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ K) ∗ F) : m.canRead a K.length = true ∧ m.canWrite a K.length = true := by
  refine ⟨canRead_of fun i hi => ?_, canWrite_of fun i hi => (sat_bytes_read hs i hi).2.1⟩
  have := sat_bytes_read hs i hi
  rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Words as byte lists -/

/-- The 4 little-endian bytes of a 32-bit word. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem leBytesToNum_unpack64 (v : BitVec 64) :
    Poly1305Boringssl.leBytesToNum (unpack64 v) = v.toNat := by
  simp only [unpack64, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem or8 (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = x * 2 ^ 8 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-! ## Reads and writes of a whole small list -/

theorem list8 {K : List (BitVec 8)} (h : K.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, K = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match K, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem sat64_read' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) :
    (m.read64 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 8 = true ∧
      m.canWrite p 8 = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  have rw8 := sat_bytes_canRW hs
  refine ⟨?_, rw8.1, rw8.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  have h4 := (sat_bytes_read hs 4 (by simp)).1
  have h5 := (sat_bytes_read hs 5 (by simp)).1
  have h6 := (sat_bytes_read hs 6 (by simp)).1
  have h7 := (sat_bytes_read hs 7 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt, or8 _ _ b3.isLt, or8 _ _ b4.isLt,
    or8 _ _ b5.isLt, or8 _ _ b6.isLt]
  omega

theorem sat64_write' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) (w : BitVec 64) :
    m.write64 p w ⊨ (p ↦ₛ unpack64 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp; omega) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp; omega) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp; omega) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp; omega) (w.extractLsb' 56 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  convert s7 using 3
  simp [unpack64]

/-- Reading back a stored 64-bit word. -/
theorem sat64_read_unpack {m : Memory} {p v : BitVec 64} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ unpack64 v) ∗ F) : m.read64 p = v ∧ m.canRead p 8 = true := by
  have h := sat64_read' hs (by simp)
  rw [leBytesToNum_unpack64] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2.1⟩

/-! ## Focusing on a slice of an owned list -/

theorem sat_focus {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + n ≤ L.length) :
    m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ (L.drop i).take n) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F) := by
  rw [pointsToBytes_split a L i (by omega),
    pointsToBytes_split (a + BitVec.ofNat 64 i) (L.drop i) n (by simp; omega),
    List.drop_drop, pc_add] at hs
  exact Satisfies.of_eq hs

theorem sat_unfocus {m : Memory} {a : BitVec 64} {L K : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ K) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F))
    (hK : K.length = n) (hi : i + n ≤ L.length) :
    m ⊨ (a ↦ₛ (L.take i ++ K ++ L.drop (i + n))) ∗ F := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, List.length_take, hK,
    Nat.min_eq_left (by omega)]
  exact Satisfies.of_eq hs

theorem sat_read64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) :
    (m.read64 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) ∧
      m.canRead (a + BitVec.ofNat 64 i) 8 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 8 = true :=
  sat64_read' (sat_focus hs hi) (by simp; omega)

theorem sat_write64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (w : BitVec 64) :
    m.write64 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack64 w ++ L.drop (i + 8))) ∗ F :=
  sat_unfocus (sat64_write' (sat_focus hs hi) (by simp; omega) w) (unpack64_length w) hi

/-- A stored 64-bit word read back: `L` holds `unpack64 v` at `i`. -/
theorem sat_read64_unpack_at {m : Memory} {a v : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat} (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (hv : (L.drop i).take 8 = unpack64 v) :
    m.read64 (a + BitVec.ofNat 64 i) = v ∧ m.canRead (a + BitVec.ofNat 64 i) 8 = true := by
  have h := sat_focus hs hi (n := 8)
  rw [hv] at h
  exact sat64_read_unpack h

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

section
variable {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- Finish a step whose effect is `upd r d val`, naming `val`. -/
theorem r_gen {i : Instr} {d : BitVec 5} {val : BitVec 64} {E : Nat}
    (hrun : s0.status = .Running) (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps m v)
    (hv : val.toNat = E)
    (h : ∀ w : BitVec 64, w.toNat = E → Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val hv)

section
variable (svc : State → State) (s : State)
theorem ex_addSubImm (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) (sh : Bool) :
    execInstWithSvc svc (.addSubImm w op rd rn imm sh) s = execAddSubImm w op rd rn imm sh s := rfl
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_logicalShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.logicalShift w op rd rn rm sh a) s = execLogicalShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_ldr (w : RegWidth) (sz : MemWidth) (sg : Bool) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldr w sz sg rt a) s = execLdr w sz sg rt a s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
theorem ex_cbz (w : RegWidth) (nz : Bool) (rt : Reg) (off : BitVec 64) :
    execInstWithSvc svc (.cbz w nz rt off) s =
      (let val := s.readReg w rt
       let cond := if nz then (val == 0#64) != true else val == 0#64
       if cond then s.setPC (s.pc + off) else s.advancePC) := rfl
theorem ex_ret (rn : Reg) : execInstWithSvc svc (.ret rn) s = s.setPC (s.readReg64 rn) := rfl
end

/-! ## Normalising nested `%` (simp set for the value proofs) -/
theorem mm_a (x : Nat) : x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_b (x : Nat) : x % 2 ^ 32 % 2 ^ 33 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_c (x : Nat) : x % 2 ^ 33 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_d (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_e (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 64 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_f (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 32 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_g (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 33 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_h (x : Nat) : x % 2 ^ 64 % 2 ^ 64 = x % 2 ^ 64 := Nat.mod_mod _ _
theorem mm_i (x : Nat) : x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod _ _

/-! ## 32-bit arithmetic and logic (results zero-extended) -/

/-- `neg wd, wn` (`sub wd, wzr, wn`). -/
theorem r_neg32 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (2 ^ 32 - (r n).toNat % 2 ^ 32) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, if_true,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_not, Nat.shiftLeft_eq]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-! ## 64-bit arithmetic -/

/-- `mov xd, xn` (`orr xd, xzr, xn`). -/
theorem r_mov64 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, hn, evalLogical, shiftVal, shift64]

/-- `mov xd, sp` (`add xd, sp, #0`). -/
theorem r_movSp {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false))
    (hd : d ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d sp) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp [State.readReg, State.writeReg, hd, evalAddSub, AddWithCarry64]

/-- `add xd, xn, #imm`. -/
theorem r_addImm64 {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n + BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hd, hn, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm` (addresses: the result as a `BitVec` sum). -/
theorem r_add64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC, shiftVal, shift64]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm` (numbers). -/
theorem r_add64n {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat) % 2 ^ 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  r_add64 hrun hf hd hn hk (h _ (by rw [BitVec.toNat_add]))

/-- `and xd, xn, #0x3f`. -/
theorem r_and64_3f {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0x3f#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (0x3f : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Control flow -/

theorem r_cbz_t {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n = 0#64)
    (h : Run pl (mkS s0 (pc + off) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_cbz_f {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n ≠ 0#64)
    (h : Run pl (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_ret {n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.ret (.gpr n)))
    (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (r n) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ret]; simp [hn]

end

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

/-! ## Lists -/

theorem splice_twice {L K1 K2 : List (BitVec 8)} {i : Nat} (hi : i + K1.length + K2.length ≤ L.length) :
    (L.take i ++ K1 ++ L.drop (i + K1.length)).take (i + K1.length) ++ K2 ++
      (L.take i ++ K1 ++ L.drop (i + K1.length)).drop (i + K1.length + K2.length) =
    L.take i ++ K1 ++ K2 ++ L.drop (i + K1.length + K2.length) := by
  have hP : (L.take i).length = i := by simp; omega
  generalize L.take i = P at hP ⊢
  subst hP
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append, List.drop_drop]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (l := P) (by omega),
    List.drop_of_length_le (l := K1) (by omega),
    show P.length + K1.length + (P.length + K1.length + K2.length - P.length - K1.length) =
      P.length + K1.length + K2.length by omega]
  simp

theorem addr_add (A : BitVec 64) (i k : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

section
variable {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `ldr xt, [xb, #off]` inside an owned list. -/
theorem r_ldr64L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldr .W64 .X64 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) →
      Run pl (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ e1

/-- `stp xt1, xt2, [sp, #off]` inside an owned list (the stack frame). -/
theorem r_stp64sp {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]!` (pre-index: `sp := sp + off`) inside an owned list. -/
theorem r_stp64spPre {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.PreIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r (sp + off) ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, mkS_writeSp,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  rw [ha] at h
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2


/-- `ldp xt1, xt2, [sp, #off]` from bytes known to be `unpack64 v1 ++ unpack64 v2`. -/
theorem r_ldp64sp {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, ha, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC]
  exact h

/-- `ldp xt1, xt2, [sp], #off` (post-index: `sp := sp + off`). -/
theorem r_ldp64spPost {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)}
    {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.PostIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) (sp + off) ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  rw [← ha] at e1 r1 e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, mkS_writeSp, h1, h2, mkS_advancePC]
  exact h

end


end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall

section
variable {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) {m : Memory}
include hP

end

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem pc_step (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  addr_add b k 4

theorem rot12 {m : Memory} {X Y R : SepProp} (h : m ⊨ X ∗ Y ∗ R) : m ⊨ Y ∗ X ∗ R :=
  Satisfies.of_eq h

theorem rot13 {m : Memory} {X Y Z R : SepProp} (h : m ⊨ X ∗ Y ∗ Z ∗ R) : m ⊨ Z ∗ X ∗ Y ∗ R :=
  Satisfies.of_eq h

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Poly1305Boringssl

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n →
    accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [Poly1305Boringssl.ProofV2.accumulate_long R a (m1 ++ m2) (by simp; omega),
      Poly1305Boringssl.ProofV2.accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ (m1.drop 16) m2 (by simp; omega)

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem u32At_take' (L : List (BitVec 8)) (n off : Nat) (h : off + 4 ≤ n) :
    u32At (L.take n) off = u32At L off := by
  unfold u32At
  rw [List.drop_take, List.take_take, show min 4 (n - off) = 4 by omega]

theorem limbVal_hLimb_take (S : List (BitVec 8)) :
    limbVal (hLimb (S.take 56)) = limbVal (hLimb S) := by
  simp only [limbVal, hLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

theorem limbVal_rLimb_take (S : List (BitVec 8)) :
    limbVal (rLimb (S.take 56)) = limbVal (rLimb S) := by
  simp only [limbVal, rLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall

section
variable {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) {m : Memory}
include hP

theorem u_120 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 120) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x00000000000000f0#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_124 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 124) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffd0#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_128 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 128) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_132 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 132) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_136 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 136) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_140 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 140) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x000000000000003f#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_144 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 144) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_148 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 148) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_152 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 152) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_156 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 156) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_160 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 160) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_164 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 164) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) 0x0000000000000070#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_168 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 168) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x09#5) 0x0010#16 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_172 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 172) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_176 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 176) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_180 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 180) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x13#5) (Arm64.CondCode.CC)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_184 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 184) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) 0x010#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_188 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 188) =
    some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000002c#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_192 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 192) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x15#5) 0x038#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_196 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 196) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_200 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 200) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_204 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 204) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_208 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 208) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0a#5) 0x0000000000000001#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_212 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 212) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x001#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_216 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 216) =
    some (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_220 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 220) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x001#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_224 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 224) =
    some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffec#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_228 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 228) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_232 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 232) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_236 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 236) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_240 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 240) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_244 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 244) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) 0x010#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_248 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 248) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_252 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 252) =
    some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000018#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_256 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 256) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x15#5) 0x038#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_260 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 260) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_264 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 264) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x0010#16 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_268 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 268) =
    some (.bl (pl.base + BitVec.ofNat 64 364 - (pl.base + BitVec.ofNat 64 268))) :=
  fun hCL => fetch_bl_block hP (Or.inl rfl) hCL

theorem u_272 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 272) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_276 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 276) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x010#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_280 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 280) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000020#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_284 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 284) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x13#5) 0xfffffffffffffff0#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_288 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 288) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_292 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 292) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_296 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 296) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_300 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 300) =
    some (.bl (pl.base + BitVec.ofNat 64 364 - (pl.base + BitVec.ofNat 64 300))) :=
  fun hCL => fetch_bl_block hP (Or.inr (Or.inl rfl)) hCL

theorem u_304 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 304) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_308 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 308) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x000000000000000f#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_312 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 312) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) 0x0000000000000024#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_316 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 316) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_320 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 320) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x15#5) 0x038#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_324 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 324) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_328 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 328) =
    some (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_332 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 332) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_336 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 336) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_340 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 340) =
    some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xfffffffffffffff0#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_344 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 344) =
    some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x15#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_348 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 348) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_352 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 352) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_356 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 356) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000030#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem u_360 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 360) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

end

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall

/-! ## Flags of a 64-bit subtraction -/

theorem awc_sub (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1.toNat = (x.toNat + 2^64 - y.toNat) % 2^64 ∧
    (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) ∧
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  have hu : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = x.toNat + 2^64 - y.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [AddWithCarry64, if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hu]
  · simp only [AddWithCarry64, if_true, BitVec.truncate_eq_setWidth]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth, hu]
    simp; omega
  · simp only [AddWithCarry64, if_true, BitVec.msb_eq_decide, hu]
    simp only [decide_eq_decide]; omega

section
variable {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

section
variable (svc : State → State) (s : State)
theorem ex_moveWide (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide w op rd imm hw) s = execMoveWide w op rd imm hw s := rfl
theorem ex_condSelect (w : RegWidth) (op : CondSelectOp) (rd rn rm : Reg) (c : CondCode) :
    execInstWithSvc svc (.condSelect w op rd rn rm c) s = execCondSelect w op rd rn rm c s := rfl
theorem ex_bCond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) s =
      (if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC) := rfl
end

/-- `mov wd, #imm` (`movz wd, #imm`). -/
theorem r_movz32 {d : BitVec 5} {imm : BitVec 16}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.moveWide .W32 .MOVZ (.gpr d) imm 0))
    (hd : d ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = imm.toNat →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_moveWide]
    simp only [execMoveWide, State.writeReg, mkS_writeGpr, hd, if_false, mkS_advancePC]
    rfl
  case hv =>
    have := imm.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_zero]
    omega

/-- `sub xd, xn, xm`. -/
theorem r_sub64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + 2 ^ 64 - (r k).toNat) % 2 ^ 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
      mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_true]
    exact (awc_sub _ _).1

/-- `cmp xn, xm` (`subs xzr, xn, xm`). -/
theorem r_cmp64 {n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0))
    (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ q : PState, q.z = decide ((r n).toNat = (r k).toNat) →
      q.c = decide ((r k).toNat ≤ (r n).toNat) →
      Run pl (mkS s0 (pc + 4#64) r sp q m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hn, hk, if_false,
    mkS_writeXzr, mkS_advancePC, mkS_setPState, evalAddSub, shiftVal, shift64, Nat.zero_mod,
    BitVec.shiftLeft_zero, if_true]
  exact h _ (awc_sub _ _).2.1 (awc_sub _ _).2.2

/-- `cmp xn, #imm` (`subs xzr, xn, #imm`). -/
theorem r_cmp64imm {n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false))
    (hn : n ≠ 31#5 := by decide)
    (h : ∀ q : PState, q.z = decide ((r n).toNat = imm.toNat) →
      q.c = decide (imm.toNat ≤ (r n).toNat) →
      Run pl (mkS s0 (pc + 4#64) r sp q m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hn, if_false,
    mkS_writeXzr, mkS_advancePC, mkS_setPState, evalAddSub, Bool.false_eq_true, if_true]
  have e : (BitVec.setWidth 64 imm).toNat = imm.toNat := by
    have := imm.isLt; simp [BitVec.toNat_setWidth]; omega
  have := awc_sub (r n) (BitVec.setWidth 64 imm)
  rw [e] at this
  exact h _ this.2.1 this.2.2

/-- `subs xd, xn, #imm`. -/
theorem r_subs64imm {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ (w : BitVec 64) (q : PState), w.toNat = ((r n).toNat + 2 ^ 64 - imm.toNat) % 2 ^ 64 →
      q.z = decide ((r n).toNat = imm.toNat) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp q m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hn, hd, if_false,
    mkS_writeGpr, mkS_advancePC, mkS_setPState, evalAddSub, Bool.false_eq_true, if_true]
  have e : (BitVec.setWidth 64 imm).toNat = imm.toNat := by
    have := imm.isLt; simp [BitVec.toNat_setWidth]; omega
  have := awc_sub (r n) (BitVec.setWidth 64 imm)
  rw [e] at this
  exact h _ _ this.1 this.2.1

/-- `csel xd, xn, xm, lo` (`cc`). -/
theorem r_cselcc {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) .CC))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (if ps.c then r k else r n)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_condSelect]
  cases hc : ps.c <;>
    simp [execCondSelect, State.readReg, State.writeReg, hd, hn, hk, ConditionHolds, hc]

theorem r_bcond_t {c : CondCode} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.bCond c off))
    (hc : ConditionHolds c ps = true)
    (h : Run pl (mkS s0 (pc + off) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_bCond]; simp [hc]

theorem r_bcond_f {c : CondCode} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.bCond c off))
    (hc : ConditionHolds c ps = false)
    (h : Run pl (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_bCond]; simp [hc]

/-- `and xd, xn, #mask`. -/
theorem r_and64imm {d n : BitVec 5} {mask : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat &&& mask.toNat) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_and]

theorem and_f0 (x : Nat) (hx : x < 2 ^ 64) : x &&& (0xfffffffffffffff0#64 : BitVec 64).toNat = x / 16 * 16 := by
  rw [show (0xfffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 64 - 16 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 4
  · have h1 : (2 ^ 64 - 16 : Nat).testBit i = false := by
      interval_cases i <;> decide
    have h2 : (x / 16 * 16).testBit i = false := by
      rw [show x / 16 * 16 = 2 ^ 4 * (x / 2 ^ 4) by omega, Nat.testBit_two_pow_mul]
      simp; omega
    rw [h1, h2, Bool.and_false]
  · by_cases hi2 : i < 64
    · have h1 : (2 ^ 64 - 16 : Nat).testBit i = true := by
        interval_cases i <;> decide
      have h2 : (x / 16 * 16).testBit i = x.testBit i := by
        rw [show x / 16 * 16 = 2 ^ 4 * (x / 2 ^ 4) by omega, Nat.testBit_two_pow_mul,
          Nat.testBit_div_two_pow]
        simp only [show (4 ≤ i) = True by simp; omega, decide_true, Bool.true_and]
        congr 1; omega
      rw [h1, h2, Bool.and_true]
    · have h1 : x.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : (x / 16 * 16).testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_le_of_lt (by omega) (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))))
      rw [h1, h2, Bool.false_and]

theorem and_0f (x : Nat) : x &&& (0xf#64 : BitVec 64).toNat = x % 16 := by
  rw [show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `mov xd, xzr` (`orr xd, xzr, xzr`). -/
theorem r_movzr {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0))
    (hd : d ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, evalLogical, shiftVal, shift64]

/-! ## Byte loads from read-only bytes, byte stores, 64-bit stores -/

theorem canRead1 {m : Memory} {x : BitVec 64} (hr : (m.perm x).r = true)
    (hl : m.isLazyFree x = false) : m.canRead x 1 = true :=
  canRead_of fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using And.intro hr hl

theorem canWrite1 {m : Memory} {x : BitVec 64} (hw : m.perm x = some Perm.rw) :
    m.canWrite x 1 = true :=
  canWrite_of fun i hi => by
    have : i = 0 := by omega
    subst this; simpa using hw

/-- `ldrb wt, [xb], #1` from read-only bytes `L` at `A`. -/
theorem r_ldrbPost {t b : BitVec 5} {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr b) 1#64)))
    (hs : m ⊨ (A ↦ᵣ L) ∗ F) (ha : r b = A + BitVec.ofNat 64 i) (hi : i < L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide) (htb : t ≠ b := by decide)
    (h : ∀ w : BitVec 64, w.setWidth 8 = L[i] →
      Run pl (mkS s0 (pc + 4#64) (upd (upd r b (r b + 1#64)) t w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, l1⟩ := sat_bytesRO_read hs i hi
  have hcr := canRead1 r1 l1
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, MemWidth.bytes,
    Memory.readSized, State.writeReg, State.writeReg64, ht]
  rw [← ha] at hcr e1
  simp only [hcr, Bool.not_true, Bool.false_eq_true, if_false, e1]
  refine Run.congr ?_ (h ((L[i]).setWidth 64) ?_)
  · simp [mkS, beq_iff_eq, hb, ht, RegFile.write, upd, State.advancePC]
    constructor <;> funext j <;> by_cases hj : j = t <;> by_cases hj' : j = b <;> simp_all
  · apply BitVec.eq_of_toNat_eq; have := (L[i]).isLt
    simp

theorem extendVal_uxtx (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by
  simp [extendVal]

/-- `ldrb wt, [xb, xk]` from read-only bytes `L` at `A`. -/
theorem r_ldrbReg {t b k : BitVec 5} {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr b) (.gpr k) .UXTX 0)))
    (hs : m ⊨ (A ↦ᵣ L) ∗ F) (ha : r b + r k = A + BitVec.ofNat 64 i) (hi : i < L.length)
    (hb : b ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.setWidth 8 = L[i] →
      Run pl (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, l1⟩ := sat_bytesRO_read hs i hi
  have hcr := canRead1 r1 l1
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, hk, extendVal_uxtx,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  rw [← ha] at hcr e1
  simp only [hcr, Bool.not_true, Bool.false_eq_true, if_false, e1]
  refine h _ ?_
  apply BitVec.eq_of_toNat_eq
  simp

/-- `strb wt, [xb, xk]` into owned bytes `L` at `A`. -/
theorem r_strbReg {t b k : BitVec 5} {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.str .B8 (.gpr t) (.RegOffset (.gpr b) (.gpr k) .UXTX 0)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + r k = A + BitVec.ofNat 64 i) (hi : i < L.length)
    (hb : b ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory, (m' ⊨ (A ↦ₛ L.set i ((r t).setWidth 8)) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, w1, -⟩ := sat_bytes_read hs i hi
  have hcw := canWrite1 w1
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, hk, ht, extendVal_uxtx,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, BitVec.truncate_eq_setWidth]
  rw [← ha] at hcw
  simp only [hcw, Bool.not_true, Bool.false_eq_true, if_false]
  rw [ha]
  exact h _ (sat_bytes_write hs i hi _)

/-- `str xt, [xb, #off]` into owned bytes `L` at `A`. -/
theorem r_str64L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.str .X64 (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t) ++ L.drop (i + 8))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ht, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC]
  exact h _ (sat_write64_at hs hi _)

/-- `str xzr, [xb, #off]` into owned bytes `L` at `A`. -/
theorem r_str64zr {b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.str .X64 .xzr (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 0#64 ++ L.drop (i + 8))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, mkS_readXzr, hb, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC]
  exact h _ (sat_write64_at hs hi _)

end

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

/-- The part of `Rep` about the struct fields that update reads or writes: the 56 limb bytes `B`,
the 16-byte buffer `Buf` and the 8-byte `buf_used` field `U`, for the message `m` so far and the
clamped `r` value `Rk`. -/
def RepF (Rk : Nat) (B Buf U m : List (BitVec 8)) : Prop :=
  B.length = 56 ∧ Buf.length = 16 ∧ U.length = 8 ∧ StateOk B ∧ limbVal (rLimb B) = Rk ∧
  leBytesToNum U = m.length % 16 ∧ Buf.take (m.length % 16) = m.drop (m.length / 16 * 16) ∧
  limbVal (hLimb B) % p1305 = accumulate Rk 0 (m.take (m.length / 16 * 16)) % p1305

theorem limbVal_rLimb_of_take36 {B B' : List (BitVec 8)} (h : B'.take 36 = B.take 36) :
    limbVal (rLimb B') = limbVal (rLimb B) := by
  have e : ∀ X : List (BitVec 8), limbVal (rLimb X) = limbVal (rLimb (X.take 36)) := by
    intro X
    simp only [limbVal, rLimb]
    rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
      u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]
  rw [e B', h, ← e B]

/-- Bytes `X` appended to the buffer, which stays partial. -/
theorem rep_fill {Rk : Nat} {B Buf U U' m X : List (BitVec 8)} (hR : RepF Rk B Buf U m)
    (hX : m.length % 16 + X.length < 16) (hU' : leBytesToNum U' = m.length % 16 + X.length)
    (hU'l : U'.length = 8) :
    RepF Rk B (Buf.take (m.length % 16) ++ X ++ Buf.drop (m.length % 16 + X.length)) U' (m ++ X) := by
  obtain ⟨hB, hBuf, -, hok, hr, -, hbuf, hacc⟩ := hR
  have e1 : (m ++ X).length % 16 = m.length % 16 + X.length := by simp; omega
  have e2 : (m ++ X).length / 16 * 16 = m.length / 16 * 16 := by simp; omega
  have hk : m.length / 16 * 16 ≤ m.length := by omega
  refine ⟨hB, ?_, hU'l, hok, hr, ?_, ?_, ?_⟩
  · simp [hBuf]; omega
  · rw [hU', e1]
  · rw [e1, e2, List.drop_append_of_le_length hk, ← hbuf]
    have hl : (Buf.take (m.length % 16) ++ X).length = m.length % 16 + X.length := by
      simp [hBuf]; omega
    exact List.take_left' hl
  · rw [e2, List.take_append_of_le_length hk, hacc]

/-- The buffer filled up to a whole block and absorbed by the block routine (`blocksSpecRw` on the
buffer), then `buf_used = 0`. -/
theorem rep_full {Rk : Nat} {B B' Buf U U' m X : List (BitVec 8)} (hR : RepF Rk B Buf U m)
    (hX : m.length % 16 + X.length = 16) (hok' : StateOk B') (h36 : B'.take 36 = B.take 36)
    (hacc' : limbVal (hLimb B') % p1305 =
      accumulate (limbVal (rLimb B)) (limbVal (hLimb B))
        (Buf.take (m.length % 16) ++ X ++ Buf.drop (m.length % 16 + X.length)) % p1305)
    (hU' : leBytesToNum U' = 0) (hU'l : U'.length = 8) :
    RepF Rk B' (Buf.take (m.length % 16) ++ X ++ Buf.drop (m.length % 16 + X.length)) U' (m ++ X) := by
  obtain ⟨hB, hBuf, -, hok, hr, -, hbuf, hacc⟩ := hR
  have e1 : (m ++ X).length % 16 = 0 := by simp; omega
  have e2 : (m ++ X).length / 16 * 16 = (m ++ X).length := by simp; omega
  have hk : m.length / 16 * 16 ≤ m.length := by omega
  have hd : Buf.drop (m.length % 16 + X.length) = [] := List.drop_of_length_le (by omega)
  refine ⟨hok'.1, ?_, hU'l, hok', ?_, ?_, ?_, ?_⟩
  · simp [hBuf]; omega
  · rw [limbVal_rLimb_of_take36 h36, hr]
  · rw [hU', e1]
  · rw [e1]; simp; omega
  · rw [e2, List.take_of_length_le (le_refl _), hacc', hd, List.append_nil, hbuf, hr,
      Poly1305Boringssl.ProofV2.accumulate_mod _ _ _ _ hacc,
      ← accumulate_append _ (m.length / 16) 0 _ _ (by simp; omega), ← List.append_assoc,
      List.take_append_drop]

/-- Whole blocks `X` absorbed from the input (`blocksSpec`), with an empty buffer. -/
theorem rep_blocks {Rk : Nat} {B B' Buf U m X : List (BitVec 8)} (hR : RepF Rk B Buf U m)
    (hm : m.length % 16 = 0) (hX : X.length % 16 = 0) (hok' : StateOk B')
    (h36 : B'.take 36 = B.take 36)
    (hacc' : limbVal (hLimb B') % p1305 =
      accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) X % p1305) :
    RepF Rk B' Buf U (m ++ X) := by
  obtain ⟨hB, hBuf, hU, hok, hr, hu, hbuf, hacc⟩ := hR
  have e1 : (m ++ X).length % 16 = m.length % 16 := by simp; omega
  have e2 : (m ++ X).length / 16 * 16 = (m ++ X).length := by simp; omega
  have e3 : m.length / 16 * 16 = m.length := by omega
  refine ⟨hok'.1, hBuf, hU, hok', ?_, ?_, ?_, ?_⟩
  · rw [limbVal_rLimb_of_take36 h36, hr]
  · rw [hu, e1]
  · rw [e1, hm, e2]; simp
  · rw [e2, List.take_of_length_le (le_refl _), hacc', hr,
      Poly1305Boringssl.ProofV2.accumulate_mod _ _ _ _ hacc, e3, List.take_of_length_le (le_refl _),
      ← accumulate_append _ (m.length / 16) 0 _ _ (by omega)]

/-! ## `Rep` and its fields -/

theorem split4 (S : List (BitVec 8)) :
    S = S.take 56 ++ (S.drop 56).take 16 ++ (S.drop 72).take 8 ++ S.drop 80 := by
  have e1 : S.drop 72 = (S.drop 56).drop 16 := by rw [List.drop_drop]
  have e2 : S.drop 80 = ((S.drop 56).drop 16).drop 8 := by rw [List.drop_drop, List.drop_drop]
  rw [e1, e2]
  simp only [List.append_assoc, List.take_append_drop]

theorem rep_split {a : BitVec 64} {st key m : List (BitVec 8)} (h : Poly1305BoringsslV2.Rep a st key m) :
    ∃ A B Buf U Rest : List (BitVec 8), st = A ++ B ++ Buf ++ U ++ Rest ∧
      A.length = (64 - a.toNat % 64) % 64 ∧ Rest.length + A.length = 432 ∧ key.length = 32 ∧
      Rest.take 16 = key.drop 16 ∧ RepF (clamp (leBytesToNum (key.take 16))) B Buf U m := by
  obtain ⟨hst, hkey, hok, hrv, hbu, hbuf, hkf, hacc⟩ := h
  generalize hoffdef : (64 - a.toNat % 64) % 64 = off at hok hrv hbu hbuf hkf hacc
  have hoff : off < 64 := by omega
  generalize hSdef : st.drop off = S at hok hrv hbu hbuf hkf hacc
  have hSl : S.length = 512 - off := by rw [← hSdef]; simp [hst]
  refine ⟨st.take off, S.take 56, (S.drop 56).take 16, (S.drop 72).take 8, S.drop 80, ?_, ?_, ?_,
    hkey, hkf, ?_⟩
  · have := split4 S
    calc st = st.take off ++ st.drop off := (List.take_append_drop _ _).symm
      _ = st.take off ++ S := by rw [hSdef]
      _ = _ := by conv_lhs => rw [this]
                  simp only [List.append_assoc]
  · simp [hst]; omega
  · simp [hSl]; omega
  · refine ⟨by simp [hSl]; omega, by simp [hSl]; omega, by simp [hSl]; omega, hok, ?_, ?_, ?_, ?_⟩
    · rw [limbVal_rLimb_take]; exact hrv
    · exact hbu
    · rw [List.take_take, Nat.min_eq_left (by omega)]; exact hbuf
    · rw [limbVal_hLimb_take]; exact hacc

theorem rep_join {a : BitVec 64} {A B Buf U Rest key m : List (BitVec 8)}
    (hA : A.length = (64 - a.toNat % 64) % 64) (hRest : Rest.length + A.length = 432)
    (hkey : key.length = 32) (hk : Rest.take 16 = key.drop 16)
    (hR : RepF (clamp (leBytesToNum (key.take 16))) B Buf U m) :
    (A ++ B ++ Buf ++ U ++ Rest).length = 512 ∧ Poly1305BoringsslV2.Rep a (A ++ B ++ Buf ++ U ++ Rest) key m := by
  obtain ⟨hB, hBuf, hU, hok, hr, hu, hbuf, hacc⟩ := hR
  have hl : (A ++ B ++ Buf ++ U ++ Rest).length = 512 := by simp; omega
  refine ⟨hl, hl, hkey, ?_⟩
  have hd : (A ++ B ++ Buf ++ U ++ Rest).drop ((64 - a.toNat % 64) % 64) = B ++ (Buf ++ (U ++ Rest)) := by
    rw [← hA]; simp [List.append_assoc]
  simp only [hd]
  have t56 : (B ++ (Buf ++ (U ++ Rest))).take 56 = B := List.take_left' hB
  have d56 : (B ++ (Buf ++ (U ++ Rest))).drop 56 = Buf ++ (U ++ Rest) := by
    rw [List.drop_append, List.drop_of_length_le (by omega)]; simp [hB]
  have d72 : (B ++ (Buf ++ (U ++ Rest))).drop 72 = U ++ Rest := by
    rw [show 72 = 56 + 16 by rfl, ← List.drop_drop, d56, List.drop_append, List.drop_of_length_le (by omega)]
    simp [hBuf]
  have d80 : (B ++ (Buf ++ (U ++ Rest))).drop 80 = Rest := by
    rw [show 80 = 72 + 8 by rfl, ← List.drop_drop, d72, List.drop_append, List.drop_of_length_le (by omega)]
    simp [hU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t56]; exact hok
  · rw [← limbVal_rLimb_take, t56]; exact hr
  · rw [d72, List.take_left' hU]; exact hu
  · rw [d56, List.take_append_of_le_length (by omega)]; exact hbuf
  · rw [d80]; exact hk
  · rw [← limbVal_hLimb_take, t56]; exact hacc

/-- The memory of the state buffer cut at the fields. -/
theorem pieces_eq (a : BitVec 64) (A B Buf U Rest : List (BitVec 8)) (hB : B.length = 56)
    (hBuf : Buf.length = 16) (hU : U.length = 8) :
    (a ↦ₛ (A ++ B ++ Buf ++ U ++ Rest)) =
      (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 A.length) ↦ₛ B) ∗
        ((a + BitVec.ofNat 64 A.length + BitVec.ofNat 64 56) ↦ₛ Buf) ∗
        ((a + BitVec.ofNat 64 A.length + BitVec.ofNat 64 72) ↦ₛ U) ∗
        ((a + BitVec.ofNat 64 A.length + BitVec.ofNat 64 80) ↦ₛ Rest) := by
  simp only [pointsToBytes_append, List.length_append, hB, hBuf, hU, addr_add, sepConj_assoc]

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

theorem fill_step (Bf inp : List (BitVec 8)) (p i k : Nat) (hp : p + k + 1 ≤ Bf.length)
    (hi : i + k + 1 ≤ inp.length) :
    (Bf.set p (inp[i]'(by omega))).take (p+1) ++ (inp.drop (i+1)).take k ++
        (Bf.set p (inp[i]'(by omega))).drop (p+1+k) =
      Bf.take p ++ (inp.drop i).take (k+1) ++ Bf.drop (p+(k+1)) := by
  rw [List.set_eq_take_append_cons_drop, if_pos (by omega)]
  rw [List.drop_eq_getElem_cons (by omega : i < inp.length)]
  have hl : (Bf.take p).length = p := by simp; omega
  simp only [List.take_succ_cons, List.append_assoc, List.cons_append]
  rw [List.take_append, List.drop_append, hl, List.take_of_length_le (by omega),
    List.drop_of_length_le (l := List.take p Bf) (by omega), show p + 1 - p = 1 by omega,
    show p + 1 + k - p = k + 1 by omega]
  simp [List.drop_drop]
  omega

theorem fill_one (Bf inp : List (BitVec 8)) (p i : Nat) (hp : p + 1 ≤ Bf.length)
    (hi : i + 1 ≤ inp.length) :
    Bf.set p (inp[i]'(by omega)) = Bf.take p ++ (inp.drop i).take (0+1) ++ Bf.drop (p+(0+1)) := by
  rw [← fill_step Bf inp p i 0 (by omega) (by omega)]
  simp

theorem upd_far (r : BitVec 5 → BitVec 64) (i : BitVec 5) (x : BitVec 64) {j : BitVec 5}
    {lo hi : Nat} (hj : j.toNat < lo ∨ hi < j.toNat) (hi1 : lo ≤ i.toNat ∧ i.toNat ≤ hi) :
    upd r i x j = r j := by
  rw [upd_apply, if_neg]; intro e; subst e; omega

theorem bv_ofNat_of_toNat {w : BitVec 64} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  subst h; simp

theorem rot21 {m : Memory} {X Y R : SepProp} (h : m ⊨ Y ∗ X ∗ R) : m ⊨ X ∗ Y ∗ R :=
  Satisfies.of_eq h

set_option maxHeartbeats 4000000 in
/-- One pass of loop 1's body, offsets 204..220, up to the `b.ne` at 224. -/
theorem body1 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {sp S ip : BitVec 64} {v : BitVec 5 → BitVec 128} {U inp Bf : List (BitVec 8)}
    {Fr : SepProp} {Q : State → Prop} {u i c : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory}
    (hrun : s0.status = .Running) (hUl : U.length = 8) (hU : leBytesToNum U = u)
    (hBf : Bf.length = 16) (hui : u + i < 16) (hi : i < inp.length)
    (h21 : r 21#5 = S) (h9 : r 9#5 = S + BitVec.ofNat 64 (56 + i))
    (h10 : r 10#5 = ip + BitVec.ofNat 64 i) (h11 : (r 11#5).toNat = c) (hc : 1 ≤ c)
    (hs : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Bf) ∗ (ip ↦ᵣ inp) ∗ Fr)
    (hK : ∀ (r4 : BitVec 5 → BitVec 64) (q : PState) (m4 : Memory),
      r4 21#5 = S → r4 9#5 = S + BitVec.ofNat 64 (56 + (i + 1)) →
      r4 10#5 = ip + BitVec.ofNat 64 (i + 1) → (r4 11#5).toNat = c - 1 → q.z = decide (c = 1) →
      (∀ j : BitVec 5, j.toNat < 9 ∨ 13 < j.toNat → r4 j = r j) →
      (m4 ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Bf.set (u + i) inp[i]) ∗
        (ip ↦ᵣ inp) ∗ Fr) →
      Run pl (mkS s0 (pl.base + BitVec.ofNat 64 224) r4 sp q m4 v) Q) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 204) r sp ps m v) Q := by
  -- 204: ldr x12, [x21, #0x48]
  refine r_ldr64L hrun (u_204 hP) hs (A := S + BitVec.ofNat 64 72) (i := 0)
    (by rw [h21]; simp) (by omega) (h := fun x12 h12 => ?_)
  simp only [List.drop_zero, List.take_of_length_le (le_of_eq hUl), hU] at h12
  have e12 : x12 = BitVec.ofNat 64 u := bv_ofNat_of_toNat h12
  rw [pc_step]
  -- 208: ldrb w13, [x10], #1
  refine r_ldrbPost hrun (u_208 hP) (rot13 hs) (i := i)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h10]) hi (h := fun x13 h13 => ?_)
  rw [pc_step]
  -- 212: subs x11, x11, #1
  refine r_subs64imm hrun (u_212 hP) (h := fun x11 q h11' hz => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h11] at h11' hz
  rw [pc_step]
  -- 216: strb w13, [x9, x12]
  refine r_strbReg hrun (u_216 hP) (rot12 hs) (i := u + i)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h9, e12, addr_add]; congr 2; omega)
    (by omega) (h := fun m4 hs4 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h13] at hs4
  rw [pc_step]
  -- 220: add x9, x9, #1
  refine r_addImm64 hrun (u_220 hP) (h := ?_)
  rw [pc_step]
  refine hK _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ (rot21 hs4)
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h9]
    rw [show (0x001#12 : BitVec 12).toNat = 1 from rfl, addr_add]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h10]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addr_add]
  · have hb := (r 11#5).isLt
    rw [h11] at hb
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [h11']
    have : (0x001#12 : BitVec 12).toNat = 1 := rfl
    rw [this]; omega
  · rw [hz]; simp
  · intro j hj
    rw [upd_far _ _ _ hj (by decide), upd_far _ _ _ hj (by decide), upd_far _ _ _ hj (by decide),
      upd_far _ _ _ hj (by decide), upd_far _ _ _ hj (by decide)]

set_option maxHeartbeats 4000000 in
/-- Loop 1 (offsets 204..224) with `k + 1` bytes left, `i` done. -/
theorem loop1 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {sp S ip : BitVec 64} {v : BitVec 5 → BitVec 128} {U inp : List (BitVec 8)}
    {Fr : SepProp} {Q : State → Prop} {u : Nat}
    (hrun : s0.status = .Running) (hUl : U.length = 8) (hU : leBytesToNum U = u) :
    ∀ (k i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (Bf : List (BitVec 8)),
    Bf.length = 16 → u + i + k + 1 ≤ 16 → i + k + 1 ≤ inp.length →
    r 21#5 = S → r 9#5 = S + BitVec.ofNat 64 (56 + i) → r 10#5 = ip + BitVec.ofNat 64 i →
    (r 11#5).toNat = k + 1 →
    (m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Bf) ∗ (ip ↦ᵣ inp) ∗ Fr) →
    (∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory),
      (∀ j : BitVec 5, j.toNat < 9 ∨ 13 < j.toNat → r' j = r j) →
      (m' ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗
        ((S + BitVec.ofNat 64 56) ↦ₛ (Bf.take (u + i) ++ (inp.drop i).take (k + 1) ++
          Bf.drop (u + i + (k + 1)))) ∗ (ip ↦ᵣ inp) ∗ Fr) →
      Run pl (mkS s0 (pl.base + BitVec.ofNat 64 228) r' sp ps' m' v) Q) →
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 204) r sp ps m v) Q := by
  intro k
  induction k with
  | zero =>
    intro i r ps m Bf hBf hui hi h21 h9 h10 h11 hs hK
    refine body1 hP hrun hUl hU hBf (by omega) (by omega) h21 h9 h10 h11 (le_refl _) hs ?_
    intro r4 q m4 _ _ _ _ hz hfar hs4
    -- 224: b.ne (not taken)
    refine r_bcond_f hrun (u_224 hP) (by simp [ConditionHolds, hz]) (h := ?_)
    rw [pc_step]
    rw [fill_one Bf inp (u + i) i (by omega) (by omega)] at hs4
    exact hK r4 q m4 hfar hs4
  | succ k ih =>
    intro i r ps m Bf hBf hui hi h21 h9 h10 h11 hs hK
    refine body1 hP hrun hUl hU hBf (by omega) (by omega) h21 h9 h10 h11 (by omega) hs ?_
    intro r4 q m4 h21' h9' h10' h11' hz hfar hs4
    -- 224: b.ne (taken, back to 204)
    refine r_bcond_t hrun (u_224 hP) (by simp [ConditionHolds, hz]) (h := ?_)
    rw [show pl.base + BitVec.ofNat 64 224 + 0xffffffffffffffec#64 = pl.base + BitVec.ofNat 64 204 by
      rw [BitVec.add_assoc]; rfl]
    refine ih (i + 1) r4 q m4 _ (by simp [hBf]) (by omega) (by omega) h21' h9' h10'
      (by rw [h11']; omega) hs4 ?_
    intro r' ps' m' hfar' hs'
    refine hK r' ps' m' (fun j hj => (hfar' j hj).trans (hfar j hj)) ?_
    rw [← fill_step Bf inp (u + i) i (k + 1) (by omega) (by omega)]
    have e : u + (i + 1) = u + i + 1 := by omega
    have e2 : u + i + 1 + (k + 1) = u + (i + 1) + (k + 1) := by omega
    rw [e2, ← e]
    exact hs'

set_option maxHeartbeats 4000000 in
/-- One pass of loop 2's body, offsets 324..336, up to the `b.ne` at 340. -/
theorem body2 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {sp S ip : BitVec 64} {v : BitVec 5 → BitVec 128} {inp Bf : List (BitVec 8)}
    {Fr : SepProp} {Q : State → Prop} {k0 j t : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory}
    (hrun : s0.status = .Running) (hBf : Bf.length = 16) (hjt : j < t) (ht : t ≤ 16)
    (hi : k0 + t ≤ inp.length)
    (h20 : r 20#5 = ip + BitVec.ofNat 64 k0) (h9 : r 9#5 = S + BitVec.ofNat 64 56)
    (h8 : r 8#5 = BitVec.ofNat 64 j) (h19 : (r 19#5).toNat = t)
    (hs : m ⊨ ((S + BitVec.ofNat 64 56) ↦ₛ Bf) ∗ (ip ↦ᵣ inp) ∗ Fr)
    (hK : ∀ (r4 : BitVec 5 → BitVec 64) (q : PState) (m4 : Memory),
      r4 20#5 = ip + BitVec.ofNat 64 k0 → r4 9#5 = S + BitVec.ofNat 64 56 →
      r4 8#5 = BitVec.ofNat 64 (j + 1) → (r4 19#5).toNat = t → q.z = decide (t = j + 1) →
      (∀ i : BitVec 5, i.toNat < 8 ∨ 10 < i.toNat → r4 i = r i) →
      (m4 ⊨ ((S + BitVec.ofNat 64 56) ↦ₛ Bf.set j (inp[k0 + j]'(by omega))) ∗ (ip ↦ᵣ inp) ∗ Fr) →
      Run pl (mkS s0 (pl.base + BitVec.ofNat 64 340) r4 sp q m4 v) Q) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 324) r sp ps m v) Q := by
  -- 324: ldrb w10, [x20, x8]
  refine r_ldrbReg hrun (u_324 hP) (rot12 hs) (i := k0 + j)
    (by rw [h20, h8, addr_add]) (by omega) (h := fun x10 h10 => ?_)
  rw [pc_step]
  -- 328: strb w10, [x9, x8]
  refine r_strbReg hrun (u_328 hP) hs (i := j)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h9, h8])
    (by omega) (h := fun m4 hs4 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h10] at hs4
  rw [pc_step]
  -- 332: add x8, x8, #1
  refine r_addImm64 hrun (u_332 hP) (h := ?_)
  rw [pc_step]
  -- 336: cmp x19, x8
  refine r_cmp64 hrun (u_336 hP) (h := fun q hz _ => ?_)
  rw [pc_step]
  have e8 : r 8#5 + BitVec.ofNat 64 (0x001#12 : BitVec 12).toNat = BitVec.ofNat 64 (j + 1) := by
    rw [h8, show (0x001#12 : BitVec 12).toNat = 1 from rfl, BitVec.ofNat_add]
  refine hK _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hs4
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h9]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, e8]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, e8, h19] at hz
    rw [hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro i hi
    rw [upd_far _ _ _ hi (by decide), upd_far _ _ _ hi (by decide)]

set_option maxHeartbeats 4000000 in
/-- Loop 2 (offsets 324..340) with `c + 1` bytes left, `j` done. -/
theorem loop2 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {sp S ip : BitVec 64} {v : BitVec 5 → BitVec 128} {inp : List (BitVec 8)}
    {Fr : SepProp} {Q : State → Prop} {k0 t : Nat}
    (hrun : s0.status = .Running) (ht : t ≤ 16) (hi : k0 + t ≤ inp.length) :
    ∀ (c j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (Bf : List (BitVec 8)),
    Bf.length = 16 → j + c + 1 = t →
    r 20#5 = ip + BitVec.ofNat 64 k0 → r 9#5 = S + BitVec.ofNat 64 56 →
    r 8#5 = BitVec.ofNat 64 j → (r 19#5).toNat = t →
    (m ⊨ ((S + BitVec.ofNat 64 56) ↦ₛ Bf) ∗ (ip ↦ᵣ inp) ∗ Fr) →
    (∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory),
      (∀ i : BitVec 5, i.toNat < 8 ∨ 10 < i.toNat → r' i = r i) →
      (m' ⊨ ((S + BitVec.ofNat 64 56) ↦ₛ (Bf.take j ++ (inp.drop (k0 + j)).take (c + 1) ++
          Bf.drop (j + (c + 1)))) ∗ (ip ↦ᵣ inp) ∗ Fr) →
      Run pl (mkS s0 (pl.base + BitVec.ofNat 64 344) r' sp ps' m' v) Q) →
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 324) r sp ps m v) Q := by
  intro c
  induction c with
  | zero =>
    intro j r ps m Bf hBf hjt h20 h9 h8 h19 hs hK
    refine body2 hP hrun hBf (by omega) ht hi h20 h9 h8 h19 hs ?_
    intro r4 q m4 _ _ _ _ hz hfar hs4
    -- 340: b.ne (not taken)
    refine r_bcond_f hrun (u_340 hP) (by simp [ConditionHolds, hz]; omega) (h := ?_)
    rw [pc_step]
    rw [fill_one Bf inp j (k0 + j) (by omega) (by omega)] at hs4
    exact hK r4 q m4 hfar hs4
  | succ c ih =>
    intro j r ps m Bf hBf hjt h20 h9 h8 h19 hs hK
    refine body2 hP hrun hBf (by omega) ht hi h20 h9 h8 h19 hs ?_
    intro r4 q m4 h20' h9' h8' h19' hz hfar hs4
    -- 340: b.ne (taken, back to 324)
    refine r_bcond_t hrun (u_340 hP) (by simp [ConditionHolds, hz]; omega) (h := ?_)
    rw [show pl.base + BitVec.ofNat 64 340 + 0xfffffffffffffff0#64 = pl.base + BitVec.ofNat 64 324 by
      rw [BitVec.add_assoc]; rfl]
    refine ih (j + 1) r4 q m4 _ (by simp [hBf]) (by omega) h20' h9' h8' h19' hs4 ?_
    intro r' ps' m' hfar' hs'
    refine hK r' ps' m' (fun i hi => (hfar' i hi).trans (hfar i hi)) ?_
    rw [← fill_step Bf inp j (k0 + j) (c + 1) (by omega) (by omega)]
    have e : k0 + (j + 1) = k0 + j + 1 := by omega
    have e2 : j + 1 + (c + 1) = j + 1 + (c + 1) := rfl
    rw [← e]
    exact hs'

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

theorem block_rw_ok {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) :
    subroutine_ok (prog pl) (pl.base + BitVec.ofNat 64 364) Poly1305BoringsslV2.blocksSpecRw :=
  Poly1305BoringsslV2.internalOk_poly1305_update_rw.2 pl hP

theorem block_ro_ok {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) :
    subroutine_ok (prog pl) (pl.base + BitVec.ofNat 64 364) Poly1305Boringssl.blocksSpec :=
  Poly1305BoringsslV2.internalOk_poly1305_update.2 pl hP

set_option maxHeartbeats 4000000 in
/-- Offsets 256..268: `add x1, x21, #0x38; mov x0, x21; mov w2, #16; bl poly1305_update` on the
struct limbs `B` and the full buffer `Buf`, through `blocksSpecRw`. -/
theorem call1 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 S : BitVec 64} {B Buf T0 : List (BitVec 8)} {Fc : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (h21 : r 21#5 = S) (hBuf : Buf.length = 16) (hT0 : T0.length = 16) (hok : StateOk B)
    (hs : m ⊨ ((sp0 - 64#64) ↦ₛ T0) ∗ (S ↦ₛ B) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ Fc)
    (hK : ∀ (sf : State) (T0' B' : List (BitVec 8)), sf.status = .Running →
      calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ → KeptRegs sf r → T0'.length = 16 →
      StateOk B' → B'.take 36 = B.take 36 →
      limbVal (hLimb B') % p1305 = accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) Buf % p1305 →
      (sf.mem ⊨ ((sp0 - 64#64) ↦ₛ T0') ∗ (S ↦ₛ B') ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ Fc) →
      Run pl (mkS sf (pl.base + BitVec.ofNat 64 272) sf.regs.regs (sp0 - 48#64) sf.pstate sf.mem
        sf.vregs.regs) Q) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 256) r (sp0 - 48#64) ps m v) Q := by
  -- 256: add x1, x21, #0x38
  refine r_addImm64 hrun (u_256 hP) (h := ?_)
  rw [pc_step]
  -- 260: mov x0, x21
  refine r_mov64 hrun (u_260 hP) (h := ?_)
  rw [pc_step]
  -- 264: mov w2, #16
  refine r_movz32 hrun (u_264 hP) (h := fun x2 h2 => ?_)
  rw [pc_step]
  -- 268: bl
  set R2 := upd (upd (upd r 1#5 (r 21#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat)) 0#5
    (upd r 1#5 (r 21#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat) 21#5)) 2#5 x2 with hR2
  set S1 := mkS s0 (pl.base + BitVec.ofNat 64 364) (upd R2 30#5 (pl.base + BitVec.ofNat 64 268 + 4#64))
    (sp0 - 48#64) ps m v with hS1
  have e0 : S1.readReg64 Reg.x0 = S := by
    simp [hS1, hR2, Reg.x0, upd_apply, h21]
  have e1 : S1.readReg64 Reg.x1 = S + BitVec.ofNat 64 56 := by
    simp only [hS1, hR2, Reg.x1, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
    rfl
  have e2 : (S1.readReg64 Reg.x2).toNat = Buf.length := by
    simp only [hS1, hR2, Reg.x2, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, h2, hBuf]
    rfl
  have esf : stackFrame S1 16 = memRegion (sp0 - 64#64) 16 := by
    show memRegion (sp0 - 48#64 - BitVec.ofNat 64 16) 16 = _
    rw [show sp0 - 48#64 - BitVec.ofNat 64 16 = sp0 - 64#64 by bv_omega]
  have h2' := sat_sep_mono hs (bytes_entails_memRegion _ _)
  rw [hT0] at h2'
  refine Run.call Poly1305BoringsslV2.blocksSpecRw (block_rw_ok hP) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (B, Buf) Fc hrun (u_268 hP) hal ?_ ?_
  · show m ⊨ (⌜StateOk B ∧ (S1.readReg64 Reg.x2).toNat = Buf.length⌝ ∗
      (S1.readReg64 Reg.x0 ↦ₛ B) ∗ (S1.readReg64 Reg.x1 ↦ₛ Buf) ∗ stackFrame S1 16) ∗ Fc
    rw [e0, e1, esf, sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hok, e2⟩, Satisfies.of_eq h2'⟩
  · intro sf hrunf hpcf hspf hkept hvf hpost
    change sf.mem ⊨ ((∃∗ st' : List (BitVec 8), (S1.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = B.take 36 ∧
            limbVal (hLimb st') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) Buf % p1305⌝) ∗
        (S1.readReg64 Reg.x1 ↦ₛ Buf) ∗ stackFrame sf 16) ∗ Fc at hpost
    rw [e0, e1, sepConj_assoc, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨B', hpost⟩ := hpost
    have hp1 := Satisfies.of_eq hpost (Q := ⌜StateOk B' ∧ B'.take 36 = B.take 36 ∧
            limbVal (hLimb B') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) Buf % p1305⌝ ∗
      (stackFrame sf 16 ∗ (S ↦ₛ B') ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ Fc))
    rw [sat_pure_sep] at hp1
    obtain ⟨⟨hok', h36, hacc'⟩, hp2⟩ := hp1
    have esf' : stackFrame sf 16 = memRegion (sp0 - 64#64) 16 := by
      show memRegion (sf.sp - BitVec.ofNat 64 16) 16 = _
      rw [hspf, show sp0 - 48#64 - BitVec.ofNat 64 16 = sp0 - 64#64 by bv_omega]
    rw [esf'] at hp2
    have hp3 := sat_sep_mono hp2 (memRegion_entails_bytes _ 16 (by norm_num))
    rw [sepExists_sepConj, sat_sepExists] at hp3
    obtain ⟨T0', hp3⟩ := hp3
    rw [sepConj_assoc, sat_pure_sep] at hp3
    obtain ⟨hT0', hp3⟩ := hp3
    have hrb : mkS sf (pl.base + BitVec.ofNat 64 272) sf.regs.regs (sp0 - 48#64) sf.pstate sf.mem
        sf.vregs.regs = sf := by
      rw [show pl.base + BitVec.ofNat 64 272 = sf.pc by rw [hpcf, pc_add], ← hspf]; rfl
    refine Run.congr hrb (hK sf T0' B' hrunf hvf ?_ hT0' hok' h36 hacc' hp3)
    intro k hk1 hk2
    rw [hkept k hk1 hk2, hR2, upd_ne, upd_ne, upd_ne]
    · intro e; subst e; simp at hk1
    · intro e; subst e; simp at hk1
    · intro e; subst e; simp at hk1

set_option maxHeartbeats 4000000 in
/-- Offsets 288..300: `mov x0, x21; mov x1, x20; mov x2, x22; bl poly1305_update` on the struct
limbs `B` and the read-only input blocks `M` at `X`, through `blocksSpec`. -/
theorem call2 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 S X : BitVec 64} {B M T0 : List (BitVec 8)} {Fc : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (h21 : r 21#5 = S) (h20 : r 20#5 = X) (h22 : (r 22#5).toNat = M.length)
    (hT0 : T0.length = 16) (hok : StateOk B)
    (hs : m ⊨ ((sp0 - 64#64) ↦ₛ T0) ∗ (S ↦ₛ B) ∗ (X ↦ᵣ M) ∗ Fc)
    (hK : ∀ (sf : State) (T0' B' : List (BitVec 8)), sf.status = .Running →
      calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ → KeptRegs sf r → T0'.length = 16 →
      StateOk B' → B'.take 36 = B.take 36 →
      limbVal (hLimb B') % p1305 = accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) M % p1305 →
      (sf.mem ⊨ ((sp0 - 64#64) ↦ₛ T0') ∗ (S ↦ₛ B') ∗ (X ↦ᵣ M) ∗ Fc) →
      Run pl (mkS sf (pl.base + BitVec.ofNat 64 304) sf.regs.regs (sp0 - 48#64) sf.pstate sf.mem
        sf.vregs.regs) Q) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 288) r (sp0 - 48#64) ps m v) Q := by
  -- 288: mov x0, x21
  refine r_mov64 hrun (u_288 hP) (h := ?_)
  rw [pc_step]
  -- 292: mov x1, x20
  refine r_mov64 hrun (u_292 hP) (h := ?_)
  rw [pc_step]
  -- 296: mov x2, x22
  refine r_mov64 hrun (u_296 hP) (h := ?_)
  rw [pc_step]
  -- 300: bl
  set R2 := upd (upd (upd r 0#5 (r 21#5)) 1#5 (upd r 0#5 (r 21#5) 20#5)) 2#5
    (upd (upd r 0#5 (r 21#5)) 1#5 (upd r 0#5 (r 21#5) 20#5) 22#5) with hR2
  set S1 := mkS s0 (pl.base + BitVec.ofNat 64 364) (upd R2 30#5 (pl.base + BitVec.ofNat 64 300 + 4#64))
    (sp0 - 48#64) ps m v with hS1
  have e0 : S1.readReg64 Reg.x0 = S := by
    simp [hS1, hR2, Reg.x0, upd_apply, h21]
  have e1 : S1.readReg64 Reg.x1 = X := by
    simp [hS1, hR2, Reg.x1, upd_apply, h20]
  have e2 : (S1.readReg64 Reg.x2).toNat = M.length := by
    simp only [hS1, hR2, Reg.x2, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, h22]
  have esf : stackFrame S1 16 = memRegion (sp0 - 64#64) 16 := by
    show memRegion (sp0 - 48#64 - BitVec.ofNat 64 16) 16 = _
    rw [show sp0 - 48#64 - BitVec.ofNat 64 16 = sp0 - 64#64 by bv_omega]
  have h2' := sat_sep_mono hs (bytes_entails_memRegion _ _)
  rw [hT0] at h2'
  refine Run.call Poly1305Boringssl.blocksSpec (block_ro_ok hP) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (B, M) Fc hrun (u_300 hP) hal ?_ ?_
  · show m ⊨ (⌜StateOk B ∧ (S1.readReg64 Reg.x2).toNat = M.length⌝ ∗
      (S1.readReg64 Reg.x0 ↦ₛ B) ∗ (S1.readReg64 Reg.x1 ↦ᵣ M) ∗ stackFrame S1 16) ∗ Fc
    rw [e0, e1, esf, sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hok, e2⟩, Satisfies.of_eq h2'⟩
  · intro sf hrunf hpcf hspf hkept hvf hpost
    change sf.mem ⊨ ((∃∗ st' : List (BitVec 8), (S1.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = B.take 36 ∧
            limbVal (hLimb st') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) M % p1305⌝) ∗
        (S1.readReg64 Reg.x1 ↦ᵣ M) ∗ stackFrame sf 16) ∗ Fc at hpost
    rw [e0, e1, sepConj_assoc, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨B', hpost⟩ := hpost
    have hp1 := Satisfies.of_eq hpost (Q := ⌜StateOk B' ∧ B'.take 36 = B.take 36 ∧
            limbVal (hLimb B') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) M % p1305⌝ ∗
      (stackFrame sf 16 ∗ (S ↦ₛ B') ∗ (X ↦ᵣ M) ∗ Fc))
    rw [sat_pure_sep] at hp1
    obtain ⟨⟨hok', h36, hacc'⟩, hp2⟩ := hp1
    have esf' : stackFrame sf 16 = memRegion (sp0 - 64#64) 16 := by
      show memRegion (sf.sp - BitVec.ofNat 64 16) 16 = _
      rw [hspf, show sp0 - 48#64 - BitVec.ofNat 64 16 = sp0 - 64#64 by bv_omega]
    rw [esf'] at hp2
    have hp3 := sat_sep_mono hp2 (memRegion_entails_bytes _ 16 (by norm_num))
    rw [sepExists_sepConj, sat_sepExists] at hp3
    obtain ⟨T0', hp3⟩ := hp3
    rw [sepConj_assoc, sat_pure_sep] at hp3
    obtain ⟨hT0', hp3⟩ := hp3
    have hrb : mkS sf (pl.base + BitVec.ofNat 64 304) sf.regs.regs (sp0 - 48#64) sf.pstate sf.mem
        sf.vregs.regs = sf := by
      rw [show pl.base + BitVec.ofNat 64 304 = sf.pc by rw [hpcf, pc_add], ← hspf]; rfl
    refine Run.congr hrb (hK sf T0' B' hrunf hvf ?_ hT0' hok' h36 hacc' hp3)
    intro k hk1 hk2
    rw [hkept k hk1 hk2, hR2, upd_ne, upd_ne, upd_ne]
    · intro e; subst e; simp at hk1
    · intro e; subst e; simp at hk1
    · intro e; subst e; simp at hk1

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

/-- The 48-byte frame after the prologue: `x29, x30, x22, x21, x20, x19` of the caller. -/
def saved (r0 : BitVec 5 → BitVec 64) : List (BitVec 8) :=
  unpack64 (r0 29#5) ++ unpack64 (r0 30#5) ++ unpack64 (r0 22#5) ++ unpack64 (r0 21#5) ++
    unpack64 (r0 20#5) ++ unpack64 (r0 19#5)

theorem saved_length (r0 : BitVec 5 → BitVec 64) : (saved r0).length = 48 := by
  simp [saved]

theorem saved_slot (r0 : BitVec 5 → BitVec 64) :
    ((saved r0).drop 0).take 8 = unpack64 (r0 29#5) ∧
    ((saved r0).drop 8).take 8 = unpack64 (r0 30#5) ∧
    ((saved r0).drop 16).take 8 = unpack64 (r0 22#5) ∧
    ((saved r0).drop 24).take 8 = unpack64 (r0 21#5) ∧
    ((saved r0).drop 32).take 8 = unpack64 (r0 20#5) ∧
    ((saved r0).drop 40).take 8 = unpack64 (r0 19#5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- What the run must reach: the caller's continuation, given the struct fields for the whole
message `mf`, the stack frame back, `x19`–`x29` restored, `pc = x30` and `sp` back. -/
def FinK (Q : State → Prop) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (sp0 S ip : BitVec 64) (inp : List (BitVec 8)) (Rk : Nat) (mf : List (BitVec 8)) (G : SepProp) :
    Prop :=
  ∀ (s1 : State) (v' : BitVec 5 → BitVec 128) (m' : Memory) (r' : BitVec 5 → BitVec 64)
    (ps' : PState) (B' Buf' U' T0' : List (BitVec 8)),
    s1.status = .Running → VRegFile.calleeSaved ⟨v'⟩ = VRegFile.calleeSaved ⟨v0⟩ →
    RepF Rk B' Buf' U' mf → T0'.length = 16 →
    (m' ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U') ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf') ∗ (S ↦ₛ B') ∗
      (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0') ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) →
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r0 k) →
    Q (mkS s1 (r0 30#5) r' sp0 ps' m' v')

theorem rotT {m : Memory} {P1 P2 P3 P4 P5 P6 G : SepProp}
    (h : m ⊨ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ G) : m ⊨ P6 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ G :=
  Satisfies.of_eq h

set_option maxHeartbeats 4000000 in
/-- The epilogue, offsets 348..360. -/
theorem epi {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s1 : State} {r r0 : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v v0 : BitVec 5 → BitVec 128} {sp0 S ip : BitVec 64} {inp B Buf U T0 mf : List (BitVec 8)}
    {Rk : Nat} {G : SepProp} {Q : State → Prop}
    (hrun : s1.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (hv : VRegFile.calleeSaved ⟨v⟩ = VRegFile.calleeSaved ⟨v0⟩)
    (hkept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (hR : RepF Rk B Buf U mf) (hT0 : T0.length = 16)
    (hs : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗
      (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G)
    (hK : FinK Q r0 v0 sp0 S ip inp Rk mf G) :
    Run pl (mkS s1 (pl.base + BitVec.ofNat 64 348) r (sp0 - 48#64) ps m v) Q := by
  obtain ⟨e29, e30, e22, e21, e20, e19⟩ := saved_slot r0
  have hs' := rotT hs
  -- 348: ldp x20, x19, [sp, #0x20]
  refine r_ldp64sp hrun (u_348 hP) hal hs' (i := 32) (by rfl) (by simp [saved_length]) e20 e19 (h := ?_)
  rw [pc_step]
  -- 352: ldp x22, x21, [sp, #0x10]
  refine r_ldp64sp hrun (u_352 hP) hal hs' (i := 16) (by rfl) (by simp [saved_length]) e22 e21 (h := ?_)
  rw [pc_step]
  -- 356: ldp x29, x30, [sp], #0x30
  refine r_ldp64spPost hrun (u_356 hP) hal hs' (i := 0) (by simp) (by simp [saved_length]) e29 e30
    (h := ?_)
  rw [pc_step]
  -- 360: ret
  refine r_ret hrun (u_360 hP) (h := ?_)
  refine Run.done ?_
  rw [show sp0 - 48#64 + 0x0000000000000030#64 = sp0 by bv_omega]
  simp only [upd_same]
  refine hK s1 v m _ ps B Buf U T0 hrun hv hR hT0 hs ?_
  intro k hk1 hk2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j <;> simp [upd_apply] <;> exact hkept _ (by decide) (by decide)

set_option maxHeartbeats 4000000 in
/-- From offset 312 (`cbz x19`): copy the `t < 16` remaining input bytes into the buffer. -/
theorem p2tail {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s1 : State} {r r0 : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v v0 : BitVec 5 → BitVec 128} {sp0 S ip : BitVec 64} {inp B Buf U T0 m1 mf : List (BitVec 8)}
    {Rk k0 t : Nat} {G : SepProp} {Q : State → Prop}
    (hrun : s1.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (hv : VRegFile.calleeSaved ⟨v⟩ = VRegFile.calleeSaved ⟨v0⟩)
    (hkept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (h21 : r 21#5 = S) (h20 : r 20#5 = ip + BitVec.ofNat 64 k0) (h19 : (r 19#5).toNat = t)
    (ht : t < 16) (hk0 : k0 + t = inp.length)
    (hR : RepF Rk B Buf U m1) (hz : m1.length % 16 = 0 ∨ t = 0) (hmf : mf = m1 ++ inp.drop k0)
    (hT0 : T0.length = 16)
    (hs : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗
      (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G)
    (hK : FinK Q r0 v0 sp0 S ip inp Rk mf G) :
    Run pl (mkS s1 (pl.base + BitVec.ofNat 64 312) r (sp0 - 48#64) ps m v) Q := by
  have hBuf : Buf.length = 16 := hR.2.1
  have hUl : U.length = 8 := hR.2.2.1
  by_cases ht0 : t = 0
  · -- 312: cbz x19 (taken, to 348)
    refine r_cbz_t hrun (u_312 hP) (hz := ?_) (h := ?_)
    · apply BitVec.eq_of_toNat_eq; rw [h19, ht0]; rfl
    rw [show pl.base + BitVec.ofNat 64 312 + 0x0000000000000024#64 = pl.base + BitVec.ofNat 64 348 by
      rw [BitVec.add_assoc]; rfl]
    have e : mf = m1 := by
      rw [hmf, List.drop_of_length_le (by omega), List.append_nil]
    rw [e] at hK
    exact epi hP hrun hal hv hkept hR hT0 hs hK
  · have hm1 : m1.length % 16 = 0 := by omega
    refine r_cbz_f hrun (u_312 hP) (hz := ?_) (h := ?_)
    · intro e; apply ht0; rw [← h19, e]; rfl
    rw [pc_step]
    -- 316: mov x8, xzr
    refine r_movzr hrun (u_316 hP) (h := ?_)
    rw [pc_step]
    -- 320: add x9, x21, #0x38
    refine r_addImm64 hrun (u_320 hP) (h := ?_)
    rw [pc_step]
    have hs2 : m ⊨ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (ip ↦ᵣ inp) ∗
        (((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ (S ↦ₛ B) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗
          ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) := Satisfies.of_eq hs
    refine loop2 hP (k0 := k0) (t := t) (S := S) (ip := ip) hrun (by omega) (by omega) (t - 1) 0 _ ps m Buf hBuf (by omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21] <;> rfl)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] <;> rfl)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]) hs2 ?_
    intro r' ps' m' hfar hs3
    -- 344: str x19, [x21, #0x48]
    have hs4 : m' ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ (((S + BitVec.ofNat 64 56) ↦ₛ
        (Buf.take 0 ++ (inp.drop (k0 + 0)).take (t - 1 + 1) ++ Buf.drop (0 + (t - 1 + 1)))) ∗
        (S ↦ₛ B) ∗ (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) :=
      Satisfies.of_eq hs3
    have r21 : r' 21#5 = S := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
    have r19 : (r' 19#5).toNat = t := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]
    refine r_str64L hrun (u_344 hP) hs4 (i := 0) (by rw [r21]; simp) (by omega)
      (h := fun m5 hs5 => ?_)
    rw [pc_step]
    rw [List.take_zero, List.nil_append, List.drop_of_length_le (l := U) (by omega),
      List.append_nil] at hs5
    have eX : (inp.drop (k0 + 0)).take (t - 1 + 1) = inp.drop k0 := by
      simp only [Nat.add_zero]; rw [List.take_of_length_le (by simp; omega)]
    rw [eX] at hs5
    have hR' := rep_fill (X := inp.drop k0) (U' := unpack64 (r' 19#5)) hR
      (by simp; omega) (by rw [leBytesToNum_unpack64, r19]; simp; omega) (by simp)
    rw [hm1, List.take_zero, List.nil_append, Nat.zero_add] at hR'
    have eB : Buf.drop (0 + (t - 1 + 1)) = Buf.drop (inp.drop k0).length := by
      congr 1; simp; omega
    rw [eB] at hs5
    rw [← hmf] at hR'
    refine epi hP hrun hal hv ?_ hR' hT0 hs5 hK
    intro k hk1 hk2
    rw [hfar _ (by omega)]
    simp only [upd_apply]
    rw [if_neg (by intro e; subst e; simp at hk1), if_neg (by intro e; subst e; simp at hk1)]
    exact hkept k hk1 hk2

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

/-- The read-only input cut at `k0` and `k0 + q`. -/
theorem in_split (ip : BitVec 64) (inp : List (BitVec 8)) (k0 q : Nat) (h : k0 ≤ inp.length) :
    (ip ↦ᵣ inp) = (ip ↦ᵣ inp.take k0) ∗ (((ip + BitVec.ofNat 64 k0) ↦ᵣ (inp.drop k0).take q) ∗
      ((ip + BitVec.ofNat 64 k0 + BitVec.ofNat 64 ((inp.drop k0).take q).length) ↦ᵣ
        (inp.drop k0).drop q)) := by
  rw [pointsToBytesRO_split ip inp k0 h, ← pointsToBytesRO_append, List.take_append_drop]

set_option maxHeartbeats 8000000 in
/-- From offset 276 (`cmp x19, #16`) to `ret`. -/
theorem p2 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s1 : State} {r r0 : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v v0 : BitVec 5 → BitVec 128} {sp0 S ip : BitVec 64} {inp B Buf U T0 m1 mf : List (BitVec 8)}
    {Rk k0 n2 : Nat} {G : SepProp} {Q : State → Prop}
    (hrun : s1.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (hv : VRegFile.calleeSaved ⟨v⟩ = VRegFile.calleeSaved ⟨v0⟩)
    (hkept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (h21 : r 21#5 = S) (h20 : r 20#5 = ip + BitVec.ofNat 64 k0) (h19 : (r 19#5).toNat = n2)
    (hk0 : k0 + n2 = inp.length)
    (hR : RepF Rk B Buf U m1) (hz : m1.length % 16 = 0 ∨ n2 = 0) (hmf : mf = m1 ++ inp.drop k0)
    (hT0 : T0.length = 16)
    (hs : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗
      (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G)
    (hK : FinK Q r0 v0 sp0 S ip inp Rk mf G) :
    Run pl (mkS s1 (pl.base + BitVec.ofNat 64 276) r (sp0 - 48#64) ps m v) Q := by
  -- 276: cmp x19, #16
  refine r_cmp64imm hrun (u_276 hP) (h := fun q _ hc => ?_)
  rw [h19, show (0x010#12 : BitVec 12).toNat = 16 from rfl] at hc
  rw [pc_step]
  by_cases hlt : n2 < 16
  · -- 280: b.lo (taken, to 312)
    refine r_bcond_t hrun (u_280 hP) (by simp [ConditionHolds, hc]; omega) (h := ?_)
    rw [show pl.base + BitVec.ofNat 64 280 + 0x0000000000000020#64 = pl.base + BitVec.ofNat 64 312 by
      rw [BitVec.add_assoc]; rfl]
    exact p2tail hP hrun hal hv hkept h21 h20 h19 hlt (by omega) hR hz hmf hT0 hs hK
  · have hm1 : m1.length % 16 = 0 := by omega
    refine r_bcond_f hrun (u_280 hP) (by simp [ConditionHolds, hc]; omega) (h := ?_)
    rw [pc_step]
    -- 284: and x22, x19, #~0xf
    refine r_and64imm hrun (u_284 hP) (h := fun x22 h22 => ?_)
    rw [h19, and_f0 _ (by rw [← h19]; exact (r 19#5).isLt)] at h22
    rw [pc_step]
    set q := n2 / 16 * 16 with hq
    have hMl : ((inp.drop k0).take q).length = q := by simp; omega
    have hIn := in_split ip inp k0 q (by omega)
    rw [hMl] at hIn
    rw [hIn] at hs
    have hs2 : m ⊨ ((sp0 - 64#64) ↦ₛ T0) ∗ (S ↦ₛ B) ∗ ((ip + BitVec.ofNat 64 k0) ↦ᵣ (inp.drop k0).take q) ∗
        (((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (ip ↦ᵣ inp.take k0) ∗
          ((ip + BitVec.ofNat 64 k0 + BitVec.ofNat 64 q) ↦ᵣ (inp.drop k0).drop q) ∗
          ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) := Satisfies.of_eq hs
    refine call2 hP hrun hal (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h22, hMl]) hT0 hR.2.2.2.1 hs2 ?_
    intro sf T0' B' hrunf hvf hkeptf hT0' hok' h36 hacc' hmem
    have k19 : sf.regs.regs 19#5 = r 19#5 := by
      rw [hkeptf 19#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    have k20 : sf.regs.regs 20#5 = ip + BitVec.ofNat 64 k0 := by
      rw [hkeptf 20#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]
    have k21 : sf.regs.regs 21#5 = S := by
      rw [hkeptf 21#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
    have k22 : sf.regs.regs 22#5 = BitVec.ofNat 64 q := by
      rw [hkeptf 22#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      exact bv_ofNat_of_toNat h22
    -- 304: add x20, x20, x22
    refine r_add64 hrunf (u_304 hP) (h := ?_)
    rw [pc_step]
    -- 308: and x19, x19, #0xf
    refine r_and64imm hrunf (u_308 hP) (h := fun x19 h19' => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, k19, h19, and_0f] at h19'
    rw [pc_step]
    have hR' := rep_blocks hR hm1 (X := (inp.drop k0).take q) (by rw [hMl]; omega) hok' h36 hacc'
    refine p2tail hP hrunf hal (hvf.trans hv) ?_ ?_ ?_ h19' (Nat.mod_lt _ (by decide)) (k0 := k0 + q)
      (by omega) hR' (Or.inl (by simp; omega)) ?_ hT0' ?_ hK
    · intro k hk1 hk2
      rw [upd_far _ _ _ (lo := 19) (hi := 20) (by omega) (by decide),
        upd_far _ _ _ (lo := 19) (hi := 20) (by omega) (by decide), hkeptf k (by omega) (by omega)]
      rw [upd_far _ _ _ (lo := 22) (hi := 22) (by omega) (by decide)]
      exact hkept k hk1 hk2
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, k21]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, k20, k22, addr_add]
    · rw [hmf, List.append_assoc, ← List.drop_drop, List.take_append_drop]
    · rw [hIn]
      exact Satisfies.of_eq hmem

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

theorem fill_norm (Buf inp : List (BitVec 8)) (u todo : Nat) (h : 1 ≤ todo) :
    Buf.take (u + 0) ++ (inp.drop 0).take (todo - 1 + 1) ++ Buf.drop (u + 0 + (todo - 1 + 1)) =
      Buf.take u ++ inp.take todo ++ Buf.drop (u + todo) := by
  rw [show todo - 1 + 1 = todo by omega]
  simp

set_option maxHeartbeats 16000000 in
/-- From offset 160 (`ldr x10, [x21, #0x48]`) to `ret`. -/
theorem p1 {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s1 : State} {r r0 : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v v0 : BitVec 5 → BitVec 128} {sp0 S ip : BitVec 64} {inp B Buf U T0 msg : List (BitVec 8)}
    {Rk n : Nat} {G : SepProp} {Q : State → Prop}
    (hrun : s1.status = .Running) (hal : (sp0 - 48#64) &&& 0b1111#64 = 0#64)
    (hv : VRegFile.calleeSaved ⟨v⟩ = VRegFile.calleeSaved ⟨v0⟩)
    (hkept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (h21 : r 21#5 = S) (h20 : r 20#5 = ip) (h19 : (r 19#5).toNat = n)
    (hn : 1 ≤ n) (hnl : n = inp.length)
    (hR : RepF Rk B Buf U msg) (hT0 : T0.length = 16)
    (hs : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗
      (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G)
    (hK : FinK Q r0 v0 sp0 S ip inp Rk (msg ++ inp) G) :
    Run pl (mkS s1 (pl.base + BitVec.ofNat 64 160) r (sp0 - 48#64) ps m v) Q := by
  have hBuf : Buf.length = 16 := hR.2.1
  have hUl : U.length = 8 := hR.2.2.1
  have hu : leBytesToNum U = msg.length % 16 := hR.2.2.2.2.2.1
  set u := msg.length % 16 with hudef
  have hu16 : u < 16 := Nat.mod_lt _ (by decide)
  -- 160: ldr x10, [x21, #0x48]
  refine r_ldr64L hrun (u_160 hP) hs (A := S + BitVec.ofNat 64 72) (i := 0)
    (by rw [h21]; simp) (by omega) (h := fun x10 h10 => ?_)
  simp only [List.drop_zero, List.take_of_length_le (le_of_eq hUl), hu] at h10
  rw [pc_step]
  by_cases hu0 : u = 0
  · -- 164: cbz x10 (taken, to 276)
    refine r_cbz_t hrun (u_164 hP) (hz := ?_) (h := ?_)
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [h10, hu0]; rfl
    rw [show pl.base + BitVec.ofNat 64 164 + 0x0000000000000070#64 = pl.base + BitVec.ofNat 64 276 by
      rw [BitVec.add_assoc]; rfl]
    refine p2 hP (k0 := 0) (n2 := n) hrun hal hv ?_ ?_ ?_ ?_ (by omega) hR (Or.inl hu0) (by simp) hT0 hs hK
    · intro k hk1 hk2; rw [upd_far _ _ _ (lo := 10) (hi := 10) (by omega) (by decide)]
      exact hkept k hk1 hk2
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; simp
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]
  · refine r_cbz_f hrun (u_164 hP) (hz := ?_) (h := ?_)
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      intro e; apply hu0; rw [← h10, e]; rfl
    rw [pc_step]
    -- 168: mov w9, #16
    refine r_movz32 hrun (u_168 hP) (h := fun x9 h9 => ?_)
    rw [pc_step]
    -- 172: sub x8, x9, x10
    refine r_sub64 hrun (u_172 hP) (h := fun x8 h8 => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h9, h10] at h8
    rw [show (0x0010#16 : BitVec 16).toNat = 16 from rfl] at h8
    have h8' : x8.toNat = 16 - u := by rw [h8]; omega
    rw [pc_step]
    -- 176: cmp x8, x19
    refine r_cmp64 hrun (u_176 hP) (h := fun q1 _ hc1 => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h8', h19] at hc1
    rw [pc_step]
    -- 180: csel x8, x8, x19, lo
    refine r_cselcc hrun (u_180 hP) (h := ?_)
    set todo := min (16 - u) n with htodo
    have hx8 : (if q1.c then upd (upd (upd r 10#5 x10) 9#5 x9) 8#5 x8 19#5
        else upd (upd (upd r 10#5 x10) 9#5 x9) 8#5 x8 8#5) = BitVec.ofNat 64 todo := by
      simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split <;> rename_i hc <;> rw [hc1] at hc <;> simp at hc
      · rw [h19]; omega
      · rw [h8']; omega
    rw [hx8]
    rw [pc_step]
    -- 184: cmp x10, #16
    refine r_cmp64imm hrun (u_184 hP) (h := fun q2 hz2 _ => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h10] at hz2
    rw [pc_step]
    -- 188: b.eq (not taken)
    refine r_bcond_f hrun (u_188 hP) (by simp [ConditionHolds, hz2]; omega) (h := ?_)
    rw [pc_step]
    -- 192: add x9, x21, #0x38
    refine r_addImm64 hrun (u_192 hP) (h := ?_)
    rw [pc_step]
    -- 196: mov x10, x20
    refine r_mov64 hrun (u_196 hP) (h := ?_)
    rw [pc_step]
    -- 200: mov x11, x8
    refine r_mov64 hrun (u_200 hP) (h := ?_)
    rw [pc_step]
    have hs1 : m ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (ip ↦ᵣ inp) ∗
        ((S ↦ₛ B) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) := Satisfies.of_eq hs
    have htodo1 : 1 ≤ todo := by omega
    refine loop1 hP (S := S) (ip := ip) hrun hUl hu (todo - 1) 0 _ q2 m Buf hBuf (by omega) (by omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]; rfl)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; simp)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hs1 ?_
    intro r' ps' m' hfar hs2
    rw [fill_norm Buf inp u todo htodo1] at hs2
    have r21 : r' 21#5 = S := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]
    have r20 : r' 20#5 = ip := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]
    have r19 : r' 19#5 = r 19#5 := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    have r8 : r' 8#5 = BitVec.ofNat 64 todo := by
      rw [hfar _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    have rk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r' k = r0 k := by
      intro k hk1 hk2
      rw [hfar _ (by omega)]
      rw [upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 11) (by omega) (by decide)]
      exact hkept k hk1 hk2
    -- 228: ldr x9, [x21, #0x48]
    refine r_ldr64L hrun (u_228 hP) hs2 (A := S + BitVec.ofNat 64 72) (i := 0)
      (by rw [r21]; simp) (by omega) (h := fun y9 hy9 => ?_)
    simp only [List.drop_zero, List.take_of_length_le (le_of_eq hUl), hu] at hy9
    rw [pc_step]
    -- 232: add x9, x9, x8
    refine r_add64n hrun (u_232 hP) (h := fun z9 hz9 => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hy9, r8] at hz9
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : todo < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : u + todo < 2 ^ 64)] at hz9
    rw [pc_step]
    -- 236: sub x19, x19, x8
    refine r_sub64 hrun (u_236 hP) (h := fun z19 hz19 => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r19, r8, h19] at hz19
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : todo < 2 ^ 64)] at hz19
    have hz19' : z19.toNat = n - todo := by rw [hz19]; omega
    rw [pc_step]
    -- 240: add x20, x20, x8
    refine r_add64 hrun (u_240 hP) (h := ?_)
    rw [pc_step]
    -- 244: cmp x9, #16
    refine r_cmp64imm hrun (u_244 hP) (h := fun q3 hz3 _ => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hz9] at hz3
    rw [show (0x010#12 : BitVec 12).toNat = 16 from rfl] at hz3
    rw [pc_step]
    -- 248: str x9, [x21, #0x48]
    refine r_str64L hrun (u_248 hP) hs2 (i := 0)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r21]; simp) (by omega)
      (h := fun m3 hs3 => ?_)
    rw [List.take_zero, List.nil_append, List.drop_of_length_le (l := U) (by omega),
      List.append_nil] at hs3
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3
    rw [pc_step]
    have hX : (inp.take todo).length = todo := by simp; omega
    have e20 : upd (upd (upd r' 9#5 y9) 9#5 z9) 19#5 z19 20#5 + upd (upd (upd r' 9#5 y9) 9#5 z9) 19#5 z19 8#5 =
        ip + BitVec.ofNat 64 todo := by
      simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r20, r8]
    have hmf : msg ++ inp = (msg ++ inp.take todo) ++ inp.drop todo := by
      rw [List.append_assoc, List.take_append_drop]
    by_cases hfull : u + todo = 16
    · -- 252: b.ne (not taken)
      refine r_bcond_f hrun (u_252 hP) (by simp [ConditionHolds, hz3, hfull]) (h := ?_)
      rw [pc_step]
      have hs4 : m3 ⊨ ((sp0 - 64#64) ↦ₛ T0) ∗ (S ↦ₛ B) ∗
          ((S + BitVec.ofNat 64 56) ↦ₛ (Buf.take u ++ inp.take todo ++ Buf.drop (u + todo))) ∗
          (((S + BitVec.ofNat 64 72) ↦ₛ unpack64 z9) ∗ (ip ↦ᵣ inp) ∗
            ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) := Satisfies.of_eq hs3
      refine call1 hP hrun hal (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r21])
        (by simp [hBuf]; omega) hT0 hR.2.2.2.1 hs4 ?_
      intro sf T0' B' hrunf hvf hkeptf hT0' hok' h36 hacc' hmem
      have k21 : sf.regs.regs 21#5 = S := by
        rw [hkeptf 21#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r21]
      -- 272: str xzr, [x21, #0x48]
      have hmem2 : sf.mem ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ unpack64 z9) ∗
          (((S + BitVec.ofNat 64 56) ↦ₛ (Buf.take u ++ inp.take todo ++ Buf.drop (u + todo))) ∗
            (S ↦ₛ B') ∗ (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0') ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G) :=
        Satisfies.of_eq hmem
      refine r_str64zr hrunf (u_272 hP) hmem2 (i := 0) (by rw [k21]; simp) (by simp)
        (h := fun m5 hs5 => ?_)
      rw [List.take_zero, List.nil_append, List.drop_of_length_le (l := unpack64 z9) (by simp),
        List.append_nil] at hs5
      rw [pc_step]
      have hfX : msg.length % 16 + (inp.take todo).length = 16 := by rw [hX]; omega
      have hR' := rep_full (X := inp.take todo) (U' := unpack64 0#64) hR hfX hok' h36
        (by rw [hX]; exact hacc') (by rw [leBytesToNum_unpack64]; rfl) (by simp)
      rw [hX] at hR'
      refine p2 hP (k0 := todo) (n2 := n - todo) hrunf hal (hvf.trans hv) ?_ k21 ?_ ?_ (by omega) hR' (Or.inl ?_)
        hmf hT0' hs5 hK
      · intro k hk1 hk2
        rw [hkeptf k (by omega) (by omega)]
        rw [upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide)]
        exact rk k hk1 hk2
      · rw [hkeptf 20#5 (by decide) (by decide)]
        simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r20, r8]
      · rw [hkeptf 19#5 (by decide) (by decide)]
        simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hz19']
      · simp; omega
    · -- 252: b.ne (taken, to 276)
      refine r_bcond_t hrun (u_252 hP) (by simp [ConditionHolds, hz3, hfull]) (h := ?_)
      rw [show pl.base + BitVec.ofNat 64 252 + 0x0000000000000018#64 = pl.base + BitVec.ofNat 64 276 by
        rw [BitVec.add_assoc]; rfl]
      have hfX : msg.length % 16 + (inp.take todo).length < 16 := by rw [hX]; omega
      have hR' := rep_fill (X := inp.take todo) (U' := unpack64 z9) hR hfX
        (by rw [leBytesToNum_unpack64, hz9, hX]) (by simp)
      rw [hX] at hR'
      have hs4 : m3 ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ unpack64 z9) ∗
          ((S + BitVec.ofNat 64 56) ↦ₛ (Buf.take u ++ inp.take todo ++ Buf.drop (u + todo))) ∗
          (S ↦ₛ B) ∗ (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T0) ∗ ((sp0 - 48#64) ↦ₛ saved r0) ∗ G :=
        Satisfies.of_eq hs3
      refine p2 hP (k0 := todo) (n2 := n - todo) hrun hal hv ?_ ?_ ?_ ?_ (by omega) hR' (Or.inr (by omega)) hmf hT0 hs4 hK
      · intro k hk1 hk2
        rw [upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide),
          upd_far _ _ _ (lo := 9) (hi := 20) (by omega) (by decide)]
        exact rk k hk1 hk2
      · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r21]
      · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, r20, r8]
      · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hz19']

end Poly1305BoringsslV2.GoalUpd
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalUpd

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305BoringsslV2.GoalFin Poly1305Boringssl

theorem frame3 (T : List (BitVec 8)) (hT : T.length = 48) (a b c d e f : BitVec 64) :
    ((T.take 0 ++ unpack64 a ++ unpack64 b ++ T.drop (0 + 16)).take 16 ++ unpack64 c ++ unpack64 d ++
      (T.take 0 ++ unpack64 a ++ unpack64 b ++ T.drop (0 + 16)).drop (16 + 16)).take 32 ++ unpack64 e ++
      unpack64 f ++ ((T.take 0 ++ unpack64 a ++ unpack64 b ++ T.drop (0 + 16)).take 16 ++ unpack64 c ++
      unpack64 d ++ (T.take 0 ++ unpack64 a ++ unpack64 b ++ T.drop (0 + 16)).drop (16 + 16)).drop (32 + 16) =
    unpack64 a ++ unpack64 b ++ unpack64 c ++ unpack64 d ++ unpack64 e ++ unpack64 f := by
  have h48 : T.drop 48 = [] := List.drop_of_length_le (by omega)
  simp [unpack64, h48]

theorem al48 {sp0 : BitVec 64} (hal : sp0 &&& 0b1111#64 = 0#64) : (sp0 - 48#64) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, (y &&& 0b1111#64).toNat = y.toNat % 16 := by
    intro y
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat hal
  rw [e] at this ⊢
  simp [BitVec.toNat_sub] at this ⊢
  omega

set_option maxHeartbeats 16000000 in
/-- `CRYPTO_poly1305_update` from its entry (text offset 120) to `ret`, on the abstract state. -/
theorem upd_run {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a ip : BitVec 64} {st key msg inp T : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : sp0 &&& 0b1111#64 = 0#64)
    (hr0 : r 0#5 = a) (hr1 : r 1#5 = ip) (hr2 : (r 2#5).toNat = inp.length)
    (hrep : Poly1305BoringsslV2.Rep a st key msg) (hT : T.length = 64)
    (hs : m ⊨ (a ↦ₛ st) ∗ (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T) ∗ F)
    (hQ : ∀ (s1 : State) (v' : BitVec 5 → BitVec 128) (m' : Memory) (r' : BitVec 5 → BitVec 64)
      (ps' : PState) (L' T' : List (BitVec 8)), s1.status = .Running →
      VRegFile.calleeSaved ⟨v'⟩ = VRegFile.calleeSaved ⟨v⟩ → L'.length = 512 →
      Poly1305BoringsslV2.Rep a L' key (msg ++ inp) → T'.length = 64 →
      (m' ⊨ (a ↦ₛ L') ∗ (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T') ∗ F) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r k) →
      Q (mkS s1 (r 30#5) r' sp0 ps' m' v')) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 120) r sp0 ps m v) Q := by
  by_cases hn : inp.length = 0
  · -- 120: cbz x2 (taken, to the ret at 360)
    refine r_cbz_t hrun (u_120 hP) (hz := ?_) (h := ?_)
    · apply BitVec.eq_of_toNat_eq; rw [hr2, hn]; rfl
    rw [show pl.base + BitVec.ofNat 64 120 + 0x00000000000000f0#64 = pl.base + BitVec.ofNat 64 360 by
      rw [BitVec.add_assoc]; rfl]
    refine r_ret hrun (u_360 hP) (h := Run.done ?_)
    have he : inp = [] := List.length_eq_zero_iff.mp hn
    refine hQ s0 v m r ps st T hrun rfl hrep.1 (by rw [he, List.append_nil]; exact hrep) hT hs
      (fun _ _ _ => rfl)
  · refine r_cbz_f hrun (u_120 hP) (hz := ?_) (h := ?_)
    · intro e; apply hn; rw [← hr2, e]; rfl
    rw [pc_step]
    obtain ⟨A, B, Buf, U, Rest, hst, hA, hRest, hkey, hk, hRF⟩ := rep_split hrep
    have hB : B.length = 56 := hRF.1
    have hBuf : Buf.length = 16 := hRF.2.1
    have hUl : U.length = 8 := hRF.2.2.1
    obtain ⟨S, hS⟩ : ∃ S, S = a + BitVec.ofNat 64 A.length := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = (a ↦ₛ A) ∗ ((S + BitVec.ofNat 64 80) ↦ₛ Rest) ∗ F := ⟨_, rfl⟩
    have hTs : ((sp0 - 64#64) ↦ₛ T) = ((sp0 - 64#64) ↦ₛ T.take 16) ∗ ((sp0 - 48#64) ↦ₛ T.drop 16) := by
      rw [pointsToBytes_split _ T 16 (by omega), show sp0 - 64#64 + BitVec.ofNat 64 16 = sp0 - 48#64 by
        bv_omega]
    rw [hst, pieces_eq a A B Buf U Rest hB hBuf hUl, hTs, ← hS] at hs
    have hs0 : m ⊨ ((sp0 - 48#64) ↦ₛ T.drop 16) ∗ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗
        ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗ (ip ↦ᵣ inp) ∗
        ((sp0 - 64#64) ↦ₛ T.take 16) ∗ G := by
      rw [hG]; exact Satisfies.of_eq hs
    have hal48 := al48 hal
    -- 124: stp x29, x30, [sp, #-48]!
    refine r_stp64spPre hrun (u_124 hP) hal hs0 (i := 0) (by bv_omega) (by simp; omega)
      (h := fun m1 hs1 => ?_)
    rw [show sp0 + 0xffffffffffffffd0#64 = sp0 - 48#64 by bv_omega, pc_step]
    -- 128: neg w8, w0
    refine r_neg32 hrun (u_128 hP) (h := fun x8 h8 => ?_)
    rw [hr0] at h8
    rw [pc_step]
    -- 132: stp x22, x21, [sp, #16]
    refine r_stp64sp hrun (u_132 hP) hal48 hs1 (i := 16) (by bv_omega) (by simp; omega)
      (h := fun m2 hs2 => ?_)
    rw [pc_step]
    -- 136: mov x29, sp
    refine r_movSp hrun (u_136 hP) (h := ?_)
    rw [pc_step]
    -- 140: and x8, x8, #0x3f
    refine r_and64_3f hrun (u_140 hP) (h := fun x8' h8' => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8'
    have hx8 : x8' = BitVec.ofNat 64 A.length := by
      apply BitVec.eq_of_toNat_eq
      rw [h8', h8, BitVec.toNat_ofNat, hA]
      omega
    rw [pc_step]
    -- 144: stp x20, x19, [sp, #32]
    refine r_stp64sp hrun (u_144 hP) hal48 hs2 (i := 32) (by bv_omega) (by simp; omega)
      (h := fun m3 hs3 => ?_)
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3
    rw [frame3 _ (by simp; omega)] at hs3
    rw [pc_step]
    -- 148: mov x19, x2
    refine r_mov64 hrun (u_148 hP) (h := ?_)
    rw [pc_step]
    -- 152: add x21, x0, x8
    refine r_add64 hrun (u_152 hP) (h := ?_)
    rw [pc_step]
    -- 156: mov x20, x1
    refine r_mov64 hrun (u_156 hP) (h := ?_)
    rw [pc_step]
    have hs4 : m3 ⊨ ((S + BitVec.ofNat 64 72) ↦ₛ U) ∗ ((S + BitVec.ofNat 64 56) ↦ₛ Buf) ∗ (S ↦ₛ B) ∗
        (ip ↦ᵣ inp) ∗ ((sp0 - 64#64) ↦ₛ T.take 16) ∗ ((sp0 - 48#64) ↦ₛ saved r) ∗ G := by
      unfold saved; exact Satisfies.of_eq hs3
    refine p1 hP (n := inp.length) hrun hal48 rfl ?_ ?_ ?_ ?_ (by omega) rfl hRF (by simp; omega) hs4 ?_
    · intro k hk1 hk2
      repeat rw [upd_far _ _ _ (lo := 19) (hi := 22) (by omega) (by decide)]
      rw [upd_far _ _ _ (lo := 8) (hi := 8) (by omega) (by decide),
        upd_far _ _ _ (lo := 29) (hi := 29) (by omega) (by decide),
        upd_far _ _ _ (lo := 8) (hi := 8) (by omega) (by decide)]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8, hS]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1]
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr2]
    · intro s1 v' m' r' ps' B' Buf' U' T0' hrun1 hv' hRF' hT0' hm' hk'
      have hj := rep_join (a := a) (key := key) hA hRest hkey hk hRF'
      have hB' : B'.length = 56 := hRF'.1
      have hBuf' : Buf'.length = 16 := hRF'.2.1
      have hU' : U'.length = 8 := hRF'.2.2.1
      refine hQ s1 v' m' r' ps' (A ++ B' ++ Buf' ++ U' ++ Rest) (T0' ++ saved r) hrun1 hv' hj.1 hj.2
        (by simp [hT0', saved_length]) ?_ hk'
      rw [pieces_eq a A B' Buf' U' Rest hB' hBuf' hU', ← hS, pointsToBytes_append, hT0',
        show sp0 - 64#64 + BitVec.ofNat 64 16 = sp0 - 48#64 by bv_omega]
      rw [hG] at hm'
      exact Satisfies.of_eq hm'

/-- The returned state meets `updateSpec Rep`'s normal outcome. -/
theorem upd_outcome {s0 s1 : State} {st key msg inp : List (BitVec 8)} {R : SepProp}
    {v' : BitVec 5 → BitVec 128} {m' : Memory} {r' : BitVec 5 → BitVec 64} {ps' : PState}
    {L' T' : List (BitVec 8)} (hrun1 : s1.status = .Running)
    (hv : VRegFile.calleeSaved ⟨v'⟩ = VRegFile.calleeSaved ⟨s0.vregs.regs⟩)
    (hL' : L'.length = 512) (hrep : Poly1305BoringsslV2.Rep (s0.readReg64 Reg.x0) L' key (msg ++ inp))
    (hT' : T'.length = 64)
    (hm : m' ⊨ (s0.readReg64 Reg.x0 ↦ₛ L') ∗ (s0.readReg64 Reg.x1 ↦ᵣ inp) ∗
      ((s0.sp - 64#64) ↦ₛ T') ∗ R)
    (hk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = s0.regs.regs k) :
    SubroutineOutcome (updateSpec Poly1305BoringsslV2.Rep) (st, key, msg, inp) R s0
      (mkS s1 (s0.regs.regs 30#5) r' s0.sp ps' m' v') := by
  left
  refine ⟨⟨?_, rfl, hrun1⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp [readGpr_unfold, Reg.lr]
  · simp only [CalleeSavedPreserved, readGpr_unfold, mkS_regs, Reg.fp, BitVec.reduceEq, ↓reduceIte]
    refine ⟨hk _ (by decide) (by decide), hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      hk _ (by decide) (by decide), hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      hk _ (by decide) (by decide), hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      hk _ (by decide) (by decide), hk _ (by decide) (by decide), hv⟩
  · show m' ⊨ ((∃∗ st' : List (BitVec 8),
          ⌜st'.length = 512 ∧ Poly1305BoringsslV2.Rep (s0.readReg64 Reg.x0) st' key (msg ++ inp)⌝ ∗
            (s0.readReg64 Reg.x0 ↦ₛ st')) ∗
        (s0.readReg64 Reg.x1 ↦ᵣ inp) ∗ memRegion (s0.sp - BitVec.ofNat 64 64) 64) ∗ R
    rw [sepConj_assoc, sepExists_sepConj, sat_sepExists]
    refine ⟨L', ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hL', hrep⟩, ?_⟩
    have h1 := Satisfies.of_eq hm (Q := ((s0.sp - 64#64) ↦ₛ T') ∗ (s0.readReg64 Reg.x0 ↦ₛ L') ∗
      (s0.readReg64 Reg.x1 ↦ᵣ inp) ∗ R)
    have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
    rw [hT'] at h2
    exact Satisfies.of_eq h2

set_option maxHeartbeats 4000000 in
/-- **`CRYPTO_poly1305_update` meets `updateSpec Rep`** (a reduction to the published contracts
`Poly1305BoringsslV2.internalOk_poly1305_update_rw` and `Poly1305BoringsslV2.internalOk_poly1305_update`
of the block routine). -/
theorem updateOk_rep : Poly1305BoringsslV2.updateOk Poly1305BoringsslV2.Rep := by
  refine ⟨by decide, fun pl hP => ?_⟩
  intro x R s0 hpc hrun hpre hal
  obtain ⟨st, key, msg, inp⟩ := x
  have hfa : Poly1305BoringsslV2.boringsslPoly1305Lib.fnAddr pl "CRYPTO_poly1305_update" =
      pl.base + BitVec.ofNat 64 120 := rfl
  rw [hfa] at hpc
  simp only [ToBaseSpec.toSpec, updateSpec] at hpre ⊢
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hrep, hx2⟩, hpre⟩ := hpre
  have hal0 : s0.sp &&& 0b1111#64 = 0#64 := by simpa [State.spAligned] using hal
  have h1 := Satisfies.of_eq hpre (Q := stackFrame s0 64 ∗
    (s0.readReg64 Reg.x0 ↦ₛ st) ∗ (s0.readReg64 Reg.x1 ↦ᵣ inp) ∗ R)
  have h2 := sat_sep_mono h1 (memRegion_entails_bytes _ 64 (by norm_num))
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨T, h2⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨hT, h2⟩ := h2
  change Run pl s0 (SubroutineOutcome (updateSpec Poly1305BoringsslV2.Rep) (st, key, msg, inp) R s0)
  refine Run.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 120) s0.regs.regs s0.sp s0.pstate
    s0.mem s0.vregs.regs) (by rw [← hpc]; rfl) ?_
  refine upd_run hP (a := s0.readReg64 Reg.x0) (ip := s0.readReg64 Reg.x1) hrun hal0
    (by simp [readGpr_unfold, Reg.x0]) (by simp [readGpr_unfold, Reg.x1])
    (by rw [← hx2]; simp [readGpr_unfold, Reg.x2]) hrep hT (Satisfies.of_eq h2) ?_
  intro s1 v' m' r' ps' L' T' hrun1 hv hL' hrep' hT' hm hk
  exact upd_outcome hrun1 hv hL' hrep' hT' hm hk

end Poly1305BoringsslV2.GoalUpd

/-- The target statement. -/
theorem Poly1305BoringsslV2.chk_updateOk_rep : Poly1305BoringsslV2.updateOk Poly1305BoringsslV2.Rep :=
  Poly1305BoringsslV2.GoalUpd.updateOk_rep
end

theorem solution : Poly1305BoringsslV2.updateOk Poly1305BoringsslV2.Rep := Poly1305BoringsslV2.chk_updateOk_rep
