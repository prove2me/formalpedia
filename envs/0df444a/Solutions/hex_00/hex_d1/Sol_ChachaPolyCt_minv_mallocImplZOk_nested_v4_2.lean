-- Prove2me | solution 2 for ChachaPolyCt.minv_mallocImplZOk_nested_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T10:59:49.06223+00:00
-- url     : https://prove2.me/submissions/16e2ce44-7999-4159-b57b-c4eee7c412d2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std.Tactic.BVDecide
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Theorems.hex_93.hex_f7.Thm_ChachaPolyCt_ml2_groupCount
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_af.hex_dd.Thm_ChachaPolyCt_ml2_allocSlotOk_v3
import Theorems.hex_8b.hex_14.Thm_ChachaPolyCt_ml2_physRoom
import Theorems.hex_f2.hex_fe.Thm_ChachaPolyCt_ml2_vaRoom
import Theorems.hex_66.hex_cc.Thm_ChachaPolyCt_ml2_vaRoomGap
import Theorems.hex_ee.hex_fc.Thm_ChachaPolyCt_ml2_vaRoomStep
import Theorems.hex_d6.hex_0e.Thm_ChachaPolyCt_ml2_allocMetaOk_v3

section
section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772

end
end

section
section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]

/-! ## `frame` and `bound` -/


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem rwN_write64 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 64)
    (h : RwN m x n) : RwN (m.write64 a v) x n := by
  unfold Mem.write64
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _
    (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))))))

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

/-- `x` is not among the `n` bytes at `a`. -/
def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772

end
end

section
section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

/-- `T` differs from `E` at most in `x0`–`x18`, the flags and the program counter (and memory,
which is said separately). -/
structure Fr (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os

theorem Fr.upd {E T : State} (h : Fr E T) (r : RegFile) (pc : BitVec 64) (ps : PState)
    (hr : ∀ j : BitVec 5, 18 < j.toNat → r.read j = T.regs.read j) :
    Fr E { T with regs := r, pc := pc, pstate := ps } :=
  ⟨fun j hj => (hr j hj).trans (h.regs j hj), h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit,
    h.excl, h.os⟩

end Q772

namespace Q772

end Q772

end
end

section
section
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _


end Q772

end
end

section
section
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

theorem wrote_w64' {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') (a v : BitVec 64)
    (ha : Q772.InSet A a 8) (h : Q772.RwN m a 8) : Q772.Wrote A m (m'.write64 a v) :=
  w.trans (Q772.Wrote.w64 v ha (w.rwN h))

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Q772.Code m) (w : Q772.Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : Q772.Code m' := by
  intro i hi
  obtain ⟨hp, hr⟩ := hc i hi
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ ?_]
  · exact hr
  · intro ha
    have := (hA _ ha).1
    rw [hp] at this
    exact absurd this (by decide)

/-! ## What the stack writes keep -/

theorem img_got {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot at h; unfold InImage InRange
  have e1 : gotAddr.toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; unfold gotLen at h; omega

theorem img_vmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  unfold InVmlock InRange at h; unfold InImage InRange
  have e1 : vmlockAddr.toNat = 0x1011e20 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

theorem img_frozen {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  rcases h with h | h | h | ⟨h, -⟩
  · exact img_got h
  · unfold InRange at h; unfold InImage InRange
    have e1 : libcAddr.toNat = 0x1010f78 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega
  · exact img_vmlock h
  · unfold InThreadDesc InRange at h; unfold InImage InRange
    have e1 : threadDescAddr.toNat = 0x1011088 := rfl
    have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
    rw [e1] at h; rw [e2]; omega

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded when only read-write bytes off the image change. -/
theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hA : ∀ x, A x → IsRw s.mem x ∧ ¬ InImage x) :
    ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro ha
    have hp := (hA _ ha).1.1
    rw [a] at hp
    have e : r.perm = Perm.rw := (Option.some.inj hp)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr_of (w.perm _) (w.vm _) b, (w.rd _ fun ha => ?_).trans c⟩
    refine (hA _ ha).2 (img_got ?_)
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

/-! ## `realloc(NULL, n)` -/

end Q812W2

end
end

section
section
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-- `v` with register `d` set to `x`. -/
def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

def fsub64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

def fsub32 (x y : BitVec 64) : PState :=
  (AddWithCarry32 (x.setWidth 32) (~~~(y.setWidth 32)) true).2

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem fsub64_c (x y : BitVec 64) : (fsub64 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub64 AddWithCarry64
  simp only [BitVec.msb_eq_decide]
  simp
  bv_omega

theorem se33 (x : BitVec 64) (hx : x.toNat < 2^31) :
    (BitVec.signExtend 33 (BitVec.setWidth 32 x)).toNat = x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem fsub32_ge (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ((fsub32 x y).n == (fsub32 x y).v) = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp [se33 x hx, se33 y hy]
  by_cases h : y.toNat ≤ x.toNat
  · have h1 : (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296)) % 4294967296
        < 2147483648 := by omega
    have h2 : (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 < 4294967296 := by omega
    simp [h, Nat.not_le.mpr h1, Nat.not_le.mpr h2]
  · have h1 : 2147483648 ≤ (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296))
        % 4294967296 := by omega
    have h2 : 4294967296 ≤ (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 := by omega
    simp [h, h1, h2]

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega


theorem c_gt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GT (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy, fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_le32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LE (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := c_gt32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

theorem c_eq64 (x y : BitVec 64) : ConditionHolds .EQ (fsub64 x y) = decide (x = y) := by
  simp only [ConditionHolds, fsub64_z]

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

theorem c_cc64 (x y : BitVec 64) :
    ConditionHolds .CC (fsub64 x y) = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, fsub64_c]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

/-- The flags of `ANDS`/`TST` with result `r`. -/
def flog (r : BitVec 64) : PState := { n := r.msb, z := r == 0#64, c := false, v := false }

theorem c_ne_log (r : BitVec 64) : ConditionHolds .NE (flog r) = decide (r ≠ 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

theorem c_eq_log (r : BitVec 64) : ConditionHolds .EQ (flog r) = decide (r = 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C

end
end

section
section
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · subst hb'; exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

theorem toNat_add_ofNat (G : BitVec 64) (x : Nat) (h : G.toNat + x < 2 ^ 64) :
    (G + BitVec.ofNat 64 x).toNat = G.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Nat.mod_eq_of_lt h

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/

/-- The footprint length of a group. -/
def fpLen (g : GroupDesc) : Nat := if 0 < g.mapPages then g.mapPages * 4096 else g.nestedBytes

/-- `a` lies in the footprint of `g`. -/
def InFp (g : GroupDesc) (a : BitVec 64) : Prop := InRange g.groupAddr (fpLen g) a

/-- The interior (offset in units, length) a slot status names. -/
def slotInt : SlotStatus → Option (Nat × Nat)
  | .userAlloc _ r o => some (o, r)
  | .nestedGroup _ r o => some (o, r)
  | .free _ => none

/-- `a` lies in the interior `[slot k + 16 o, + r)` of `g`. -/
def InSlotInt (g : GroupDesc) (k o r : Nat) (a : BitVec 64) : Prop :=
  g.groupAddr.toNat + (16 + k * g.stride + 16 * o) ≤ a.toNat ∧
    a.toNat < g.groupAddr.toNat + (16 + k * g.stride + 16 * o) + r

/-- `c` is a nested group in a slot of `p`. -/
def IsChild (st : MallocngState) (p c : GroupDesc) : Prop :=
  p ∈ st.groups ∧ c ∈ st.groups ∧ c.mapPages = 0 ∧ c.nestingDepth = p.nestingDepth + 1 ∧
  ∃ idx, ∃ h : idx < p.slots.length, ∃ off,
    p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
    16 * off + c.nestedBytes + 4 ≤ p.stride ∧
    c.groupAddr = p.slotAddr idx + BitVec.ofNat 64 (16 * off)

inductive Anc (st : MallocngState) : GroupDesc → GroupDesc → Prop
  | child {p c : GroupDesc} : IsChild st p c → Anc st p c
  | step {p c h : GroupDesc} : IsChild st p c → Anc st c h → Anc st p h

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


theorem si_wf_T {st : MallocngState} (hsi : StateInvTrim st) : ∀ g ∈ st.groups, GroupWfTrim st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


theorem si_ids_T {st : MallocngState} (hsi : StateInvTrim st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem gwfTrim_of {st : MallocngState} {g : GroupDesc} (h : GroupWf st g) : GroupWfTrim st g := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := h
  exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, fun a b => Or.inl (d14 a b), d15,
    d16, d17, d18, d19, d20, d21, d22, d23, d24⟩

theorem stateInvTrim_of {st : MallocngState} (h : StateInv st) : StateInvTrim st := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, fun g hg => gwfTrim_of (c24 g hg), c25, c26, c27, c28⟩

theorem bv32_lt2 {a : BitVec 32} (h : a < 2#32) : a = 0#32 ∨ a = 1#32 := by
  have h' : a.toNat < 2 := by rw [BitVec.lt_def] at h; simpa using h
  rcases (by omega : a.toNat = 0 ∨ a.toNat = 1) with e | e
  · left; apply BitVec.eq_of_toNat_eq; simp [e]
  · right; apply BitVec.eq_of_toNat_eq; simp [e]

instance {st : MallocngState} : Coe (StateInv st) (StateInvTrim st) := ⟨stateInvTrim_of⟩
instance {st : MallocngState} {g : GroupDesc} : Coe (GroupWf st g) (GroupWfTrim st g) := ⟨gwfTrim_of⟩

/-- A trimmed group with a slot in use has both masks zero. -/
theorem trim_ne_masks {st : MallocngState} {x : GroupDesc} (hw : GroupWfTrim st x) (ht : TrimmedGroup x)
    (hne : ¬ GroupEmpty x) : x.availMask = 0#32 ∧ x.freedMask = 0#32 := by
  obtain ⟨_, hl, _, _⟩ := ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _, h20, h21, _, _, h24⟩ := hw
  have hlen : x.slots.length = 1 := by omega
  have hb : ((x.availMask ||| x.freedMask).getLsbD 0 || decide (x.activeIdx < 0)) = false := by
    have hc := h24 0 (by omega)
    revert hc
    cases hs : x.slots[0] with
    | free h0 =>
      intro _; exfalso; apply hne; intro sl hsl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
      have : j = 0 := by omega
      subst this; exact ⟨h0, hs⟩
    | userAlloc aid r o => intro hc; exact hc.1
    | nestedGroup c p o => intro hc; exact hc.1
  have ha : x.availMask < 2#32 := by rw [BitVec.lt_def]; rw [hl] at h20; simpa using h20
  have hf : x.freedMask < 2#32 := by rw [BitVec.lt_def]; rw [hl] at h21; simpa using h21
  have hb' : (x.availMask ||| x.freedMask).getLsbD 0 = false := by simpa using hb
  rcases bv32_lt2 ha with e1 | e1 <;> rcases bv32_lt2 hf with e2 | e2 <;> rw [e1, e2] at hb' ⊢
  · exact ⟨rfl, rfl⟩
  all_goals exact absurd hb' (by decide)

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


theorem si_parent_T {st : MallocngState} (hsi : StateInvTrim st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


theorem si_metaAreas_T {st : MallocngState} (hsi : StateInvTrim st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h


theorem si_freeMeta_T {st : MallocngState} (hsi : StateInvTrim st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

/-- Numeric facts of a well-formed group. -/
structure GFacts (g : GroupDesc) : Prop where
  stride : 16 ≤ g.stride
  len : g.slots.length = g.lastIdx + 1
  fp : 12 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  top : 0 < g.mapPages → 16 + (g.lastIdx + 1) * g.stride ≤ fpLen g
  bound : g.groupAddr.toNat + fpLen g ≤ 2 ^ 48
  slot : ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    16 * o + r + 4 ≤ g.stride

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1



theorem gfacts_T {st : MallocngState} {g : GroupDesc} (hwf : GroupWfTrim st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1

theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24


theorem wf_slot_T {st : MallocngState} {g : GroupDesc} (hwf : GroupWfTrim st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩


theorem isChild_of_slot_T {st : MallocngState} (hsi : StateInvTrim st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot_T (si_wf_T hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩


theorem parent_of_T {st : MallocngState} (hsi : StateInvTrim st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf_T hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent_T hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot_T hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids_T hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add, toNat_add_ofNat]
  omega


theorem slotAddr_toNat_T {st : MallocngState} (hsi : StateInvTrim st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts_T (si_wf_T hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add, toNat_add_ofNat]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega


theorem slotInt_fp_T {st : MallocngState} (hsi : StateInvTrim st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts_T (si_wf_T hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]


theorem child_geom_T {st : MallocngState} (hsi : StateInvTrim st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat_T hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)


theorem fp_child_T {st : MallocngState} (hsi : StateInvTrim st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom_T hsi hc
  exact slotInt_fp_T hsi hc.1 hidx hb ((hiff a).1 ha)

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)


theorem anc_fp_T {st : MallocngState} (hsi : StateInvTrim st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child_T hsi hc ha
  | step hc _ ih => exact fp_child_T hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)


theorem slot_sep_T {st : MallocngState} (hsi : StateInvTrim st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid


theorem children_eq_T {st : MallocngState} (hsi : StateInvTrim st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom_T hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom_T hsi h₂
  have := slot_sep_T hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids_T hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)


theorem tri_step_T {st : MallocngState} (hsi : StateInvTrim st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of_T hsi hh h0
  have hpa : InFp p a := fp_child_T hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp_T hsi hcg hga
    have : c = h := children_eq_T hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)


theorem tri_T {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInvTrim st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step_T hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step_T hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids_T hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩



theorem fp_top_T {st : MallocngState} (hsi : StateInvTrim st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of_T hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child_T hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩

/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega


theorem live_slot_T {st : MallocngState} {L : Live} (hsi : StateInvTrim st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts_T (si_wf_T hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat_T hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h

/-- `y` (an offset in `g`) lies in no slot interior of `g`. -/
def NIX (g : GroupDesc) (y : Nat) : Prop :=
  ∀ k (hk : k < g.slots.length) o r, slotInt (g.slots[k]) = some (o, r) →
    ¬ (16 + k * g.stride + 16 * o ≤ y ∧ y < 16 + k * g.stride + 16 * o + r)

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk



theorem frame_noLive_T {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInvTrim st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts_T (si_wf_T hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top_T hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot_T hsi habs hl
  have hfh := slotInt_fp_T hsi hh hj hb hin
  rcases tri_T hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp_T hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom_T hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp_T hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom_T hsi hc
    have hkj := slot_sep_T hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk

/-! ## Memory transfer -/

/-- Permissions and VM metadata agree. -/
def PV (m m' : Memory) : Prop := ∀ a, m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem isRw_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsRw m a) : IsRw m' a := by
  unfold IsRw at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem isReadable_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsReadable m a) :
    IsReadable m' a := by
  unfold IsReadable at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem rwAt_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} {n : Nat} (h : RwAt m a n) :
    RwAt m' a n := fun i hi => isRw_tr hp (h i hi)

theorem bytesAt_tr {m m' : Memory} (hp : PV m m') {P : BitVec 64 → Prop}
    (hP : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨isRw_tr hp h1, by rw [hP _ (h i hi)]; exact h2⟩

theorem bytesAt_off {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    (x : Nat) {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q (x + i))
    (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) : BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add _ _ _⟩) hb

theorem bytesAt_off0 {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q i)
    (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes64 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
theorem len_leBytes32 (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

/-- `y` lies in slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` outside its interior. -/
def SR (g : GroupDesc) (idx : Nat) (sl : SlotStatus) (y : Nat) : Prop :=
  12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    ∀ o r, slotInt sl = some (o, r) →
      ¬ (16 + idx * g.stride + 16 * o ≤ y ∧ y < 16 + idx * g.stride + 16 * o + r)

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki

theorem nix_lt12 {g : GroupDesc} {y : Nat} (hy : y < 12) : NIX g y := by
  intro k hk o r _ h; omega

theorem nix_end {g : GroupDesc} (F : GFacts g) : NIX g (12 + (g.lastIdx + 1) * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  omega

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega

theorem prefix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o : Nat}
    (ho : 16 * o + 4 ≤ g.stride) {hdr : List (BitVec 8)} (hlen : hdr.length = 4)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 16 + idx * g.stride + 16 * o →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotPrefixRep m (g.slotAddr idx) o hdr) : SlotPrefixRep m' (g.slotAddr idx) o hdr := by
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 16 + idx * g.stride + 16 * o) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotPrefixRep at *
  split
  · rename_i h0
    rw [if_pos h0, sa_sub4] at h; rw [sa_sub4]
    exact bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h
  · rename_i h0
    rw [if_neg h0, sa_sub4, sa_off_sub4] at h; rw [sa_sub4, sa_off_sub4]
    exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes16] at hi; omega) h.1,
      bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h.2⟩

theorem suffix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o r : Nat}
    (hor : 16 * o + r + 4 ≤ g.stride)
    (hb : ∀ y, 16 + idx * g.stride + (16 * o + r) ≤ y → y < 12 + idx * g.stride + g.stride →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotSuffixRep m (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r))) :
    SlotSuffixRep m' (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r)) := by
  have hb' : ∀ y, (16 + idx * g.stride + (16 * o + r) ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotSuffixRep at *
  rw [sa_off, se_sub5] at *
  split
  · trivial
  · rename_i h0; rw [if_neg h0] at h
    split
    · rename_i h1; rw [if_pos h1] at h
      exact bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h
    · rename_i h1; rw [if_neg h1] at h
      split
      · rename_i h2; rw [if_pos h2] at h
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32] at hi; omega) h.2⟩


theorem slotRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, SR g idx (g.slots[idx]) y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  generalize g.slots[idx] = sl at hb h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [ibHeaderBytes, len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega

theorem groupRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    exact ⟨by have := F.top hpos; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩


/-! ## The context and `meta` areas -/

theorem ctxRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState}
    (hs : ∀ a, HeapStatic a → m'.read8 a = m.read8 a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega


theorem inMeta_of_T {st : MallocngState} (hsi : StateInvTrim st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas_T hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩


theorem metaAreaRep_tr_T {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInvTrim st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of_T hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩

theorem freeMetaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h2


theorem freeMetaRep_tr_T {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInvTrim st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta_T hsi x hx
  have hc := (si_metaAreas_T hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of_T hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64] at hi; omega) h2

/-! ## The `auxv` clauses -/

theorem auxv_clause_tr {m m' : Memory} (C : BitVec 64 → Nat → Prop) (D : Nat → Prop)
    (auxv : BitVec 64) (len : Nat)
    (hlibc : readLe m' (libcAddr + 8#64) 8 = readLe m (libcAddr + 8#64) 8)
    (x1 : readLe m (libcAddr + 8#64) 8 = auxv.toNat)
    (x4 : readLe m (auxv + BitVec.ofNat 64 (16 * len)) 8 = 0)
    (hr : ∀ y, y + 8 ≤ 16 * (len + 1) →
      readLe m' (auxv + BitVec.ofNat 64 y) 8 = readLe m (auxv + BitVec.ofNat 64 y) 8)
    (H : ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd)) :
    ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m' (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m' (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m' (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m' (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd) := by
  intro auxv' k rnd h1 h2
  have hav : auxv' = auxv := BitVec.eq_of_toNat_eq (by rw [← h1, hlibc, x1])
  subst hav
  have hk : k ≤ len := by
    refine Nat.le_of_not_lt (fun hlt => h2 len hlt ?_)
    rw [hr _ (by omega)]; exact x4
  have h2' : ∀ i < k, readLe m (auxv' + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
    intro i hi; rw [← hr _ (by omega)]; exact h2 i hi
  obtain ⟨c1, c2⟩ := H auxv' k rnd x1 h2'
  refine ⟨c1, fun h3 h4 => c2 ?_ ?_⟩
  · rw [← hr _ (by omega)]; exact h3
  · rw [← hr _ (by omega)]; exact h4


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2

end
end

section
section
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

theorem u32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) :
    m.read32 a = v ∧ m.canRead a 4 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 4 (Nat.le_refl _))⟩
  unfold Mem.read32
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le32 v

/-- The low 16 bits and the low byte of a word at `a`. -/
theorem u64_low {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read16 a = v.extractLsb' 8 8 ++ v.extractLsb' 0 8 ∧ m.canRead a 2 = true ∧
    m.read8 a = v.extractLsb' 0 8 ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (by simp [leBytes64])), ?_,
    Q772.canRead_rw (rwN_of h 1 (by simp [leBytes64]))⟩
  · unfold Mem.read16
    rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]; rfl
  · have := (h 0 (by simp [leBytes64, leBytes32, leBytes16])).2
    rw [show a + BitVec.ofNat 64 0 = a by simp] at this
    exact this

/-! ## The flags word of a `meta` -/

theorem toNat_pack (li : Nat) (sc : Nat) (mp : Nat) (hmp : mp < 2 ^ 52) :
    (packMetaFlags li true sc mp).toNat = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
  unfold packMetaFlags
  simp only [if_true, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : li % 32 % 2 ^ 64 = li % 32 := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 : Nat) % 2 ^ 64 = 32 := rfl
  have h3 : sc % 64 % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = sc % 64 * 64 := by
    rw [Nat.mod_eq_of_lt (a := sc % 64) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : mp % 2 ^ 64 * 2 ^ 12 % 2 ^ 64 = mp * 4096 := by
    rw [Nat.mod_eq_of_lt (a := mp) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  have e1 : li % 32 ||| 32 = li % 32 + 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.or_two_pow_eq_add_of_lt (by omega)]
  have e2 : li % 32 + 32 ||| sc % 64 * 64 = li % 32 + 32 + sc % 64 * 64 := by
    rw [Nat.or_comm, show sc % 64 * 64 = 2 ^ 6 * (sc % 64) by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have e3 : li % 32 + 32 + sc % 64 * 64 ||| mp * 4096 = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
    rw [Nat.or_comm, show mp * 4096 = 2 ^ 12 * mp by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e1, e2, e3]

/-! ## Read-only data: the size-class table -/

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

/-- Read-only data as `m` holds it. -/
def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem sc_table : ∀ sc, sc < 48 →
    scriptElfAt (0x4d9 + 2 * sc) ++ scriptElfAt (0x4d8 + 2 * sc) =
      BitVec.ofNat 16 (sizeClassUnits sc) := by
  decide +kernel

theorem table_read {m : Memory} (h : RoData m) {sc : Nat} (hsc : sc < 48) :
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) = BitVec.ofNat 16 (sizeClassUnits sc) ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) 2 = true := by
  have e0 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 0#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e1 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 1#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d9 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  refine ⟨?_, canRead_of 2 _ (fun i hi => ?_)⟩
  · unfold Mem.read16
    rw [e0, e1, (h _ (by omega)).2.2, (h _ (by omega)).2.2]
    exact sc_table sc hsc
  · have e : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + BitVec.ofNat 64 i =
        0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e]
    exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C

end
end

section
section
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc64_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth]
  omega

theorem awc64_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc64_res x y
  simp only [AddWithCarry64, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega

theorem awc32_res (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc32_res x y
  simp only [AddWithCarry32, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega

theorem x_cmp64 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]


theorem toNat_eq_iff {w : Nat} (x y : BitVec w) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩

/-- `cmp x, y; b.hi`: taken iff `y < x`. -/
theorem c_hi64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have hc := awc64_c x y; have hz := awc64_z x y
  simp only [ConditionHolds, hc, hz, toNat_eq_iff]
  by_cases h : y.toNat < x.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · simp [h]; omega

/-- `cmp x, y; b.ls`: taken iff `x ≤ y`. -/
theorem c_ls64 (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := c_hi64 x y
  simp only [ConditionHolds] at h ⊢
  rw [h]; by_cases e : x.toNat ≤ y.toNat <;> simp [e] <;> omega

theorem c_ne64 (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  simp only [ConditionHolds, awc64_z]

theorem c_eq32 (x y : BitVec 32) :
    ConditionHolds .EQ (AddWithCarry32 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, awc32_z]

end Q812Re

end
end

section
section
/-! Sorried local copies of the q812 nested statements until published. -/

open ChachaPolyCt


end
end

section
section
/-!
# q812 `realloc`: stepping tools

One instruction of `__libc_realloc` (`0x100cd24`–`0x100d114`), the same in both runs, inside a
`realloc` call entered at `s`. `RV E u X v dom ps`: the state `u` reached from the base state `E`
by register-only steps: at `X`, the registers of `dom` (all `≤ x26`) holding `v`, the other
registers, memory and the rest as at `E`, and the flags `ps` (when known). Unlike `Q812C.RV`, the
callee-saved registers `x19`–`x26` may be written (realloc saved them).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## Low equivalence of two `RV` runs -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the prologue (`0x100cd20`–`0x100cd5c`)

`b __libc_realloc`, then `stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x21, x22; mov x21, x1;
cbz x0; stp x19, x20; mov x19, x0; mov x0, #0x7fffffffffffeffe; cmp x1, x0; b.hi; stp x23, x24;
ands x1, x19, #15; stp x25, x26; b.ne`, for a nonzero 16-byte aligned `x0` and `x1 ≤ 2^63 - 4098`.
The frame base is a variable `B` (`= Q812W2.Bp s`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## The saved registers -/

/-! ## Instructions -/

/-! ## The prologue's states -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the frame, the entry facts, the state after the prologue

`RI env p s u ex fr`: the state `u` runs inside `realloc`'s frame (entered at `s`, base
`Q812W2.Bp s = s.sp - 0x50`): the ten saved registers (`x29 x30 x19`–`x26`) at the frame, `x27`,
`x28` kept, `x29` the frame base, memory changed only in the call's footprint (with the extra bytes
`ex`), permissions of `others` and of the live blocks (except `fr`) kept, the environment kept.
`EB`: `realloc`'s entry facts in one run (`HeapReallocOk`'s precondition, `RPre`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## `HeapReallocOk`'s pre- and postcondition -/

/-! ## Facts about the environment (as in `Q812C`) -/

/-! ## Entry facts -/

/-! ## The block in the pure state -/

/-! ## The frame -/

/-! ## After the prologue -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: leaving the frame

`RF env p s E e ptr`: a base state `E` inside `realloc`'s frame with `HeapReallocOk`'s conclusion
about the returned block `ptr` (the old block `e` released). `ld2`: `ldp x23, x24, [sp, #0x30];
ldp x25, x26, [sp, #0x40]`. `exitTail`: `mov x0, x20; ldp x19, x20; ldp x21, x22;
ldp x29, x30, [sp], #0x50; ret` at `0x100cfb8`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: nested calls inside the frame, and the `__libc_malloc_impl` call

`RI.after`: the frame facts survive a call that returns by AAPCS64 and writes only its footprint
(below the frame). `callImpl`: `bl __libc_malloc_impl` at `0x100cf88` with `x0 = req`, by
`ChachaPolyCt.minv_mallocImplZOk_nested`; at the return `0x100cf8c` the new block is fresh and
`MInv_v2` holds with it appended.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `memcpy` call at `0x100cfa4`

`callCpy`: `bl memcpy` with `x0 = ptr` (the new block), `x1 = e.1` (the old block),
`x2 = min e.2 req`, by `ChachaPolyCt.memOk`. At the return `0x100cfa8` the first `min e.2 req`
bytes of the new block are those of the old block at `realloc`'s entry, the frame facts and
`MInv_v2` (with the new block appended) hold.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

/-! ## `memcpy`'s parameter -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the `free` call at `0x100cfac` and the way out

`callFree`: `bl __libc_free` with `x0 = e.1` (the old block, at its index in `L ++ [new]`), by
`ChachaPolyCt.minv_libcFreeOk_nested`; at the return `0x100cfb0` the state is an `RF` base:
`HeapReallocOk`'s conclusion for the new block. `ld2Exit`: `ldp x23, x24; ldp x25, x26` and the
tail (`exitTail`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the move path from `0x100cf84`

`ld2Exit`: `ldp x23, x24, [sp, #0x30]; ldp x25, x26, [sp, #0x40]` at `0x100cfb0` and the tail.
`movePath`: from `0x100cf84` (`x19 = e.1`, `x21 = req`, `x23 = e.1 + e.2`) through
`__libc_malloc_impl`, `memcpy` and `__libc_free` to `realloc`'s return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the inlined `get_meta` (`0x100cd60`–`0x100ce40`)

From the end of the prologue (`x19 = p`, `x21 = n`) through the in-band header, the group
`meta`, its `mem` back pointer, the `last_idx`, `avail_mask`/`freed_mask` checks, the
`meta_area` check word and the size-class checks, reading what `Q812C.AZ` describes (the same
reads as `__malloc_allzerop`). The run ends at `0x100ce40` with the decoded view `vC`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR fsub64 fsub32 flog)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The whole decode, and the dispatch at `0x100ceec` -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly

`realloc_treach`: the lockstep run of `__libc_realloc` on a live block, from the prologue
(`Q812Re.prologue`) through `afterPrologue` (the `get_meta` decode, the size checks and the three
paths) to `realloc`'s return. The move path is `movePath` (proved); `afterPrologue` is the open
part.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: the decoded view of a live block (`decodeFacts'`)

From `MInv_v2` in both runs, the bytes the decode reads (the in-band header, the group `meta`, the
`meta_area` check word, the size-class table, the slot's reserved-space bytes and the byte at the
slot's end) as `mallocng` lays them out, with the same values in both runs.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

/-! ## Bytes at a slot's end -/

/-! ## Numbers of a slot -/

/-! ## Both runs -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- The `meta` address of group `i` (`0` if none). -/
def fmeta (st : MallocngState) (i : Nat) : BitVec 64 :=
  match st.groups.find? (fun x => x.groupId == i) with
  | some x => x.metaAddr
  | none => 0#64

/-! ## `StateInv` -/

/-- The slot clause of `GroupWf`. -/
def SC (st : MallocngState) (g : GroupDesc) (idx : Nat) (bitSet : Bool) (sl : SlotStatus) : Prop :=
  match sl with
  | .free _ => bitSet = true
  | .userAlloc aid req off =>
      bitSet = false ∧
      aid < st.nextAllocId ∧
      off ≤ 255 ∧
      16 * off + req + 4 ≤ g.stride ∧
      (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
      (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
  | .nestedGroup cgid preq off =>
      bitSet = false ∧
      g.sc < 48 ∧
      off ≤ 255 ∧
      16 * off + preq + 4 ≤ g.stride ∧
      ∃ cg ∈ st.groups,
        cg.groupId = cgid ∧
        cg.sc < g.sc ∧
        cg.mapPages = 0 ∧
        cg.parentSlot = some (g.groupId, idx) ∧
        cg.nestingDepth = g.nestingDepth + 1 ∧
        cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
        preq = cg.nestedBytes

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this


theorem sc_of_T {st : MallocngState} {g : GroupDesc} (hwf : GroupWfTrim st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot_T hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

/-- The user blocks of one group. -/
def UB (g : GroupDesc) : List (BitVec 64 × Nat) :=
  (g.slots.zipIdx).filterMap fun x =>
    match x.1 with
    | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
    | _ => none

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

theorem zipIdx_set {α : Type} (l : List α) (i k : Nat) (a : α) :
    (l.set i a).zipIdx k = (l.zipIdx k).set i (a, k + i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_zipIdx, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end Q812Rq

end
end

section
section
/-!
# `realloc`'s in-place path (`inPlace'`, q812 brief B)

From `0x100cef4` with the decoded values: the inlined `size_to_class(n)` (`clsRun`), the class
comparison at `0x100cf7c`, then either the move path (`0x100cf84`, `MoveK`) or `set_size` at
`0x100cff0` (`ssRun`) and the return through `0x100d028` (`ld2ExitN`). The allocator facts the
in-place return needs (`IPF`: the bytes `set_size` writes, the fresh block, the rebuilt
`MInv_v2`) are isolated in `ipFacts`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd rd_wr TR fsub64 fsub32)

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  show ((0#33 + (y.zeroExtend 33 + x.zeroExtend 33)).truncate 32) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem t_ubfmLsr32 (u : State) (d n : BitVec 5) (sh : Nat) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hsh : sh < 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) sh 31) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x >>> sh)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, Nat.mod_eq_of_lt hsh]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt (a := (x.toNat % 18446744073709551616) >>> sh)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by have := x.isLt; omega))]
  try rw [Nat.mod_eq_of_lt (a := (x.toNat % 18446744073709551616) >>> sh)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by have := x.isLt; omega))]

theorem t_orrLsr (u : State) (d n m : BitVec 5) (sh : Nat) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hsh : sh < 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr m) .LSR sh) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x ||| y >>> sh)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy, Nat.mod_eq_of_lt hsh]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 18446744073709551616 by omega)]
  rw [Nat.mod_eq_of_lt (a := y.toNat >>> sh) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))]
  try rw [Nat.mod_eq_of_lt (a := y.toNat >>> sh) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))]

theorem t_add32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x + BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, awc32_add]

theorem t_sub32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x - BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, awc32_res]

theorem t_bic32 (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .BIC (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& ~~~y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  done

theorem t_madd32 (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W32 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x * y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  done

theorem t_lsl2 (u : State) (d n : BitVec 5) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 30 29) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x <<< 2)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx]
  done

theorem t_add32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a + c < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_add32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a + c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc]; omega
  rw [e2]

theorem t_sub32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : c ≤ a) (ha2 : a < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_sub32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have hi := imm.isLt
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a - BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a - c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc, BitVec.toNat_sub]; omega
  rw [e2]

theorem t_lsl2n (u : State) (d n : BitVec 5) (a : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a * 4 < 2 ^ 32) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 30 29) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a * 4)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [t_lsl2 u d n (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a <<< 2) = BitVec.ofNat 64 (a * 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [e2]
/-! ## The size class of the request (brute force over the requests that fit in place) -/

def bfK (u : Nat) : Nat := (debruijn32Bytes.getD (sizeClassDebruijnIdx (BitVec.ofNat 32 u)) 0#8).toNat
def bfB (u : Nat) : Nat := (bfK u - 1) * 4
def bfC (u : Nat) : Nat := if sizeClassUnits (bfB u + 1) < u then bfB u + 2 else bfB u
def bfCls (u : Nat) : Nat := if u ≤ sizeClassUnits (bfC u) then bfC u else bfC u + 1

theorem deb_lt : ∀ i, i < 32 → (debruijn32Bytes.getD i 0#8).toNat < 32 := by decide

theorem dbIdx_lt (w : BitVec 32) : sizeClassDebruijnIdx w < 32 := by
  unfold sizeClassDebruijnIdx
  generalize (sizeClassBitSmearP2 w * 0x076be629#32) = z
  have := z.isLt
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem dbIdx_eq (w : BitVec 32) : BitVec.setWidth 64 ((sizeClassBitSmearP2 w * 0x076be629#32) >>> 27) =
      BitVec.ofNat 64 (sizeClassDebruijnIdx w) := by
  unfold sizeClassDebruijnIdx; apply BitVec.eq_of_toNat_eq
  generalize (sizeClassBitSmearP2 w * 0x076be629#32) = z
  have := z.isLt
  simp [Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem sw64 (u : Nat) (h : u < 2 ^ 32) : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sx_small (c : Nat) (h : c < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem units_le : ∀ i, i < 48 → sizeClassUnits i ≤ 8191 := by decide


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re

end
end

section
section
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-- `a` is a byte of slot `idx`'s region `[12 + idx S, 12 + (idx + 1) S)` of `g`. -/
def InReg (g : GroupDesc) (idx : Nat) (a : BitVec 64) : Prop :=
  ∃ y, 12 + idx * g.stride ≤ y ∧ y < 12 + idx * g.stride + g.stride ∧
    a = g.groupAddr + BitVec.ofNat 64 y

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

theorem rw_top {s : State} (hrep : MRep s st) {a : BitVec 64} (h : InTopGroup st a) :
    IsRw s.mem a := by
  obtain ⟨g0, hg0, hp, hr⟩ := h
  have hrw := ((hrep.2.2.2.1 g0 hg0).2.2.2.2.2.2.2.2.2.2.2.1 hp).2
  have e : g0.groupAddr + BitVec.ofNat 64 (a.toNat - g0.groupAddr.toNat) = a := by
    unfold InRange at hr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← e]
  unfold InRange at hr
  exact hrw _ (by omega)

end

/-! ## `set_size`'s memory -/

section
variable {P : BitVec 64} {A req : Nat}

end

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

end

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of hsi hma (by omega)


theorem metaIn_T {st : MallocngState} (hsi : StateInvTrim st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf_T hsi x hx
  have hc := (si_metaAreas_T hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add]
  exact inMeta_of_T hsi hma (by omega)

end

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}

end

end Q812Rq

end
end

section
section
/-!
# q812 `realloc` in place: the allocator facts (`ipFacts'`, q812 brief C)

`ipFacts` (`ReallocN`) with one more hypothesis, `Q812C.RoData E.mem` (the image's read-only data,
as `ImageLoaded` gives it, and as `inPlace'` already has it as `hro`): without it the size-class
table entry `U` that `DF.tab` reads is unconstrained and `eAddr` need not be the slot's end. With
it, the decoded values are the slot's (`AZ.uniq_all`, `table_read`), and after `set_size` the pure
state with that slot's request changed (`Q812Rq.rqS`) represents memory: `MInv_v2` for the list
with `e` replaced by `(e.1, req)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Re

open Q812Rq

end Q812Re

end
end

section
section
/-! `inPlace2`: `inPlace'` with the proved rebuild `ipFacts'`. -/

open Arm64 ChachaPolyCt Mng Q812Fr2
set_option maxRecDepth 1000000
namespace Q812Re
open Q812C (upd rd_wr TR fsub64 fsub32)

end Q812Re

end
end

section
section
/-!
# q812 `realloc`: assembly with the proved decode (`decodeFacts'`) and in-place path (`inPlace'`)
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re

open Q812C (upd rd_wr TR)

end Q812Re

end
end

section
section
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3

end
end

section
section
/-! q812: `MInv_v3` under `HeapFrame` (`ChachaPolyCt.minv_frame_v3`): `Frame2`'s proof for the
`MInv_v2` conjuncts, with `MExtra3` kept since permissions and VM metadata are. -/

open ChachaPolyCt Arm64 Mng

end
end

section
section


end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the pre- and postcondition, the entry facts

The third-edition copies (namespace `Q812Re.V3`) of `ReallocC`'s `RPre`, `RPost`, `QR`, `EB`,
`C8`, with `MInv_v3` in place of `MInv_v2`, and the wrappers of the `MInv_v2` facts the realloc
proofs use (through `Q812X3.to_v2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

/-! ## Wrappers of the `MInv_v2` facts -/

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: leaving the frame

Copies of `ReallocF.exitTail`, `ReallocJ.ld2Exit` and `ReallocN.ld2ExitN` with `RF` and `QR` over
`MInv_v3` (`minv_frame_v3_dev` in place of `minv_frame_v2`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the nested calls and the move path

Copies of `ReallocG.callImpl`, `ReallocH.callCpy`, `ReallocI.callFree` and `ReallocJ.movePath`
over `MInv_v3`, the nested allocator calls through `minv_mallocImplZOk_nested_v3` and
`minv_libcFreeOk_nested_v3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812Re.V3

open Q812C (upd rd_wr TR)

end Q812Re.V3

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the in-place path

Copies of `ReallocN.IPF`, `ReallocQ.ipFacts'` (with `MExtra3` for the pure state whose slot's
request changed: `set_size` writes bytes only, so permissions and VM metadata are kept, and the
groups' mappings and the `meta` bookkeeping are unchanged), `ReallocK.MoveK` and
`ReallocR.inPlace2`, over `MInv_v3`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 1000000
set_option linter.unusedVariables false

namespace Q812Re.V3

open Q812C (upd rd_wr TR fsub64 fsub32)
open Q812Rq

end Q812Re.V3

end
end

section
section
/-!
# q812: one lockstep `svc #0` step

`stSvc`: one `svc #0`, the same in both runs, under `kernelProgram k`: the next states are the
kernel's results `wrapSvcState (S b) (k (S b))`, the step's effects those of `linuxSvcEffects`.
`stSvcRet`: the register-only system calls (`brk`, `munmap`, `mremap`, `mmap`, `madvise`) when
both runs agree on the arguments, on the result `x0`, and the kernel returns normally.
`stPlace`: a placing call (`mmap`, `mremap`) under `KernelOk k` and the two runs' `PlacementView`.
`stMremap`: the `svc` of the `mremap` wrapper at `0x100d244`, with the kernel's normal return
derived from `execMremapRel` (pc + 4, only `x0`, memory and the budget changed).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812Sv

open Q812C (TR)

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem readReg64_gpr (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  unfold CpuState.readReg64
  simp [h]

/-- The arguments `x0`–`x5` and number `x8` of two states agree. -/
def ArgEq (s₁ s₂ : State) : Prop :=
  ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → s₁.regs.read i = s₂.regs.read i

/-- The effects of a register-only system call `nr` returning normally: one `svcObs`. -/
def svcArgs (s s' : State) (nr : BitVec 64) : List (BitVec 64) :=
  let a0 := s.regs.read 0
  let a1 := s.regs.read 1
  let a2 := s.regs.read 2
  let a3 := s.regs.read 3
  let a4 := s.regs.read 4
  let a5 := s.regs.read 5
  let ret := s'.regs.read 0
  if nr = 214#64 then [a0, ret]
  else if nr = 215#64 then [a0, a1, ret]
  else if nr = 216#64 then [a0, a1, a2, a3, a4, ret]
  else if nr = 222#64 then [a0, a1, a2, a3, a4, a5, ret]
  else [a0, a1, a2, ret]

theorem svcArgs_eq {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  unfold svcArgs
  rw [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), hr]

theorem clean_svcObs (nr : BitVec 64) (l : List (BitVec 64)) : Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result -/

@[simp] theorem wrap_regs (s r : State) : (wrapSvcState s r).regs = r.regs := rfl
@[simp] theorem wrap_status (s r : State) : (wrapSvcState s r).status = r.status := rfl
@[simp] theorem wrap_pc (s r : State) : (wrapSvcState s r).pc = r.pc := rfl
@[simp] theorem wrap_sp (s r : State) : (wrapSvcState s r).sp = r.sp := rfl
@[simp] theorem wrap_pstate (s r : State) : (wrapSvcState s r).pstate = r.pstate := rfl
@[simp] theorem wrap_vregs (s r : State) : (wrapSvcState s r).vregs = r.vregs := rfl
@[simp] theorem wrap_dit (s r : State) : (wrapSvcState s r).dit = r.dit := rfl
@[simp] theorem wrap_tp (s r : State) : (wrapSvcState s r).tpidrEl0 = s.tpidrEl0 := rfl
@[simp] theorem wrap_os (s r : State) : (wrapSvcState s r).os = r.os := rfl

theorem wrap_cells (s r : State) (a : BitVec 64) :
    (wrapSvcState s r).mem.cells a = if (s.mem.perm a).frozen then s.mem.cells a else r.mem.cells a :=
  rfl

/-! ## One `svc #0` in both runs -/

/-! ## `mremap` -/

theorem status_setStatus (s : State) (e : ExecStatus) (h : (s.setStatus e).status = .Running) :
    e = .Running := h

theorem ite_or {c : Prop} [Decidable c] {a b : Prop} (h : if c then a else b) : a ∨ b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

theorem ite_eq_or {c : Prop} [Decidable c] {x a b : State} (h : x = if c then a else b) :
    x = a ∨ x = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact Or.inl h
  · rw [if_neg hc] at h; exact Or.inr h

/-! ## Normal returns -/

/-- `t` is a normal return of a system call at `s`: pc + 4, the status kept, only `x0` of the
general registers written, `sp`, flags, vector registers, `DIT`, thread pointer, `FPSR` and the
store-exclusive schedule kept. -/
structure SvcRet (s t : State) : Prop where
  pc : t.pc = s.pc + 4#64
  status : t.status = s.status
  regs : ∀ i : BitVec 5, i ≠ 0#5 → t.regs.read i = s.regs.read i
  sp : t.sp = s.sp
  pstate : t.pstate = s.pstate
  vregs : t.vregs = s.vregs
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails

end Q812Sv

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

section remap

variable (m : Memory) (G : BitVec 64) (L : Nat) (nb : BitVec 64) (N : Nat)

end remap

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


theorem x_bcT (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = true) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, h, CpuState.setPC]

theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]


/-! ## Memory helpers -/


theorem allPerm_at {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, m.allPerm p a n = true →
      ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, h, i, hi => by
    unfold Mem.allPerm at h
    rw [Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := allPerm_at h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_none {m : Memory} {nb a : BitVec 64} {N : Nat} (h : m.canMap nb N = true)
    (ha : (a - nb).toNat < N) : m.perm a = none := by
  have := allPerm_at h _ ha
  rw [show nb + BitVec.ofNat 64 (a - nb).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this
  simpa using this

theorem code_wrap {S r : State} (h : Q772.Code S.mem) : Q772.Code (wrapSvcState S r).mem := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hf : (S.mem.perm (0x1001000#64 + BitVec.ofNat 64 i)).frozen = true := by rw [h1]; rfl
  have hc : (wrapSvcState S r).mem.cells (0x1001000#64 + BitVec.ofNat 64 i) =
      S.mem.cells (0x1001000#64 + BitVec.ofNat 64 i) := by
    rw [Q812Sv.wrap_cells, if_pos hf]
  refine ⟨?_, ?_⟩
  · unfold Mem.perm at h1 ⊢; rw [hc]; exact h1
  · unfold Mem.read8 at h2 ⊢; rw [hc]; exact h2


/-! ## More instruction forms -/

theorem x_stsp (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_stsp (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]

end Q812R3S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

section tail

variable (t : State)

end tail

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

section pro

variable (S : State) (F : BitVec 64)

end pro

theorem awc_add_c (x y : BitVec 64) : (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, Bool.false_eq_true, if_false]
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  omega

theorem c_hi_cmnF (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := by
  simp only [ConditionHolds, awc_add_c]
  simp; omega

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

section post

variable (V : State) (X : BitVec 64)

end post

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S

end
end

section
section
/-!
# q812 `realloc` over `MInv_v3`: the whole `mremap` wrapper call in both runs

`wrapRun`: from the wrapper's entry `0x100d214` to `0x100d104` in both runs, through the kernel's
`mremap` (`KernelOk`): either an error return (`x0 = -1`, `errno` written) or the move to the
kernel's new base, the wrapper's and `__syscall_ret`'s stack bytes (the 0x90 bytes below `B`)
written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## The wrapper call -/

end Q812R3S

end
end

section
section
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-- A run state inside an internal call. -/
structure SV (E u : State) (X SP : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 64)
    (ps : Option PState) (O : LinuxOsState) : Prop where
  pc : u.pc = X
  sp : u.sp = SP
  mem : u.mem = m
  regs : ∀ j, u.regs.read j = v j
  fl : ∀ p, ps = some p → u.pstate = p
  vregs : u.vregs = E.vregs
  status : u.status = .Running
  dit : u.dit = true
  tp : u.tpidrEl0 = E.tpidrEl0
  fpsr : u.fpsr = E.fpsr
  excl : u.exclFails = E.exclFails
  os : u.os = O
  code : Q772.Code m

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

theorem SV.regs_eq {E u : State} {X SP : BitVec 64} {m : Memory} {v v' : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (hv : ∀ j, v j = v' j) :
    SV E u X SP m v' ps O :=
  ⟨h.pc, h.sp, h.mem, fun j => (h.regs j).trans (hv j), h.fl, h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩

/-- The view of an entry state. -/
theorem sv_entry (u : State) (hc : Q772.Code u.mem) (hr : u.status = .Running)
    (hd : u.dit = true) : SV u u u.pc u.sp u.mem (fun j => u.regs.read j) none u.os :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ hp => (by cases hp), rfl, hr, hd, rfl, rfl, rfl, rfl, hc⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A register write `d := x b`, no flags, no effects, next pc `Y`. -/
theorem stR {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d (x b), pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩

/-- A jump to `Y` (registers, flags, memory unchanged), no effects. -/
theorem stJ {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_nop (u : State) : execInstPure .nop u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

theorem x_adr (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) u
      = { u with regs := u.regs.write d (u.pc + off), pc := u.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true,
    if_false]

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_movz (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d ((imm.zeroExtend 32).zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Q812W2.addWC_add]

theorem x_movw (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (((u.regs.read m).setWidth 32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift32]

/-- `sxtw` of the low word of `x`. -/
def sxtwV (x : BitVec 64) : BitVec 64 := evalBitfield .W64 .SBFM 0#64 x 0 31

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `stp x29, x30, [sp, #off]!` -/
theorem stStpPre (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

/-- `str xr, [sp, #off]` -/
theorem stStr (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .X64 (.gpr r) (.Offset .sp off)))
    (hw : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      ((m b).write64 (SP + off) (v b r)) (v b) (ps b) (O b)) → TR k s T Q)
    (hr : (r == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812R3S.x_stsp _ _ _ (hal' b) (q b) hr, (hS b).sp, (hS b).mem, (hS b).regs, (hS b).pc, hX']
  · rw [Q812R3S.e_stsp _ _ _ _ (hS b).dit (hal' b) (q b), (hS b).sp]
  · exact Q772.code_write64 _ (hS b).code (hw b)

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldr xd, [sp, #off]` -/
theorem stLdrSp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp off)))
    (hr : ∀ b, Q772.RwN (m b) (SP + off) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (v b) d ((m b).read64 (SP + off))) (ps b) (O b)) → TR k s T Q)
    (hd : (d == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp off) = (SP + off, none) := fun b => by
    simp only [evalAddrMode, CpuState.readReg64, (hS b).sp]
  have hca : ∀ b, checkAddrSPAligned (S b) (.Offset .sp off) = true := fun b => by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hal' b]
  refine stL hS hlt o _ X' SP (fun b => (S b).regs.write d ((S b).mem.read64 (SP + off)))
    (fun b => upd (v b) d ((m b).read64 (SP + off)))
    [.memRead (SP + off) 8] hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_)
    (Q772.clean_read _ _) h ha ho h4 hpv (fun e => by cases e)
  · rw [Q772.exec_ldr (S b) .W64 .X64 d _ (SP + off) ((S b).mem.read64 (SP + off)) hd (hca b) (hea b)
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b)) rfl, (hS b).pc, hX', (hS b).sp]
  · show ((S b).regs.write d _).read j = _
    rw [rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · exact (hS b).regs j
  · rw [Q772.eff_ldr _ _ _ _ _ _ (SP + off) (hS b).dit (hca b) (by rw [hea b])
      (by rw [(hS b).mem]; exact Q772.canRead_rw (hr b))]

end mem

/-! ## Casting a view -/

theorem SV.cast {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

/-! ## Stack windows -/

/-- The `n` bytes below `B`. -/
def Win (B : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := B.toNat - n ≤ a.toNat ∧ a.toNat < B.toNat

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem win_mono {B B' : BitVec 64} {n n' : Nat} (h1 : B.toNat ≤ B'.toNat)
    (h2 : B'.toNat - n' ≤ B.toNat - n) {a : BitVec 64} (h : Win B n a) : Win B' n' a := by
  unfold Win at *; omega

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

/-- Reads of a 3-slot frame `[A, A + 24)` after writing it. -/
theorem rd_frame3 (m : Memory) (A v0 v8 v16 : BitVec 64) (hA : A.toNat + 24 ≤ 2 ^ 64) :
    let M := ((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 := by
  intro M
  refine ⟨?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

end Q812L2

end
end

section
section
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

theorem upd_restore (v : BitVec 5 → BitVec 64) (a x y z w : BitVec 64) (hy : y = v 19)
    (hz : z = v 29) (hw : w = v 30) (j : BitVec 5) :
    upd (upd (upd (upd (upd v 29 a) 19 x) 19 y) 29 z) 30 w j = v j := by
  simp only [upd_apply]
  by_cases h30 : j = 30#5
  · subst h30; simp [hw]
  by_cases h29 : j = 29#5
  · subst h29; simp [hz]
  by_cases h19 : j = 19#5
  · subst h19; simp [hy]
  simp [h30, h29, h19]

theorem c_hi_cmn (x : BitVec 64) (h : x.toNat + 4096 < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 x 4096#64 false).2 = false := Q812R3S.c_hi_cmnF x h

theorem x_cmn4096 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 4096#64 false).2, pc := u.pc + 4#64 } :=
  Q812R3S.x_cmn4096 u

/-- `__syscall_ret` entered at `0x100b1fc` with stack pointer `SP`, return address `r` and a
result `x` with `x + 4096 < 2^64`: back at `r`, every register as at the entry, the 32 bytes below
`SP` written. -/
theorem sysretRun {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {r x : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b1fc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0) (h20 : 0x20 ≤ SP.toNat)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (m b) a)
    (hr : ∀ b, v b 30 = r) (hx : ∀ b, v b 0#5 = x) (hx4 : x.toNat + 4096 < 2 ^ 64)
    (h : ∀ (T : Bool → State) (M : Bool → Memory), (∀ b, Q772.Wrote (Win SP 0x20) (m b) (M b)) →
      (∀ b, SV (E b) (T b) r SP (M b) (v b) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h20 (by decide) (by decide)
  have hA8 : (SP + 0xffffffffffffffe0#64 + 8#64).toNat = SP.toNat - 0x20 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (SP + 0xffffffffffffffe0#64 + 16#64).toNat = SP.toNat - 0x20 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hAl : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have w0 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64) 8 := fun b =>
    win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) h20
  have w8 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 8#64) 8 := fun b =>
    win_rw (o := 8) (hW b) hA8 (by omega) h20
  have w16 : ∀ b, Q772.RwN (m b) (SP + 0xffffffffffffffe0#64 + 16#64) 8 := fun b =>
    win_rw (o := 16) (hW b) hA16 (by omega) h20
  -- stp x29, x30, [sp, #-0x20]!
  refine stStpPre hS hlt hal 0xa1fc 0xffffffffffffffe0#64 0x100b200#64 rfl w0 w8 (fun T1 h1 => ?_)
  -- cmn x0, #0x1000
  refine stF h1 hlA 0xa200 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1#12 true) 0x100b204#64 (fun _ => (AddWithCarry64 x 4096#64 false).2) rfl
    (fun b => by rw [x_cmn4096, (h1 b).regs, hx b, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x29, sp
  refine stR h2 hlA 0xa204 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b208#64 29 (fun b => (T2 b).sp) rfl
    (fun b => by rw [Q812W2.x_movsp]; rw [(h2 b).pc]; rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- str x19, [sp, #0x10]
  refine stStr h3 hlA hAl 0xa208 19 16#64 0x100b20c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))) (fun T4 h4 => ?_)
  -- mov x19, x0
  refine stR h4 hlA 0xa20c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b210#64 19 (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h4 b).regs]; simp only [upd_apply]; rw [hx b, (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- b.hi (not taken)
  refine stJ h5 hlA 0xa210 (.bCond .HI 16#64) 0x100b214#64 rfl
    (fun b => by rw [Q812R3S.x_bcN _ _ _ (by rw [(h5 b).fl _ rfl]; exact c_hi_cmn x hx4), (h5 b).pc]; rfl)
    (fun T6 h6 => ?_)
  -- the frame's memory
  have F := fun b => rd_frame3 (m b) (SP + 0xffffffffffffffe0#64) (v b 29) (v b 30) (v b 19)
    (by rw [hAn]; omega)
  -- ldr x19, [sp, #0x10]
  refine stLdrSp h6 hlA hAl 0xa214 19 16#64 0x100b218#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b))))
    (fun T7 h7 => ?_)
  -- ldp x29, x30, [sp], #0x20
  refine stLdpPost h7 hlA hAl 0xa218 0x20#64 0x100b21c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w0 b))))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w8 b))))
    (fun T8 h8 => ?_)
  have hSP : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero SP
  have H8 := fun b => (h8 b).cast rfl hSP rfl (upd_restore (v b) _ _ _ _ _ (F b).2.2 (F b).1 (F b).2.1)
  -- ret
  refine stJ H8 hlt 0xa21c (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (H8 b).regs, hr b]) (fun T9 h9 => ?_)
  refine h T9 _ (fun b => ?_) (fun b => (h9 b).weak)
  have i0 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) h20
  have i8 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 8#64) 8 :=
    win_set (o := 8) hA8 (by omega) h20
  have i16 : Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + 16#64) 8 :=
    win_set (o := 16) hA16 (by omega) h20
  exact Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b))
    _ _ i8 (w8 b)) _ _ i16 (w16 b)

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

end Q812L2

end
end

section
section
/-!
# q812 level 2: the kernel's allocator calls under `KernelOk` (Brief K, item 3)

- `k_brk`, `k_munmap`, `k_mprotect`: under `KernelOk k` the kernel's result at a `brk`, `munmap`,
  `mprotect` call is the deterministic function of upstream's table; `k_mmap`: at an `mmap` call
  it is a transition of `execMmapRel`.
- `KRet s s'`: `s'` is a normal return of a system call at `s` (only `x0`, memory and the OS
  state changed, pc + 4); `mmap_ret`, `munmap_ret`, `mprotect_ret`, `brk_ret`: every outcome of
  these calls in which the process keeps running is a `KRet`.
- `munmap_eq`, `mprotect_eq`, `brk_eq`: the cross-run equality of the returned `x0` and of the
  status of the non-placing calls, from the two runs' agreement on what the call reads (the
  `PlacementView`: arguments, perms, VM metadata, `physMemAvail`, status; for `brk` also `brk`
  and `brkStart`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's relation at each call -/

theorem k_mmap {k : State → State} (hk : KernelOk k) (s : State) (h8 : s.regs.read 8 = 222#64) :
    execMmapRel s (k s) := by
  have hs := hk.1 s
  unfold Syscall.standard Syscall.dispatch at hs
  rw [show s.readReg64 Reg.x8 = 222#64 from h8, show Syscall.standardTable.find? (·.1 == 222#64) =
    some (222#64, execMmapRel) from rfl] at hs
  exact hs

/-! ## Normal returns -/

/-- `s'` is a normal return of a system call at `s`: only memory, the OS state and `x0` written,
pc + 4. -/
def KRet (s s' : State) : Prop :=
  ∃ (m : Memory) (o : LinuxOsState) (x : BitVec 64),
    s' = (({ s with mem := m, os := o } : State).writeReg64 Reg.x0 x).advancePC

theorem kret_x (s : State) (x : BitVec 64) : KRet s ((s.writeReg64 Reg.x0 x).advancePC) :=
  ⟨s.mem, s.os, x, rfl⟩

theorem kret_m (s : State) (m : Memory) (x : BitVec 64) :
    KRet s (((s.setMem m).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, s.os, x, rfl⟩

theorem kret_mp (s : State) (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s ((((s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) :=
  ⟨m, { s.os with physMemAvail := n }, x, rfl⟩

theorem kret_ite (s : State) (c : Prop) [Decidable c] (m : Memory) (n : Nat) (x : BitVec 64) :
    KRet s (((if c then s.setMem m else (s.setMem m).setPhysMemAvail n).writeReg64 Reg.x0 x).advancePC) := by
  by_cases hc : c
  · rw [if_pos hc]; exact kret_m _ _ _
  · rw [if_neg hc]; exact kret_mp _ _ _ _

theorem kret_svcRet {s r : State} (h : KRet s r) : Q812Sv.SvcRet s (wrapSvcState s r) := by
  obtain ⟨m, o, x, rfl⟩ := h
  refine ⟨rfl, rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show (s.regs.write 0#5 x).read i = s.regs.read i
  rw [rd_wr, if_neg hi]

/-- Every outcome of `mmap` in which the process keeps running is a normal return. -/
theorem mmap_ret {s s' : State} (h : execMmapRel s s') (hr : s'.status = .Running) : KRet s s' := by
  unfold execMmapRel execMmapAt at h
  simp only at h
  repeat' (first
    | (refine Or.elim (Q812Sv.ite_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim (Q812Sv.ite_eq_or h) (fun h => ?_) (fun h => ?_))
    | (refine Or.elim h (fun h => ?_) (fun h => ?_))
    | (refine Exists.elim h (fun _ h => ?_))
    | (refine And.elim (fun _ h => ?_) h)
    | (subst h
       first
        | exact kret_x _ _
        | exact kret_m _ _ _
        | exact kret_mp _ _ _ _
        | exact kret_ite _ _ _ _ _
        | exact absurd (Q812Sv.status_setStatus _ _ hr) (by intro h; cases h)))

/-! ## Cross-run equality of the non-placing calls -/

theorem allPerm_congr {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool) :
    ∀ (n : Nat) (a : BitVec 64), m₁.allPerm p a n = m₂.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by
    unfold Mem.allPerm
    rw [hp a, allPerm_congr hp p n]

/-! ## One allocator `svc #0` in both runs, on the `SV` view -/

/-- The register-only allocator calls, `mprotect` (226) included. -/
def RegOnly' (nr : BitVec 64) : Prop :=
  nr = 214#64 ∨ nr = 215#64 ∨ nr = 216#64 ∨ nr = 222#64 ∨ nr = 226#64 ∨ nr = 233#64

theorem eff_regOnly' (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr) (ho : RegOnly' nr)
    (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (Q812Sv.svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects Q812Sv.svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Q812L2

end
end

section
section
/-!
# q812 level 2: the `munmap` wrapper in both runs (Brief K, item 3)

`munmapRun`: musl's `munmap` (`0x100d2a4`: frame, `__vm_wait`, `svc #0` with `x8 = 215`,
`__syscall_ret`, epilogue) entered in both runs with the same registers, a call the kernel
accepts (page-aligned address, non-zero length inside the user VA space, no frozen byte, the
stack frames outside the range): back at the return address with `x0 = 0`, the kernel's `munmap`
applied to the memory at the `svc` (which differs from the entry memory only in the 64 bytes
below the entry stack pointer), and those 64 bytes written once more.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## The kernel's successful `munmap` -/

theorem cells_read8 {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h]

theorem cells_isRw {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) (hr : IsRw m a) :
    IsRw m' a := by
  unfold IsRw Mem.perm Mem.metaReadable at *; rw [h]; exact hr

/-! ## `mprotect` -/

end Q812L2

end
end

section
section
/-!
# q812 level 2: the `mmap` wrapper in both runs (Brief K, item 3)

The instruction lemmas of musl's `mmap` (`0x100d114`), the kernel's non-fixed anonymous `mmap`
outcome (`mmap_place`), and `mmapRun`: the non-`MAP_FIXED` path in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

/-! ## Instructions -/

def tstP (x : BitVec 64) : PState := { n := x.msb, z := x == 0#64, c := false, v := false }

theorem x_tst5 (u : State) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) u
      = { u with pstate := tstP (u.regs.read 5#5 &&& 0xfff#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, tstP]

theorem c_ne_tst (x : BitVec 64) (h : x = 0#64) : ConditionHolds .NE (tstP x) = false := by
  subst h; rfl

theorem x_movImm (u : State) :
    execInstPure (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) u
      = { u with regs := u.regs.write 0 0x7ffffffffffffffe#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_tbnz4N (u : State) (t : BitVec 5) (ht : (t == 31#5) = false)
    (h : (u.regs.read t).getLsbD 4 = false) (off : BitVec 64) :
    execInstPure (.tbz .W32 true (.gpr t) 4 off) u = { u with pc := u.pc + 4#64 } := by
  have h' : ((u.regs.read t).getLsbD 4 == true) = false := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, ht, h', Bool.false_eq_true, if_false,
    CpuState.advancePC]

theorem x_cmp0 (u : State) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 20#5) (~~~0#64) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_ccmn (u : State) :
    execInstPure (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) u
      = { u with pstate := (if ConditionHolds .EQ u.pstate = true then
          (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2 else PState.ofBits4 0#4), pc := u.pc + 4#64 } := by
  simp only [execInstPure, execCondCompare]
  split
  · simp [CpuState.readReg, CpuState.readReg64, evalAddSub, CpuState.setPState, CpuState.advancePC, *]
  · simp [CpuState.setPState, CpuState.advancePC, *]

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

/-! ## The kernel's non-fixed anonymous `mmap` -/

theorem ofNat_succ_add (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem allPerm_at {m : Memory} {p : Option Perm → Bool} :
    ∀ {n : Nat} {a : BitVec 64}, m.allPerm p a n = true → ∀ i, i < n →
      p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, a, h, i, hi => by
    unfold Mem.allPerm at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact h.1
    | succ j =>
      rw [← ofNat_succ_add]
      exact allPerm_at h.2 j (by omega)

theorem add_ofNat_sub (a base : BitVec 64) : base + BitVec.ofNat 64 (a - base).toNat = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := base.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- A byte mapped before a valid placement is outside it. -/
theorem mapped_not_in {m : Memory} {base a : BitVec 64} {size : Nat} (hv : ValidMmapAddr m base size)
    (ha : (m.perm a).mapped = true) : ¬ (a - base).toNat < size := by
  intro hlt
  have h := allPerm_at hv.2.2.2.2.2 _ hlt
  rw [add_ofNat_sub] at h
  rw [ha] at h
  cases h

/-- The outcome of a placement in which the process keeps running: memory, `x0`. -/
theorem mmapAt_run (u : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (hr : (execMmapAt u base size prot).status = .Running) :
    (execMmapAt u base size prot).regs.read 0 = base ∧
      ((execMmapAt u base size prot).mem = (u.mem.mapZero base size).setPermNonFrozen base size Perm.protNone ∨
       (execMmapAt u base size prot).mem = u.mem.mapZero base size) := by
  unfold execMmapAt at hr ⊢
  by_cases hp : (prot == MMAP_PROT_NONE) = true
  · rw [if_pos hp] at hr ⊢
    exact ⟨rfl, Or.inl rfl⟩
  · rw [if_neg hp] at hr ⊢
    by_cases hq : (!decide (size ≤ u.physMemAvail + 0)) = true
    · rw [if_pos hq] at hr; cases hr
    · rw [if_neg hq]
      exact ⟨rfl, Or.inr rfl⟩

/-- A placement keeps the cells of every byte mapped before it. -/
theorem mmapAt_cells (u : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (hv : ValidMmapAddr u.mem base size) (hr : (execMmapAt u base size prot).status = .Running)
    (a : BitVec 64) (ha : (u.mem.perm a).mapped = true) :
    (execMmapAt u base size prot).mem.cells a = u.mem.cells a := by
  have hn := mapped_not_in hv ha
  have hz : (u.mem.mapZero base size).cells a = u.mem.cells a := by
    show (if (a - base).toNat < size && !(u.mem.perm a).mapped then _ else u.mem.cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true] at hc; exact hn (of_decide_eq_true hc.1))]
  rcases (mmapAt_run u base size prot hr).2 with e | e <;> rw [e]
  · show (if (a - base).toNat < size && _ && _ then _ else (u.mem.mapZero base size).cells a) = _
    rw [if_neg (by intro hc; rw [Bool.and_eq_true, Bool.and_eq_true] at hc; exact hn (of_decide_eq_true hc.1.1))]
    exact hz
  · exact hz

/-- The non-fixed anonymous `mmap` the wrapper issues (`prot` none or read-write, flags private
anonymous with or without `MAP_STACK`, offset 0, non-zero length): every running outcome is a
placement at a valid address; if a valid address exists and (for read-write) the physical budget
suffices, every outcome is running. -/
theorem mmap_place {u u' : State} (h : execMmapRel u u')
    (hp : u.regs.read 2#5 = MMAP_PROT_RW ∨ u.regs.read 2#5 = MMAP_PROT_NONE)
    (hf : u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨ u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (h5 : u.regs.read 5#5 = 0#64) (hl : (u.regs.read 1#5).toNat ≠ 0) :
    ((∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat) ∧
        u' = execMmapAt u base (pageAlignUp (u.regs.read 1#5).toNat) (u.regs.read 2#5)) ∨
      ((¬ ∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat)) ∧
        u' = u.setStatus .OutOfMemory)) := by
  have r1 : u.readReg64 Reg.x1 = u.regs.read 1#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r2 : u.readReg64 Reg.x2 = u.regs.read 2#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r3 : u.readReg64 Reg.x3 = u.regs.read 3#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  have r5 : u.readReg64 Reg.x5 = u.regs.read 5#5 := Q812Sv.readReg64_gpr _ _ (by decide)
  unfold execMmapRel at h
  simp only [r1, r2, r3, r5] at h
  rw [if_neg (by rcases hp with e | e <;> rcases hf with f | f <;> rw [e, f, h5] <;> decide),
    if_neg (by simp [hl]), if_neg (by rcases hf with f | f <;> rw [f] <;> decide)] at h
  exact h

theorem mmap_running {u u' : State} (h : execMmapRel u u')
    (hp : u.regs.read 2#5 = MMAP_PROT_RW ∨ u.regs.read 2#5 = MMAP_PROT_NONE)
    (hf : u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨ u.regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (h5 : u.regs.read 5#5 = 0#64) (hl : (u.regs.read 1#5).toNat ≠ 0)
    (hex : ∃ base, ValidMmapAddr u.mem base (pageAlignUp (u.regs.read 1#5).toNat))
    (hph : u.regs.read 2#5 = MMAP_PROT_RW → pageAlignUp (u.regs.read 1#5).toNat ≤ u.physMemAvail)
    (hrun : u.status = .Running) :
    u'.status = .Running := by
  rcases mmap_place h hp hf h5 hl with ⟨base, hv, rfl⟩ | ⟨hne, _⟩
  · unfold execMmapAt
    by_cases hq : (u.regs.read 2#5 == MMAP_PROT_NONE) = true
    · rw [if_pos hq]; exact hrun
    · rw [if_neg hq]
      have e : u.regs.read 2#5 = MMAP_PROT_RW := by
        rcases hp with e | e
        · exact e
        · rw [e] at hq; exact absurd rfl hq
      rw [if_neg (by simp [hph e])]
      exact hrun
  · exact absurd hex hne

theorem c_ne_ccmn (y x : BitVec 64) (hx : x.toNat < 2 ^ 48) :
    ConditionHolds .NE (if ConditionHolds .EQ (AddWithCarry64 y (~~~0#64) true).2 = true then
      (AddWithCarry64 x 1#64 false).2 else PState.ofBits4 0#4) = true := by
  split
  · unfold ConditionHolds AddWithCarry64
    simp only [Bool.false_eq_true, if_false]
    simp
    intro e
    have := congrArg BitVec.toNat e
    simp at this
    omega
  · rfl

theorem rd_frame6 (m : Memory) (A v0 v8 v16 v24 v32 v40 : BitVec 64) :
    let M := (((((m.write64 A v0).write64 (A + 8#64) v8).write64 (A + 16#64) v16).write64
      (A + 16#64 + 8#64) v24).write64 (A + 32#64) v32).write64 (A + 32#64 + 8#64) v40
    M.read64 A = v0 ∧ M.read64 (A + 8#64) = v8 ∧ M.read64 (A + 16#64) = v16 ∧
      M.read64 (A + 16#64 + 8#64) = v24 ∧ M.read64 (A + 32#64) = v32 ∧
      M.read64 (A + 32#64 + 8#64) = v40 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffd8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem valid_congr {m m' : Memory} {base : BitVec 64} {size : Nat} (hp : ∀ a, m'.perm a = m.perm a)
    (h : ValidMmapAddr m base size) : ValidMmapAddr m' base size := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  unfold Mem.canMap at *
  rw [allPerm_congr hp]; exact h6

/-- The low 32 bits of `x`, zero-extended (`mov wd, wn`). -/
def zx (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

theorem zx_def (x : BitVec 64) : zx x = (x.setWidth 32).setWidth 64 := rfl

attribute [local irreducible] sxtwV zx

theorem restore6 (w t : BitVec 5 → BitVec 64) (y19 y20 y21 y22 y29 y30 : BitVec 64)
    (hw : ∀ j, j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 29#5 → j ≠ 30#5 → w j = t j)
    (h19 : y19 = t 19#5) (h20 : y20 = t 20#5) (h21 : y21 = t 21#5) (h22 : y22 = t 22#5)
    (h29 : y29 = t 29#5) (h30 : y30 = t 30#5) (j : BitVec 5) :
    upd (upd (upd (upd (upd (upd w 19#5 y19) 20#5 y20) 21#5 y21) 22#5 y22) 29#5 y29) 30#5 y30 j = t j := by
  simp only [upd_apply]
  by_cases a30 : j = 30#5
  · subst a30; simp [h30]
  by_cases a29 : j = 29#5
  · subst a29; simp [h29]
  by_cases a22 : j = 22#5
  · subst a22; simp [h22]
  by_cases a21 : j = 21#5
  · subst a21; simp [h21]
  by_cases a20 : j = 20#5
  · subst a20; simp [h20]
  by_cases a19 : j = 19#5
  · subst a19; simp [h19]
  simp only [a30, a29, a22, a21, a20, a19, if_false]
  exact hw j a19 a20 a21 a22 a29 a30

end Q812L2

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h

theorem stSvcI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Q772.word o) = some (.system false 0#16)) (hg : Q772.Good S)
    (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => wrapSvcState (S b) (k (S b))) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide) :
    TR k s S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (base := 0x1001000#64)
      (code := scriptElfAt) (len := 0xe000) (hg b).1 pcv o ha ho h4 (by decide) (by decide)]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [Q812Sv.instEffects_svc, he b, hpc b]
  rw [← e]
  exact .step (Q812R3S.nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hstep (hr b)

theorem svKI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hsp : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (nr x : BitVec 64) (hnro : RegOnly' nr)
    (hdec : decode (Q772.word o) = some (.system false 0#16))
    (hnr : ∀ b, v b 8 = nr)
    (harg : ∀ i : BitVec 5, (i.toNat ≤ 5 ∨ i.toNat = 8) → v false i = v true i)
    (hkr : ∀ b, KRet (S b) (k (S b))) (hx : ∀ b, (k (S b)).regs.read 0 = x)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : ∀ T : Bool → State, (∀ b, T b = wrapSvcState (S b) (k (S b))) →
      (∀ b, SV (E b) (T b) (X + 4#64) SP (wrapSvcState (S b) (k (S b))).mem (upd (v b) 0 x) (ps b)
        (k (S b)).os) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hargS : Q812Sv.ArgEq (S false) (S true) := fun i hi => by
    rw [(hS false).regs, (hS true).regs]; exact harg i hi
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs nr (Q812Sv.svcArgs (S false) (wrapSvcState (S false) (k (S false))) nr)] := by
    intro b
    rw [eff_regOnly' _ _ nr (by rw [(hS b).regs]; exact hnr b) hnro (by rw [Q812Sv.wrap_status]; exact hrun b)]
    cases b
    · rfl
    · exact congrArg (fun l => [Effect.svcObs nr l])
        (Q812Sv.svcArgs_eq (s₁' := wrapSvcState (S false) (k (S false)))
          (s₂' := wrapSvcState (S true) (k (S true))) nr hargS
          (by show (k (S false)).regs.read 0 = (k (S true)).regs.read 0; rw [hx, hx])).symm
  refine stSvcI X o _ hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hsp b) he (Q812Sv.clean_svcObs _ _)
    (h _ (fun _ => rfl) (fun b => ?_)) ha ho h4 hpv
  have H := hS b
  have R := kret_svcRet (hkr b)
  exact ⟨by rw [R.pc, H.pc], by rw [R.sp, H.sp], rfl, fun j => by
      by_cases hj : j = 0#5
      · subst hj; show (k (S b)).regs.read 0 = _; rw [hx b]; rfl
      · rw [R.regs j hj, H.regs j]; unfold upd; exact (if_neg hj).symm,
    fun p hp => by rw [R.pstate]; exact H.fl p hp, by rw [R.vregs]; exact H.vregs,
    by rw [R.status]; exact H.status, by rw [R.dit]; exact H.dit, by rw [R.tp]; exact H.tp,
    by rw [R.fpsr]; exact H.fpsr, by rw [R.excl]; exact H.excl, rfl,
    Q812R3S.code_wrap (by rw [H.mem]; exact H.code)⟩

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

/-- A store of `sz` bytes of `x b` at `ea` (no writeback). -/
theorem sSt (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hx : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea sz.bytes = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (hw b)
  refine stM hS hlt o _ (X + 4#64) SP (fun b => (m b).writeSized sz ea (x b)) [.memWrite ea sz.bytes]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) hcode h ha ho h4 hpv (by simp)
  · have e1 := (hS b).sp
    have e2 := (hS b).mem
    have cw' : (m b).canWrite ea sz.bytes = true := Q772.canWrite_rw (hw b)
    simp only [execInstPure, execStr, hal, hea b, e2, cw', Bool.not_true, Bool.false_eq_true, if_false,
      hx b, CpuState.setMem, CpuState.advancePC, (hS b).pc]
    rw [← e1]
  · have d : (S b).dit = true := (hS b).dit
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal, hea b, cw b, Bool.not_true, Bool.false_eq_true, if_false]

/-- A conditional branch on known flags `p`. -/
theorem sBc {p : PState} (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (some p) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (cond : CondCode) (off Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hY : (if ConditionHolds cond p = true then X + off else X + 4#64) = Y)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some p) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  refine stJ hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

attribute [local irreducible] sxtwV zx

/-- The registers after a successful non-fixed `mmap` returning `x`, with the arguments `av`. -/
def mmRegsI (v av : BitVec 5 → BitVec 64) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd v 0 x) 2 (sxtwV (zx (av 2#5)))) 3 (sxtwV (zx (av 3#5)))) 4 (sxtwV (zx (av 4#5))))
    8 222#64

theorem mmapRunI {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64} {av : BitVec 5 → BitVec 64} {r : BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} (hk : KernelOk k)
    (hS : ∀ b, SV (E b) (S b) 0x100d114#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a)
    (hva : ∀ b (i : BitVec 5), i.toNat ≤ 5 → v b i = av i) (hr : ∀ b, v b 30 = r)
    (h5 : av 5#5 = 0#64) (hlen : (av 1#5).toNat ≤ 0x7ffffffffffffffe) (hl0 : (av 1#5).toNat ≠ 0)
    (hfx : (zx (av 3#5)).getLsbD 4 = false)
    (hp : sxtwV (zx (av 2#5)) = MMAP_PROT_RW ∨ sxtwV (zx (av 2#5)) = MMAP_PROT_NONE)
    (hf : sxtwV (zx (av 3#5)) = MMAP_FLAGS_PRIVATE_ANON ∨
      sxtwV (zx (av 3#5)) = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hgap : ∀ b, ∃ base, ValidMmapAddr (m b) base (pageAlignUp (av 1#5).toNat))
    (hph : sxtwV (zx (av 2#5)) = MMAP_PROT_RW → ∀ b, pageAlignUp (av 1#5).toNat ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory) (x : BitVec 64),
      (∀ b, Q772.Wrote (Win B 0x40) (m b) (U b).mem) →
      (∀ b, (U b).regs.read 0#5 = av 0#5 ∧ (U b).regs.read 1#5 = av 1#5 ∧
        (U b).regs.read 2#5 = sxtwV (zx (av 2#5)) ∧ (U b).regs.read 3#5 = sxtwV (zx (av 3#5))) →
      (∀ b, (U b).os = O b) →
      (∀ b, ValidMmapAddr (U b).mem x (pageAlignUp (av 1#5).toNat) ∧
        k (U b) = execMmapAt (U b) x (pageAlignUp (av 1#5).toNat) (sxtwV (zx (av 2#5)))) →
      (∀ b, Q772.Wrote (Win B 0x40) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) r B (M b) (mmRegsI (v b) av x) none (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have hAn : (B + 0xffffffffffffffc0#64).toNat = B.toNat - 0x40 :=
    toNat_subc B 0x40 hB (by decide) (by decide)
  have hA8 : (B + 0xffffffffffffffc0#64 + 8#64).toNat = B.toNat - 0x40 + 8 := by
    rw [toNat_addc _ 8 (by omega), hAn]
  have hA16 : (B + 0xffffffffffffffc0#64 + 16#64).toNat = B.toNat - 0x40 + 16 := by
    rw [toNat_addc _ 16 (by omega), hAn]
  have hA24 : (B + 0xffffffffffffffc0#64 + 16#64 + 8#64).toNat = B.toNat - 0x40 + 24 := by
    rw [toNat_addc _ 8 (by omega), hA16]
  have hA32 : (B + 0xffffffffffffffc0#64 + 32#64).toNat = B.toNat - 0x40 + 32 := by
    rw [toNat_addc _ 32 (by omega), hAn]
  have hA40 : (B + 0xffffffffffffffc0#64 + 32#64 + 8#64).toNat = B.toNat - 0x40 + 40 := by
    rw [toNat_addc _ 8 (by omega), hA32]
  have hAl : (B + 0xffffffffffffffc0#64).toNat % 16 = 0 := by rw [hAn]; omega
  have hlA : ∀ b, (B + 0xffffffffffffffc0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hAn]; have := hlt b; omega
  have sBB : ∀ a, Win B 0x20 a → Win B 0x40 a := fun a => win_mono (Nat.le_refl _) (by omega)
  have w0 := fun b => win_rw (o := 0) (hW b) (by rw [hAn]; rfl) (by omega) hB
  have w8 := fun b => win_rw (o := 8) (hW b) hA8 (by omega) hB
  have w16 := fun b => win_rw (o := 16) (hW b) hA16 (by omega) hB
  have w24 := fun b => win_rw (o := 24) (hW b) hA24 (by omega) hB
  have w32 := fun b => win_rw (o := 32) (hW b) hA32 (by omega) hB
  have w40 := fun b => win_rw (o := 40) (hW b) hA40 (by omega) hB
  have i0 : Q772.InSet (Win B 0x40) (B + 0xffffffffffffffc0#64) 8 :=
    win_set (o := 0) (by rw [hAn]; rfl) (by omega) hB
  have i8 := win_set (B := B) (n := 0x40) (o := 8) hA8 (by omega) hB
  have i16 := win_set (B := B) (n := 0x40) (o := 16) hA16 (by omega) hB
  have i24 := win_set (B := B) (n := 0x40) (o := 24) hA24 (by omega) hB
  have i32 := win_set (B := B) (n := 0x40) (o := 32) hA32 (by omega) hB
  have i40 := win_set (B := B) (n := 0x40) (o := 40) hA40 (by omega) hB
  -- stp x29, x30, [sp, #-0x40]!
  refine stStpPre hS hlt hal 0xc114 0xffffffffffffffc0#64 0x100d118#64 rfl (w0 ·) (w8 ·) (fun T1 h1 => ?_)
  -- tst x5, #0xfff
  refine stF h1 hlA 0xc118 (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0xfff#64) 0x100d11c#64
    (fun _ => tstP (av 5#5 &&& 0xfff#64)) rfl
    (fun b => by
      rw [x_tst5, show (T1 b).regs.read 5#5 = av 5#5 from ((h1 b).regs 5#5).trans (hva b 5#5 (by decide)), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_) (hi := fun e => by cases e)
  -- mov x29, sp
  refine stR h2 hlA 0xc11c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100d120#64 29
    (fun _ => B + 0xffffffffffffffc0#64) rfl
    (fun b => by
      rw [Q812W2.x_movsp, show (T2 b).regs.write 29 (T2 b).sp =
        (T2 b).regs.write 29 (B + 0xffffffffffffffc0#64) by rw [(h2 b).sp], (h2 b).pc]
      rfl) (fun T3 h3 => ?_)
    (hi := fun e => by cases e)
  -- b.ne (not taken)
  refine stJ h3 hlA 0xc120 (.bCond .NE 0x70#64) 0x100d124#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h3 b).fl _ rfl]; exact c_ne_tst _ (by rw [h5]; rfl)), (h3 b).pc]
      rfl) (fun T4 h4 => ?_)
  -- stp x19, x20, [sp, #0x10]
  refine stStp h4 hlA hAl 0xc124 19 20 16#64 0x100d128#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w16 b)))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (w24 b))) (fun T5 h5' => ?_)
  -- mov x20, x0
  refine stR h5' hlA 0xc128 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100d12c#64 20
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T5 b).regs.read 0#5 = av 0#5 from ((h5' b).regs 0#5).trans (hva b 0#5 (by decide)), (h5' b).pc]
      rfl) (fun T6 h6 => ?_)
  -- mov x0, #0x7ffffffffffffffe
  refine stR h6 hlA 0xc12c (.logicalImm .W64 .ORR (.gpr 0#5) .xzr 0x7ffffffffffffffe#64) 0x100d130#64 0
    (fun _ => 0x7ffffffffffffffe#64) rfl
    (fun b => by rw [x_movImm, (h6 b).pc]; rfl) (fun T7 h7 => ?_)
  -- cmp x1, x0
  refine stF h7 hlA 0xc130 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100d134#64
    (fun _ => (AddWithCarry64 (av 1#5) (~~~0x7ffffffffffffffe#64) true).2) rfl
    (fun b => by
      rw [Q812Re.x_cmp64 _ _ _ rfl rfl, show (T7 b).regs.read 1#5 = av 1#5 from ((h7 b).regs 1#5).trans (hva b 1#5 (by decide)),
        show (T7 b).regs.read 0#5 = 0x7ffffffffffffffe#64 from (h7 b).regs 0#5, (h7 b).pc]
      rfl) (fun T8 h8 => ?_) (hi := fun e => by cases e)
  -- b.hi (not taken)
  refine stJ h8 hlA 0xc134 (.bCond .HI 0x74#64) 0x100d138#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by
        rw [(h8 b).fl _ rfl, Q812Re.c_hi64]
        exact decide_eq_false (by show ¬ (9223372036854775806 < (av 1#5).toNat); omega)), (h8 b).pc]
      rfl) (fun T9 h9 => ?_)
  -- stp x21, x22, [sp, #0x20]
  refine stStp h9 hlA hAl 0xc138 21 22 32#64 0x100d13c#64 rfl
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (Q772.rwN_write64 _ _ (w32 b)))))
    (fun b => Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
      (Q772.rwN_write64 _ _ (w40 b))))) (fun T10 h10 => ?_)
  have W3 : ∀ b, Q772.Wrote (Win B 0x40) (m b) (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64) (v b 22)) :=
    fun b => Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q812W2.wrote_w64'
      (Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (w0 b)) _ _ i8 (w8 b))
      _ _ i16 (w16 b)) _ _ i24 (w24 b)) _ _ i32 (w32 b)) _ _ i40 (w40 b)
  -- mov w19, w3
  refine stR h10 hlA 0xc13c (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0) 0x100d140#64 19
    (fun _ => zx (av 3#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T10 b).regs.read 3#5 = av 3#5 from ((h10 b).regs 3#5).trans (hva b 3#5 (by decide)), (h10 b).pc]
      rfl) (fun T11 h11 => ?_)
  -- mov w22, w2
  refine stR h11 hlA 0xc140 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0) 0x100d144#64 22
    (fun _ => zx (av 2#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T11 b).regs.read 2#5 = av 2#5 from ((h11 b).regs 2#5).trans (hva b 2#5 (by decide)), (h11 b).pc]
      rfl) (fun T12 h12 => ?_)
  -- mov w21, w4
  refine stR h12 hlA 0xc144 (.logicalShift .W32 .ORR (.gpr 21#5) .xzr (.gpr 4#5) .LSL 0) 0x100d148#64 21
    (fun _ => zx (av 4#5)) rfl
    (fun b => by
      rw [x_movw _ _ _ rfl rfl, ← zx_def, show (T12 b).regs.read 4#5 = av 4#5 from ((h12 b).regs 4#5).trans (hva b 4#5 (by decide)), (h12 b).pc]
      rfl) (fun T13 h13 => ?_)
  -- tbnz w19, #4 (not taken)
  refine stJ h13 hlA 0xc148 (.tbz .W32 true (.gpr 19#5) 4 0x74#64) 0x100d14c#64 rfl
    (fun b => by
      rw [x_tbnz4N _ 19#5 rfl (by rw [show (T13 b).regs.read 19#5 = zx (av 3#5) from (h13 b).regs 19#5]; exact hfx),
        (h13 b).pc]
      rfl) (fun T14 h14 => ?_)
  -- sxtw x2, w22
  refine stR h14 hlA 0xc14c (.bitfield .W64 .SBFM (.gpr 2#5) (.gpr 22#5) 0 31) 0x100d150#64 2
    (fun _ => sxtwV (zx (av 2#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T14 b).regs.read 22#5 = zx (av 2#5) from (h14 b).regs 22#5, (h14 b).pc]
      rfl) (fun T15 h15 => ?_)
  -- sxtw x4, w21
  refine stR h15 hlA 0xc150 (.bitfield .W64 .SBFM (.gpr 4#5) (.gpr 21#5) 0 31) 0x100d154#64 4
    (fun _ => sxtwV (zx (av 4#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T15 b).regs.read 21#5 = zx (av 4#5) from (h15 b).regs 21#5, (h15 b).pc]
      rfl) (fun T16 h16 => ?_)
  -- mov x0, x20
  refine stR h16 hlA 0xc154 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) 0x100d158#64 0
    (fun _ => av 0#5) rfl
    (fun b => by
      rw [Q812W2.x_movx _ _ _ rfl rfl, show (T16 b).regs.read 20#5 = av 0#5 from (h16 b).regs 20#5, (h16 b).pc]
      rfl) (fun T17 h17 => ?_)
  -- sxtw x3, w19
  refine stR h17 hlA 0xc158 (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 19#5) 0 31) 0x100d15c#64 3
    (fun _ => sxtwV (zx (av 3#5))) rfl
    (fun b => by
      rw [x_sxtw _ _ _ rfl rfl, show (T17 b).regs.read 19#5 = zx (av 3#5) from (h17 b).regs 19#5, (h17 b).pc]
      rfl) (fun T18 h18 => ?_)
  -- movz x8, #222
  refine stR h18 hlA 0xc15c (.moveWide .W64 .MOVZ (.gpr 8#5) 0xde#16 0) 0x100d160#64 8
    (fun _ => 222#64) rfl
    (fun b => by rw [x_movz _ _ _ rfl, (h18 b).pc]; rfl) (fun T19 h19 => ?_)
  -- the kernel's mmap at the svc
  have WU : ∀ b, Q772.Wrote (Win B 0x40) (m b) (T19 b).mem := fun b => by rw [(h19 b).mem]; exact W3 b
  have e0 : ∀ b, (T19 b).regs.read 0#5 = av 0#5 := fun b => (h19 b).regs 0#5
  have e1 : ∀ b, (T19 b).regs.read 1#5 = av 1#5 := fun b => ((h19 b).regs 1#5).trans (hva b 1#5 (by decide))
  have e2 : ∀ b, (T19 b).regs.read 2#5 = sxtwV (zx (av 2#5)) := fun b => (h19 b).regs 2#5
  have e3 : ∀ b, (T19 b).regs.read 3#5 = sxtwV (zx (av 3#5)) := fun b => (h19 b).regs 3#5
  have e5 : ∀ b, (T19 b).regs.read 5#5 = 0#64 := fun b => (((h19 b).regs 5#5).trans (hva b 5#5 (by decide))).trans h5
  have e8 : ∀ b, (T19 b).regs.read 8#5 = 222#64 := fun b => (h19 b).regs 8#5
  have KR : ∀ b, execMmapRel (T19 b) (k (T19 b)) := fun b => k_mmap hk _ (e8 b)
  have hp' : ∀ b, (T19 b).regs.read 2#5 = MMAP_PROT_RW ∨ (T19 b).regs.read 2#5 = MMAP_PROT_NONE :=
    fun b => by rw [e2]; exact hp
  have hf' : ∀ b, (T19 b).regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON ∨
      (T19 b).regs.read 3#5 = MMAP_FLAGS_PRIVATE_ANON_STACK := fun b => by rw [e3]; exact hf
  have hl' : ∀ b, ((T19 b).regs.read 1#5).toNat ≠ 0 := fun b => by rw [e1]; exact hl0
  have RUN : ∀ b, (k (T19 b)).status = .Running := fun b =>
    mmap_running (KR b) (hp' b) (hf' b) (e5 b) (hl' b)
      (by rw [e1]; obtain ⟨base, hb⟩ := hgap b; exact ⟨base, valid_congr (fun a => (WU b).perm a) hb⟩)
      (fun e => by
        rw [e1]
        show _ ≤ (T19 b).os.physMemAvail
        rw [(h19 b).os]; exact hph (by rw [← e2 b]; exact e) b)
      (h19 b).status
  have PV : PlacementView (T19 false) (T19 true) :=
    ⟨fun i hi => by
      rw [(h19 false).regs, (h19 true).regs]
      rcases hi with hi | hi
      · simp only [upd, hva false i hi, hva true i hi]
      · have e : i = 8#5 := BitVec.eq_of_toNat_eq (by rw [hi]; rfl)
        subst e; simp [upd],
     fun a => ((WU false).perm a).trans ((hpe a).trans ((WU true).perm a).symm),
     fun a => ((WU false).vm a).trans ((hve a).trans ((WU true).vm a).symm),
     by show (T19 false).os.physMemAvail = (T19 true).os.physMemAvail
        rw [(h19 false).os, (h19 true).os]; exact hpo,
     by rw [(h19 false).status, (h19 true).status]⟩
  have X0E : ∀ b, (k (T19 b)).regs.read 0 = (k (T19 false)).regs.read 0 := fun b => by
    cases b
    · rfl
    · exact (hk.2 _ _ (Or.inl (e8 false)) PV).1.symm
  have PL : ∀ b, ValidMmapAddr (T19 b).mem ((k (T19 false)).regs.read 0) (pageAlignUp (av 1#5).toNat) ∧
      k (T19 b) = execMmapAt (T19 b) ((k (T19 false)).regs.read 0) (pageAlignUp (av 1#5).toNat)
        (sxtwV (zx (av 2#5))) := fun b => by
    rcases mmap_place (KR b) (hp' b) (hf' b) (e5 b) (hl' b) with ⟨base, hv, he⟩ | ⟨_, he⟩
    · have hx : base = (k (T19 false)).regs.read 0 := by
        rw [← X0E b, he]
        exact ((mmapAt_run _ _ _ _ (by rw [← he]; exact RUN b)).1).symm
      rw [e1, e2] at *
      rw [← hx]; exact ⟨hv, he⟩
    · have := RUN b; rw [he] at this; cases this
  have X48 : ((k (T19 false)).regs.read 0).toNat < 2 ^ 48 := by
    obtain ⟨h1, -, -, -, h5v, -⟩ := (PL false).1
    unfold USER_VA_LIMIT at h5v
    omega
  -- svc #0
  refine svKI h19 hlA 0xc160 222#64 ((k (T19 false)).regs.read 0)
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl (fun b => rfl)
    (fun i hi => by
      rcases hi with hi | hi
      · simp only [upd, hva false i hi, hva true i hi]
      · have e : i = 8#5 := BitVec.eq_of_toNat_eq (by rw [hi]; rfl)
        subst e; simp [upd])
    (fun b => mmap_ret (KR b) (RUN b)) X0E RUN
    (fun T20 hT20 h20 => ?_)
  -- the kernel's memory on the stack
  have CK : ∀ b a, Win B 0x40 a → (wrapSvcState (T19 b) (k (T19 b))).mem.cells a = (T19 b).mem.cells a :=
    fun b a ha => by
      rw [Q812Sv.wrap_cells]
      split
      · rfl
      · rw [(PL b).2]
        refine mmapAt_cells _ _ _ _ (PL b).1 (by rw [← (PL b).2]; exact RUN b) a ?_
        rw [((WU b).isRw (hW b a ha)).1]; rfl
  have WK : ∀ b a, Win B 0x40 a → IsRw (wrapSvcState (T19 b) (k (T19 b))).mem a := fun b a ha =>
    cells_isRw (CK b a ha) ((WU b).isRw (hW b a ha))
  -- cmp x20, #0
  refine stF h20 hlA 0xc164 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0#12 false) 0x100d168#64
    (fun _ => (AddWithCarry64 (av 0#5) (~~~0#64) true).2) rfl
    (fun b => by
      rw [x_cmp0, show (T20 b).regs.read 20#5 = av 0#5 from (h20 b).regs 20#5, (h20 b).pc]; rfl)
    (fun T21 h21 => ?_) (hi := fun e => by cases e)
  -- ccmn x0, #1, #0, eq
  refine stF h21 hlA 0xc168 (.condCompareImm .W64 false (.gpr 0#5) 1#5 0#4 .EQ) 0x100d16c#64
    (fun _ => if ConditionHolds .EQ (AddWithCarry64 (av 0#5) (~~~0#64) true).2 = true then
      (AddWithCarry64 ((k (T19 false)).regs.read 0) 1#64 false).2 else PState.ofBits4 0#4) rfl
    (fun b => by
      rw [x_ccmn, (h21 b).fl _ rfl, show (T21 b).regs.read 0#5 = (k (T19 false)).regs.read 0 from
        (h21 b).regs 0#5, (h21 b).pc]; rfl)
    (fun T22 h22 => ?_) (hi := fun e => by cases e)
  -- b.ne 0x100d180 (taken)
  refine stJ h22 hlA 0xc16c (.bCond .NE 0x14#64) 0x100d180#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcT _ _ _ (by rw [(h22 b).fl _ rfl]; exact c_ne_ccmn _ _ X48), (h22 b).pc]
      rfl) (fun T23 h23 => ?_)
  -- the frame's bytes
  have R : ∀ b a, Win B 0x40 a → (wrapSvcState (T19 b) (k (T19 b))).mem.read8 a =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read8 a := fun b a ha => by
    rw [cells_read8 (CK b a ha), (h19 b).mem]; rfl
  have rd : ∀ b (x : BitVec 64), Q772.InSet (Win B 0x40) x 8 →
      (wrapSvcState (T19 b) (k (T19 b))).mem.read64 x =
      (((((((m b).write64 (B + 0xffffffffffffffc0#64) (v b 29)).write64
      (B + 0xffffffffffffffc0#64 + 8#64) (v b 30)).write64 (B + 0xffffffffffffffc0#64 + 16#64)
      (v b 19)).write64 (B + 0xffffffffffffffc0#64 + 16#64 + 8#64) (v b 20)).write64
      (B + 0xffffffffffffffc0#64 + 32#64) (v b 21)).write64 (B + 0xffffffffffffffc0#64 + 32#64 + 8#64)
      (v b 22)).read64 x := fun b x hx =>
    Q772.read64_congr (P := Win B 0x40) (fun a ha => R b a ha) x hx
  have F := fun b => rd_frame6 (m b) (B + 0xffffffffffffffc0#64) (v b 29) (v b 30) (v b 19) (v b 20) (v b 21) (v b 22)
  have rw8 : ∀ b x, Q772.InSet (Win B 0x40) x 8 → Q772.RwN (wrapSvcState (T19 b) (k (T19 b))).mem x 8 :=
    fun b x hx i hi => WK b _ (hx i hi)
  -- ldp x19, x20, [sp, #0x10]
  refine stLdp h23 hlA hAl 0xc180 19 20 16#64 0x100d184#64 rfl
    (fun b => rw8 b _ i16) (fun b => rw8 b _ i24) (fun T24 h24 => ?_)
  -- ldp x21, x22, [sp, #0x20]
  refine stLdp h24 hlA hAl 0xc184 21 22 32#64 0x100d188#64 rfl
    (fun b => rw8 b _ i32) (fun b => rw8 b _ i40) (fun T25 h25 => ?_)
  -- ldp x29, x30, [sp], #0x40
  refine stLdpPost h25 hlA hAl 0xc188 0x40#64 0x100d18c#64 rfl
    (fun b => rw8 b _ i0) (fun b => rw8 b _ i8) (fun T26 h26 => ?_)
  have hSP : B + 0xffffffffffffffc0#64 + 0x40#64 = B := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero B
  have H26 := fun b => (h26 b).cast rfl hSP rfl
    (fun j => by
      refine restore6 _ (mmRegsI (v b) av ((k (T19 false)).regs.read 0)) _ _ _ _ _ _ ?_
        ((rd b _ i16).trans (F b).2.2.1) ((rd b _ i24).trans (F b).2.2.2.1)
        ((rd b _ i32).trans (F b).2.2.2.2.1) ((rd b _ i40).trans (F b).2.2.2.2.2)
        ((rd b _ i0).trans (F b).1) ((rd b _ i8).trans (F b).2.1) j
      intro j n19 n20 n21 n22 n29 n30
      simp only [upd_apply, mmRegsI]
      by_cases a0 : j = 0#5
      · subst a0; simp
      by_cases a2 : j = 2#5
      · subst a2; simp
      by_cases a3 : j = 3#5
      · subst a3; simp
      by_cases a4 : j = 4#5
      · subst a4; simp
      by_cases a8 : j = 8#5
      · subst a8; simp
      simp [a0, a2, a3, a4, a8, n19, n20, n21, n22, n29, n30])
  -- b __syscall_ret
  refine stJ H26 hlt 0xc18c (.b 0xffffffffffffe070#64) 0x100b1fc#64 rfl
    (fun b => by rw [x_b, (H26 b).pc]; rfl) (fun T27 h27 => ?_)
  have X4 : ((k (T19 false)).regs.read 0).toNat + 4096 < 2 ^ 64 := by omega
  refine sysretRun (r := r) (x := (k (T19 false)).regs.read 0) h27 hlt hal (by omega)
    (fun b a ha => WK b a (sBB a ha)) (fun b => by simp only [mmRegsI, upd]; exact hr b) (fun b => rfl) X4 (fun T28 M28 W28 h28 => ?_)
  exact h T28 T19 M28 _ WU (fun b => ⟨e0 b, e1 b, e2 b, e3 b⟩) (fun b => (h19 b).os) PL
    (fun b => (W28 b).mono sBB) h28

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): `__unlock` and the common tail

`unlockRun`: `__unlock` (`0x100dbb8`) with the lock word zero returns at once. `tailRun`: from
`0x100c8f8` (the claimed slot's `meta` in `x22`, its index in `x21`/`w23`, `req` in `x20`, the
counter in `w19`) through `__unlock` and the inlined `enframe` to the epilogue at `0x100cb90`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem awc0 (x : BitVec 64) : (AddWithCarry64 x 0#64 false).fst = x := by
  unfold AddWithCarry64; simp

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).fst = x + y := by
  unfold AddWithCarry64; simp; bv_omega

theorem f16_toNat (FL : BitVec 64) :
    (FL.extractLsb' 8 8 ++ FL.extractLsb' 0 8).toNat = FL.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Q812C.or8]
  omega

theorem upd_out (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5)
    (hd : d.toNat < 19 ∨ d.toNat = 30) (hj1 : 19 ≤ j.toNat) (hj2 : j.toNat ≠ 30) :
    upd v d x j = v j := by
  unfold upd; rw [if_neg]; intro e; subst e; omega

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `__unlock` with the lock word zero: back at `r` with `x3 = x0 = lock`, `x0 = 0`. -/
theorem unlockRun {r : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100dbb8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = mallocLockAddr) (hr : ∀ b, v b 30#5 = r)
    (hlk : ∀ b, (m b).read32 mallocLockAddr = 0#32)
    (hrd : ∀ b, (m b).canRead mallocLockAddr 4 = true)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) r SP (m b)
      (upd (upd (v b) 3 mallocLockAddr) 0 0#64) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR hS hlt 0xcbb8 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 0#5) .LSL 0) 0x100dbbc#64 3
    (fun _ => mallocLockAddr) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hS b).regs, h0 b, (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine sLd hT hlt 0xcbbc .W32 .W32 0 (.Offset (.gpr 0#5) 0#64) mallocLockAddr (fun _ => 0#64) rfl
    (fun b => by simp [(hT b).regs, h0 b]) (fun b => hrd b)
    (fun b => by simp [hlk b]) (fun T hT => ?_)
  refine stJ hT hlt 0xcbc0 (.tbz .W32 true (.gpr 0#5) 31 0x8#64) 0x100dbc4#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stJ hT hlt 0xcbc4 (.ret (.gpr 30#5)) r rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [hr b]) (fun T hT => h T (fun b => ?_))
  exact (hT b).weak

/-- The stride `enframe` computes from the `meta` flags word `FL` and the table entry `U` of its
class. -/
def tStride (FL : BitVec 64) (U : BitVec 16) : Nat :=
  if FL.toNat % 32 ≠ 0 ∨ FL.toNat / 4096 = 0 then U.toNat * 16 else FL.toNat / 4096 * 4096 - 16

/-- The table path's class. -/
def tSc (FL : BitVec 64) : Nat := FL.toNat / 64 % 64

/-- From `0x100c8f8` through `__unlock` and the stride computation to `0x100caa0`, `x4` the
stride; `x19`–`x29` kept. -/
theorem tailA {MT FL : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c8f8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h24 : ∀ b, v b 24#5 = mallocLockAddr) (h22 : ∀ b, v b 22#5 = MT)
    (hlk : ∀ b, U32At (m b) mallocLockAddr 0#32)
    (hfl : ∀ b, U64At (m b) (MT + 0x20#64) FL)
    (hro : ∀ b, Q812C.RoData (m b))
    (hsc : (FL.toNat % 32 ≠ 0 ∨ FL.toNat / 4096 = 0) → tSc FL < 48)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100caa0#64 SP (m b) w none (O b) ∧
      w 4#5 = BitVec.ofNat 64 (tStride FL (BitVec.ofNat 16 (sizeClassUnits (tSc FL)))) ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stR hS hlt 0xb8f8 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 24#5) 0#12 false) 0x100c8fc#64 0
    (fun _ => mallocLockAddr) rfl (fun b => by simp [(hS b).regs, (hS b).pc, h24 b, awc0]) (fun T hT => ?_)
  refine stR hT hlt 0xb8fc (.bl 0x12bc#64) 0x100dbb8#64 30 (fun _ => 0x100c900#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine unlockRun (r := 0x100c900#64) hT hlt (fun b => by simp) (fun b => by simp)
    (fun b => (Q812C.u32_read (hlk b)).1) (fun b => (Q812C.u32_read (hlk b)).2) (fun T hT => ?_)
  have hf := fun b => Q812C.u64_low (hfl b)
  refine sLd hT hlt 0xb900 .W32 .B8 0 (.Offset (.gpr 22#5) 0x20#64) (MT + 0x20#64)
    (fun _ => BitVec.setWidth 64 (FL.extractLsb' 0 8)) rfl
    (fun b => by simp [(hT b).regs, h22 b]) (fun b => (hf b).2.2.2)
    (fun b => by simp [(hf b).2.2.1]) (fun T hT => ?_)
  refine stF hT hlt 0xb904 (.logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0x1f#64) 0x100c908#64
    (fun _ => Q812C.flog (BitVec.setWidth 64 (FL.extractLsb' 0 8) &&& 0x1f#64)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.flog]) (fun T hT => ?_)
  have hFL : FL.toNat < 2 ^ 64 := FL.isLt
  have e8 : (BitVec.setWidth 64 (FL.extractLsb' 0 8) &&& 0x1f#64) = BitVec.ofNat 64 (FL.toNat % 32) := by
    rw [Q812C.v1]; congr 1; simp
  -- the table path, at `0x100ca88`
  have TB : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100ca88#64 SP (m b) w none (O b) ∧ w 22#5 = MT ∧
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) →
      (FL.toNat % 32 ≠ 0 ∨ FL.toNat / 4096 = 0) → TR k s T Q := by
    intro T hT0 ht
    let w := fun b => Classical.choose (hT0 b)
    have hw : ∀ b, SV (E b) (T b) 0x100ca88#64 SP (m b) (w b) none (O b) ∧ w b 22#5 = MT ∧
        ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≠ 30 → w b j = v b j :=
      fun b => Classical.choose_spec (hT0 b)
    have hT := fun b => (hw b).1
    have hsc' := hsc ht
    refine sLd hT hlt 0xba88 .W32 .H16 1 (.Offset (.gpr 22#5) 0x20#64) (MT + 0x20#64)
      (fun _ => BitVec.setWidth 64 (FL.extractLsb' 8 8 ++ FL.extractLsb' 0 8)) rfl
      (fun b => by simp [(hT b).regs, (hw b).2.1]) (fun b => (hf b).2.1)
      (fun b => by simp [(hf b).1]) (fun T hT => ?_)
    refine stJ hT hlt 0xba8c .nop 0x100ca90#64 rfl (fun b => by rw [x_nop, (hT b).pc]; rfl)
      (fun T hT => ?_)
    refine stR hT hlt 0xba90 (.adr false (.gpr 0#5) 0xffffffffffff3a48#64) 0x100ca94#64 0
      (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
    refine stR hT hlt 0xba94 (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 6 11) 0x100ca98#64 1
      (fun _ => BitVec.ofNat 64 (tSc FL)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc]; congr 1
        rw [Q812C.v_sc, f16_toNat]; unfold tSc; congr 1; omega) (fun T hT => ?_)
    have htr := fun b => Q812C.table_read (hro b) hsc'
    refine sLd hT hlt 0xba98 .W32 .H16 4 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * tSc FL))
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClassUnits (tSc FL)))) rfl
      (fun b => by
        simp [(hT b).regs]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; unfold tSc; omega) (fun b => (htr b).2)
      (fun b => by simp [(htr b).1]) (fun T hT => ?_)
    refine stR hT hlt 0xba9c (.bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 60 15) 0x100caa0#64 4
      (fun _ => BitVec.ofNat 64 (sizeClassUnits (tSc FL) * 16)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
        have hu := (Q812C.units_le _ hsc').2
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq]
        rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega) (fun T hT => ?_)
    refine H T (fun b => ⟨_, (hT b).weak, ?_, fun j h1 h2 => ?_⟩)
    · simp only [upd, tStride, if_pos ht]; simp
      rw [Nat.mod_eq_of_lt (by have := (Q812C.units_le _ hsc').2; omega)]
    · simp (disch := first | decide | assumption) only [upd_out]; exact (hw b).2.2 j h1 h2
  by_cases h8 : FL.toNat % 32 = 0
  · refine sBc hT hlt 0xb908 .NE 0x180#64 0x100c90c#64 rfl
      (by rw [e8, Q812C.c_ne_log, h8]; rfl) (fun T hT => ?_)
    refine sLd hT hlt 0xb90c .W64 .X64 4 (.Offset (.gpr 22#5) 0x20#64) (MT + 0x20#64)
      (fun _ => FL) rfl (fun b => by simp [(hT b).regs, h22 b])
      (fun b => (Q812C.u64_read (hfl b)).2) (fun b => by simp [(Q812C.u64_read (hfl b)).1])
      (fun T hT => ?_)
    refine stF hT hlt 0xb910 (.logicalImm .W64 .ANDS .xzr (.gpr 4#5) 0xfffffffffffff000#64)
      0x100c914#64 (fun _ => Q812C.flog (FL &&& 0xfffffffffffff000#64)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.flog]) (fun T hT => ?_)
    have hpg := Q812C.toNat_page FL
    by_cases hm : FL.toNat / 4096 = 0
    · refine sBc hT hlt 0xb914 .EQ 0x174#64 0x100ca88#64 rfl
        (by
          rw [Q812C.c_eq_log, decide_eq_true (show FL &&& 0xfffffffffffff000#64 = 0#64 by
            apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm])]; rfl) (fun T hT => ?_)
      exact TB T (fun b => ⟨_, (hT b).weak, by simp [upd, h22 b], fun j h1 h2 => by
        simp (disch := first | decide | assumption) only [upd_out]⟩) (Or.inr hm)
    · refine sBc hT hlt 0xb914 .EQ 0x174#64 0x100c918#64 rfl
        (by
          rw [Q812C.c_eq_log, decide_eq_false (show ¬ FL &&& 0xfffffffffffff000#64 = 0#64 by
            intro h0; rw [h0] at hpg; simp at hpg; omega)]; rfl) (fun T hT => ?_)
      refine stR hT hlt 0xb918 (.logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0xfffffffffffff000#64)
        0x100c91c#64 4 (fun _ => FL &&& 0xfffffffffffff000#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
      refine stR hT hlt 0xb91c (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 4#5) 0x010#12 false)
        0x100c920#64 4 (fun _ => BitVec.ofNat 64 (FL.toNat / 4096 * 4096 - 16)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812C.awc_m16]; congr 1; apply BitVec.eq_of_toNat_eq
          have := Q812C.toNat_page FL
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
          rw [show (18446744073709547520#64 : BitVec 64) = 0xfffffffffffff000#64 from rfl, this]
          omega) (fun T hT => ?_)
      refine stJ hT hlt 0xb920 (.b 0x180#64) 0x100caa0#64 rfl
        (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
      refine H T (fun b => ⟨_, (hT b).weak, ?_, fun j h1 h2 => ?_⟩)
      · simp only [upd, tStride, if_neg (show ¬ (FL.toNat % 32 ≠ 0 ∨ FL.toNat / 4096 = 0) by omega)]
        simp
      · simp (disch := first | decide | assumption) only [upd_out]
  · refine sBc hT hlt 0xb908 .NE 0x180#64 0x100ca88#64 rfl
      (by rw [e8, Q812C.c_ne_log, decide_eq_true (show BitVec.ofNat 64 (FL.toNat % 32) ≠ 0#64 by
            intro h0; have := congrArg BitVec.toNat h0; simp at this; omega)]; rfl) (fun T hT => ?_)
    exact TB T (fun b => ⟨_, (hT b).weak, by simp [upd, h22 b], fun j h1 h2 => by
      simp (disch := first | decide | assumption) only [upd_out]⟩) (Or.inl h8)

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- Byte `c` of the region of slot `idx` (stride `S`) of the group at `G`. -/
def tA (G : BitVec 64) (S idx c : Nat) : BitVec 64 := G + BitVec.ofNat 64 (12 + idx * S + c)

/-- The offset before reduction: the old header's offset plus one, or the counter. -/
def tOff0 (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) : Nat :=
  if B3 = 0#8 then C.toNat % 256 else (H16.toNat + 1) % 256

/-- The bits below the top bit of `x < 256`, set. -/
def tSm (x : Nat) : Nat :=
  (x ||| x / 2 ||| (x ||| x / 2) / 4) ||| (x ||| x / 2 ||| (x ||| x / 2) / 4) / 16

/-- The offset after reduction below the slack `sl`. -/
def tOff (o sl : Nat) : Nat :=
  if o ≤ sl then o else if sl < (o &&& tSm sl) then (o &&& tSm sl) - sl - 1 else o &&& tSm sl

/-- The bytes past the block. -/
def tRem (S req off : Nat) : Nat := S - 4 - 16 * off - req

/-- The memory after `enframe`'s writes. -/
def tM1 (G : BitVec 64) (S idx off : Nat) (m : Memory) : Memory :=
  if off = 0 then m else
    ((m.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
      (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64

def tM2 (G : BitVec 64) (S idx off : Nat) (m : Memory) : Memory :=
  (m.writeSized .B8 (tA G S idx (16 * off + 1)) (BitVec.ofNat 64 idx)).writeSized .H16
    (tA G S idx (16 * off + 2)) (BitVec.ofNat 64 (idx * (S / 16) + off))

def tM3 (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  if tRem S req off = 0 then m
  else if tRem S req off ≤ 4 then m.writeSized .B8 (tA G S idx (16 * off + 4 + req)) 0#64
  else ((m.writeSized .B8 (tA G S idx (16 * off + 4 + req)) 0#64).writeSized .B8
    (tA G S idx (S - 5)) 0#64).writeSized .W32 (tA G S idx (S - 4))
      (BitVec.ofNat 64 (tRem S req off))

def tM4 (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  m.writeSized .B8 (tA G S idx (16 * off + 1))
    (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem S req off) + idx))

def enM (G : BitVec 64) (S idx req off : Nat) (m : Memory) : Memory :=
  tM4 G S idx req off (tM3 G S idx req off (tM2 G S idx off (tM1 G S idx off m)))

theorem tA_add (G : BitVec 64) (S idx c d : Nat) :
    tA G S idx c + BitVec.ofNat 64 d = tA G S idx (c + d) := by
  unfold tA; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem tA_neg (G : BitVec 64) (S idx c d : Nat) (hd : d ≤ c) (hd' : d < 2 ^ 64) :
    tA G S idx c + (0#64 - BitVec.ofNat 64 d) = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add, Nat.sub_add_cancel hd]
  rw [this, BitVec.add_assoc]; simp; bv_omega

theorem tA_slot (G : BitVec 64) (S idx : Nat) :
    BitVec.ofNat 64 S * BitVec.ofNat 64 idx + (G + 16#64) = tA G S idx 4 := by
  unfold tA
  rw [← BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_assoc]
  congr 1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  congr 1; rw [Nat.mul_comm]; omega

theorem awc_t (x y : BitVec 64) : (AddWithCarry64 x y true).fst = x + y + 1#64 := by
  unfold AddWithCarry64; simp; bv_omega

theorem sub4_eq (x : BitVec 64) : x + 18446744073709551611#64 + 1#64 = x - 4#64 := by bv_omega

theorem ofNat_sub2 (Z r : Nat) (h : r ≤ Z) (hZ : Z < 2 ^ 64) :
    BitVec.ofNat 64 Z - BitVec.ofNat 64 r = BitVec.ofNat 64 (Z - r) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hZ, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show Z - r < 2 ^ 64 by omega)]
  omega

theorem tA_m (G : BitVec 64) (S idx c d : Nat) (hd : d ≤ c) (k : BitVec 64)
    (hk : k = 0#64 - BitVec.ofNat 64 d) (hd' : d < 2 ^ 64 := by omega) :
    tA G S idx c + k = tA G S idx (c - d) := by
  rw [hk]; exact tA_neg G S idx c d hd hd'

theorem tA_end (G : BitVec 64) (S idx : Nat) (hS : 4 ≤ S) :
    tA G S idx 4 + (BitVec.ofNat 64 S - 4#64) = tA G S idx S := by
  have e : tA G S idx 4 + (BitVec.ofNat 64 S - 4#64) = tA G S idx (4 + S) + (0#64 - BitVec.ofNat 64 4) := by
    rw [← tA_add]; bv_omega
  rw [e, tA_neg _ _ _ _ _ (by omega) (by omega)]; congr 1; omega

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem wS_bytes (sz : MemWidth) : sz.bytes ≤ 8 := by cases sz <;> decide

theorem code_wS {m : Memory} (sz : MemWidth) (ea x : BitVec 64) (h : Q772.Code m)
    (hw : Q772.RwN m ea sz.bytes) : Q772.Code (m.writeSized sz ea x) := by
  have k : ∀ i, i < sz.bytes → IsRw m (ea + BitVec.ofNat 64 i) := hw
  cases sz
  · exact Q772.code_write8 _ h (by have := k 0 (by decide); simpa using this)
  · simp only [Mem.writeSized, Mem.write16]
    refine Q772.code_write8 _ (Q772.code_write8 _ h ?_) ?_
    · exact k 0 (by decide)
    · exact Q772.isRw_write8 _ _ _ _ (k 1 (by decide))
  · exact Q772.code_write32 _ h hw
  · exact Q772.code_write64 _ h hw

theorem rd_wS_ne {m : Memory} (sz : MemWidth) (ea x a : BitVec 64)
    (h : ∀ j, j < sz.bytes → a ≠ ea + BitVec.ofNat 64 j) :
    (m.writeSized sz ea x).read8 a = m.read8 a := by
  cases sz
  · simp only [Mem.writeSized]; rw [Q772.read8_write8, if_neg]
    have := h 0 (by decide); simpa using this
  · simp only [Mem.writeSized, Mem.write16]
    rw [Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write32]
    rw [Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write64]
    rw [Q772.read8_write8, if_neg (h 7 (by decide)), Q772.read8_write8, if_neg (h 6 (by decide)),
      Q772.read8_write8, if_neg (h 5 (by decide)), Q772.read8_write8, if_neg (h 4 (by decide)),
      Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]

theorem bytesAt_wS {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (sz : MemWidth)
    (ea x : BitVec 64) (hb : BytesAt m a bs)
    (h : ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.writeSized sz ea x) a bs := fun i hi =>
  ⟨rw_wS sz ea x (hb i hi).1, by rw [rd_wS_ne sz ea x _ (h i hi)]; exact (hb i hi).2⟩

/-- Distinct bytes of the region are distinct addresses. -/
theorem tA_ne {G : BitVec 64} {S idx c c' : Nat} (hb : G.toNat + 12 + idx * S + S < 2 ^ 64)
    (hc : c < S) (hc' : c' < S) (h : c ≠ c') : tA G S idx c ≠ tA G S idx c' := by
  intro e
  have := congrArg BitVec.toNat e
  unfold tA at this
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

/-- A write of `sz` bytes at region byte `c` does not touch region byte `c'` outside it. -/
theorem rd_wS_tA {m : Memory} {G : BitVec 64} {S idx c c' : Nat}
    (hb : G.toNat + 12 + idx * S + S < 2 ^ 64) (sz : MemWidth) (x : BitVec 64)
    (hc : c + sz.bytes ≤ S) (hc' : c' < S) (h : c' < c ∨ c + sz.bytes ≤ c') :
    (m.writeSized sz (tA G S idx c) x).read8 (tA G S idx c') = m.read8 (tA G S idx c') := by
  refine rd_wS_ne sz _ x _ (fun j hj => ?_)
  rw [tA_add]
  exact tA_ne hb hc' (by omega) (by omega)

theorem rwN_tA {m : Memory} {G : BitVec 64} {S idx c n : Nat}
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) (hc : c + n ≤ S) : Q772.RwN m (tA G S idx c) n :=
  fun i hi => by rw [tA_add]; exact h _ (by omega)

/-- The offset `enframe` picks. -/
def tO (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) (Z req : Nat) : Nat :=
  tOff (tOff0 B3 H16 C) ((Z - req - 4) / 16)

theorem tSm_le : ∀ x, x < 256 → x ≤ tSm x ∧ tSm x ≤ 2 * x := by decide

theorem tOff_le (o sl : Nat) (ho : o < 256) : tOff o sl ≤ sl ∧ tOff o sl ≤ o := by
  unfold tOff
  split
  · omega
  · have h1 := tSm_le sl (by omega)
    have h2 : o &&& tSm sl ≤ tSm sl := Nat.and_le_right
    have h3 : o &&& tSm sl ≤ o := Nat.and_le_left
    split <;> omega

theorem tOff0_lt (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) : tOff0 B3 H16 C < 256 := by
  unfold tOff0; split <;> omega

theorem tO_le (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) (Z req : Nat) :
    tO B3 H16 C Z req ≤ (Z - req - 4) / 16 ∧ tO B3 H16 C Z req < 256 := by
  have := tOff_le (tOff0 B3 H16 C) ((Z - req - 4) / 16) (tOff0_lt _ _ _)
  have := tOff0_lt B3 H16 C
  unfold tO; omega

theorem rr_wS {m : Memory} {G : BitVec 64} {S idx : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) : ∀ c, c < S → IsRw (m.writeSized sz ea x) (tA G S idx c) :=
  fun c hc => rw_wS sz ea x (h c hc)

theorem z32 (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    (Q812C.fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).z = decide (a = b) := by
  unfold Q812C.fsub32 AddWithCarry32
  simp
  by_cases h : a = b
  · subst h; simp; bv_omega
  · simp [h]
    intro e; have := congrArg BitVec.toNat e
    simp [BitVec.toNat_add, BitVec.toNat_not] at this
    omega

theorem v32 (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 (BitVec.ofNat 64 a))
      (~~~(BitVec.setWidth 32 (BitVec.ofNat 64 b))) true).1 = BitVec.ofNat 64 (a - b) := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem v32' (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    BitVec.setWidth 64 (AddWithCarry32 (BitVec.ofNat 32 a) (~~~(BitVec.ofNat 32 b)) true).1 =
      BitVec.ofNat 64 (a - b) := by
  have := v32 a b hb hab ha
  simpa using this

theorem tA_subG (G : BitVec 64) (S idx d : Nat) :
    tA G S idx (4 + d) - (G + 16#64) = BitVec.ofNat 64 (idx * S + d) := by
  unfold tA
  rw [show 12 + idx * S + (4 + d) = (idx * S + d) + 16 by omega, BitVec.ofNat_add]
  bv_omega

theorem tA_diff (G : BitVec 64) (S idx c d : Nat) (h : c ≤ d) :
    tA G S idx d - tA G S idx c = BitVec.ofNat 64 (d - c) := by
  have : tA G S idx d = tA G S idx c + BitVec.ofNat 64 (d - c) := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem sx_neg (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (2^32 - r))) =
      0#64 - BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hm : (BitVec.ofNat 32 (4294967296 - r)).msb = true := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp [hm]
  omega

theorem sx_neg' (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (2^32 - r)) = 0#64 - BitVec.ofNat 64 r := by
  have := sx_neg r h1 h2; simpa using this

theorem neg32 (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.setWidth 64 (AddWithCarry32 0#32 (~~~(BitVec.setWidth 32 (BitVec.ofNat 64 r))) true).1 =
      BitVec.ofNat 64 (2^32 - r) := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem div16 (idx Z off : Nat) (h : Z % 16 = 0) :
    (idx * Z + 16 * off) / 16 = idx * (Z / 16) + off := by
  obtain ⟨q, rfl⟩ : ∃ q, Z = 16 * q := ⟨Z / 16, by omega⟩
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_left_comm, ← Nat.mul_add,
    Nat.mul_div_cancel_left _ (by omega)]

theorem neg32' (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.setWidth 64 (AddWithCarry32 0#32 (~~~(BitVec.ofNat 32 r)) true).1 =
      BitVec.ofNat 64 (2^32 - r) := by
  have := neg32 r h1 h2; simpa using this

theorem c_eqz (p : PState) : ConditionHolds .EQ p = p.z := rfl

theorem upd_ne' (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5)
    (h : d.toNat ≠ j.toNat) : upd v d x j = v j := by
  unfold upd; rw [if_neg]; intro e; subst e; exact h rfl

theorem or_ofNat (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x ||| BitVec.ofNat 64 y = BitVec.ofNat 64 (x ||| y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem shr_ofNat (x k : Nat) (hx : x < 2^64) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx]
  exact (Nat.mod_eq_of_lt (by have := Nat.div_le_self x (2^k); omega)).symm

theorem exW {P : Bool → (BitVec 5 → BitVec 64) → Prop} (h : ∀ b, ∃ w, P b w) :
    ∃ w : Bool → BitVec 5 → BitVec 64, ∀ b, P b (w b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A register write `d := x b` with flags `p b`, next pc `Y`, no effects. -/
theorem stRF {X : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (x b), pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr,
    H.excl, H.os, H.code⟩

set_option maxHeartbeats 800000 in
/-- `enframe`, from `0x100caa0` to `0x100cb90`. -/
theorem tailB {MT G C : BitVec 64} {Z idx req : Nat} {B3 : BitVec 8} {H16 : BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100caa0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h4 : ∀ b, v b 4#5 = BitVec.ofNat 64 Z) (h19 : ∀ b, v b 19#5 = C)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 req) (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 idx)
    (h22 : ∀ b, v b 22#5 = MT) (h23 : ∀ b, v b 23#5 = BitVec.ofNat 64 idx)
    (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
    (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
    (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
    (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
    (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
    (hZ16 : Z % 16 = 0) (hreq : req + 4 ≤ Z) (hidx : idx < 32) (hZ : Z < 2 ^ 60)
    (hrem : Z - 4 - req < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100cb90#64 SP (enM G Z idx req (tO B3 H16 C Z req) (m b)) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * tO B3 H16 C Z req) ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hO := tO_le B3 H16 C Z req
  have hsl : 16 * ((Z - req - 4) / 16) ≤ Z - req - 4 := Nat.mul_div_le _ _
  generalize hoff : tO B3 H16 C Z req = off at H hO
  -- the header byte, at `0x100cb84`
  have K84 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100cb84#64 SP (tM3 G Z idx req (off)
        (tM2 G Z idx (off) (tM1 G Z idx (off) (m b)))) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * off) ∧ w 1#5 = BitVec.ofNat 64 idx ∧
      w 4#5 = BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req (off))) ∧
      (∀ c, c < Z → IsRw (tM3 G Z idx req (off)
        (tM2 G Z idx (off) (tM1 G Z idx (off) (m b)))) (tA G Z idx c)) ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have ht5 : ibHdrTag5 (tRem Z req (off)) ≤ 5 := by
      unfold ibHdrTag5; split
      · omega
      · split <;> omega
    refine stR hT hlt 0xbb84 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x0000001f0000001f#64)
      0x100cb88#64 1 (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, (hw b).2.2.1]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (fun T hT => ?_)
    refine stR hT hlt 0xbb88 (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 4#5) (.gpr 1#5) .LSL 0)
      0x100cb8c#64 1 (fun _ => BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req (off)) + idx)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, (hw b).2.2.2.1, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      (fun T hT => ?_)
    refine sSt hT hlt 0xbb8c .B8 (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
      (tA G Z idx (16 * off + 1))
      (fun _ => BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req (off)) + idx)) rfl
      (fun b => by
        simp [(hT b).regs, (hw b).2.1]
        rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (hw b).2.2.2.2.1 (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (hw b).2.2.2.2.1 (by simp [MemWidth.bytes]; omega)))
      (fun T hT' => H T (fun b => ⟨_, (hT' b).weak, by simp [(hw b).2.1], fun j h1 h2 => by
        simp (disch := (simp; omega)) only [upd_ne']; exact (hw b).2.2.2.2.2 j h1 h2⟩))
  -- the header and the suffix, at `0x100cb44`
  have K44 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100cb44#64 SP (tM1 G Z idx off (m b)) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * off) ∧ w 2#5 = G + 16#64 ∧ w 4#5 = 0#64 ∧
      w 6#5 = tA G Z idx Z ∧ w 20#5 = BitVec.ofNat 64 req ∧ w 23#5 = BitVec.ofNat 64 idx ∧
      (∀ c, c < Z → IsRw (tM1 G Z idx off (m b)) (tA G Z idx c)) ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w2 := fun b => (hw b).2.2.1
    have w4 := fun b => (hw b).2.2.2.1
    have w6 := fun b => (hw b).2.2.2.2.1
    have w20 := fun b => (hw b).2.2.2.2.2.1
    have w23 := fun b => (hw b).2.2.2.2.2.2.1
    have wrw := fun b => (hw b).2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2
    refine stR hT hlt 0xbb44 (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 0#5) (.gpr 2#5) .LSL 0)
      0x100cb48#64 2 (fun _ => BitVec.ofNat 64 (idx * Z + 16 * off)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w0 b, w2 b, Q812C.awc_sub, tA_subG]) (fun T hT => ?_)
    refine stR hT hlt 0xbb48 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 23#5) 0x000000ff000000ff#64)
      0x100cb4c#64 1 (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w23 b]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
    refine sSt hT hlt 0xbb4c .B8 (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
      (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, w0 b]
        rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (wrw b) (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw b) (by simp [MemWidth.bytes]; omega)))
      (fun T hT => ?_)
    refine stR hT hlt 0xbb50 (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 6#5) (.gpr 0#5) .LSL 0)
      0x100cb54#64 3 (fun _ => BitVec.ofNat 64 (Z - (4 + 16 * off))) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w0 b, w6 b, Q812C.awc_sub, tA_diff _ _ _ _ _ (show 4 + 16 * off ≤ Z by omega)])
      (fun T hT => ?_)
    refine stR hT hlt 0xbb54 (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 4 63) 0x100cb58#64 2
      (fun _ => BitVec.ofNat 64 (idx * (Z / 16) + off)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt (show idx * Z + 16 * off < 2 ^ 64 by omega), div16 _ _ _ hZ16,
          Nat.mod_eq_of_lt (by have := div16 idx Z off hZ16; omega)]) (fun T hT => ?_)
    have wrw1 : ∀ b c, c < Z → IsRw (((tM1 G Z idx off (m b)).writeSized .B8 (tA G Z idx (16 * off + 1))
        (BitVec.ofNat 64 idx))) (tA G Z idx c) := fun b => rr_wS _ _ _ (wrw b)
    refine sSt hT hlt 0xbb58 .H16 (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
      (tA G Z idx (16 * off + 2)) (fun _ => BitVec.ofNat 64 (idx * (Z / 16) + off)) rfl
      (fun b => by
        simp [(hT b).regs, w0 b]
        rw [tA_m G Z idx _ 2 (by omega) 0xfffffffffffffffe#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (wrw1 b) (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw1 b) (by simp [MemWidth.bytes]; omega)))
      (fun T hT => ?_)
    have hre : Z - (4 + 16 * off) - req = tRem Z req off := by unfold tRem; omega
    have hrl : tRem Z req off < 2 ^ 31 := by unfold tRem; omega
    refine stRF hT hlt 0xbb5c (.addSubShift .W32 .SUBS (.gpr 20#5) (.gpr 3#5) (.gpr 20#5) .LSL 0)
      0x100cb60#64 20 (fun _ => BitVec.ofNat 64 (tRem Z req off))
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (Z - (4 + 16 * off))) (BitVec.ofNat 64 req)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w20 b, Q812C.fsub32]
        rw [v32' _ _ (by omega) (by omega) (by omega), hre]) (fun T hT => ?_)
    have hz32 := z32 (Z - (4 + 16 * off)) req (by omega) (by omega) (by omega)
    have wrw2 : ∀ b c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off (m b))) (tA G Z idx c) :=
      fun b => rr_wS _ _ _ (wrw1 b)
    by_cases h0 : tRem Z req off = 0
    · refine sBc hT hlt 0xbb60 .EQ 0x24#64 0x100cb84#64 rfl
        (by
          rw [c_eqz, hz32,
            decide_eq_true (show Z - (4 + 16 * off) = req by unfold tRem at h0; omega)]; rfl)
        (fun T hT' => ?_)
      have em : ∀ b, tM2 G Z idx off (tM1 G Z idx off (m b)) =
          tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
        unfold tM3; rw [if_pos h0]
      refine K84 T (fun b => ⟨_, ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl), ?_, ?_, ?_,
        fun c hc => by rw [← em b]; exact wrw2 b c hc, fun j h1 h2 => ?_⟩)
      · simp [w0 b]
      · simp
      · simp [w4 b, h0, ibHdrTag5]
      · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2
    · refine sBc hT hlt 0xbb60 .EQ 0x24#64 0x100cb64#64 rfl
        (by
          rw [c_eqz, hz32,
            decide_eq_false (show ¬ Z - (4 + 16 * off) = req by unfold tRem at h0; omega)]; rfl)
        (fun T hT => ?_)
      refine stR hT hlt 0xbb64 (.addSubShift .W32 .SUB (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0)
        0x100cb68#64 1 (fun _ => BitVec.ofNat 64 (2 ^ 32 - tRem Z req off)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc]; rw [neg32' _ (by omega) hrl]) (fun T hT => ?_)
      refine stF hT hlt 0xbb68 (.addSubImm .W32 .SUBS .xzr (.gpr 20#5) 0x004#12 false) 0x100cb6c#64
        (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (tRem Z req off)) 4#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub32]) (fun T hT => ?_)
      have hc3 : Z - tRem Z req off = 16 * off + 4 + req := by unfold tRem; omega
      refine sSt hT hlt 0xbb6c .B8 .xzr (.RegOffset (.gpr 6#5) (.gpr 1#5) .SXTW 0)
        (tA G Z idx (16 * off + 4 + req)) (fun _ => 0#64) rfl
        (fun b => by
          simp [(hT b).regs, w6 b]
          rw [sx_neg' _ (by omega) hrl, tA_neg _ _ _ _ _ (by unfold tRem; omega) (by omega), hc3])
        (fun b => rwN_tA (wrw2 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw2 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have wrw3 : ∀ b c, c < Z → IsRw ((tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
          (tA G Z idx (16 * off + 4 + req)) 0#64) (tA G Z idx c) := fun b => rr_wS _ _ _ (wrw2 b)
      have hle := Q812C.c_le32 (BitVec.ofNat 64 (tRem Z req off)) 4#64
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hrl) (by decide)
      -- the byte read back: the header byte written at `0x100cb4c`
      have hidx8 : ∀ M : Memory, ((M.writeSized .B8 (tA G Z idx (16 * off + 1))
          (BitVec.ofNat 64 idx)).writeSized .H16 (tA G Z idx (16 * off + 2))
            (BitVec.ofNat 64 (idx * (Z / 16) + off))).read8 (tA G Z idx (16 * off + 1)) =
          BitVec.ofNat 8 idx := fun M => by
        rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega)]
        simp only [Mem.writeSized]; rw [Q772.read8_write8, if_pos rfl]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      by_cases h4 : tRem Z req off ≤ 4
      · refine sBc hT hlt 0xbb70 .LE 0x38#64 0x100cba8#64 rfl
          (by
            rw [hle, decide_eq_true (show (BitVec.ofNat 64 (tRem Z req off)).toNat ≤ (4#64).toNat by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h4)]; rfl) (fun T hT => ?_)
        refine sLd hT hlt 0xbba8 .W32 .B8 1 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
          (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
          (fun b => by
            simp [(hT b).regs, w0 b]
            rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
          (fun b => Q772.canRead_rw (rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega)))
          (fun b => by
            simp only [Q772.ldVal, Mem.readSized, Bool.false_eq_true, if_false]
            rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega), hidx8]
            apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
        refine stR hT hlt 0xbbac (.bitfield .W32 .UBFM (.gpr 4#5) (.gpr 20#5) 27 2) 0x100cbb0#64 4
          (fun _ => BitVec.ofNat 64 (32 * tRem Z req off)) rfl
          (fun b => by
            simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            rw [show (7 : Nat) = 2^3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
        refine stJ hT hlt 0xbbb0 (.b 0xffffffffffffffd4#64) 0x100cb84#64 rfl
          (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
        have em : ∀ b, (tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
            (tA G Z idx (16 * off + 4 + req)) 0#64 =
            tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
          unfold tM3; rw [if_neg h0, if_pos h4]
        have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
        refine K84 T (fun b => ⟨_, hT2 b, ?_, ?_, ?_,
          fun c hc => by rw [← em b]; exact wrw3 b c hc, fun j h1 h2 => ?_⟩)
        · simp [w0 b]
        · simp
        · simp [ibHdrTag5, h0, h4]
        · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2
      · refine sBc hT hlt 0xbb70 .LE 0x38#64 0x100cb74#64 rfl
          (by
            rw [hle, decide_eq_false (show ¬ (BitVec.ofNat 64 (tRem Z req off)).toNat ≤ (4#64).toNat by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h4)]; rfl) (fun T hT => ?_)
        have hz5 : 16 * off + 4 + req ≤ Z - 5 := by unfold tRem at h4; omega
        refine sSt hT hlt 0xbb74 .B8 .xzr (.UnscaledOffset (.gpr 6#5) 0xfffffffffffffffb#64)
          (tA G Z idx (Z - 5)) (fun _ => 0#64) rfl
          (fun b => by
            simp [(hT b).regs, w6 b]
            rw [tA_m G Z idx _ 5 (by omega) 0xfffffffffffffffb#64 (by decide)])
          (fun b => rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega))
          (fun b => by simp [(hT b).regs])
          (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega)))
          (fun T hT => ?_)
        refine stR hT hlt 0xbb78 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x00a0#16 0) 0x100cb7c#64 4
          (fun _ => 0xa0#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
        have wrw4 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .B8 (tA G Z idx (Z - 5)) 0#64 (wrw3 b)
        refine sSt hT hlt 0xbb7c .W32 (.gpr 20#5) (.UnscaledOffset (.gpr 6#5) 0xfffffffffffffffc#64)
          (tA G Z idx (Z - 4)) (fun _ => BitVec.ofNat 64 (tRem Z req off)) rfl
          (fun b => by
            simp [(hT b).regs, w6 b]
            rw [tA_m G Z idx _ 4 (by omega) 0xfffffffffffffffc#64 (by decide)])
          (fun b => rwN_tA (wrw4 b) (by simp [MemWidth.bytes]; omega))
          (fun b => by simp [(hT b).regs])
          (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw4 b) (by simp [MemWidth.bytes]; omega)))
          (fun T hT => ?_)
        have wrw5 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .W32 (tA G Z idx (Z - 4))
          (BitVec.ofNat 64 (tRem Z req off)) (wrw4 b)
        refine sLd hT hlt 0xbb80 .W32 .B8 1 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
          (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
          (fun b => by
            simp [(hT b).regs, w0 b]
            rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
          (fun b => Q772.canRead_rw (rwN_tA (wrw5 b) (by simp [MemWidth.bytes]; omega)))
          (fun b => by
            simp only [Q772.ldVal, Mem.readSized, Bool.false_eq_true, if_false]
            rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega),
              rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega),
              rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega), hidx8]
            apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
        have em : ∀ b, (((tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
            (tA G Z idx (16 * off + 4 + req)) 0#64).writeSized .B8 (tA G Z idx (Z - 5)) 0#64).writeSized
              .W32 (tA G Z idx (Z - 4)) (BitVec.ofNat 64 (tRem Z req off)) =
            tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
          unfold tM3; rw [if_neg h0, if_neg h4]
        have hT2 := fun b => ((hT' b).weak).cast (show (0x100cb80#64 : BitVec 64) + 4#64 = 0x100cb84#64 from rfl) rfl (em b) (fun _ => rfl)
        refine K84 T (fun b => ⟨_, hT2 b, ?_, ?_, ?_,
          fun c hc => by rw [← em b]; exact wrw5 b c hc, fun j h1 h2 => ?_⟩)
        · simp [w0 b]
        · simp
        · simp [ibHdrTag5, h0, h4]
        · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2
  -- the offset prefix, at `0x100cb20`
  have K20 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100cb20#64 SP (m b) w none (O b) ∧
      w 0#5 = tA G Z idx 4 ∧ w 1#5 = BitVec.ofNat 64 off ∧ w 2#5 = G + 16#64 ∧ w 4#5 = 0#64 ∧
      w 6#5 = tA G Z idx Z ∧ w 20#5 = BitVec.ofNat 64 req ∧ w 22#5 = MT ∧
      w 23#5 = BitVec.ofNat 64 idx ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w1 := fun b => (hw b).2.2.1
    have w2 := fun b => (hw b).2.2.2.1
    have w4 := fun b => (hw b).2.2.2.2.1
    have w6 := fun b => (hw b).2.2.2.2.2.1
    have w20 := fun b => (hw b).2.2.2.2.2.2.1
    have w22 := fun b => (hw b).2.2.2.2.2.2.2.1
    have w23 := fun b => (hw b).2.2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2.2
    by_cases hz0 : off = 0
    · refine stJ hT hlt 0xbb20 (.cbz .W32 false (.gpr 1#5) 0x24#64) 0x100cb44#64 rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, w1 b, hz0]) (fun T hT' => ?_)
      have em : ∀ b, m b = tM1 G Z idx off (m b) := fun b => by unfold tM1; rw [if_pos hz0]
      have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
      refine K44 T (fun b => ⟨_, hT2 b, ?_, w2 b, w4 b, w6 b, w20 b, w23 b,
        fun c hc => by rw [← em b]; exact hrw b c hc, wk b⟩)
      rw [w0 b, hz0]
    · refine stJ hT hlt 0xbb20 (.cbz .W32 false (.gpr 1#5) 0x24#64) 0x100cb24#64 rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w1 b]
          intro e; have := congrArg BitVec.toNat e; simp at this; omega) (fun T hT => ?_)
      refine stR hT hlt 0xbb24 (.bitfield .W32 .UBFM (.gpr 2#5) (.gpr 1#5) 28 27) 0x100cb28#64 2
        (fun _ => BitVec.ofNat 64 (16 * off)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w1 b]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          omega) (fun T hT => ?_)
      refine stR hT hlt 0xbb28 (.moveWide .W32 .MOVN (.gpr 3#5) 0x001f#16 0) 0x100cb2c#64 3
        (fun _ => 0xffffffe0#64) rfl (fun b => by simp [(hT b).pc]; done) (fun T hT => ?_)
      have hoZ : 16 * off + 4 ≤ Z := by omega
      refine sSt hT hlt 0xbb2c .B8 (.gpr 3#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
        (tA G Z idx 1) (fun _ => 0xffffffe0#64) rfl
        (fun b => by
          simp [(hT b).regs, w0 b]
          rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)])
        (fun b => rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have r1 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .B8 (tA G Z idx 1) 0xffffffe0#64 (hrw b)
      refine sSt hT hlt 0xbb30 .H16 (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
        (tA G Z idx 2) (fun _ => BitVec.ofNat 64 off) rfl
        (fun b => by
          simp [(hT b).regs, w0 b]
          rw [tA_m G Z idx _ 2 (by omega) 0xfffffffffffffffe#64 (by decide)])
        (fun b => rwN_tA (r1 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs, w1 b])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (r1 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have r2 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .H16 (tA G Z idx 2) (BitVec.ofNat 64 off) (r1 b)
      refine stR hT hlt 0xbb34 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .SXTW 0)
        0x100cb38#64 0 (fun _ => tA G Z idx (4 + 16 * off)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w0 b, awc_add]
          rw [Q812C.se32 _ (by omega), tA_add]) (fun T hT => ?_)
      refine sSt hT hlt 0xbb38 .B8 .xzr (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)
        (tA G Z idx (16 * off)) (fun _ => 0#64) rfl
        (fun b => by
          simp [(hT b).regs]
          rw [tA_m G Z idx _ 4 (by omega) 0xfffffffffffffffc#64 (by decide)]; congr 1; omega)
        (fun b => rwN_tA (r2 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (r2 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have em : ∀ b, (((m b).writeSized .B8 (tA G Z idx 1) 0xffffffe0#64).writeSized .H16
          (tA G Z idx 2) (BitVec.ofNat 64 off)).writeSized .B8 (tA G Z idx (16 * off)) 0#64 =
          tM1 G Z idx off (m b) := fun b => by unfold tM1; rw [if_neg hz0]
      have hGw : ∀ b, U64At (tM1 G Z idx off (m b)) (MT + 0x10#64) G := fun b => by
        rw [← em b]
        have dj : ∀ c, c < Z → ∀ sz : MemWidth, c + sz.bytes ≤ Z → ∀ x : BitVec 64, ∀ (M : Memory),
            U64At M (MT + 0x10#64) G → U64At (M.writeSized sz (tA G Z idx c) x) (MT + 0x10#64) G :=
          fun c hc sz hsz x M hM => bytesAt_wS sz _ x hM (fun i hi j hj => by
            rw [tA_add]; simp [leBytes64, leBytes32, leBytes16] at hi
            exact hMT _ (by omega) i hi)
        exact dj _ (by omega) .B8 (by simp [MemWidth.bytes]; omega) _ _
          (dj _ (by omega) .H16 (by simp [MemWidth.bytes]; omega) _ _
            (dj _ (by omega) .B8 (by simp [MemWidth.bytes]; omega) _ _ (hG b)))
      refine sLd hT hlt 0xbb3c .W64 .X64 2 (.Offset (.gpr 22#5) 0x10#64) (MT + 0x10#64)
        (fun _ => G) rfl (fun b => by simp [(hT b).regs, w22 b])
        (fun b => by rw [em b]; exact (Q812C.u64_read (hGw b)).2)
        (fun b => by rw [em b]; simp [(Q812C.u64_read (hGw b)).1]) (fun T hT => ?_)
      refine stR hT hlt 0xbb40 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x010#12 false)
        0x100cb44#64 2 (fun _ => G + 16#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, awc_add]) (fun T hT' => ?_)
      have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
      have r3 : ∀ b c, c < Z → IsRw (tM1 G Z idx off (m b)) (tA G Z idx c) := fun b c hc => by
        rw [← em b]; exact rw_wS _ _ _ (r2 b c hc)
      refine K44 T (fun b => ⟨_, hT2 b, by simp, by simp, ?_, ?_, ?_, ?_, r3 b, fun j h1 h2 => ?_⟩)
      · simp [w4 b]
      · simp [w6 b]
      · simp [w20 b]
      · simp [w23 b]
      · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2
  have hrd : ∀ b c, c < Z → (m b).canRead (tA G Z idx c) 1 = true := fun b c hc =>
    Q772.canRead_rw (fun i hi => by
      rw [show i = 0 by omega, show tA G Z idx c + BitVec.ofNat 64 0 = tA G Z idx c by simp]
      exact hrw b c hc)
  -- the offset, at `0x100cad8`
  have Kd8 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100cad8#64 SP (m b) w none (O b) ∧
      w 0#5 = tA G Z idx 4 ∧ w 1#5 = BitVec.ofNat 64 (tOff0 B3 H16 C) ∧ w 2#5 = G + 16#64 ∧
      w 3#5 = BitVec.ofNat 64 (Z - req - 4) ∧ w 5#5 = BitVec.ofNat 64 ((Z - req - 4) / 16) ∧
      w 6#5 = tA G Z idx Z ∧ w 20#5 = BitVec.ofNat 64 req ∧ w 22#5 = MT ∧
      w 23#5 = BitVec.ofNat 64 idx ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w1 := fun b => (hw b).2.2.1
    have w2 := fun b => (hw b).2.2.2.1
    have w3 := fun b => (hw b).2.2.2.2.1
    have w5 := fun b => (hw b).2.2.2.2.2.1
    have w6 := fun b => (hw b).2.2.2.2.2.2.1
    have w20 := fun b => (hw b).2.2.2.2.2.2.2.1
    have w22 := fun b => (hw b).2.2.2.2.2.2.2.2.1
    have w23 := fun b => (hw b).2.2.2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2.2.2
    have ho0 := tOff0_lt B3 H16 C
    refine sLd hT hlt 0xbad8 .W32 .B8 4 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)
      (tA G Z idx 0) (fun _ => 0#64) rfl
      (fun b => by simp [(hT b).regs, w0 b, tA_m G Z idx 4 4 (by omega) 0xfffffffffffffffc#64 (by decide)])
      (fun b => hrd b 0 (by omega)) (fun b => by simp [hz b]) (fun T hT => ?_)
    refine stJ hT hlt 0xbadc (.cbz .W32 false (.gpr 4#5) 0x10#64) 0x100caec#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
    refine stF hT hlt 0xbaec (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) 0x100caf0#64
      (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 (tOff0 B3 H16 C)))
      rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w1 b, w5 b, Q812C.fsub64]
        rw [Q812C.se32 _ (by omega)]) (fun T hT => ?_)
    have hcs := Q812C.c_cs64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 (tOff0 B3 H16 C))
    have hsl64 : (Z - req - 4) / 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
      Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 64 by omega)] at hcs
    have hof : tOff (tOff0 B3 H16 C) ((Z - req - 4) / 16) = off := hoff
    by_cases hle : tOff0 B3 H16 C ≤ (Z - req - 4) / 16
    · refine sBc hT hlt 0xbaf0 .CS 0x30#64 0x100cb20#64 rfl
        (by rw [hcs, decide_eq_true hle]; rfl) (fun T hT' => ?_)
      have e : tOff0 B3 H16 C = off := by rw [← hof]; unfold tOff; rw [if_pos hle]
      refine K20 T (fun b => ⟨_, (hT' b).weak, by simp [w0 b], by simp [w1 b, e], by simp [w2 b],
        by simp, by simp [w6 b], by simp [w20 b], by simp [w22 b], by simp [w23 b],
        fun j h1 h2 => by simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2⟩)
    · refine sBc hT hlt 0xbaf0 .CS 0x30#64 0x100caf4#64 rfl
        (by rw [hcs, decide_eq_false hle]; rfl) (fun T hT => ?_)
      have hsl8 : (Z - req - 4) / 16 < 255 := by omega
      have hsm := tSm_le ((Z - req - 4) / 16) (by omega)
      refine stR hT hlt 0xbaf4 (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5)
        0x100caf8#64 3 (fun _ => BitVec.ofNat 64 ((Z - req - 4) / 16 ||| (Z - req - 4) / 16 / 2)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w3 b, w5 b]
          rw [shr_ofNat _ _ (by omega), show (Z - req - 4) / 2 ^ 5 = (Z - req - 4) / 16 / 2 by omega])
        (fun T hT => ?_)
      refine stR hT hlt 0xbaf8 (.logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0)
        0x100cafc#64 7 (fun _ => BitVec.setWidth 64 (~~~(BitVec.ofNat 32 ((Z - req - 4) / 16)))) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w5 b]
          done) (fun T hT => ?_)
      generalize hA1 : (Z - req - 4) / 16 ||| (Z - req - 4) / 16 / 2 = A1 at hT
      have hA1l : A1 < 2 ^ 64 := by rw [← hA1]; exact Nat.or_lt_two_pow (by omega) (by omega)
      refine stR hT hlt 0xbafc (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2)
        0x100cb00#64 3 (fun _ => BitVec.ofNat 64 (A1 ||| A1 / 4)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc]
          rw [shr_ofNat _ _ hA1l]; done) (fun T hT => ?_)
      generalize hA2 : A1 ||| A1 / 4 = A2 at hT
      have hA2l : A2 < 2 ^ 64 := by rw [← hA2]; exact Nat.or_lt_two_pow hA1l (by omega)
      have hsmv : tSm ((Z - req - 4) / 16) = A2 ||| A2 / 16 := by
        rw [← hA2, ← hA1]; rfl
      refine stR hT hlt 0xbb00 (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4)
        0x100cb04#64 3 (fun _ => BitVec.ofNat 64 (tSm ((Z - req - 4) / 16))) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc]
          rw [shr_ofNat _ _ hA2l, hsmv, or_ofNat _ _ hA2l (by omega)]) (fun T hT => ?_)
      generalize hsm' : tSm ((Z - req - 4) / 16) = SM at hT hsm
      generalize ha : tOff0 B3 H16 C &&& SM = a
      have hal : a ≤ SM := by rw [← ha]; exact Nat.and_le_right
      refine stR hT hlt 0xbb04 (.logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0)
        0x100cb08#64 8 (fun _ => BitVec.ofNat 64 a) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w1 b]
          congr 1; apply BitVec.eq_of_toNat_eq; rw [← ha]
          simp [BitVec.toNat_and]
          rw [Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show SM < 2 ^ 32 by omega)]
          done) (fun T hT => ?_)
      refine stR hT hlt 0xbb08 (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0)
        0x100cb0c#64 1 (fun _ => BitVec.ofNat 64 a) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w1 b]
          congr 1; apply BitVec.eq_of_toNat_eq; rw [← ha]
          simp [BitVec.toNat_and]
          rw [Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show SM < 2 ^ 32 by omega)]) (fun T hT => ?_)
      refine stF hT hlt 0xbb0c (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0) 0x100cb10#64
        (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 a)) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, w5 b, Q812C.fsub64]) (fun T hT => ?_)
      refine stR hT hlt 0xbb10 (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0)
        0x100cb14#64 1 (fun _ => BitVec.ofNat 64 ((a + (2 ^ 32 - 1 - (Z - req - 4) / 16)) % 2 ^ 32)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812C.awc32_add]
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_not]
          rw [Nat.mod_eq_of_lt (show (Z - req - 4) / 16 < 4294967296 by omega)]) (fun T hT => ?_)
      have hcc := Q812C.c_cc64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 a)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] at hcc
      have hoffv : off = if (Z - req - 4) / 16 < a then a - (Z - req - 4) / 16 - 1 else a := by
        rw [← hof]; unfold tOff; rw [if_neg hle, hsm', ha]
      refine stR hT hlt 0xbb14 (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC)
        0x100cb18#64 1 (fun _ => BitVec.ofNat 64 off) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, (hT b).fl _ rfl, Q812C.fsub64_c]
          rw [Nat.mod_eq_of_lt hsl64, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hoffv]
          congr 1
          by_cases hc : (Z - req - 4) / 16 < a
          · rw [if_pos hc, if_pos hc]; apply BitVec.eq_of_toNat_eq; simp; omega
          · rw [if_neg hc, if_neg hc]; apply BitVec.eq_of_toNat_eq; simp; omega)
        (fun T hT => ?_)
      have hoffle : off ≤ (Z - req - 4) / 16 := by rw [← hof]; exact (tOff_le _ _ ho0).1
      refine stF hT hlt 0xbb18 (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) 0x100cb1c#64
        (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 off))
        rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w5 b, Q812C.fsub64]
          rw [Q812C.se32 _ (by omega)]) (fun T hT => ?_)
      have hcc2 := Q812C.c_cc64 (BitVec.ofNat 64 ((Z - req - 4) / 16)) (BitVec.ofNat 64 off)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)] at hcc2
      refine sBc hT hlt 0xbb1c .CC 0xffffffffffffffc4#64 0x100cb20#64 rfl
        (by rw [hcc2, decide_eq_false (by omega)]; rfl) (fun T hT' => ?_)
      refine K20 T (fun b => ⟨_, (hT' b).weak, by simp [w0 b], by simp, by simp [w2 b],
        by simp, by simp [w6 b], by simp [w20 b], by simp [w22 b], by simp [w23 b],
        fun j h1 h2 => by simp (disch := (simp; omega)) only [upd_ne']; exact wk b j h1 h2⟩)
  refine sLd hS hlt 0xbaa0 .W64 .X64 2 (.Offset (.gpr 22#5) 0x10#64) (MT + 0x10#64)
    (fun _ => G) rfl (fun b => by simp [(hS b).regs, h22 b])
    (fun b => (Q812C.u64_read (hG b)).2) (fun b => by simp [(Q812C.u64_read (hG b)).1])
    (fun T hT => ?_)
  refine stR hT hlt 0xbaa4 (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 4#5) (.gpr 20#5) .LSL 0)
    0x100caa8#64 3 (fun _ => BitVec.ofNat 64 Z - BitVec.ofNat 64 req) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h4 b, h20 b, Q812C.awc_sub]) (fun T hT => ?_)
  refine stR hT hlt 0xbaa8 (.addSubImm .W64 .SUB (.gpr 6#5) (.gpr 4#5) 0x004#12 false)
    0x100caac#64 6 (fun _ => BitVec.ofNat 64 Z - 4#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h4 b, awc_t, sub4_eq]) (fun T hT => ?_)
  refine stR hT hlt 0xbaac (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x004#12 false)
    0x100cab0#64 3 (fun _ => BitVec.ofNat 64 (Z - req - 4)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, awc_t, sub4_eq]
      rw [ofNat_sub2 _ _ (by omega) (by omega), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ofNat_sub2 _ _ (by omega) (by omega), Nat.sub_sub]) (fun T hT => ?_)
  refine stR hT hlt 0xbab0 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x010#12 false)
    0x100cab4#64 2 (fun _ => G + 16#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc_add]) (fun T hT => ?_)
  refine stR hT hlt 0xbab4 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 19#5) 0x000000ff000000ff#64)
    0x100cab8#64 1 (fun _ => BitVec.ofNat 64 (C.toNat % 256)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, h19 b]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and]
      rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xbab8 (.bitfield .W64 .UBFM (.gpr 5#5) (.gpr 3#5) 4 63) 0x100cabc#64 5
    (fun _ => BitVec.ofNat 64 ((Z - req - 4) / 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) (fun T hT => ?_)
  refine stR hT hlt 0xbabc (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 4#5) (.gpr 21#5) (.gpr 2#5))
    0x100cac0#64 0 (fun _ => tA G Z idx 4) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, h4 b, h21 b]; rw [← tA_slot, BitVec.add_comm]) (fun T hT => ?_)
  refine stR hT hlt 0xbac0 (.addSubShift .W64 .ADD (.gpr 6#5) (.gpr 0#5) (.gpr 6#5) .LSL 0)
    0x100cac4#64 6 (fun _ => tA G Z idx Z) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc_add, tA_end _ _ _ (show 4 ≤ Z by omega)])
    (fun T hT => ?_)
  refine sLd hT hlt 0xbac4 .W32 .B8 4 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (tA G Z idx 1) (fun _ => BitVec.setWidth 64 B3) rfl
    (fun b => by simp [(hT b).regs, tA_m G Z idx 4 3 (by omega) 0xfffffffffffffffd#64 (by decide)])
    (fun b => hrd b 1 (by omega)) (fun b => by simp [hb3 b]) (fun T hT => ?_)
  by_cases hB : B3 = 0#8
  · refine stJ hT hlt 0xbac8 (.cbz .W32 false (.gpr 4#5) 0x10#64) 0x100cad8#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, hB]) (fun T hT' => ?_)
    refine Kd8 T (fun b => ⟨_, (hT' b).weak, by simp, ?_, by simp, by simp, by simp, by simp,
      by simp [h20 b], by simp [h22 b], by simp [h23 b],
      fun j h1 h2 => by simp (disch := (simp; omega)) only [upd_ne']⟩)
    simp [tOff0, hB]
  · refine stJ hT hlt 0xbac8 (.cbz .W32 false (.gpr 4#5) 0x10#64) 0x100cacc#64 rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc]
        intro e; apply hB; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e
        simp at this; have := B3.isLt; simp; omega) (fun T hT => ?_)
    have hH := hh hB
    refine sLd hT hlt 0xbacc .W32 .H16 1 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
      (tA G Z idx 2) (fun _ => BitVec.setWidth 64 H16) rfl
      (fun b => by simp [(hT b).regs, tA_m G Z idx 4 2 (by omega) 0xfffffffffffffffe#64 (by decide)])
      (fun b => Q772.canRead_rw (rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega)))
      (fun b => by simp [hH b]) (fun T hT => ?_)
    refine stR hT hlt 0xbad0 (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 0x001#12 false)
      0x100cad4#64 1 (fun _ => BitVec.ofNat 64 (H16.toNat + 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega) (fun T hT => ?_)
    refine stR hT hlt 0xbad4 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64)
      0x100cad8#64 1 (fun _ => BitVec.ofNat 64 (tOff0 B3 H16 C)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, tOff0, hB]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (fun T hT' => ?_)
    refine Kd8 T (fun b => ⟨_, (hT' b).weak, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [h20 b], by simp [h22 b], by simp [h23 b],
      fun j h1 h2 => by simp (disch := (simp; omega)) only [upd_ne']⟩)

end

end Q812CI

end
end

section
section
/-!
# q812 level 2, Brief N: the pure commit of a claimed slot (`Q812CI`)

`__libc_malloc_impl` hands out slot `idx` of group `gid`: its bit leaves `avail_mask` and the slot
becomes a user block with a fresh allocation id (`cmS`). Every invariant of the pure state that
`MInv_v3` asks for carries over (`StateInv`, from `MExtraExcept` also `MExtraInv` and
`NoEmptyTrimmed`, `MSep`), and the user blocks gain the new block (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-! ## Bits -/

theorem getLsbD_clr (x : BitVec 32) (idx j : Nat) (hidx : idx < 32) :
    (x &&& ~~~(1#32 <<< idx)).getLsbD j = (x.getLsbD j && !(decide (j = idx))) := by
  rw [BitVec.getLsbD_and]
  by_cases hj : j < 32
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    simp only [hj, decide_true, Bool.true_and]
    by_cases h : j = idx
    · subst h; simp
    · by_cases h2 : j < idx
      · simp [h, h2]
      · have : j - idx ≠ 0 := by omega
        simp [h, h2, BitVec.getLsbD_one, this]
  · have : x.getLsbD j = false := BitVec.getLsbD_of_ge x j (by omega)
    simp [this]

theorem clr_toNat_le (x : BitVec 32) (y : BitVec 32) : (x &&& y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem le_of_getLsbD {x : BitVec 32} {i : Nat} (h : x.getLsbD i = true) : 2 ^ i ≤ x.toNat := by
  rw [BitVec.getLsbD] at h
  exact Nat.ge_two_pow_of_testBit h

/-! ## The commit -/

/-- Group `x`, when it is group `gid`, with bit `idx` of `avail_mask` cleared and slot `idx` set to
`sl`. -/
def cmG (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then
    { x with availMask := x.availMask &&& ~~~(1#32 <<< idx), slots := x.slots.set idx sl }
  else x

/-- The pure state with slot `idx` of group `gid` handed out as a user block of `req` bytes at
offset `off`, with the next allocation id. -/
def cmS (st : MallocngState) (gid idx req off : Nat) : MallocngState :=
  { st with
    nextAllocId := st.nextAllocId + 1
    groups := st.groups.map (cmG gid idx (.userAlloc st.nextAllocId req off)) }

/-- Group `x`, when it is group `gid`, with bit `idx` of `avail_mask` cleared. -/
def clG (gid idx : Nat) (x : GroupDesc) : GroupDesc :=
  if x.groupId = gid then { x with availMask := x.availMask &&& ~~~(1#32 <<< idx) } else x

theorem cmG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    cmG gid idx sl x = x := by
  unfold cmG; rw [if_neg h]

theorem clG_ne {gid idx : Nat} {x : GroupDesc} (h : x.groupId ≠ gid) : clG gid idx x = x := by
  unfold clG; rw [if_neg h]

theorem cmG_self (idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    cmG x.groupId idx sl x =
      { x with availMask := x.availMask &&& ~~~(1#32 <<< idx), slots := x.slots.set idx sl } := by
  unfold cmG; exact if_pos rfl

section fields
variable (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc)
theorem cmG_id : (cmG gid idx sl x).groupId = x.groupId := by unfold cmG; split <;> rfl
theorem cmG_sc : (cmG gid idx sl x).sc = x.sc := by unfold cmG; split <;> rfl
theorem cmG_mp : (cmG gid idx sl x).mapPages = x.mapPages := by unfold cmG; split <;> rfl
theorem cmG_nd : (cmG gid idx sl x).nestingDepth = x.nestingDepth := by unfold cmG; split <;> rfl
theorem cmG_addr : (cmG gid idx sl x).groupAddr = x.groupAddr := by unfold cmG; split <;> rfl
theorem cmG_li : (cmG gid idx sl x).lastIdx = x.lastIdx := by unfold cmG; split <;> rfl
theorem cmG_ai : (cmG gid idx sl x).activeIdx = x.activeIdx := by unfold cmG; split <;> rfl
theorem cmG_ps : (cmG gid idx sl x).parentSlot = x.parentSlot := by unfold cmG; split <;> rfl
theorem cmG_nb : (cmG gid idx sl x).nestedBytes = x.nestedBytes := by unfold cmG; split <;> rfl
theorem cmG_meta : (cmG gid idx sl x).metaAddr = x.metaAddr := by unfold cmG; split <;> rfl
theorem cmG_fm : (cmG gid idx sl x).freedMask = x.freedMask := by unfold cmG; split <;> rfl
theorem cmG_pm : (cmG gid idx sl x).prevMeta = x.prevMeta := by unfold cmG; split <;> rfl
theorem cmG_nm : (cmG gid idx sl x).nextMeta = x.nextMeta := by unfold cmG; split <;> rfl
theorem cmG_stride : (cmG gid idx sl x).stride = x.stride := by unfold cmG; split <;> rfl
theorem cmG_slotAddr (i : Nat) : (cmG gid idx sl x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [cmG_stride, cmG_addr]
end fields

theorem cmG_len (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) :
    (cmG gid idx sl x).slots.length = x.slots.length := by
  unfold cmG; split <;> simp

theorem mem_cm {st : MallocngState} {gid idx req off : Nat} {y : GroupDesc}
    (hy : y ∈ (cmS st gid idx req off).groups) :
    ∃ x ∈ st.groups, cmG gid idx (.userAlloc st.nextAllocId req off) x = y := by
  unfold cmS at hy; exact List.mem_map.1 hy

theorem cm_mem {st : MallocngState} {gid idx req off : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    cmG gid idx (.userAlloc st.nextAllocId req off) x ∈ (cmS st gid idx req off).groups := by
  unfold cmS; exact List.mem_map_of_mem hx

theorem map_cm {β : Type} {gid idx : Nat} {sl : SlotStatus} (φ : GroupDesc → β)
    (hφ : ∀ x, φ (cmG gid idx sl x) = φ x) (l : List GroupDesc) :
    (l.map (cmG gid idx sl)).map φ = l.map φ := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hφ x)

theorem nodup_idx {α : Type} : ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length)
    (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hj; omega)) h.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
        exact absurd (e ▸ List.getElem_mem (by simp at hi; omega)) h.1
      | succ j =>
        simp only [List.getElem_cons_succ] at e
        have := nodup_idx h.2 (by simp at hi; omega) (by simp at hj; omega) e
        omega

/-- `claimSlot` in the `map` form. -/
theorem claim_eq {st : MallocngState} {gPos idx : Nat} {g : GroupDesc}
    (hg : st.groups[gPos]? = some g) (hn : (st.groups.map GroupDesc.groupId).Nodup) :
    claimSlot st gPos idx = { st with groups := st.groups.map (clG g.groupId idx) } := by
  unfold claimSlot
  congr 1
  obtain ⟨hp, hgp⟩ := List.getElem?_eq_some_iff.1 hg
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_modify, List.getElem_map]
  by_cases hj : gPos = j
  · subst hj; rw [if_pos rfl, hgp]; unfold clG; rw [if_pos rfl]
  · rw [if_neg hj, clG_ne]
    intro he
    have hj' : j < st.groups.length := by simpa using h2
    have e1 : (st.groups.map GroupDesc.groupId)[j]'(by simpa using hj') =
        (st.groups.map GroupDesc.groupId)[gPos]'(by simpa using hp) := by
      simp only [List.getElem_map]; rw [he, hgp]
    exact hj (nodup_idx hn _ _ e1).symm

/-! ## The claim's facts -/

/-- Slot `idx` of `g` of `st` is free with its `avail_mask` bit set: the slot `alloc_slot` or the
inline claim hands to `__libc_malloc_impl`, to be committed as `req` bytes at offset `off`. -/
structure CL (st : MallocngState) (g : GroupDesc) (idx req off : Nat) : Prop where
  hsi : StateInvTrim st
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hfree : ∃ h, g.slots[idx] = .free h
  hbit : g.availMask.getLsbD idx = true
  hfit : 16 * off + req + 4 ≤ g.stride
  hoff : off ≤ 255
  hthr : MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC
  h63 : g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096
  hex : MExtraExcept st g.groupId

section
variable {st : MallocngState} {g : GroupDesc} {idx req off : Nat}

theorem CL.eq (C : CL st g idx req off) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj (si_ids_T C.hsi) hx C.hg h

theorem CL.idx32 (C : CL st g idx req off) : idx < 32 := by
  have F := gfacts_T (si_wf_T C.hsi g C.hg)
  have := F.len; have := C.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf_T C.hsi g C.hg
  omega

theorem CL.freed (C : CL st g idx req off) : g.freedMask.getLsbD idx = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := si_wf_T C.hsi g C.hg
  have := congrArg (fun x : BitVec 32 => x.getLsbD idx) h18
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, C.hbit, Bool.true_and] at this
  exact this

theorem CL.act (C : CL st g idx req off) : idx ≤ g.activeIdx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := si_wf_T C.hsi g C.hg
  have h1 := le_of_getLsbD C.hbit
  have h2 : 2 ^ idx < 2 ^ (g.activeIdx + 1) := Nat.lt_of_le_of_lt h1 h19
  have := (Nat.pow_lt_pow_iff_right (by omega)).1 h2
  omega

theorem CL.ne_zero (C : CL st g idx req off) : g.availMask ≠ 0#32 := by
  intro h; have := C.hbit; rw [h] at this; simp at this

/-- The slots of a committed group. -/
theorem CL.get (C : CL st g idx req off) {sl : SlotStatus} {x : GroupDesc} (hx : x ∈ st.groups) (j : Nat)
    (hj : j < (cmG g.groupId idx sl x).slots.length) :
    ((cmG g.groupId idx sl x).slots[j] = x.slots[j]'(by rw [cmG_len] at hj; exact hj) ∧
        ¬ (x = g ∧ j = idx)) ∨
      (x = g ∧ j = idx ∧ (cmG g.groupId idx sl x).slots[j] = sl) := by
  by_cases h : x.groupId = g.groupId
  · have e := C.eq hx h
    subst e
    have hj' : j < x.slots.length := by rw [cmG_len] at hj; exact hj
    by_cases hji : j = idx
    · subst hji
      right
      refine ⟨rfl, rfl, ?_⟩
      simp only [cmG_self, List.getElem_set_self]
    · left
      refine ⟨?_, fun ⟨_, h2⟩ => hji h2⟩
      simp only [cmG_self]
      rw [List.getElem_set_ne (by omega)]
  · left
    refine ⟨by simp only [cmG_ne h], fun ⟨h1, _⟩ => h (by rw [h1])⟩

end

/-! ## `StateInv` -/

theorem sc_cm {st : MallocngState} {gid idx0 req0 off0 : Nat} {x : GroupDesc} {j : Nat}
    {b : Bool} {sl : SlotStatus} (h : Q812Rq.SC st x j b sl) :
    Q812Rq.SC (cmS st gid idx0 req0 off0) (cmG gid idx0 (.userAlloc st.nextAllocId req0 off0) x) j b sl := by
  unfold Q812Rq.SC at h ⊢
  split at h
  · exact h
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨a1, by show _ < st.nextAllocId + 1; omega, a3, by rw [cmG_stride]; exact a4,
      by rw [cmG_sc]; exact a5, by rw [cmG_sc, cmG_mp]; exact a6⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    exact ⟨a1, by rw [cmG_sc]; exact a2, a3, by rw [cmG_stride]; exact a4, _, cm_mem hcg,
      by rw [cmG_id]; exact c1, by rw [cmG_sc, cmG_sc]; exact c2, by rw [cmG_mp]; exact c3,
      by rw [cmG_ps, cmG_id]; exact c4, by rw [cmG_nd, cmG_nd]; exact c5,
      by rw [cmG_addr, cmG_slotAddr]; exact c6, by rw [cmG_nb]; exact c7⟩

/-- The claimed group, when trimmed, has both masks zero once its slot is taken. -/
theorem trim_cm_masks {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off)
    (ht : TrimmedGroup g) : (g.availMask &&& ~~~(1#32 <<< idx)) = 0#32 ∧ g.freedMask = 0#32 := by
  obtain ⟨_, hl, _, _⟩ := ht
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _, h20, h21, _⟩ := si_wf_T C.hsi g C.hg
  have hi : idx = 0 := by have := C.hidx; omega
  subst hi
  have hfr := C.freed
  have ha : g.availMask < 2#32 := by rw [BitVec.lt_def]; rw [hl] at h20; simpa using h20
  have hf : g.freedMask < 2#32 := by rw [BitVec.lt_def]; rw [hl] at h21; simpa using h21
  rcases bv32_lt2 ha with e1 | e1 <;> rcases bv32_lt2 hf with e2 | e2 <;> rw [e2] at hfr <;> rw [e1, e2]
  · exact ⟨by decide, rfl⟩
  · exact absurd hfr (by decide)
  · exact ⟨by decide, rfl⟩
  · exact absurd hfr (by decide)

theorem gwf_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off)
    {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (cmS st g.groupId idx req off) (cmG g.groupId idx (.userAlloc st.nextAllocId req off) x) := by
  by_cases hxg : x.groupId = g.groupId
  · have e := C.eq hx hxg
    subst e
    have hwf := si_wf_T C.hsi x hx
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    have hi32 := C.idx32
    have hgt : ∀ j, (x.availMask &&& ~~~(1#32 <<< idx)).getLsbD j = (x.availMask.getLsbD j && !(decide (j = idx))) :=
      fun j => getLsbD_clr _ _ _ hi32
    have hle := clr_toNat_le x.availMask (~~~(1#32 <<< idx))
    rw [cmG_self]
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ?_, c15, c16,
      by simp only [List.length_set]; exact c17, ?_, by simp only; omega, by simp only; omega, c21, c22,
      ?_, ?_⟩
    · intro hs hm
      rcases c14 hs (Or.inl C.ne_zero) with e | e
      · exact e
      · exfalso
        obtain ⟨m1, m2⟩ := trim_cm_masks C e
        rcases hm with hm | hm
        · exact hm m1
        · exact hm m2
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      have := congrArg (fun y : BitVec 32 => y.getLsbD j) c18
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this ⊢
      revert this
      cases x.availMask.getLsbD j <;> cases x.freedMask.getLsbD j <;> simp
    · intro h1 h2 g2 hg2 h3 h4
      obtain ⟨y, hy, rfl⟩ := mem_cm hg2
      have e3 : (cmG x.groupId idx (.userAlloc st.nextAllocId req off) y).sc = y.sc := by
        unfold cmG; split <;> rfl
      have e4 : (cmG x.groupId idx (.userAlloc st.nextAllocId req off) y).activeIdx = y.activeIdx := by
        unfold cmG; split <;> rfl
      have e5 : (cmG x.groupId idx (.userAlloc st.nextAllocId req off) y).lastIdx = y.lastIdx := by
        unfold cmG; split <;> rfl
      have e6 : (cmG x.groupId idx (.userAlloc st.nextAllocId req off) y).groupId = y.groupId := by
        unfold cmG; split <;> rfl
      rw [e3] at h3; rw [e4, e5] at h4; rw [e6]
      exact c23 h1 h2 y hy h3 h4
    · intro j hj
      have hj' : j < x.slots.length := by simpa using hj
      show Q812Rq.SC _ _ j _ _
      by_cases hji : j = idx
      · subst hji
        simp only [List.getElem_set_self]
        have hb : ((x.availMask &&& ~~~(1#32 <<< j)) ||| x.freedMask).getLsbD j = false := by
          rw [BitVec.getLsbD_or, hgt, C.freed]; simp
        have ha : decide (x.activeIdx < j) = false := by have := C.act; simp; omega
        unfold Q812Rq.SC
        refine ⟨by rw [hb, ha]; rfl, by show st.nextAllocId < st.nextAllocId + 1; omega, C.hoff,
          C.hfit, C.hthr, C.h63⟩
      · rw [List.getElem_set_ne (by omega)]
        have h0 := Q812Rq.sc_of_T (si_wf_T C.hsi x hx) j hj'
        have hb : ((x.availMask &&& ~~~(1#32 <<< idx)) ||| x.freedMask).getLsbD j =
            (x.availMask ||| x.freedMask).getLsbD j := by
          rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hgt]; simp [hji]
        rw [hb]
        have := sc_cm (gid := x.groupId) (idx0 := idx) (req0 := req) (off0 := off) h0
        unfold Q812Rq.SC at this ⊢
        rw [cmG_self] at this
        exact this
  · rw [cmG_ne hxg]
    have hwf := si_wf_T C.hsi x hx
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    have c14' : x.sc < 48 → (x.availMask ≠ 0#32 ∨ x.freedMask ≠ 0#32) → sizeClassStride x.sc ≤ x.stride :=
      fun a b => by
        rcases c14 a b with e | e
        · exact e
        · exfalso
          obtain ⟨m1, m2⟩ := trim_ne_masks (si_wf_T C.hsi x hx) e (C.hex.2.2.2 x hx hxg e)
          rcases b with b | b
          · exact b m1
          · exact b m2
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14', c15, c16, c17, c18, c19,
      c20, c21, c22, ?_, ?_⟩
    · intro h1 h2 g2 hg2 h3 h4
      obtain ⟨y, hy, rfl⟩ := mem_cm hg2
      have e3 : (cmG g.groupId idx (.userAlloc st.nextAllocId req off) y).sc = y.sc := by
        unfold cmG; split <;> rfl
      have e4 : (cmG g.groupId idx (.userAlloc st.nextAllocId req off) y).activeIdx = y.activeIdx := by
        unfold cmG; split <;> rfl
      have e5 : (cmG g.groupId idx (.userAlloc st.nextAllocId req off) y).lastIdx = y.lastIdx := by
        unfold cmG; split <;> rfl
      have e6 : (cmG g.groupId idx (.userAlloc st.nextAllocId req off) y).groupId = y.groupId := by
        unfold cmG; split <;> rfl
      rw [e3] at h3; rw [e4, e5] at h4; rw [e6]
      exact c23 h1 h2 y hy h3 h4
    · intro j hj
      show Q812Rq.SC _ _ j _ _
      have h0 := Q812Rq.sc_of_T (si_wf_T C.hsi x hx) j hj
      have := sc_cm (gid := g.groupId) (idx0 := idx) (req0 := req) (off0 := off) h0
      rw [cmG_ne hxg] at this
      exact this

theorem flatMap_map_congr' {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr' f φ l (fun y hy => h y (by simp [hy]))]

/-- The `meta` address of group `i` is unchanged by the commit. -/
theorem find_cm (st : MallocngState) (gid idx req off : Nat) (i : Nat) :
    Q812Rq.fmeta (cmS st gid idx req off) i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (cmG gid idx (.userAlloc st.nextAllocId req off))).find?
      (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ cmG gid idx (.userAlloc st.nextAllocId req off)) =
      (fun x => x.groupId == i) := by
    funext x; simp only [Function.comp, cmG_id]
  rw [this]
  cases h : st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => simp only [Option.map_some, cmG_meta]

theorem activeHead_cm (st : MallocngState) (gid idx req off : Nat) (sc : Nat) :
    activeHeadMeta (cmS st gid idx req off) sc = activeHeadMeta st sc := by
  have := find_cm st gid idx req off
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match ((st.activeRings.getD sc []).head?) with
    | none => 0#64
    | some gid' => match (cmS st gid idx req off).groups.find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr
      | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i

theorem filterMap_set_none {α β : Type} (φ : α → Option β) (y : α) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), φ (l[i]) = none →
      ∃ A B, l.filterMap φ = A ++ B ∧ (l.set i y).filterMap φ = A ++ (φ y).toList ++ B
  | [], _, hi, _ => by simp at hi
  | x :: l, 0, hi, h => by
    simp only [List.getElem_cons_zero] at h
    refine ⟨[], l.filterMap φ, by simp [h], ?_⟩
    cases hy : φ y <;> simp [hy]
  | x :: l, i + 1, hi, h => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_none φ y l i (by simp at hi; omega) h
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1], by simp [hx, h2]⟩

theorem uids_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off) :
    ∃ A B, userAllocIds g = A ++ B ∧
      userAllocIds (cmG g.groupId idx (.userAlloc st.nextAllocId req off) g) = A ++ st.nextAllocId :: B := by
  rw [cmG_self]
  obtain ⟨hh, hf⟩ := C.hfree
  unfold userAllocIds
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_none (fun sl : SlotStatus =>
    match sl with
    | .userAlloc aid _ _ => some aid
    | _ => none) (.userAlloc st.nextAllocId req off) g.slots idx C.hidx (by rw [hf])
  exact ⟨A, B, h1, Eq.trans h2 (by simp)⟩


theorem lt_of_uid_T {st : MallocngState} (hsi : StateInvTrim st) {x : GroupDesc} (hx : x ∈ st.groups)
    {a : Nat} (ha : a ∈ userAllocIds x) : a < st.nextAllocId := by
  unfold userAllocIds at ha
  rw [List.mem_filterMap] at ha
  obtain ⟨sl, hsl, hsa⟩ := ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  have h := Q812Rq.sc_of_T (si_wf_T hsi x hx) j hj
  generalize x.slots[j] = sl at h hsa
  cases sl with
  | free _ => cases hsa
  | nestedGroup _ _ _ => cases hsa
  | userAlloc aid r o =>
    simp only [Option.some.injEq] at hsa
    subst hsa
    exact h.2.1

theorem stateInv_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off) :
    StateInv (cmS st g.groupId idx req off) := by
  have hsi := C.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hid : ((cmS st g.groupId idx req off).groups.map GroupDesc.groupId) =
      st.groups.map GroupDesc.groupId := map_cm _ (cmG_id _ _ _) _
  have hma : ((cmS st g.groupId idx req off).groups.map GroupDesc.metaAddr) =
      st.groups.map GroupDesc.metaAddr := map_cm _ (cmG_meta _ _ _) _
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [hid]; exact c21, by rw [hma]; exact c22, by rw [hma]; exact c23, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c7 h0
    have := C.hg; rw [d6] at this; cases this
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_cm hy
    exact gwf_cm C hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_cm hy
    rw [cmG_ps] at hps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    refine ⟨_, cm_mem hpg, by rw [cmG_id]; exact hpid, by rw [cmG_len]; exact hpi, preq, poff, ?_⟩
    rw [cmG_id]
    rcases C.get hpg pidx (sl := .userAlloc st.nextAllocId req off) (by rw [cmG_len]; exact hpi) with
      ⟨e, -⟩ | ⟨rfl, rfl, -⟩
    · rw [e]; exact hpsl
    · obtain ⟨hh, hf⟩ := C.hfree; rw [hf] at hpsl; cases hpsl
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      exact ⟨_, cm_mem hx, by rw [cmG_id]; exact h1, by rw [cmG_sc]; exact h2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_cm hy
      rw [cmG_id] at hyi
      obtain ⟨e1, e2⟩ := d3 i hi x hx hyi
      refine ⟨?_, by rw [cmG_fm]; exact e2⟩
      unfold cmG; split
      · simp only; rw [e1]; simp
      · exact e1
    · obtain ⟨x, hx, rfl⟩ := mem_cm hy
      rw [cmG_id] at hyi
      have := d4 i hi x hx hyi
      have hl : ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (cmS st g.groupId idx req off))) =
          ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta st)) :=
        List.map_congr_left (fun i _ => find_cm st _ _ _ _ i)
      show (cmG _ _ _ x).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (cmS st g.groupId idx req off))) i ∧
        (cmG _ _ _ x).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (cmS st g.groupId idx req off))) i
      rw [hl, cmG_pm, cmG_nm]
      exact this
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups.map _).flatMap userAllocIds).Nodup
      obtain ⟨G1, G2, hG⟩ := List.append_of_mem C.hg
      have hn := si_ids_T C.hsi
      rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
      obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
      have k1 : ∀ x ∈ G1, userAllocIds (cmG g.groupId idx (.userAlloc st.nextAllocId req off) x) =
          userAllocIds x := by
        intro x hx
        have : x.groupId ≠ g.groupId := hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
        rw [cmG_ne this]
      have k2 : ∀ x ∈ G2, userAllocIds (cmG g.groupId idx (.userAlloc st.nextAllocId req off) x) =
          userAllocIds x := by
        intro x hx
        have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
        rw [cmG_ne this]
      obtain ⟨A, B, kA, kg⟩ := uids_cm C
      rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
        flatMap_map_congr' _ _ _ k1, flatMap_map_congr' _ _ _ k2, kg]
      have hd := d1
      rw [hG, List.flatMap_append, List.flatMap_cons, kA] at hd
      have hfresh : st.nextAllocId ∉ st.groups.flatMap userAllocIds := by
        intro hm
        rw [List.mem_flatMap] at hm
        obtain ⟨x, hx, ha⟩ := hm
        have := lt_of_uid_T C.hsi hx ha
        omega
      rw [hG, List.flatMap_append, List.flatMap_cons, kA] at hfresh
      have e : (G1.flatMap userAllocIds ++ (A ++ st.nextAllocId :: B ++ G2.flatMap userAllocIds)).Perm
          ((G1.flatMap userAllocIds ++ (A ++ B ++ G2.flatMap userAllocIds)) ++ [st.nextAllocId]) := by
        have : G1.flatMap userAllocIds ++ (A ++ st.nextAllocId :: B ++ G2.flatMap userAllocIds) =
            (G1.flatMap userAllocIds ++ A) ++ st.nextAllocId :: (B ++ G2.flatMap userAllocIds) := by simp
        rw [this]
        refine List.perm_middle.trans ((List.perm_append_singleton _ _).symm.trans ?_)
        simp
      refine e.nodup_iff.2 (List.nodup_append.2 ⟨hd, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
        fun a ha b hb => ?_⟩)
      simp only [List.mem_singleton] at hb; subst hb; intro h; subst h; exact hfresh ha
    · obtain ⟨x, hx, rfl⟩ := mem_cm hy
      rw [cmG_sc, cmG_id] at h
      obtain ⟨e1, e2, e3⟩ := d2 x hx h
      refine ⟨by rw [cmG_pm]; exact e1, by rw [cmG_nm]; exact e2, fun hs => ?_⟩
      obtain ⟨f1, f2⟩ := e3 (by rw [cmG_sc] at hs; exact hs)
      refine ⟨?_, by rw [cmG_fm]; exact f2⟩
      unfold cmG; split
      · simp only; rw [f1]; simp
      · exact f1
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_cm hy
    · rw [cmG_sc, cmG_ai, cmG_li]; exact d2 x hx
    · rw [cmG_sc, cmG_li, cmG_mp]; exact d3 x hx
    · rw [cmG_sc, cmG_stride]; exact d4 x hx

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, accounting, user blocks -/

theorem notEmpty_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off) :
    ¬ GroupEmpty (cmG g.groupId idx (.userAlloc st.nextAllocId req off) g) := by
  intro h
  have hm : SlotStatus.userAlloc st.nextAllocId req off ∈
      (cmG g.groupId idx (.userAlloc st.nextAllocId req off) g).slots := by
    rw [cmG_self]
    exact List.mem_iff_getElem.2 ⟨idx, by simpa using C.hidx, by simp⟩
  obtain ⟨_, h1⟩ := h _ hm
  cases h1

theorem empty_cm {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (hx : x.groupId ≠ gid)
    (h : GroupEmpty (cmG gid idx sl x)) : GroupEmpty x := by
  rw [cmG_ne hx] at h; exact h

theorem trimmed_cm {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} :
    TrimmedGroup (cmG gid idx sl x) ↔ TrimmedGroup x := by
  unfold TrimmedGroup; rw [cmG_sc, cmG_li, cmG_mp]

theorem mextra_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off)
    (h : MExtraExcept st g.groupId) : MExtraInv (cmS st g.groupId idx req off) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_cm hy
    by_cases hxg : x.groupId = g.groupId
    · have := C.eq hx hxg; subst this; exact absurd he (notEmpty_cm C)
    · rw [cmG_sc, cmG_mp]; exact h1 x hx hxg (empty_cm hxg he)
  · obtain ⟨x1, hx1, rfl⟩ := mem_cm hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_cm hy2
    by_cases e1 : x1.groupId = g.groupId
    · have := C.eq hx1 e1; subst this; exact absurd he1 (notEmpty_cm C)
    by_cases e2 : x2.groupId = g.groupId
    · have := C.eq hx2 e2; subst this; exact absurd he2 (notEmpty_cm C)
    rw [cmG_id, cmG_id]; rw [cmG_sc, cmG_sc] at hsc
    exact h2 x1 hx1 x2 hx2 e1 e2 (empty_cm e1 he1) (empty_cm e2 he2) hsc
  · obtain ⟨x, hx, rfl⟩ := mem_cm hy
    rw [cmG_sc, cmG_mp]; exact h3 x hx

theorem net_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off)
    (h : MExtraExcept st g.groupId) : NoEmptyTrimmed (cmS st g.groupId idx req off) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_cm hy
  by_cases hxg : x.groupId = g.groupId
  · have := C.eq hx hxg; subst this; exact notEmpty_cm C he
  · exact h.2.2.2 x hx hxg (trimmed_cm.1 ht) (empty_cm hxg he)

theorem top_cm {st : MallocngState} {gid idx req off : Nat} {a : BitVec 64} :
    InTopGroup (cmS st gid idx req off) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_cm hy
    rw [cmG_mp, cmG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, cm_mem hx, by rw [cmG_mp]; exact h1, by rw [cmG_mp, cmG_addr]; exact h2⟩

theorem reg_cm {st : MallocngState} {gid idx req off : Nat} {rs : List (BitVec 64 × Nat)}
    {a : BitVec 64} : InMRegion (cmS st gid idx req off) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_cm]; exact Iff.rfl

theorem msep_cm {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx req off : Nat}
    (h : MSep env st rs) : MSep env (cmS st gid idx req off) rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (reg_cm.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => h3 a (top_cm.1 ha), h4, h5, h6, h7, h8⟩
  obtain ⟨x1, hx1, rfl⟩ := mem_cm hy1
  obtain ⟨x2, hx2, rfl⟩ := mem_cm hy2
  rw [cmG_mp] at p1 p2; rw [cmG_id, cmG_id] at hid; rw [cmG_mp, cmG_addr] at r1 ⊢
  exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem mPhys_cm (st : MallocngState) (gid idx req off : Nat) :
    mPhys (cmS st gid idx req off) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length +
    ((st.groups.map (cmG gid idx (.userAlloc st.nextAllocId req off))).map GroupDesc.physBytes).sum = _
  rw [map_cm _ (fun x => by unfold GroupDesc.physBytes; rw [cmG_mp])]

theorem len_cm (st : MallocngState) (gid idx req off : Nat) :
    (cmS st gid idx req off).groups.length = st.groups.length := by
  unfold cmS; simp

/-- The user-block entry of a slot (`Q812Rq.UB`'s function). -/
def ubF (g : GroupDesc) (x : SlotStatus × Nat) : Option (BitVec 64 × Nat) :=
  match x.1 with
  | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
  | _ => none

theorem ub_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off) :
    ∃ A B, userBlocks st = A ++ B ∧
      userBlocks (cmS st g.groupId idx req off) =
        A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), req) :: B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem C.hg
  have hn := si_ids_T C.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, Q812Rq.UB (cmG g.groupId idx (.userAlloc st.nextAllocId req off) x) = Q812Rq.UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [cmG_ne this]
  have k2 : ∀ x ∈ G2, Q812Rq.UB (cmG g.groupId idx (.userAlloc st.nextAllocId req off) x) = Q812Rq.UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [cmG_ne this]
  obtain ⟨hh, hf⟩ := C.hfree
  have hz : idx < (g.slots.zipIdx).length := by simp [C.hidx]
  have hzi : (g.slots.zipIdx)[idx] = (g.slots[idx]'C.hidx, idx) := by
    simp [List.getElem_zipIdx]
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_none (ubF g)
    (.userAlloc st.nextAllocId req off, idx) (g.slots.zipIdx) idx hz
    (by rw [hzi, hf]; rfl)
  have h1' : Q812Rq.UB g = A ++ B := h1
  have hg' : Q812Rq.UB (cmG g.groupId idx (.userAlloc st.nextAllocId req off) g) =
      ((g.slots.zipIdx).set idx (.userAlloc st.nextAllocId req off, idx)).filterMap (ubF g) := by
    rw [← show (g.slots.set idx (.userAlloc st.nextAllocId req off)).zipIdx =
        (g.slots.zipIdx).set idx (.userAlloc st.nextAllocId req off, idx) by rw [Q812Rq.zipIdx_set]; simp]
    rw [cmG_self]; rfl
  refine ⟨G1.flatMap Q812Rq.UB ++ A, B ++ G2.flatMap Q812Rq.UB, ?_, ?_⟩
  · rw [Q812Rq.ub_eq, hG, List.flatMap_append, List.flatMap_cons, h1']; simp
  · rw [Q812Rq.ub_eq]
    show List.flatMap Q812Rq.UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_map_congr' _ _ _ k1, flatMap_map_congr' _ _ _ k2, hg', h2]
    simp [ubF]

theorem mabs_cm {st : MallocngState} {g : GroupDesc} {idx req off : Nat} (C : CL st g idx req off)
    {L : Live} (habs : MAbs st L) :
    MAbs (cmS st g.groupId idx req off) (L ++ [(g.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) := by
  obtain ⟨A, B, h1, h2⟩ := ub_cm C
  unfold MAbs at *
  rw [h2]; rw [h1] at habs
  refine (habs.append_right _).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left A (List.perm_append_singleton _ _)

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot's region

`GF`: a free slot `idx` of a group `g` of a well-formed, separated state. Its region
`[12 + idx S, 12 + (idx + 1) S)` lies in a top group's mapping, off every other group's bookkeeping
bytes, every `meta_area` page and every live block (copies of `Q812Rq.GX`'s lemmas for a free slot).
`grp_slot`, `mrep_cm`: the representation after a write confined to the region that makes the slot
the committed user slot.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

open Q812Rq (InReg rw_top metaIn_T)

/-- A free slot of a group of a well-formed, separated state. -/
structure GF (env : HeapEnv) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (L : Live)
    (g : GroupDesc) (idx : Nat) : Prop where
  hsi : StateInvTrim st
  hsep : MSep env st rs
  habs : MAbs st L
  hg : g ∈ st.groups
  hidx : idx < g.slots.length
  hfree : ∃ h, g.slots[idx] = .free h

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

theorem GF.F (X : GF env st rs L g idx) : GFacts g := gfacts_T (si_wf_T X.hsi g X.hg)

theorem GF.reg_lt (X : GF env st rs L g idx) :
    12 + idx * g.stride + g.stride ≤ fpLen g := by
  have F := X.F
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; have := X.hidx; omega)
  have := F.fp
  omega

theorem GF.toNat (X : GF env st rs L g idx) {y : Nat} (hy : y < fpLen g) :
    (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
  toNat_add_ofNat _ _ (by have := X.F.bound; omega)

theorem GF.inj (X : GF env st rs L g idx) {y y' : Nat} (hy : y < fpLen g)
    (hy' : y' < fpLen g) (h : g.groupAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 y') :
    y = y' := by
  have := congrArg BitVec.toNat h
  rw [X.toNat hy, X.toNat hy'] at this
  omega

theorem GF.fp (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : InFp g a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  unfold InFp InRange; rw [X.toNat (by omega)]; omega

theorem GF.top (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    InTopGroup st a :=
  fp_top_T X.hsi _ g X.hg (Nat.lt_succ_self _) (X.fp ha)

theorem GF.sep (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ env.others a ∧ ¬ InImage a := by
  have := X.hsep.1 a (Or.inl (X.top ha))
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem GF.noMeta (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) :
    ¬ InMetaArea st a := by
  intro hm
  have h3 := X.hsep.2.2.1 a (X.top ha)
  rcases X.hsep.2.2.2.2.2.1 a hm with h | h
  · exact h3.1 h
  · exact h3.2 h

/-- No byte of a free slot's region is live. -/
theorem GF.live (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a) : ¬ InLive L a := by
  obtain ⟨y, h1, h2, rfl⟩ := ha
  obtain ⟨h, hs⟩ := X.hfree
  have hsr : SR g idx (g.slots[idx]'X.hidx) y := ⟨h1, h2, fun o r hsl => by
    rw [hs] at hsl; simp [slotInt] at hsl⟩
  obtain ⟨hy, hn⟩ := SR_nix X.F X.hidx hsr
  exact (frame_noLive_T X.hsi X.hsep X.habs X.hg hy hn).1

/-- A byte of the slot's region is no bookkeeping byte (`NIX`) of another group. -/
theorem GF.other (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a)
    {g2 : GroupDesc} (hg2 : g2 ∈ st.groups) (hne : g2 ≠ g) {y2 : Nat} (hy2 : y2 < fpLen g2)
    (hn : NIX g2 y2) : a ≠ g2.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have F2 := gfacts_T (si_wf_T X.hsi g2 hg2)
  have hl := X.reg_lt
  have t1 := X.toNat (y := y) (by omega)
  have t2 : (g2.groupAddr + BitVec.ofNat 64 y2).toNat = g2.groupAddr.toNat + y2 :=
    toNat_add_ofNat _ _ (by have := F2.bound; omega)
  rw [← he] at t2
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t1]; omega
  have hfp2 : InFp g2 (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [t2]; omega
  rcases tri_T X.hsi X.hsep _ g g2 X.hg hg2 (Nat.lt_succ_self _) hfp hfp2 with e | e | e
  · exact hne e.symm
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp2
      · exact anc_fp_T X.hsi hcg hfp2
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom_T X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t1] at hin
    by_cases hki : k = idx
    · subst hki; obtain ⟨h, hs⟩ := X.hfree; rw [hs] at hsk; cases hsk
    · exact slot_region_nat hbk h1 h2 hki ⟨by omega, by omega⟩
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp_T X.hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom_T X.hsi hc
    have hin := (hiff _).1 hca
    unfold InSlotInt at hin; rw [t2] at hin
    exact hn k hk o c.nestedBytes (by rw [hsk]; rfl) ⟨by omega, by omega⟩

/-- A byte of `g` outside the slot's region is not in it. -/
theorem GF.self (X : GF env st rs L g idx) {a : BitVec 64} (ha : InReg g idx a)
    {y2 : Nat} (hy2 : y2 < fpLen g)
    (hout : y2 < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y2) :
    a ≠ g.groupAddr + BitVec.ofNat 64 y2 := by
  intro he
  obtain ⟨y, h1, h2, rfl⟩ := ha
  have := X.reg_lt
  have := X.inj (by omega) hy2 he
  omega

theorem GF.idx32 (X : GF env st rs L g idx) : idx < 32 := by
  have := X.F.len
  have := X.hidx
  obtain ⟨_, _, _, _, _, h, _⟩ := si_wf_T X.hsi g X.hg
  omega

end

/-! ## The group after a write confined to one slot's region -/

theorem grp_slot {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length) (sl : SlotStatus)
    (hb' : ∀ y, (y < fpLen g ∧ (y < 12 + idx * g.stride ∨ 12 + idx * g.stride + g.stride ≤ y)) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (hnew : SlotRep m' g sl idx)
    (hold : GroupRep m g) : GroupRep m' { g with slots := g.slots.set idx sl } := by
  have hS := F.stride
  have hfp := F.fp
  have hlen := F.len
  have hend : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride :=
    mul_succ_le (show idx < g.lastIdx + 1 by omega)
  have hst : ({ g with slots := g.slots.set idx sl } : GroupDesc).stride = g.stride := rfl
  dsimp only [GroupRep] at hold ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hold
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by rw [len_leBytes64] at hi; exact ⟨by omega, Or.inl (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb' 8 ⟨by omega, Or.inl (by omega)⟩]; exact h9
  · intro j hj
    have hj' : j < g.slots.length := by simpa using hj
    rw [List.getElem_set]
    split
    · rename_i hij
      subst hij
      exact hnew
    · rename_i hij
      refine slotRep_tr hp F hj' (fun y hy => hb' y ⟨(SR_nix F hj' hy).1, ?_⟩) (h11 j hj')
      obtain ⟨y1, y2, -⟩ := hy
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := mul_succ_le (S := g.stride) h; omega
      · have := mul_succ_le (S := g.stride) h; omega
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    exact ⟨by have := F.top hpos; omega, Or.inr (by omega)⟩
  · intro h0 hlt
    have hlt' := hlt
    rw [hst] at hlt'
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero, hst]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, Or.inr (by omega)⟩

theorem ctx_cm {m : Memory} {st : MallocngState} {gid idx req off : Nat}
    (h : CtxRep m st) : CtxRep m (cmS st gid idx req off) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [activeHead_cm]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

theorem fmeta_cl (st : MallocngState) (gid idx : Nat) (i : Nat) :
    Q812Rq.fmeta { st with groups := st.groups.map (clG gid idx) } i = Q812Rq.fmeta st i := by
  unfold Q812Rq.fmeta
  show (match (st.groups.map (clG gid idx)).find? _ with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x => x.groupId == i) ∘ clG gid idx) = (fun x => x.groupId == i) := by
    funext x; unfold clG; simp only [Function.comp]; split <;> rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x => unfold clG; simp only [Option.map_some]; split <;> rfl

theorem activeHead_cl (st : MallocngState) (gid idx : Nat) (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.map (clG gid idx) } sc = activeHeadMeta st sc := by
  have := fmeta_cl st gid idx
  unfold Q812Rq.fmeta at this
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some gid' => match (st.groups.map (clG gid idx)).find? (fun g : GroupDesc => g.groupId == gid') with
      | some g => g.metaAddr | none => 0#64) = _
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i => exact this i

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

/-- `MRep` of the committed state after a write confined to the slot's region that leaves the
slot's new bytes. -/
theorem GF.mrep (X : GF env st rs L g idx) {gPos : Nat} (hgp : st.groups[gPos]? = some g)
    {s : State} {m' : Memory} {req off : Nat}
    (hrep : MRep s (claimSlot st gPos idx)) (hp : PV s.mem m')
    (hun : ∀ a, ¬ InReg g idx a → m'.read8 a = s.mem.read8 a)
    (hnew : SlotRep m' g (.userAlloc st.nextAllocId req off) idx) :
    MRep { s with mem := m' } (cmS st g.groupId idx req off) := by
  rw [claim_eq hgp (si_ids_T X.hsi)] at hrep
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
  have hstat : ∀ a, HeapStatic a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (fun hr => (X.sep hr).2 (heapStatic_image ha))
  have hmeta : ∀ a, InMetaArea st a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (fun hr => X.noMeta hr ha)
  have hctx' : CtxRep m' st := by
    have := ctxRep_tr hp hstat hctx
    dsimp only [CtxRep] at this ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := this
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      fun sc hsc => by have := c12 sc hsc; rw [activeHead_cl] at this; exact this,
      c13, c14, c15, c16, c17, c18, c19, c20⟩
  refine ⟨ctx_cm hctx', fun ma hma => metaAreaRep_tr_T hp X.hsi hmeta hma (hmas ma hma),
    fun i hi => freeMetaRep_tr_T hp X.hsi hmeta (List.getElem_mem hi) (hfree i hi), fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, hb1, hb2⟩
  obtain ⟨x, hx, rfl⟩ := mem_cm hy
  have hgx := hgroups (clG g.groupId idx x) (List.mem_map_of_mem hx)
  by_cases hxg : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids_T X.hsi) hx X.hg hxg
    subst this
    rw [cmG_self]
    unfold clG at hgx; rw [if_pos rfl] at hgx
    have F0 := X.F
    have F : GFacts { x with availMask := x.availMask &&& ~~~(1#32 <<< idx) } :=
      ⟨F0.stride, F0.len, F0.fp, F0.top, F0.bound, F0.slot⟩
    have hl := X.reg_lt
    exact grp_slot hp F X.hidx _
      (fun y hy => hun _ (fun hr => X.self hr hy.1 hy.2 rfl))
      (fun y hy => hun _ (fun hr => X.noMeta hr (metaIn_T X.hsi X.hg hy))) hnew hgx
  · rw [cmG_ne hxg]
    rw [clG_ne hxg] at hgx
    have hne : x ≠ g := fun h => hxg (h ▸ rfl)
    exact groupRep_tr hp (gfacts_T (si_wf_T X.hsi x hx))
      (fun y hy hn => hun _ (fun hr => X.other hr hx hne hy hn rfl))
      (fun y hy => hun _ (fun hr => X.noMeta hr (metaIn_T X.hsi hx hy))) hgx

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the slot `enframe` writes

`enM` writes only bytes of the slot's region, keeps permissions and VM metadata (`Wrote`), and
leaves the slot laid out as the user slot of `req` bytes at offset `off` (`SlotRep`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

/-- Byte `j` of a write of `x` at region byte `c`. -/
theorem rd_same {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c j : Nat} (hj : j < sz.bytes) (hc : c + sz.bytes ≤ Z) :
    (m.writeSized sz (tA G Z idx c) x).read8 (tA G Z idx (c + j)) = x.extractLsb' (8 * j) 8 := by
  have hb := wS_bytes sz
  have ne : ∀ k, k < sz.bytes → k ≠ j → tA G Z idx (c + j) ≠ tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk hkj => by rw [tA_add]; exact tA_ne hGb (by omega) (by omega) (by omega)
  have eq : ∀ k, k = j → tA G Z idx (c + j) = tA G Z idx c + BitVec.ofNat 64 k :=
    fun k hk => by rw [tA_add, hk]
  have e0 : tA G Z idx c + 0#64 = tA G Z idx c + BitVec.ofNat 64 0 := rfl
  have e1 : tA G Z idx c + 1#64 = tA G Z idx c + BitVec.ofNat 64 1 := rfl
  have e2 : tA G Z idx c + 2#64 = tA G Z idx c + BitVec.ofNat 64 2 := rfl
  have e3 : tA G Z idx c + 3#64 = tA G Z idx c + BitVec.ofNat 64 3 := rfl
  cases sz
  · simp only [MemWidth.bytes] at hj
    have : j = 0 := by omega
    subst this
    simp only [Mem.writeSized]
    rw [Q772.read8_write8, if_pos (by simp)]
    apply BitVec.eq_of_toNat_eq; simp
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write16, e0, e1]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · simp only [MemWidth.bytes] at hj
    simp only [Mem.writeSized, Mem.write32, e0, e1, e2, e3]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 1 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 0 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_neg (ne 2 (by decide) (by decide)), Q772.read8_write8, if_pos (eq 1 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_neg (ne 3 (by decide) (by decide)), Q772.read8_write8,
        if_pos (eq 2 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [Q772.read8_write8, if_pos (eq 3 rfl)]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  · exact absurd rfl hsz

/-- A byte of the region after a write inside it. -/
theorem rd_gen {m : Memory} {G : BitVec 64} {Z idx : Nat} (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (sz : MemWidth) (hsz : sz ≠ .X64) (x : BitVec 64) {c0 c : Nat} (hc0 : c0 + sz.bytes ≤ Z)
    (hc : c < Z) :
    (m.writeSized sz (tA G Z idx c0) x).read8 (tA G Z idx c) =
      if c0 ≤ c ∧ c < c0 + sz.bytes then x.extractLsb' (8 * (c - c0)) 8 else m.read8 (tA G Z idx c) := by
  split
  · rename_i h
    have e : c = c0 + (c - c0) := by omega
    conv => lhs; rw [e]
    exact rd_same hGb sz hsz x (by omega) hc0
  · rename_i h
    exact rd_wS_tA hGb sz x hc0 hc (by omega)

theorem hb_toNat' (idx r : Nat) (h : idx < 32) :
    (ibHdrByte idx r).toNat = idx + 32 * ibHdrTag5 r := by
  have ht : ibHdrTag5 r ≤ 5 := by
    unfold ibHdrTag5; split
    · omega
    · split <;> omega
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem tag_le5 (r : Nat) : ibHdrTag5 r ≤ 5 := by
  unfold ibHdrTag5; split
  · omega
  · split <;> omega

theorem rd_tM1 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM1 G Z idx off m).read8 (tA G Z idx c) =
      if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold tM1
  by_cases h0 : off = 0
  · simp [h0]
  rw [if_neg h0]
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | (obtain rfl : c = 1 := (by omega); decide)

theorem rd_tM2 {m : Memory} {G : BitVec 64} {Z idx off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 ≤ Z) (hc : c < Z) :
    (tM2 G Z idx off m).read8 (tA G Z idx c) =
      if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if c = 16 * off + 1 then (BitVec.ofNat 64 idx).extractLsb' 0 8
      else m.read8 (tA G Z idx c) := by
  unfold tM2
  rw [rd_gen hGb .H16 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (obtain rfl : c = 16 * off + 1 := (by omega); simp)

theorem rd_tM3 {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (tM3 G Z idx req off m).read8 (tA G Z idx c) =
      if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else m.read8 (tA G Z idx c) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  unfold tM3
  by_cases r0 : tRem Z req off = 0
  · rw [if_pos r0]; simp [r0]
  rw [if_neg r0]
  by_cases r4 : tRem Z req off ≤ 4
  · rw [if_pos r4, rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
    simp only [MemWidth.bytes]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | simp
  rw [if_neg r4]
  rw [rd_gen hGb .W32 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc]
  simp only [MemWidth.bytes]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | simp | skip

/-- A region byte after all of `enframe`'s writes. -/
theorem rd_enM {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hc : c < Z) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      if c = 16 * off + 1 then (BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z req off) + idx)).extractLsb' 0 8
      else if tRem Z req off ≠ 0 ∧ c = 16 * off + 4 + req then 0#8
      else if 5 ≤ tRem Z req off ∧ c = Z - 5 then 0#8
      else if 5 ≤ tRem Z req off ∧ Z - 4 ≤ c then
        (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8
      else if 16 * off + 2 ≤ c ∧ c < 16 * off + 4 then
        (BitVec.ofNat 64 (idx * (Z / 16) + off)).extractLsb' (8 * (c - (16 * off + 2))) 8
      else if off ≠ 0 ∧ c = 16 * off then 0#8
      else if off ≠ 0 ∧ c = 1 then 0xe0#8
      else if off ≠ 0 ∧ 2 ≤ c ∧ c < 4 then (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8
      else m.read8 (tA G Z idx c) := by
  unfold enM tM4
  rw [rd_gen hGb .B8 (by decide) _ (by simp [MemWidth.bytes]; omega) hc,
    rd_tM3 hGb hfit hc, rd_tM2 hGb (by omega) hc, rd_tM1 hGb (by omega) hc]
  simp only [MemWidth.bytes]
  by_cases h : c = 16 * off + 1
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h, h]; simp
  · simp only [h, if_false, show ¬(16 * off + 1 ≤ c ∧ c < 16 * off + 1 + 1) by omega]

theorem rw_enM {m : Memory} {a : BitVec 64} (G : BitVec 64) (Z idx req off : Nat) (h : IsRw m a) :
    IsRw (enM G Z idx req off m) a := by
  have h1 : IsRw (tM1 G Z idx off m) a := by
    unfold tM1; split
    · exact h
    · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h))
  have h2 : IsRw (tM2 G Z idx off (tM1 G Z idx off m)) a := rw_wS _ _ _ (rw_wS _ _ _ h1)
  have h3 : IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) a := by
    unfold tM3; split
    · exact h2
    · split
      · exact rw_wS _ _ _ h2
      · exact rw_wS _ _ _ (rw_wS _ _ _ (rw_wS _ _ _ h2))
  unfold enM tM4; exact rw_wS _ _ _ h3

theorem tA_subN (G : BitVec 64) (S idx c d : Nat) (h : d ≤ c) :
    tA G S idx c - BitVec.ofNat 64 d = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem bytesAt_tA {m : Memory} {G : BitVec 64} {S idx c : Nat} {bs : List (BitVec 8)}
    (h : ∀ i (hi : i < bs.length), IsRw m (tA G S idx (c + i)) ∧ m.read8 (tA G S idx (c + i)) = bs[i]) :
    BytesAt m (tA G S idx c) bs := fun i hi => by rw [tA_add]; exact h i hi

theorem slot_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotAddr idx = tA G Z idx 4 := by
  unfold GroupDesc.slotAddr tA; rw [hG, hZ]; congr 2; omega

theorem slotEnd_tA {g : GroupDesc} {G : BitVec 64} {Z : Nat} (hG : g.groupAddr = G) (hZ : g.stride = Z)
    (idx : Nat) : g.slotEndAddr idx = tA G Z idx Z := by
  unfold GroupDesc.slotEndAddr tA; rw [hG, hZ]; congr 2; rw [Nat.add_mul]; omega

theorem rd_enM_pre {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (h0 : off ≠ 0) (hc : c < 4) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      if c = 0 then m.read8 (tA G Z idx c) else if c = 1 then 0xe0#8
      else (BitVec.ofNat 64 off).extractLsb' (8 * (c - 2)) 8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases e0 : c = 0
  · rw [if_neg (by omega), if_neg (by omega), if_pos e0]
  by_cases e1 : c = 1
  · rw [if_pos ⟨h0, e1⟩, if_neg e0, if_pos e1]
  rw [if_neg (by omega), if_pos ⟨h0, by omega, hc⟩, if_neg e0, if_neg e1]

theorem rd_enM_end {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : tRem Z req off ≠ 0) :
    (enM G Z idx req off m).read8 (tA G Z idx (16 * off + 4 + req)) = 0#8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega), if_pos ⟨hr, rfl⟩]

theorem rd_enM_z5 {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : 5 ≤ tRem Z req off) :
    (enM G Z idx req off m).read8 (tA G Z idx (Z - 5)) = 0#8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit (by omega), if_neg (by omega)]
  by_cases e : Z - 5 = 16 * off + 4 + req
  · rw [if_pos ⟨by omega, e⟩]
  · rw [if_neg (by omega), if_pos ⟨hr, rfl⟩]

theorem rd_enM_w {m : Memory} {G : BitVec 64} {Z idx req off c : Nat}
    (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hr : 5 ≤ tRem Z req off) (hc1 : Z - 4 ≤ c) (hc : c < Z) :
    (enM G Z idx req off m).read8 (tA G Z idx c) =
      (BitVec.ofNat 64 (tRem Z req off)).extractLsb' (8 * (c - (Z - 4))) 8 := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  rw [rd_enM hGb hfit hc, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨hr, hc1⟩]

/-- `enframe` leaves slot `idx` as the user slot of `req` bytes at offset `off`. -/
theorem enM_slotRep {m : Memory} {g : GroupDesc} {G : BitVec 64} {Z idx req off aid : Nat}
    (hG : g.groupAddr = G) (hZ : g.stride = Z) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) (hz : m.read8 (tA G Z idx 0) = 0#8)
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req) (hidx : idx < 32) :
    SlotRep (enM G Z idx req off m) g (.userAlloc aid req off) idx := by
  have hR : (g.stride - 4) - (16 * off + req) = tRem Z req off := by unfold tRem; omega
  have rr : ∀ c, c < Z → IsRw (enM G Z idx req off m) (tA G Z idx c) :=
    fun c hc => rw_enM _ _ _ _ _ (hrw c hc)
  have ht := tag_le5 (tRem Z req off)
  have hdr : ∀ c, c = 16 * off → BytesAt (enM G Z idx req off m) (tA G Z idx c)
      (ibHeaderBytes idx (tRem Z req off) (idx * (Z / 16) + off)) := by
    intro c hc
    apply bytesAt_tA
    intro i hi
    simp only [ibHeaderBytes, leBytes16, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] at hi ⊢
    refine ⟨rr _ (by omega), ?_⟩
    rw [rd_enM hGb hfit (by omega)]
    subst hc
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals (repeat' split) <;> first | (exfalso; omega) | rfl | skip
    · obtain rfl : off = 0 := by omega
      simpa using hz
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      apply BitVec.eq_of_toNat_eq; rw [hb_toNat' _ _ hidx]; simp; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.sub_self]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
        show 16 * off + 3 - (16 * off + 2) = 1 by omega]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  have e4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  have e5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
  simp only [SlotRep]
  rw [hR, slot_tA hG hZ, slotEnd_tA hG hZ, hZ, tA_add]
  constructor
  · unfold SlotPrefixRep
    split
    · rename_i h0
      subst h0
      rw [e4, tA_subN _ _ _ _ _ (by omega)]
      exact hdr 0 (by omega)
    · rename_i h0
      refine ⟨?_, ?_⟩
      · rw [e4, tA_subN _ _ _ _ _ (by omega)]
        apply bytesAt_tA
        intro i hi
        simp only [leBytes16, List.length_cons, List.length_nil, List.cons_append,
          List.nil_append] at hi ⊢
        refine ⟨rr _ (by omega), ?_⟩
        rw [rd_enM_pre hGb hfit hreq h0 (by omega)]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · simpa using hz
        · rfl
        · apply BitVec.eq_of_toNat_eq; simp
        · apply BitVec.eq_of_toNat_eq; simp; omega
      · rw [tA_add, e4, tA_subN _ _ _ _ _ (by omega)]
        exact hdr _ (by omega)
  · unfold SlotSuffixRep
    have hR' : tRem Z req off = Z - 4 - 16 * off - req := rfl
    have ea : 4 + (16 * off + req) = 16 * off + 4 + req := by omega
    rw [ea]
    split
    · trivial
    rename_i r0
    have b1 : BytesAt (enM G Z idx req off m) (tA G Z idx (16 * off + 4 + req)) [0#8] := by
      apply bytesAt_tA
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      obtain rfl : i = 0 := by omega
      exact ⟨rr _ (by omega), rd_enM_end hGb hfit hreq r0⟩
    have b2 : 5 ≤ tRem Z req off → BytesAt (enM G Z idx req off m) (tA G Z idx Z - 5#64)
        ([0#8] ++ leBytes32 (BitVec.ofNat 32 (tRem Z req off))) := by
      intro r5
      rw [e5, tA_subN _ _ _ _ _ (by omega)]
      apply bytesAt_tA
      intro i hi
      simp only [leBytes32, List.length_cons, List.length_nil, List.cons_append,
        List.nil_append] at hi ⊢
      refine ⟨rr _ (by omega), ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact rd_enM_z5 hGb hfit hreq r5
      all_goals rw [rd_enM_w hGb hfit hreq r5 (by omega) (by omega)]
      all_goals simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      all_goals apply BitVec.eq_of_toNat_eq
      all_goals simp only [show Z - 5 + 1 - (Z - 4) = 0 by omega, show Z - 5 + 2 - (Z - 4) = 1 by omega,
        show Z - 5 + 3 - (Z - 4) = 2 by omega, show Z - 5 + 4 - (Z - 4) = 3 by omega]
      all_goals simp [Nat.shiftRight_eq_div_pow]
      all_goals omega
    split
    · exact b1
    split
    · rename_i r4 r5
      have := b2 (by omega)
      rw [r5] at this
      exact this
    · exact ⟨b1, b2 (by omega)⟩

/-- The bytes of slot `idx`'s region (from the 4 bytes before the slot to its end). -/
def RegA (G : BitVec 64) (Z idx : Nat) (a : BitVec 64) : Prop := ∃ c, c < Z ∧ a = tA G Z idx c

theorem wrote_wS {m : Memory} {G : BitVec 64} {Z idx : Nat} (sz : MemWidth) (hsz : sz ≠ .X64)
    (x : BitVec 64) {c0 : Nat} (hc0 : c0 + sz.bytes ≤ Z) (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (m.writeSized sz (tA G Z idx c0) x) := by
  have hin : Q772.InSet (RegA G Z idx) (tA G Z idx c0) sz.bytes :=
    fun i hi => ⟨c0 + i, by omega, (tA_add _ _ _ _ _)⟩
  have hn : Q772.RwN m (tA G Z idx c0) sz.bytes := rwN_tA hrw hc0
  cases sz
  · exact Q772.Wrote.w8 _ ⟨c0, by simp [MemWidth.bytes] at hc0; omega, rfl⟩ (hrw c0 (by simp [MemWidth.bytes] at hc0; omega))
  · simp only [Mem.writeSized, Mem.write16]
    exact ((Q772.Wrote.refl _ m).next hin hn (i := 0) (by decide) _).next hin hn (i := 1) (by decide) _
  · exact Q772.Wrote.w32 _ hin hn
  · exact absurd rfl hsz

theorem wrote_enM {m : Memory} {G : BitVec 64} {Z idx req off : Nat}
    (hfit : 16 * off + 4 + req ≤ Z) (hreq : 1 ≤ req)
    (hrw : ∀ c, c < Z → IsRw m (tA G Z idx c)) :
    Q772.Wrote (RegA G Z idx) m (enM G Z idx req off m) := by
  have hR : tRem Z req off = Z - 4 - 16 * off - req := rfl
  have b8 : MemWidth.B8.bytes = 1 := rfl
  have h16 : MemWidth.H16.bytes = 2 := rfl
  have h32 : MemWidth.W32.bytes = 4 := rfl
  have w1 : Q772.Wrote (RegA G Z idx) m (tM1 G Z idx off m) ∧
      ∀ c, c < Z → IsRw (tM1 G Z idx off m) (tA G Z idx c) := by
    unfold tM1; split
    · exact ⟨Q772.Wrote.refl _ _, hrw⟩
    · refine ⟨((wrote_wS .B8 (by decide) _ (by omega) hrw).trans
        (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ hrw))).trans
        (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ hrw))), ?_⟩
      exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ hrw))
  obtain ⟨w1, r1⟩ := w1
  have w2 : Q772.Wrote (RegA G Z idx) m (tM2 G Z idx off (tM1 G Z idx off m)) :=
    (w1.trans (wrote_wS .B8 (by decide) _ (by omega) r1)).trans
      (wrote_wS .H16 (by decide) _ (by omega) (rr_wS _ _ _ r1))
  have r2 : ∀ c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off m)) (tA G Z idx c) :=
    rr_wS _ _ _ (rr_wS _ _ _ r1)
  have w3 : Q772.Wrote (RegA G Z idx) m (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) ∧
      ∀ c, c < Z → IsRw (tM3 G Z idx req off (tM2 G Z idx off (tM1 G Z idx off m))) (tA G Z idx c) := by
    unfold tM3; split
    · exact ⟨w2, r2⟩
    · split
      · exact ⟨w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2), rr_wS _ _ _ r2⟩
      · refine ⟨((w2.trans (wrote_wS .B8 (by decide) _ (by omega) r2)).trans
          (wrote_wS .B8 (by decide) _ (by omega) (rr_wS _ _ _ r2))).trans
          (wrote_wS .W32 (by decide) _ (by omega) (rr_wS _ _ _ (rr_wS _ _ _ r2))), ?_⟩
        exact rr_wS _ _ _ (rr_wS _ _ _ (rr_wS _ _ _ r2))
  obtain ⟨w3, r3⟩ := w3
  unfold enM tM4
  exact w3.trans (wrote_wS .B8 (by decide) _ (by omega) r3)

theorem regA_in {g : GroupDesc} {idx : Nat} {a : BitVec 64} (h : RegA g.groupAddr g.stride idx a) :
    Q812Rq.InReg g idx a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨12 + idx * g.stride + c, by omega, by omega, rfl⟩

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx : Nat}

/-- `MRep` of the committed state after `enframe`'s writes. -/
theorem GF.enM_mrep (X : GF env st rs L g idx) {gPos : Nat} (hgp : st.groups[gPos]? = some g)
    {s : State} {req off : Nat}
    (hrep : MRep s (claimSlot st gPos idx))
    (hrw : ∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c))
    (hz : s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8)
    (hfit : 16 * off + 4 + req ≤ g.stride) (hreq : 1 ≤ req) :
    MRep { s with mem := enM g.groupAddr g.stride idx req off s.mem } (cmS st g.groupId idx req off) := by
  have hl := X.reg_lt
  have hb := X.F.bound
  have hGb : g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 := by
    omega
  have W := wrote_enM (m := s.mem) (G := g.groupAddr) (idx := idx) hfit hreq hrw
  exact X.mrep hgp hrep (fun a => ⟨W.perm a, W.vm a⟩)
    (fun a ha => W.rd a (fun h => ha (regA_in h)))
    (enM_slotRep rfl rfl hGb hrw hz hfit hreq X.idx32)

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim's `avail_mask` write

The inline claim stores the head group's new `avail_mask` (the old one minus its lowest bit) at
`meta + 24`. Those four bytes are no other representation byte: the `meta` records are 40-byte
slots `base + 24 + 40 k` of page-aligned `meta_area` pages, so they miss every other `meta`
record, every free `meta`'s 16 bytes, every page's 20-byte header, the context (in the image) and
every group's footprint (in a top group's mapping, apart from the `meta_area` pages).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- The `avail_mask` bytes of the group whose `meta` is `M`. -/
def AvB (M a : BitVec 64) : Prop := ∃ j, j < 4 ∧ a = M + BitVec.ofNat 64 (24 + j)

/-- Two addresses in page-aligned pages, at in-page offsets, are equal only in the same page at
the same offset. -/
theorem page_eq {b1 b2 : BitVec 64} {o1 o2 : Nat} (h1 : b1.toNat % 4096 = 0)
    (h2 : b2.toNat % 4096 = 0) (hb1 : b1.toNat + 4096 ≤ 2 ^ 48) (hb2 : b2.toNat + 4096 ≤ 2 ^ 48)
    (ho1 : o1 < 4096) (ho2 : o2 < 4096)
    (e : b1 + BitVec.ofNat 64 o1 = b2 + BitVec.ofNat 64 o2) : b1 = b2 ∧ o1 = o2 := by
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  have hb : b1.toNat = b2.toNat := by omega
  exact ⟨BitVec.eq_of_toNat_eq hb, by omega⟩

/-- A carved `meta` record: `base + 24 + 40 k` of a `meta_area` page. -/
theorem meta_geom {st : MallocngState} (hsi : StateInv st) {M : BitVec 64}
    (h : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have := si_metaAreas_T hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at this
  exact ⟨ma, hma, k, by omega, rfl, this.2.1, this.2.2.2.1⟩

theorem grp_meta {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ x.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 := by
  obtain ⟨_, _, h, _⟩ := si_wf_T hsi x hx
  exact meta_geom hsi h

/-- An `avail_mask` byte of `M` is byte `y < 40` of the `meta` record `M'` only if `M' = M`. -/
theorem avB_meta {st : MallocngState} (hsi : StateInv st) {M M' a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (hM' : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M' = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {y : Nat} (hy : y < 40) (e : a = M' + BitVec.ofNat 64 y) : M' = M := by
  obtain ⟨ma, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := hM'
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨eb, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  rw [eb]; congr 2; omega

/-- An `avail_mask` byte is no `meta_area` header byte. -/
theorem avB_hdr {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24)
    (e : a = ma.base + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨j, hj, rfl⟩ := ha
  have := si_metaAreas_T hsi ma hma
  unfold PURE_USER_VA_LIMIT at this
  rw [add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 this.2.1 q1 this.2.2.2.1 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte is no byte of a free `meta`'s two links. -/
theorem avB_free {st : MallocngState} (hsi : StateInv st) {M a : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ M = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48)
    (ha : AvB M a) {f : BitVec 64} (hf : f ∈ st.freeMetaRing) {y : Nat} (hy : y < 16)
    (e : a = f + BitVec.ofNat 64 y) : False := by
  obtain ⟨ma1, -, k, hk, rfl, p1, q1⟩ := hM
  obtain ⟨ma', -, k', hk', rfl, p2, q2⟩ := meta_geom hsi (si_freeMeta_T hsi f hf).2
  obtain ⟨j, hj, rfl⟩ := ha
  rw [add_ofNat_add, add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq p1 p2 q1 q2 (by omega) (by omega) e
  omega

/-- An `avail_mask` byte lies in a `meta_area` page. -/
theorem avB_in {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {a : BitVec 64} (ha : AvB g.metaAddr a) : InMetaArea st a := by
  obtain ⟨j, hj, rfl⟩ := ha
  exact Q812Rq.metaIn_T hsi hg (by omega)

/-- `GroupRep` after a write of the `avail_mask` only. -/
theorem groupRep_av {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 → (y < 24 ∨ 28 ≤ y) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    {av : BitVec 32} (hav : U32At m' (g.metaAddr + 24#64) av)
    (h : GroupRep m g) : GroupRep m' { g with availMask := av } := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hm' : ∀ y, (y < 40 ∧ (y < 24 ∨ 28 ≤ y)) →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun y hy => hm y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm' (fun i hi => by rw [len_leBytes64] at hi; omega) h1,
    bytesAt_off hp _ hm' 8 (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
    bytesAt_off hp _ hm' 16 (fun i hi => by rw [len_leBytes64] at hi; omega) h3,
    hav,
    bytesAt_off hp _ hm' 28 (fun i hi => by rw [len_leBytes32] at hi; omega) h5,
    bytesAt_off hp _ hm' 32 (fun i hi => by rw [len_leBytes64] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    have := F.top hpos
    exact ⟨by unfold GroupDesc.stride at *; dsimp only at *; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩

/-- A footprint byte of a group is no `meta_area` byte. -/
theorem fp_noMeta {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < fpLen x) : ¬ InMetaArea st (x.groupAddr + BitVec.ofNat 64 y) := by
  intro hm
  have F := gfacts_T (si_wf_T hsi x hx)
  have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [toNat_add_ofNat _ _ (by have := F.bound; omega)]; omega
  have ht := fp_top_T hsi _ x hx (Nat.lt_succ_self _) hfp
  have h3 := hsep.2.2.1 _ ht
  rcases hsep.2.2.2.2.2.1 _ hm with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem si_metas {st : MallocngState} (hsi : StateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

/-- `MRep` after the inline claim's `avail_mask` store. -/
theorem mrep_av {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {s : State}
    {m' : Memory} {gPos idx : Nat} {g : GroupDesc} (hsi : StateInv st) (hsep : MSep env st rs)
    (hgp : st.groups[gPos]? = some g) (hrep : MRep s st) (hp : PV s.mem m')
    (hun : ∀ a, ¬ AvB g.metaAddr a → m'.read8 a = s.mem.read8 a)
    (hnew : U32At m' (g.metaAddr + 24#64) (g.availMask &&& ~~~(1#32 <<< idx))) :
    MRep { s with mem := m' } (claimSlot st gPos idx) := by
  have hg : g ∈ st.groups := List.mem_of_getElem? hgp
  have gM := grp_meta hsi hg
  rw [claim_eq hgp (si_ids_T hsi)]
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
  have hnotS : ∀ a, AvB g.metaAddr a → ¬ HeapStatic a := fun a ha hs => by
    have hm := avB_in hsi hg ha
    have := (hsep.1 a (Or.inr (Or.inl hm))).2.2.2
    exact this (heapStatic_image hs)
  have hstat : ∀ a, HeapStatic a → m'.read8 a = s.mem.read8 a :=
    fun a ha => hun a (fun h => hnotS a h ha)
  have hctx' : CtxRep m' st := by
    have := ctxRep_tr hp hstat hctx
    exact this
  refine ⟨?_, fun ma hma => ?_, fun i hi => ?_, fun y hy => ?_,
    fun i hi => by rw [(hp _).1]; exact hav i hi, hb1, hb2⟩
  · have c := hctx'
    dsimp only [CtxRep] at c ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := c
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      fun sc hsc => by rw [activeHead_cl]; exact c12 sc hsc,
      c13, c14, c15, c16, c17, c18, c19, c20⟩
  · have hQ : ∀ y, y < 24 →
        m'.read8 (ma.base + BitVec.ofNat 64 y) = s.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => avB_hdr hsi gM ha hma hy rfl)
    obtain ⟨h1, h2, h3, h4⟩ := hmas ma hma
    exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩
  · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
    have hQ : ∀ y, y < 16 → m'.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => hun _ (fun ha => avB_free hsi gM ha hx hy rfl)
    obtain ⟨h1, h2⟩ := hfree i hi
    exact ⟨bytesAt_off0 hp _ hQ (fun j hj => by rw [len_leBytes64] at hj; omega) h1,
      bytesAt_off hp _ hQ 8 (fun j hj => by rw [len_leBytes64] at hj; omega) h2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have F := gfacts_T (si_wf_T hsi x hx)
    have hb : ∀ y, y < fpLen x → NIX x y →
        m'.read8 (x.groupAddr + BitVec.ofNat 64 y) = s.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy _ => hun _ (fun ha => fp_noMeta hsi hsep hx hy (by
        have := avB_in hsi hg ha; exact this))
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids_T hsi) hx hg hxg
      subst this
      unfold clG; rw [if_pos rfl]
      refine groupRep_av hp F hb (fun y hy hy' => hun _ (fun ha => ?_)) hnew (hgroups x hx)
      obtain ⟨j, hj, e⟩ := ha
      obtain ⟨ma, -, k, hk, e1, p1, q1⟩ := gM
      rw [e1, add_ofNat_add, add_ofNat_add] at e
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · rw [clG_ne hxg]
      refine groupRep_tr hp F hb (fun y hy => hun _ (fun ha => hxg ?_)) (hgroups x hx)
      have := avB_meta hsi gM (grp_meta hsi hx) ha hy rfl
      have := nodup_map_inj (si_metas hsi) hx hg this
      rw [this]

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed state `claimSlot`

`claimSlot st gPos idx` (in the `map clG` form `clS`) differs from `st` only in one group's
`avail_mask`: every region, the user blocks, the physical bytes and the counts are the same, so
`MSep`, `MAbs`, `MAnon`, `AvailInReserve`, `RegionsMapped`, `MetaAccounted`, `FlightOk` and
`MStart` carry over both ways.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- `claimSlot` in the `map` form. -/
def clS (st : MallocngState) (gid idx : Nat) : MallocngState :=
  { st with groups := st.groups.map (clG gid idx) }

section
variable {gid idx : Nat} {x : GroupDesc}

theorem clG_id : (clG gid idx x).groupId = x.groupId := by unfold clG; split <;> rfl
theorem clG_addr : (clG gid idx x).groupAddr = x.groupAddr := by unfold clG; split <;> rfl
theorem clG_mp : (clG gid idx x).mapPages = x.mapPages := by unfold clG; split <;> rfl
theorem clG_meta : (clG gid idx x).metaAddr = x.metaAddr := by unfold clG; split <;> rfl
theorem clG_slots : (clG gid idx x).slots = x.slots := by unfold clG; split <;> rfl
theorem clG_stride : (clG gid idx x).stride = x.stride := by unfold clG; split <;> rfl
theorem clG_slotAddr (i : Nat) : (clG gid idx x).slotAddr i = x.slotAddr i := by
  unfold GroupDesc.slotAddr; rw [clG_addr, clG_stride]
theorem clG_phys : (clG gid idx x).physBytes = x.physBytes := by
  unfold GroupDesc.physBytes; rw [clG_mp]
end

theorem mem_cl {st : MallocngState} {gid idx : Nat} {y : GroupDesc} (hy : y ∈ (clS st gid idx).groups) :
    ∃ x ∈ st.groups, clG gid idx x = y := List.mem_map.1 hy

theorem cl_mem {st : MallocngState} {gid idx : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    clG gid idx x ∈ (clS st gid idx).groups := List.mem_map_of_mem hx

theorem top_cl {st : MallocngState} {gid idx : Nat} {a : BitVec 64} :
    InTopGroup (clS st gid idx) a ↔ InTopGroup st a := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp, clG_addr] at *
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, cl_mem hx, by rw [clG_mp]; exact h1, by rw [clG_mp, clG_addr]; exact h2⟩

theorem reg_cl {st : MallocngState} {gid idx : Nat} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (clS st gid idx) rs a ↔ InMRegion st rs a := by
  unfold InMRegion; rw [top_cl]; exact Iff.rfl

theorem msep_cl {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {gid idx : Nat} :
    MSep env (clS st gid idx) rs ↔ MSep env st rs := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.2 ha), fun x1 hx1 x2 hx2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.2 ha), h4, h5, h6, h7, h8⟩
    have := h2 _ (cl_mem hx1) _ (cl_mem hx2) (by rw [clG_mp]; exact p1) (by rw [clG_mp]; exact p2)
      (by rw [clG_id, clG_id]; exact hid) a (by rw [clG_mp, clG_addr]; exact r1)
    rw [clG_mp, clG_addr] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun a ha => h1 a (reg_cl.1 ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
      fun a ha => h3 a (top_cl.1 ha), h4, h5, h6, h7, h8⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_cl hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_cl hy2
    rw [clG_mp] at p1 p2; rw [clG_id, clG_id] at hid; rw [clG_mp, clG_addr] at r1 ⊢
    exact h2 x1 hx1 x2 hx2 p1 p2 hid a r1

theorem ub_cl (st : MallocngState) (gid idx : Nat) : userBlocks (clS st gid idx) = userBlocks st := by
  rw [Q812Rq.ub_eq, Q812Rq.ub_eq]
  show List.flatMap Q812Rq.UB (st.groups.map _) = _
  rw [List.flatMap_map]
  congr 1; funext x
  unfold Q812Rq.UB; rw [clG_slots]
  congr 1; funext y
  rcases y with ⟨sl, i⟩
  cases sl <;> simp only [clG_slotAddr]

theorem mabs_cl {st : MallocngState} {gid idx : Nat} {L : Live} :
    MAbs (clS st gid idx) L ↔ MAbs st L := by
  unfold MAbs; rw [ub_cl]

theorem manon_cl {s : State} {st : MallocngState} {gid idx : Nat} :
    MAnon s (clS st gid idx) ↔ MAnon s st := by
  constructor
  · intro h x hx hm i hi
    have := h _ (cl_mem hx) (by rw [clG_mp]; exact hm) i (by rw [clG_mp]; exact hi)
    rwa [clG_addr] at this
  · intro h y hy hm i hi
    obtain ⟨x, hx, rfl⟩ := mem_cl hy
    rw [clG_mp] at hm hi; rw [clG_addr]
    exact h x hx hm i hi

theorem mPhys_cl (st : MallocngState) (gid idx : Nat) : mPhys (clS st gid idx) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map (clG gid idx)).map GroupDesc.physBytes).sum = _
  rw [List.map_map, show (GroupDesc.physBytes ∘ clG gid idx) = GroupDesc.physBytes from
    funext (fun x => clG_phys)]

theorem len_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.length = st.groups.length := by
  unfold clS; simp

theorem metas_cl (st : MallocngState) (gid idx : Nat) :
    (clS st gid idx).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  unfold clS; rw [List.map_map]; exact List.map_congr_left (fun x _ => clG_meta)

theorem flight_cl {st : MallocngState} {gid idx : Nat} {fl : List (BitVec 64)} :
    FlightOk (clS st gid idx) fl ↔ FlightOk st fl := by
  unfold FlightOk; rw [metas_cl]; exact Iff.rfl

theorem mstart_cl {env : HeapEnv} {L : Live} {s : State} {st : MallocngState} {gid idx : Nat} :
    MStart env L (clS st gid idx) s ↔ MStart env L st s := Iff.rfl

/-- `MBody` of `st` and of its claimed state with the same memory facts, apart from `MRep`. -/
theorem mbody_cl {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} {gid idx : Nat} :
    MBody env L (clS st gid idx) rs fl s ↔
      MRep s (clS st gid idx) ∧ MSep env st rs ∧ MAbs st L ∧ HeapLive env L s ∧ MStart env L st s ∧
      MAnon s st ∧ OthersMapped env s ∧ AvailInReserve st rs ∧ RegionsMapped s st rs ∧
      101 * st.metaAreas.length = st.groups.length + st.freeMetaRing.length + st.availMetaCount + fl.length ∧
      FlightOk st fl ∧
      s.mem.read8 (libcAddr + 3#64) = 0#8 ∧ readLe s.mem (libcAddr + 48#64) 8 = 4096 := by
  unfold MBody
  rw [msep_cl, mabs_cl, mstart_cl, manon_cl, flight_cl, len_cl]
  exact Iff.rfl

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the slotted path's post

From the claimed state (`MBody` of `claimSlot st gPos idx`, after the inline claim or
`alloc_slot`), the commit `cmS` of the slot as `req` bytes at offset `off`, with `enframe`'s
writes: `MInvZ_v3` for `L ++ [(p, req)]` with the request's costs taken from the credits, and
`FreshBlock` for `p`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

theorem isLazy_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazy_eq, isLazy_eq, h]

/-- `AvailNotLazy` depends on memory only through the VM metadata, and on the pure state only
through the uncarved `meta_area` pages. -/
theorem anl_vm {s s' : State} {st st' : MallocngState} (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a)
    (h1 : st'.availMetaAreas = st.availMetaAreas) (h2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (h : AvailNotLazy s st) : AvailNotLazy s' st' := by
  intro i hi
  rw [h1] at hi; rw [h2, isLazy_congr (hv _)]; exact h i hi

theorem stride16 (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

theorem mem_ub {st : MallocngState} {x : GroupDesc} (hx : x ∈ st.groups) {j : Nat}
    (hj : j < x.slots.length) {aid r o : Nat} (hs : x.slots[j] = .userAlloc aid r o) :
    (x.slotAddr j + BitVec.ofNat 64 (16 * o), r) ∈ userBlocks st := by
  unfold userBlocks
  rw [List.mem_flatMap]
  refine ⟨x, hx, List.mem_filterMap.2 ⟨(x.slots[j], j), ?_, by rw [hs]⟩⟩
  rw [List.mem_iff_getElem]
  exact ⟨j, by simp [hj], by simp [List.getElem_zipIdx]⟩

theorem mrep_congr {s s' : State} {st : MallocngState} (h : MRep s st) (hm : s'.mem = s.mem)
    (ho : s'.os = s.os) : MRep s' st := by
  unfold MRep at *; rw [hm, ho]; exact h

/-- The first header byte of a free slot is zero. -/
theorem free_z {m : Memory} {g : GroupDesc} (hg : GroupRep m g) {idx : Nat}
    (hidx : idx < g.slots.length) {h : Option (BitVec 8 × BitVec 16)} (hs : g.slots[idx] = .free h) :
    m.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
  have hr := hg.2.2.2.2.2.2.2.2.2.2.1 idx hidx
  rw [hs] at hr
  have e : g.slotAddr idx - 4#64 = tA g.groupAddr g.stride idx 0 := by
    rw [slot_tA rfl rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      tA_subN _ _ _ _ _ (by omega)]
  cases h with
  | none =>
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this
  | some p =>
    obtain ⟨b3, o16⟩ := p
    have := (hr 0 (by simp)).2
    simp only [BitVec.add_zero] at this
    rw [← e]; simpa using this

theorem manon_cm {s : State} {st : MallocngState} {gid idx req off : Nat} (h : MAnon s st) :
    MAnon s (cmS st gid idx req off) := by
  intro y hy hm i hi
  obtain ⟨x, hx, rfl⟩ := mem_cm hy
  rw [cmG_mp] at hm hi; rw [cmG_addr]
  exact h x hx hm i hi

theorem sum_cnt (L : Live) : (L.map fun e => mapCountCost e.2).sum = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; simp only [mapCountCost]; omega

/-- A byte of a block `[p, p + req)` is `p + i`. -/
theorem inR_off {p a : BitVec 64} {req : Nat} (ha : InRange p req a) (hp : p.toNat + req ≤ 2 ^ 64) :
    ∃ i, i < req ∧ a = p + BitVec.ofNat 64 i := by
  unfold InRange at ha
  refine ⟨a.toNat - p.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- The slotted path's post. -/
theorem post_slotted {env : HeapEnv} {L : Live} {R b n t : Nat} {st0 st : MallocngState}
    {rs0 rs : List (BitVec 64 × Nat)} {s0 s sF : State} {g : GroupDesc} {gPos idx req off : Nat}
    (hacct : MAcct L R b n t st0 rs0 s0) (hgrow : MGrow st0 st rs0 rs [] s0 s)
    (hsi : StateInvTrim st) (C : CL st g idx req off) (hEx : MExtraExcept st g.groupId)
    (hgp : st.groups[gPos]? = some g)
    (hB : MBody env L (claimSlot st gPos idx) rs [] s)
    (htz : TrimmedGroup g → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8)
    (hanl : AvailNotLazy s st) (hsc48 : g.sc < 48) (hreq : 1 ≤ req) (hcost : mallocPhysCost req ≤ b) (hn : 2 ≤ n) (ht : mapByteCost req ≤ t)
    (hmem : sF.mem = enM g.groupAddr g.stride idx req off s.mem) (hos : sF.os = s.os)
    (hph : sF.physMemAvail = s.physMemAvail) :
    MInvZ_v4 env (L ++ [(g.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) R
        (b - mallocPhysCost req) (n - mapCountCost req) (t - mapByteCost req)
        (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) req sF ∧
      FreshBlock env.others L sF.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) req := by
  have hcl := claim_eq (idx := idx) hgp (si_ids_T hsi)
  have hB' := hB
  rw [hcl] at hB'
  obtain ⟨hrep', hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ :=
    mbody_cl.1 hB'
  have hrep : MRep s (claimSlot st gPos idx) := hB.1
  have X : GF env st rs L g idx := ⟨hsi, hsep, habs, C.hg, C.hidx, C.hfree⟩
  have hl := X.reg_lt
  have hbd := X.F.bound
  have hGb : g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 := by omega
  have hrw : ∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c) := fun c hc =>
    Q812Rq.rw_top hrep' (top_cl.2 (X.top (regA_in ⟨c, hc, rfl⟩)))
  have hfit : 16 * off + 4 + req ≤ g.stride := by have := C.hfit; omega
  have hz : s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
    obtain ⟨h, hs⟩ := C.hfree
    have hgr := hrep'.2.2.2.1 _ (cl_mem C.hg)
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact C.hidx
    have := free_z hgr hidx' (h := h) (by simp only [clG_slots]; exact hs)
    rwa [clG_addr, clG_stride] at this
  have W := wrote_enM (m := s.mem) (G := g.groupAddr) (idx := idx) hfit hreq hrw
  have hrep2 := X.enM_mrep hgp hrep hrw hz hfit hreq
  -- the block
  have hpA : ∀ i, g.slotAddr idx + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 i =
      tA g.groupAddr g.stride idx (4 + 16 * off + i) := by
    intro i; rw [slot_tA rfl rfl, tA_add, tA_add, Nat.add_assoc]
  have hpT : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
      g.groupAddr.toNat + 12 + idx * g.stride + (4 + 16 * off) := by
    have := hpA 0
    rw [BitVec.add_zero] at this
    rw [this]; unfold tA; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hPv : PV s.mem sF.mem := fun a => by rw [hmem]; exact ⟨W.perm a, W.vm a⟩
  have hout : ∀ a, ¬ Q812Rq.InReg g idx a → sF.mem.read8 a = s.mem.read8 a :=
    fun a ha => by rw [hmem]; exact W.rd a (fun h => ha (regA_in h))
  have hblk : ∀ i, i < req → Q812Rq.InReg g idx
      (g.slotAddr idx + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 i) := fun i hi => by
    rw [hpA]; exact regA_in ⟨_, by omega, rfl⟩
  generalize hpdef : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = p at hpA hpT hblk ⊢
  have hbyte : ∀ a, InRange p req a → Q812Rq.InReg g idx a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := inR_off ha (by omega)
    exact hblk i hi
  have hreg1 : InMRegion st rs p := by
    have := hblk 0 hreq; rw [BitVec.add_zero] at this
    exact Or.inl (X.top this)
  have hreg2 : InMRegion st rs (p + BitVec.ofNat 64 (req - 1)) := Or.inl (X.top (hblk _ (by omega)))
  have hp16 := (hsep.1 _ hreg1).1
  have hp48 := (hsep.1 _ hreg2).2.1
  rw [toNat_add_ofNat _ _ (by omega)] at hp48
  have hbytes : ∀ a, InRange p req a → IsRw sF.mem a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => by
      have hr := hbyte a ha
      exact ⟨isRw_tr hPv (Q812Rq.rw_top hrep' (top_cl.2 (X.top hr))), X.live hr, (X.sep hr).1,
        (X.sep hr).2⟩
  have hga : g.groupAddr.toNat % 16 = 0 := (si_wf_T hsi g C.hg).2.2.2.2.1
  have hfresh : FreshBlock env.others L sF.mem p req := by
    refine ⟨fun h0 => by rw [h0] at hp16; simp at hp16, by omega, ?_, by omega, hbytes⟩
    have := stride16 g
    rw [hpT]
    have : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, this]; simp
    omega
  refine ⟨?_, hfresh⟩
  have hsiF := stateInv_cm C
  have hexF := mextra_cm C hEx
  have habsF : MAbs (cmS st g.groupId idx req off) (L ++ [(p, req)]) := by
    rw [← hpdef]; exact mabs_cm C habs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgrow
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
  have hlibc : ∀ a, InImage a → sF.mem.read8 a = s.mem.read8 a :=
    fun a ha => hout a (fun hr => (X.sep hr).2 ha)
  refine ⟨cmS st g.groupId idx req off, rs, hsiF, hexF, net_cm C hEx,
    mrep_congr hrep2 (by rw [hmem]) hos, msep_cm hsep, habsF, ?_, ?_, ?_, ?_, ?_, ?_,
    anl_vm (fun a => (hPv a).2) rfl rfl hanl, ?_⟩
  · -- HeapLive
    refine ⟨List.pairwise_append.2 ⟨hlive.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
    · intro e he f hf a hae haf
      rw [List.mem_singleton] at hf; subst hf
      exact X.live (hbyte a haf) ⟨e, he, hae⟩
    · intro e he
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · obtain ⟨h1, h2⟩ := hlive.2 e he
        exact ⟨h1, fun a ha => ⟨isRw_tr hPv (h2 a ha).1, (h2 a ha).2⟩⟩
      · exact ⟨show p.toNat + req ≤ 2 ^ 48 by omega, fun a ha => ⟨(hbytes a ha).1, (hbytes a ha).2.2⟩⟩
  · -- MStart
    intro h0
    have : (cmS st g.groupId idx req off).initDone = st.initDone := rfl
    omega
  · -- MAcct
    have hL := sum_cnt L
    have hL' := sum_cnt (L ++ [(p, req)])
    refine ⟨Bh, Nh, Th, I0, T0, ivs, ?_, ?_, ?_, ?_, a5, a6, ?_, a8, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
    · rw [hL']; simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [mapCountCost] at *; omega
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
    · rw [mPhys_cm, hph]
      have := mPhys_cl st g.groupId idx
      omega
    · intro a ha hs
      rw [(hPv a).1] at hs
      rcases g2 a hs with h0 | h1
      · rcases a7 a ha h0 with h | h
        · exact Or.inl h
        · exact Or.inr (reg_cm.2 (g3 a h))
      · exact Or.inr (reg_cm.2 h1)
    · show 101 * (st.metaAreas.length - 1) ≤ 24 * Nh + 48
      have hgc := ChachaPolyCt.ml2_groupCount _ _ hsiF hexF habsF
      rw [len_cm] at hgc
      simp only [List.length_append, List.length_cons, List.length_nil] at hgc
      simp only [mapCountCost] at hL a2
      by_cases hlt : st0.metaAreas.length < st.metaAreas.length
      · have := g6 hlt
        simp only [List.length_nil] at this
        omega
      · omega
  · -- libc + 3
    rw [hlibc _ (libc_image (by simp only [InRange, libcAddr]; bv_omega))]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc _ (libc_image (by
      have := libc_in j 48 (by omega)
      rw [add_ofNat_add] at this ⊢
      exact this)))]
    exact hl48
  · -- MExtra3
    refine ⟨manon_cm (fun x hx hm i hi => by
        rw [Q812X3.isAnon_congr (hPv _).2]; exact hanon x hx hm i hi),
      fun a h => by rw [(hPv a).1]; exact hom a h, hair,
      fun a h => by rw [(hPv a).1]; exact hrm a h, ?_⟩
    show 101 * st.metaAreas.length = (cmS st g.groupId idx req off).groups.length +
      st.freeMetaRing.length + st.availMetaCount
    rw [len_cm]; simp only [List.length_nil] at hcnt; omega
  · -- ZeroFresh
    have hold : ∀ x ∈ st.groups, ∀ j (hj : j < x.slots.length) aid o,
        x.slots[j] = .userAlloc aid req o → x.slotAddr j + BitVec.ofNat 64 (16 * o) = p → False := by
      intro x hx j hj aid o hs he
      have hm := mem_ub hx hj hs
      rw [he] at hm
      have hL := (List.Perm.mem_iff habs).2 hm
      have hb0 := hblk 0 hreq
      rw [BitVec.add_zero] at hb0
      exact X.live hb0 ⟨_, hL, show InRange p req p by unfold InRange; omega⟩
    intro y hy j hj aid o hs he hsc
    obtain ⟨x, hx, rfl⟩ := mem_cm hy
    by_cases hxg : x.groupId = g.groupId
    · have := C.eq hx hxg
      subst this
      simp only [cmG_self, List.getElem_set] at hs
      rw [cmG_self] at he hsc
      by_cases hjx : idx = j
      · subst hjx
        simp only [if_true, SlotStatus.userAlloc.injEq] at hs
        obtain ⟨-, -, rfl⟩ := hs
        have htr : TrimmedGroup x := by
          rcases hsc with h | h
          · simp only [MMAP_SC] at h; omega
          · exact h
        have hlast := htr.2.1
        have hidx0 : idx = 0 := by have := X.F.len; have := C.hidx; omega
        subst hidx0
        intro i hi
        rw [hpA i, hmem, rd_enM hGb hfit (by omega)]
        have hR : tRem x.stride req off = x.stride - 4 - 16 * off - req := rfl
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hmp := htr.2.2.1
        have hfp : fpLen x = x.mapPages * 4096 := by unfold fpLen; simp [hmp]
        have := htz htr (12 + 0 * x.stride + (4 + 16 * off + i)) (by omega) (by omega)
        unfold tA; exact this
      · rw [if_neg hjx] at hs
        exact (hold x hx j (by rw [cmG_len] at hj; exact hj) aid o hs (by
          rw [← he]; unfold GroupDesc.slotAddr GroupDesc.stride groupStride; rfl)).elim
    · simp only [cmG_ne hxg] at hs
      rw [cmG_ne hxg] at he
      exact (hold x hx j (by rw [cmG_ne hxg] at hj; exact hj) aid o hs he).elim

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the prologue, `0x100c75c`–`0x100c794`

`stp x29, x30, [sp, #-80]!` (at the entry stack pointer, `stpPre0`), the `size_overflows` test
(not taken: `req < 2^48`), the callee-saved stores `x19`–`x25` into the frame, `mov x20, x0`, and
the `MMAP_THRESHOLD` test: on to `0x100c798` (`req ≤ 131051`) or `0x100c93c`.

`pM`: the frame's nine words; `pM_rd`: read back; `pM_wrote`: only the frame is written;
`ML`: two runs' memories agree outside a set (kept by equal writes and by writes inside it).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store at a stack pointer at most the entry's. -/
theorem gM0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst0 hS hle hra o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- `stp x29, x30, [sp, #off]!` at the entry stack pointer. -/
theorem stpPre0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine gM0 hS hle hra o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

end

/-! ## The frame -/

/-- Word `i` of the frame at `B`. -/
def fa (B : BitVec 64) (i : Nat) : BitVec 64 := B + BitVec.ofNat 64 (8 * i)

/-- The frame's bytes. -/
def FW (B : BitVec 64) (a : BitVec 64) : Prop := ∃ c, c < 80 ∧ a = B + BitVec.ofNat 64 c

theorem fa_add (B : BitVec 64) (i d : Nat) : fa B i + BitVec.ofNat 64 d = B + BitVec.ofNat 64 (8 * i + d) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fa_inSet (B : BitVec 64) (i : Nat) (hi : i < 10) : Q772.InSet (FW B) (fa B i) 8 := by
  intro c hc
  exact ⟨8 * i + c, by omega, fa_add B i c⟩

theorem fa_rwN {m : Memory} {B : BitVec 64} (hW : ∀ c, c < 80 → IsRw m (B + BitVec.ofNat 64 c))
    (i : Nat) (hi : i < 10) : Q772.RwN m (fa B i) 8 := by
  intro c hc
  rw [fa_add]; exact hW _ (by omega)

theorem fa_shift (B : BitVec 64) (j d : Nat) (hd : j ≤ d) : fa B d = fa B j + BitVec.ofNat 64 (8 * (d - j)) := by
  rw [fa_add]; unfold fa; congr 2; omega

theorem fa_apart (B : BitVec 64) {i j : Nat} (hi : i < 10) (hj : j < 10) (hij : i ≠ j) :
    Q772.Apart (fa B i) 8 (fa B j) 8 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · refine Q812R3S.apartE _ _ (0#64 - BitVec.ofNat 64 (8 * (j - i))) ?_ ?_ ?_
    · rw [fa_shift B i j (by omega)]; bv_omega
    · rw [BitVec.toNat_sub]; simp; omega
    · rw [BitVec.toNat_sub]; simp; omega
  · refine Q812R3S.apartE _ _ (BitVec.ofNat 64 (8 * (i - j))) ?_ ?_ ?_
    · rw [fa_shift B j i (by omega)]; bv_omega
    · simp; omega
    · simp; omega

theorem rd_fa (m : Memory) (B : BitVec 64) {i j : Nat} (hi : i < 10) (hj : j < 10) (x : BitVec 64) :
    (m.write64 (fa B j) x).read64 (fa B i) = if i = j then x else m.read64 (fa B i) := by
  split
  · subst i; exact Q772.read64_write64_same _ _ _
  · rename_i h; exact Q772.read64_write64_apart _ _ _ _ (fa_apart B hi hj h)

/-- The frame the prologue writes. -/
def pM (u : State) (B : BitVec 64) : Memory :=
  ((((((((u.mem.write64 (fa B 0) (u.regs.read 29)).write64 (fa B 1) (u.regs.read 30)).write64 (fa B 2)
    (u.regs.read 19)).write64 (fa B 3) (u.regs.read 20)).write64 (fa B 4) (u.regs.read 21)).write64
    (fa B 5) (u.regs.read 22)).write64 (fa B 6) (u.regs.read 23)).write64 (fa B 7)
    (u.regs.read 24)).write64 (fa B 8) (u.regs.read 25)

/-- The registers after the prologue. -/
def pR (u : State) (B : BitVec 64) (req : Nat) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (fun j => u.regs.read j) 1#5 0x7fffffffffffeffe#64) 29#5 B) 20#5
    (BitVec.ofNat 64 req)) 0#5 0x1ffeb#64

theorem pM_rd (u : State) (B : BitVec 64) :
    (pM u B).read64 (fa B 0) = u.regs.read 29 ∧ (pM u B).read64 (fa B 1) = u.regs.read 30 ∧
    (pM u B).read64 (fa B 2) = u.regs.read 19 ∧ (pM u B).read64 (fa B 3) = u.regs.read 20 ∧
    (pM u B).read64 (fa B 4) = u.regs.read 21 ∧ (pM u B).read64 (fa B 5) = u.regs.read 22 ∧
    (pM u B).read64 (fa B 6) = u.regs.read 23 ∧ (pM u B).read64 (fa B 7) = u.regs.read 24 ∧
    (pM u B).read64 (fa B 8) = u.regs.read 25 := by
  unfold pM
  simp only [rd_fa _ B (show (0:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (4:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (5:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (6:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (7:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (8:Nat) < 10 by decide) (show (8:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (4:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (5:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (6:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (7:Nat) < 10 by decide) (show (7:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (4:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (5:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (6:Nat) < 10 by decide) (show (6:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (4:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (5:Nat) < 10 by decide) (show (5:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (4:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (4:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (4:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (4:Nat) < 10 by decide),
    rd_fa _ B (show (4:Nat) < 10 by decide) (show (4:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (3:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (3:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (3:Nat) < 10 by decide),
    rd_fa _ B (show (3:Nat) < 10 by decide) (show (3:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (2:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (2:Nat) < 10 by decide),
    rd_fa _ B (show (2:Nat) < 10 by decide) (show (2:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (1:Nat) < 10 by decide),
    rd_fa _ B (show (1:Nat) < 10 by decide) (show (1:Nat) < 10 by decide),
    rd_fa _ B (show (0:Nat) < 10 by decide) (show (0:Nat) < 10 by decide)]
  simp

/-- The prologue only writes its frame. -/
theorem pM_wrote {u : State} {B : BitVec 64} (hW : ∀ c, c < 80 → IsRw u.mem (B + BitVec.ofNat 64 c)) :
    Q772.Wrote (FW B) u.mem (pM u B) := by
  unfold pM
  have w0 := Q772.Wrote.w64 (u.regs.read 29) (fa_inSet B 0 (by decide)) (fa_rwN hW 0 (by decide))
  have w1 := w0.trans (Q772.Wrote.w64 (u.regs.read 30) (fa_inSet B 1 (by decide))
    (w0.rwN (fa_rwN hW 1 (by decide))))
  have w2 := w1.trans (Q772.Wrote.w64 (u.regs.read 19) (fa_inSet B 2 (by decide))
    (w1.rwN (fa_rwN hW 2 (by decide))))
  have w3 := w2.trans (Q772.Wrote.w64 (u.regs.read 20) (fa_inSet B 3 (by decide))
    (w2.rwN (fa_rwN hW 3 (by decide))))
  have w4 := w3.trans (Q772.Wrote.w64 (u.regs.read 21) (fa_inSet B 4 (by decide))
    (w3.rwN (fa_rwN hW 4 (by decide))))
  have w5 := w4.trans (Q772.Wrote.w64 (u.regs.read 22) (fa_inSet B 5 (by decide))
    (w4.rwN (fa_rwN hW 5 (by decide))))
  have w6 := w5.trans (Q772.Wrote.w64 (u.regs.read 23) (fa_inSet B 6 (by decide))
    (w5.rwN (fa_rwN hW 6 (by decide))))
  have w7 := w6.trans (Q772.Wrote.w64 (u.regs.read 24) (fa_inSet B 7 (by decide))
    (w6.rwN (fa_rwN hW 7 (by decide))))
  exact w7.trans (Q772.Wrote.w64 (u.regs.read 25) (fa_inSet B 8 (by decide))
    (w7.rwN (fa_rwN hW 8 (by decide))))

/-! ## Two runs' memories -/

/-- `m₁` and `m₂` agree outside `A`. -/
def ML (A : BitVec 64 → Prop) (m₁ m₂ : Memory) : Prop := ∀ a, ¬ A a → m₁.read8 a = m₂.read8 a

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w16 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 16) :
    ML A (m₁.write16 x v) (m₂.write16 x v) := by
  unfold Mem.write16; exact (h.w8 _ _).w8 _ _

theorem ML.w32 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 32) :
    ML A (m₁.write32 x v) (m₂.write32 x v) := by
  unfold Mem.write32; exact (((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 64) :
    ML A (m₁.write64 x v) (m₂.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

theorem ML.sized (h : ML A m₁ m₂) (sz : MemWidth) (x v : BitVec 64) :
    ML A (m₁.writeSized sz x v) (m₂.writeSized sz x v) := by
  cases sz
  · exact h.w8 _ _
  · exact h.w16 _ _
  · exact h.w32 _ _
  · exact h.w64 _ _

end

/-- The prologues of two runs agree outside their frame. -/
theorem pM_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ a, FW B a → A a) :
    ML A (pM u₁ B) (pM u₂ B) := by
  unfold pM
  have hs : ∀ i, i < 10 → Q772.InSet A (fa B i) 8 := fun i hi c hc => hA _ (fa_inSet B i hi c hc)
  exact ((((((((h.w64in (hs 0 (by decide)) _ _).w64in (hs 1 (by decide)) _ _).w64in (hs 2 (by decide)) _ _).w64in
    (hs 3 (by decide)) _ _).w64in (hs 4 (by decide)) _ _).w64in (hs 5 (by decide)) _ _).w64in
    (hs 6 (by decide)) _ _).w64in (hs 7 (by decide)) _ _).w64in (hs 8 (by decide)) _ _

/-! ## The prologue run -/

theorem fa_eqs (B : BitVec 64) :
    B = fa B 0 ∧ B + 8#64 = fa B 1 ∧ B + 0x10#64 = fa B 2 ∧ B + 0x10#64 + 8#64 = fa B 3 ∧
    B + 0x20#64 = fa B 4 ∧ B + 0x20#64 + 8#64 = fa B 5 ∧ B + 0x30#64 = fa B 6 ∧
    B + 0x30#64 + 8#64 = fa B 7 ∧ B + 0x40#64 = fa B 8 := by
  unfold fa
  refine ⟨?_, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩ <;> bv_omega

theorem proRun {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {SP0 : BitVec 64} {req : Nat}
    (hc : ∀ b, Q772.Code (s b).mem) (hr : ∀ b, (s b).status = .Running) (hd : ∀ b, (s b).dit = true)
    (hpc : ∀ b, (s b).pc = 0x100c75c#64) (hsp : ∀ b, (s b).sp = SP0)
    (hal : SP0.toNat % 16 = 0) (h80 : 80 ≤ SP0.toNat)
    (hra : ∀ b, (0x100c75c#64 : BitVec 64) ≠ (s b).regs.read 30)
    (h0 : ∀ b, (s b).regs.read 0#5 = BitVec.ofNat 64 req) (hreq : req < 2 ^ 48)
    (hW : ∀ b c, c < 80 → IsRw (s b).mem (SP0 + 0xffffffffffffffb0#64 + BitVec.ofNat 64 c))
    (H : ∀ T : Bool → State, (∀ b, SV (s b) (T b)
      (if req ≤ 131051 then 0x100c798#64 else 0x100c93c#64) (SP0 + 0xffffffffffffffb0#64)
      (pM (s b) (SP0 + 0xffffffffffffffb0#64)) (pR (s b) (SP0 + 0xffffffffffffffb0#64) req) none
      (s b).os) → TR k s T Q) :
    TR k s s Q := by
  have hS : ∀ b, SV (s b) (s b) 0x100c75c#64 SP0 (s b).mem (fun j => (s b).regs.read j) none (s b).os :=
    fun b => by
      have := sv_entry (s b) (hc b) (hr b) (hd b)
      rw [hpc b, hsp b] at this; exact this
  have hle : ∀ b, SP0.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  generalize hB : SP0 + 0xffffffffffffffb0#64 = B at hW H
  have hBn : B.toNat = SP0.toNat - 80 := by
    rw [← hB, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc SP0 80 h80 (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [hsp b]; omega
  have hal' : B.toNat % 16 = 0 := by omega
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := fa_eqs B
  have hw : ∀ b i, i < 10 → Q772.RwN (s b).mem (fa B i) 8 := fun b i hi => fa_rwN (hW b) i hi
  refine stpPre0 hS hle hra hal 0xb75c 0xffffffffffffffb0#64 0x100c760#64 rfl
    (fun b => by rw [hB, e0]; exact hw b 0 (by decide))
    (fun b => by rw [hB, e1]; exact hw b 1 (by decide)) (fun T hT => ?_)
  rw [hB] at hT
  refine stR hT hlt 0xb760 (.moveWide .W64 .MOVN (.gpr 1#5) 0x1001#16 0) 0x100c764#64 1
    (fun _ => 0xffffffffffffeffe#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb764 (.moveWide .W64 .MOVK (.gpr 1#5) 0x7fff#16 48) 0x100c768#64 1
    (fun _ => 0x7fffffffffffeffe#64) rfl (fun b => by simp [(hT' b).pc, (hT' b).regs])
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb768 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100c76c#64 29
    (fun _ => B) rfl
    (fun b => by rw [Q812W2.x_movsp]; simp [(hT b).sp, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xb76c (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100c770#64
    (fun _ => Q812C.fsub64 (BitVec.ofNat 64 req) 0x7fffffffffffeffe#64) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, Q812C.fsub64, h0 b]) (fun T hT => ?_)
  clear hT'
  refine sBc hT hlt 0xb770 .HI 0x1b4#64 0x100c774#64 rfl ?_ (fun T hT' => ?_)
  · unfold Q812C.fsub64; rw [Q812Re.c_hi64]
    have : ¬ (0x7fffffffffffeffe#64 : BitVec 64).toNat < (BitVec.ofNat 64 req).toNat := by
      simp; omega
    simp only [this, decide_false]; rfl
  clear hT
  refine stStp hT' hlt hal' 0xb774 19 20 0x10#64 0x100c778#64 rfl
    (fun b => by
      rw [e2]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 2 (by decide))))
    (fun b => by
      rw [e3]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 3 (by decide))))
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb778 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 0x100c77c#64 20
    (fun _ => BitVec.ofNat 64 req) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [h0 b]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb77c (.moveWide .W64 .MOVZ (.gpr 0#5) 0xffeb#16 0) 0x100c780#64 0
    (fun _ => 0xffeb#64) rfl (fun b => by simp [(hT' b).pc]) (fun T hT => ?_)
  clear hT'
  refine stStp hT hlt hal' 0xb780 21 22 0x20#64 0x100c784#64 rfl
    (fun b => by
      rw [e4]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (hw b 4 (by decide))))))
    (fun b => by
      rw [e5]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (hw b 5 (by decide))))))
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb784 (.moveWide .W64 .MOVK (.gpr 0#5) 0x0001#16 16) 0x100c788#64 0
    (fun _ => 0x1ffeb#64) rfl (fun b => by simp [(hT' b).pc, (hT' b).regs]) (fun T hT => ?_)
  clear hT'
  refine stF hT hlt 0xb788 (.addSubShift .W64 .SUBS .xzr (.gpr 20#5) (.gpr 0#5) .LSL 0) 0x100c78c#64
    (fun _ => Q812C.fsub64 (BitVec.ofNat 64 req) 0x1ffeb#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub64]) (fun T hT' => ?_)
  clear hT
  refine stStp hT' hlt hal' 0xb78c 23 24 0x30#64 0x100c790#64 rfl
    (fun b => by
      rw [e6]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 6 (by decide))))))))
    (fun b => by
      rw [e7]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (hw b 7 (by decide))))))))
    (fun T hT => ?_)
  clear hT'
  refine stStr hT hlt hal' 0xb790 25 0x40#64 0x100c794#64 rfl
    (fun b => by
      rw [e8]; exact Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _ (Q772.rwN_write64 _ _
        (Q772.rwN_write64 _ _ (hw b 8 (by decide)))))))))) (fun T hT' => ?_)
  clear hT
  refine sBc hT' hlt 0xb794 .HI 0x1a8#64 (if req ≤ 131051 then 0x100c798#64 else 0x100c93c#64) rfl ?_
    (fun T hT => H T (fun b => ((hT b).weak).cast rfl rfl ?_ (fun j => ?_)))
  · unfold Q812C.fsub64; rw [Q812Re.c_hi64]
    have e : (BitVec.ofNat 64 req).toNat = req := by simp; omega
    rw [e]
    by_cases h : req ≤ 131051
    · have : ¬ (0x1ffeb#64 : BitVec 64).toNat < req := by simp; omega
      simp only [this, decide_false, h, if_true]; rfl
    · have : (0x1ffeb#64 : BitVec 64).toNat < req := by simp; omega
      simp only [this, decide_true, h, if_true, if_false]; rfl
  · unfold pM; rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
    simp [upd]
  · unfold pR; simp only [upd]
    by_cases a0 : j = 0#5
    · simp [a0]
    by_cases a1 : j = 1#5
    · subst a1; simp
    simp [a0, a1]

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `size_to_class`, `0x100c798`–`0x100c820`

For `1 ≤ req ≤ 131051`: the small classes (`req + 3 ≤ 0x9f`: `sc = (req + 3) / 16`), otherwise the
de Bruijn lookup (table at `0x1000538`) and the two table compares (brute force over the
`8192` unit counts, `bfOk'`). The class `sc ≤ 47` has `req + 4 ≤ 16 * sizeClassUnits sc`; it is in
`w19` and `x21`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## Brute force -/

def bfOk' (u : Nat) : Bool :=
  decide (1 ≤ Q812Re.bfK u ∧ Q812Re.bfB u + 3 < 48 ∧ Q812Re.bfCls u ≤ 47 ∧
    u ≤ sizeClassUnits (Q812Re.bfCls u))

theorem bf_all' : (List.range 8192).all (fun u => decide (u < 11) || bfOk' u) = true := by
  decide +kernel

theorem bf_ok' (u : Nat) (h1 : 11 ≤ u) (h2 : u ≤ 8191) :
    1 ≤ Q812Re.bfK u ∧ Q812Re.bfB u + 3 < 48 ∧ Q812Re.bfCls u ≤ 47 ∧
      u ≤ sizeClassUnits (Q812Re.bfCls u) := by
  have := List.all_eq_true.1 bf_all' u (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · omega
  · simpa [bfOk'] using h

theorem deb_tab' : ∀ i, i < 32 → scriptElfAt (0x538 + i) = debruijn32Bytes.getD i 0#8 := by
  decide +kernel

theorem deb_read' {m : Memory} (h : Q812C.RoData m) {i : Nat} (hi : i < 32) :
    m.read8 (0x1000538#64 + BitVec.ofNat 64 i) = debruijn32Bytes.getD i 0#8 ∧
    m.canRead (0x1000538#64 + BitVec.ofNat 64 i) 1 = true := by
  have e : 0x1000538#64 + BitVec.ofNat 64 i = 0x1000000#64 + BitVec.ofNat 64 (0x538 + i) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]
  refine ⟨by rw [(h _ (by omega)).2.2, deb_tab' i hi], Q812C.canRead_of 1 _ (fun j hj => ?_)⟩
  have : j = 0 := by omega
  subst this
  simp only [BitVec.add_zero]
  exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_small : ∀ i, i < 10 → sizeClassUnits i = i + 1 := by decide

theorem sxtwV_small (c : Nat) (h : c < 2 ^ 31) : sxtwV (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
  unfold sxtwV
  have hb : (BitVec.ofNat 64 c)[31] = false := by
    have : (BitVec.ofNat 64 c).toNat < 2^31 := by simp; omega
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]; exact Nat.testBit_lt_two_pow this
  simp [evalBitfield]
  apply BitVec.eq_of_toNat_eq
  simp [hb]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem t_csel32 (u : State) (d n m : BitVec 5) (c : CondCode) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSEL (.gpr d) (.gpr n) (.gpr m) c) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (if ConditionHolds c u.pstate then x else y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]
  congr 1
  split
  · apply BitVec.eq_of_toNat_eq; simp
  · apply BitVec.eq_of_toNat_eq; simp

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {req : Nat}

/-- The continuation after `size_to_class`. -/
def ClsK (k : State → State) (s : Bool → State) (Q : (Bool → State) → Prop) (E : Bool → State)
    (SP : BitVec 64) (m : Bool → Memory) (v : Bool → BitVec 5 → BitVec 64) (O : Bool → LinuxOsState)
    (req : Nat) : Prop :=
  ∀ (T : Bool → State) (sc : Nat), sc ≤ 47 → req + 4 ≤ 16 * sizeClassUnits sc →
    (∀ b, ∃ w : BitVec 5 → BitVec 64, SV (E b) (T b) 0x100c820#64 SP (m b) w none (O b) ∧
      w 19#5 = BitVec.ofNat 64 sc ∧ w 21#5 = BitVec.ofNat 64 sc ∧
      ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 21#5 → w j = v b j) → TR k s T Q

theorem upd_keep (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5)
    (h : j ≠ d) : upd v d x j = v j := by
  simp [upd, h]

/-- `sxtw x21, w19` at `0x100c81c` and the end. -/
theorem clsEnd {sc : Nat} {v' : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c81c#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, v' b 19#5 = BitVec.ofNat 64 sc) (hsc : sc ≤ 47)
    (hk : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 21#5 → v' b j = v b j)
    (hfit : req + 4 ≤ 16 * sizeClassUnits sc)
    (H : ClsK k s Q E SP m v O req) : TR k s S Q := by
  refine stR hS hlt 0xb81c (.bitfield .W64 .SBFM (.gpr 21#5) (.gpr 19#5) 0 31) 0x100c820#64 21#5
    (fun _ => BitVec.ofNat 64 sc) rfl
    (fun b => by rw [x_sxtw _ 21#5 19#5 rfl rfl, (hS b).regs, h19 b, sxtwV_small sc (by omega), (hS b).pc]; rfl)
    (fun T hT => H T sc hsc hfit (fun b => ⟨_, (hT b).weak, ?_, by simp [upd], fun j h1 h2 => ?_⟩))
  · rw [upd_keep _ _ _ _ (by decide)]; exact h19 b
  · rw [upd_keep _ _ _ _ h2]; exact hk b j h1 h2

/-- The de Bruijn path, from `0x100c7a8` (`x19 = u - 1`). -/
theorem clsBig {u : Nat} {v' : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c7a8#64 SP (m b) (v' b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (hq : 11 ≤ u) (hq2 : u ≤ 8191) (h19 : ∀ b, v' b 19#5 = BitVec.ofNat 64 (u - 1))
    (hk : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 21#5 → v' b j = v b j)
    (hfit : req + 4 ≤ 16 * u)
    (H : ClsK k s Q E SP m v O req) : TR k s S Q := by
  obtain ⟨bk, bb, bc, bu⟩ := bf_ok' u hq hq2
  have x1 : BitVec.ofNat 64 u = BitVec.setWidth 64 (BitVec.ofNat 32 u) := Q812Re.sw64 u (by omega)
  refine stR hS hlt 0xb7a8 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x001#12 false) 0x100c7ac#64 1#5
    (fun _ => BitVec.ofNat 64 u) rfl (fun b => by
      simp [(hS b).regs, h19 b, (hS b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
  refine stR hT hlt 0xb7ac (.moveWide .W32 .MOVZ (.gpr 4#5) 0xe629#16 0) 0x100c7b0#64 4#5
    (fun _ => 0xe629#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7b0 (.moveWide .W32 .MOVK (.gpr 4#5) 0x076b#16 16) 0x100c7b4#64 4#5
    (fun _ => 0x076be629#64) rfl (fun b => by simp [(hT' b).pc, (hT' b).regs]) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb7b4 (.adr true (.gpr 3#5) 0xffffffffffff4000#64) 0x100c7b8#64 3#5
    (fun _ => 0x1000000#64) rfl (fun b => by
      rw [Q772.exec_adrp _ _ _ 0x100c7b4#64 0x1000000#64 rfl (hT b).pc (by decide), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7b8 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 1#5) 2 31) 0x100c7bc#64 0#5
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 u >>> 2)) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 0#5 1#5 2 (BitVec.ofNat 32 u) (by rw [(hT' b).regs]; simp [upd, x1])
        (by omega) rfl rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb7bc (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x538#12 false) 0x100c7c0#64 3#5
    (fun _ => 0x1000538#64) rfl (fun b => by
      simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7c0 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSR 1) 0x100c7c4#64 0#5
    (fun _ => BitVec.setWidth 64 ((BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1))) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 0#5 0#5 1#5 1 (BitVec.ofNat 32 u >>> 2) (BitVec.ofNat 32 u)
        (by rw [(hT' b).regs]; simp [upd]) (by rw [(hT' b).regs]; simp [upd, x1]) (by omega) rfl rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stJ hT hlt 0xb7c4 .nop 0x100c7c8#64 rfl (fun b => by rw [x_nop, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7c8 (.adr false (.gpr 2#5) 0xffffffffffff3d10#64) 0x100c7cc#64 2#5
    (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  generalize ha0 : (BitVec.ofNat 32 u >>> 2) ||| (BitVec.ofNat 32 u >>> 1) = a0 at hT
  refine stR hT hlt 0xb7cc (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 2) 0x100c7d0#64 0#5
    (fun _ => BitVec.setWidth 64 (a0 ||| a0 >>> 2)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 0#5 0#5 0#5 2 a0 a0 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  generalize ha1 : a0 ||| a0 >>> 2 = a1 at hT'
  refine stR hT' hlt 0xb7d0 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 4) 0x100c7d4#64 0#5
    (fun _ => BitVec.setWidth 64 (a1 ||| a1 >>> 4)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 0#5 0#5 0#5 4 a1 a1 (by rw [(hT' b).regs]; simp [upd])
        (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  generalize ha2 : a1 ||| a1 >>> 4 = a2 at hT
  refine stR hT hlt 0xb7d4 (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 0#5) .LSR 8) 0x100c7d8#64 0#5
    (fun _ => BitVec.setWidth 64 (a2 ||| a2 >>> 8)) rfl (fun b => by
      rw [Q812Re.t_orrLsr _ 0#5 0#5 0#5 8 a2 a2 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hsm3 : a2 ||| a2 >>> 8 = sizeClassBitSmear (BitVec.ofNat 32 u) := by
    rw [← ha2, ← ha1, ← ha0]; rfl
  rw [hsm3] at hT'
  generalize ha3 : sizeClassBitSmear (BitVec.ofNat 32 u) = a3 at hT'
  refine stR hT' hlt 0xb7d8 (.addSubImm .W32 .ADD (.gpr 5#5) (.gpr 0#5) 0x001#12 false) 0x100c7dc#64 5#5
    (fun _ => BitVec.setWidth 64 (a3 + 1#32)) rfl (fun b => by
      rw [Q812Re.t_add32 _ 5#5 0#5 _ a3 (by rw [(hT' b).regs]; simp [upd]) rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb7dc (.logicalShift .W32 .BIC (.gpr 0#5) (.gpr 5#5) (.gpr 0#5) .LSL 0) 0x100c7e0#64 0#5
    (fun _ => BitVec.setWidth 64 ((a3 + 1#32) &&& ~~~a3)) rfl (fun b => by
      rw [Q812Re.t_bic32 _ 0#5 5#5 0#5 (a3 + 1#32) a3 (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) rfl rfl rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  have hp2 : (a3 + 1#32) &&& ~~~a3 = sizeClassBitSmearP2 (BitVec.ofNat 32 u) := by
    rw [← ha3]; rfl
  rw [hp2] at hT'
  refine stR hT' hlt 0xb7e0 (.dataProc3 .W32 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .xzr) 0x100c7e4#64 0#5
    (fun _ => BitVec.setWidth 64 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)) rfl (fun b => by
      rw [Q812Re.t_madd32 _ 0#5 0#5 4#5 (sizeClassBitSmearP2 (BitVec.ofNat 32 u)) 0x076be629#32
        (by rw [(hT' b).regs]; simp [upd]) (by rw [(hT' b).regs]; simp [upd]) rfl rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb7e4 (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 27 31) 0x100c7e8#64 0#5
    (fun _ => BitVec.ofNat 64 (sizeClassDebruijnIdx (BitVec.ofNat 32 u))) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 0#5 0#5 27 (sizeClassBitSmearP2 (BitVec.ofNat 32 u) * 0x076be629#32)
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl, (hT b).pc, Q812Re.dbIdx_eq]; rfl)
    (fun T hT' => ?_)
  clear hT
  have hi32 := Q812Re.dbIdx_lt (BitVec.ofNat 32 u)
  generalize hI : sizeClassDebruijnIdx (BitVec.ofNat 32 u) = I at hi32 hT'
  have hK : Q812Re.bfK u = (debruijn32Bytes.getD I 0#8).toNat := by rw [Q812Re.bfK, hI]
  generalize hKK : Q812Re.bfK u = K at hK bk bb bc bu
  have hK31 : K < 32 := by rw [hK]; exact Q812Re.deb_lt I hi32
  refine sLd hT' hlt 0xb7e8 .W32 .B8 19#5 (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTW 0)
    (0x1000538#64 + BitVec.ofNat 64 I) (fun _ => BitVec.ofNat 64 K) rfl
    (fun b => by
      simp [(hT' b).regs, upd]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (deb_read' (hro b) hi32).2)
    (fun b => by simp [(deb_read' (hro b) hi32).1]; apply BitVec.eq_of_toNat_eq; simp [hK]) (fun T hT => ?_)
  clear hT'
  have hB : Q812Re.bfB u = (K - 1) * 4 := by rw [Q812Re.bfB, hKK]
  rw [hB] at bb
  refine stR hT hlt 0xb7ec (.addSubImm .W32 .SUB (.gpr 19#5) (.gpr 19#5) 0x001#12 false) 0x100c7f0#64 19#5
    (fun _ => BitVec.ofNat 64 (K - 1)) rfl (fun b => by
      rw [Q812Re.t_sub32n _ 19#5 19#5 _ K 1 (by rw [(hT b).regs]; simp [upd]) (by omega) (by omega) rfl rfl rfl,
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7f0 (.bitfield .W32 .UBFM (.gpr 19#5) (.gpr 19#5) 30 29) 0x100c7f4#64 19#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4)) rfl (fun b => by
      rw [Q812Re.t_lsl2n _ 19#5 19#5 (K - 1) (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb7f4 (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 19#5) 0x001#12 false) 0x100c7f8#64 3#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4 + 1)) rfl (fun b => by
      rw [Q812Re.t_add32n _ 3#5 19#5 _ ((K - 1) * 4) 1 (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl rfl,
        (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7f8 (.addSubImm .W32 .ADD (.gpr 0#5) (.gpr 19#5) 0x002#12 false) 0x100c7fc#64 0#5
    (fun _ => BitVec.ofNat 64 ((K - 1) * 4 + 2)) rfl (fun b => by
      rw [Q812Re.t_add32n _ 0#5 19#5 _ ((K - 1) * 4) 2 (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl,
        (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  have hU1 := Q812Re.units_le ((K - 1) * 4 + 1) (by omega)
  refine sLd hT hlt 0xb7fc .W32 .H16 3#5 (.RegOffset (.gpr 2#5) (.gpr 3#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * ((K - 1) * 4 + 1)))
    (fun _ => BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))) rfl
    (fun b => by
      simp [(hT b).regs, upd, Q812Re.sx_small _ (show (K - 1) * 4 + 1 < 2 ^ 31 by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) (show (K - 1) * 4 + 1 < 48 by omega)).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xb800 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 3#5) .LSL 0) 0x100c804#64
    (fun _ => Q812C.fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1)))) rfl
    (fun b => by simp [(hT' b).regs, upd, (hT' b).pc, Q812C.fsub64]) (fun T hT => ?_)
  clear hT'
  have e1 : (BitVec.ofNat 64 u).toNat = u := by simp; omega
  have e2 : (BitVec.ofNat 64 (sizeClassUnits ((K - 1) * 4 + 1))).toNat = sizeClassUnits ((K - 1) * 4 + 1) := by
    simp; omega
  have hC : Q812Re.bfC u = if sizeClassUnits ((K - 1) * 4 + 1) < u then (K - 1) * 4 + 2 else (K - 1) * 4 := by
    rw [Q812Re.bfC, hB]
  have hCl : Q812Re.bfC u < 48 := by rw [hC]; split <;> omega
  refine stR hT hlt 0xb804 (.condSelect .W32 .CSEL (.gpr 19#5) (.gpr 0#5) (.gpr 19#5) .HI) 0x100c808#64 19#5
    (fun _ => BitVec.ofNat 64 (Q812Re.bfC u)) rfl (fun b => by
      rw [t_csel32 _ 19#5 0#5 19#5 .HI (BitVec.ofNat 32 ((K - 1) * 4 + 2)) (BitVec.ofNat 32 ((K - 1) * 4))
        (by rw [(hT b).regs]; simp [upd]; exact Q812Re.sw64 _ (by omega))
        (by rw [(hT b).regs]; simp [upd]; exact Q812Re.sw64 _ (by omega)) rfl rfl rfl, (hT b).pc]
      have hc : ConditionHolds .HI (T b).pstate = decide (sizeClassUnits ((K - 1) * 4 + 1) < u) := by
        rw [(hT b).fl _ rfl]; unfold Q812C.fsub64; rw [Q812Re.c_hi64, e1, e2]
      rw [hc, hC]
      by_cases hh : sizeClassUnits ((K - 1) * 4 + 1) < u
      · simp only [hh, decide_true, if_true]; congr 2; exact (Q812Re.sw64 _ (by omega)).symm
      · simp only [hh, decide_false, if_false]; congr 2
        exact (Q812Re.sw64 _ (by omega)).symm) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb808 (.bitfield .W64 .SBFM (.gpr 21#5) (.gpr 19#5) 0 31) 0x100c80c#64 21#5
    (fun _ => BitVec.ofNat 64 (Q812Re.bfC u)) rfl
    (fun b => by
      have h19' : (T b).regs.read 19#5 = BitVec.ofNat 64 (Q812Re.bfC u) := by rw [(hT' b).regs]; simp [upd]
      rw [x_sxtw _ 21#5 19#5 rfl rfl, h19', sxtwV_small _ (by omega), (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  have hU2 := Q812Re.units_le (Q812Re.bfC u) hCl
  refine sLd hT hlt 0xb80c .W32 .H16 0#5 (.RegOffset (.gpr 2#5) (.gpr 19#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * Q812Re.bfC u))
    (fun _ => BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u))) rfl
    (fun b => by
      simp [(hT b).regs, upd, Q812Re.sx_small _ (show Q812Re.bfC u < 2 ^ 31 by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) hCl).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) hCl).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xb810 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) 0x100c814#64
    (fun _ => Q812C.fsub64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u)))) rfl
    (fun b => by simp [(hT' b).regs, upd, (hT' b).pc, Q812C.fsub64]) (fun T hT => ?_)
  clear hT'
  have e3 : (BitVec.ofNat 64 (sizeClassUnits (Q812Re.bfC u))).toNat = sizeClassUnits (Q812Re.bfC u) := by
    simp; omega
  have hCls : Q812Re.bfCls u = if u ≤ sizeClassUnits (Q812Re.bfC u) then Q812Re.bfC u else Q812Re.bfC u + 1 := by
    rw [Q812Re.bfCls]
  by_cases hle : u ≤ sizeClassUnits (Q812Re.bfC u)
  · rw [if_pos hle] at hCls
    refine sBc hT hlt 0xb814 .LS 0xc#64 0x100c820#64 rfl ?_ (fun T hT' => ?_)
    · unfold Q812C.fsub64; rw [Q812Re.c_ls64, e1, e3]; simp [hle]
    refine H T (Q812Re.bfC u) (by omega) (by rw [← hCls]; omega)
      (fun b => ⟨_, (hT' b).weak, by simp [upd], by simp [upd], fun j h1 h2 => ?_⟩)
    have : j ≠ 19#5 := by rintro rfl; simp at h1
    have : j ≠ 0#5 := by rintro rfl; simp at h1
    have : j ≠ 1#5 := by rintro rfl; simp at h1
    have : j ≠ 2#5 := by rintro rfl; simp at h1
    have : j ≠ 3#5 := by rintro rfl; simp at h1
    have : j ≠ 4#5 := by rintro rfl; simp at h1
    have : j ≠ 5#5 := by rintro rfl; simp at h1
    simp [upd, *]
  · rw [if_neg hle] at hCls
    refine sBc hT hlt 0xb814 .LS 0xc#64 0x100c818#64 rfl ?_ (fun T hT' => ?_)
    · unfold Q812C.fsub64; rw [Q812Re.c_ls64, e1, e3]; simp [hle]
    clear hT
    refine stR hT' hlt 0xb818 (.addSubImm .W32 .ADD (.gpr 19#5) (.gpr 19#5) 0x001#12 false) 0x100c81c#64 19#5
      (fun _ => BitVec.ofNat 64 (Q812Re.bfC u + 1)) rfl (fun b => by
        rw [Q812Re.t_add32n _ 19#5 19#5 _ (Q812Re.bfC u) 1 (by rw [(hT' b).regs]; simp [upd]) (by omega) rfl rfl rfl,
          (hT' b).pc]; rfl) (fun T hT => ?_)
    refine clsEnd hT hlt (sc := Q812Re.bfC u + 1) (fun b => by simp [upd]) (by omega) (fun b j h1 h2 => ?_)
      (by rw [← hCls]; omega) H
    have : j ≠ 19#5 := by rintro rfl; simp at h1
    have : j ≠ 0#5 := by rintro rfl; simp at h1
    have : j ≠ 1#5 := by rintro rfl; simp at h1
    have : j ≠ 2#5 := by rintro rfl; simp at h1
    have : j ≠ 3#5 := by rintro rfl; simp at h1
    have : j ≠ 4#5 := by rintro rfl; simp at h1
    have : j ≠ 5#5 := by rintro rfl; simp at h1
    simp [upd, *]

/-- `size_to_class(req)` from `0x100c798`. -/
theorem clsM
    (hS : ∀ b, SV (E b) (S b) 0x100c798#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hro : ∀ b, Q812C.RoData (m b))
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 req) (hreq : req ≤ 131051)
    (H : ClsK k s Q E SP m v O req) : TR k s S Q := by
  refine stR hS hlt 0xb798 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 20#5) 0x003#12 false) 0x100c79c#64 19#5
    (fun _ => BitVec.ofNat 64 (req + 3)) rfl (fun b => by
      simp [(hS b).regs, h20 b, (hS b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega) (fun T hT => ?_)
  refine stF hT hlt 0xb79c (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0x09f#12 false) 0x100c7a0#64
    (fun _ => Q812C.fsub64 (BitVec.ofNat 64 (req + 3)) 0x9f#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub64]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb7a0 (.bitfield .W64 .UBFM (.gpr 19#5) (.gpr 19#5) 4 63) 0x100c7a4#64 19#5
    (fun _ => BitVec.ofNat 64 ((req + 3) / 16)) rfl (fun b => by
      simp (config := {decide := true}) [(hT' b).regs, (hT' b).pc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega) (fun T hT => ?_)
  clear hT'
  have e1 : (BitVec.ofNat 64 (req + 3)).toNat = req + 3 := by simp; omega
  have hk : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 21#5 →
      upd (upd (v b) 19#5 (BitVec.ofNat 64 (req + 3))) 19#5 (BitVec.ofNat 64 ((req + 3) / 16)) j = v b j :=
      fun b j h1 h2 => by
    have : j ≠ 19#5 := by rintro rfl; simp at h1
    simp [upd, this]
  by_cases hsm : req + 3 ≤ 0x9f
  · refine sBc hT hlt 0xb7a4 .LS 0x78#64 0x100c81c#64 rfl ?_ (fun T hT' => ?_)
    · unfold Q812C.fsub64; rw [Q812Re.c_ls64, e1]; simp; omega
    exact clsEnd hT' hlt (sc := (req + 3) / 16) (fun b => by simp [upd]) (by omega) hk
      (by rw [units_small _ (by omega)]; omega) H
  · refine sBc hT hlt 0xb7a4 .LS 0x78#64 0x100c7a8#64 rfl ?_ (fun T hT' => ?_)
    · unfold Q812C.fsub64; rw [Q812Re.c_ls64, e1]; simp; omega
    exact clsBig (u := (req + 3) / 16 + 1) hT' hlt hro (by omega) (by omega)
      (fun b => by simp [upd]) hk (by omega) H

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the lock test and the class choice, `0x100c820`–`0x100c8ac`

`need_locks` (`libc + 3`) is zero; `x24 = __malloc_lock`, `x25 = 0x1011000`; `x22` the active head
`meta` of the class. When no group is active, a small even class may move to the next coarse class
(`sc | 1`, by the usage counts). Then on to the inline claim at `0x100c8b0` (a head `meta`), or to
`alloc_slot` at `0x100ca50`. The values read (`AH`, `UB`, `AV`, `FM`) are the same in both runs.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The registers kept to the claim: `x24`, `x25` set; `x20`, `x23`, `x26`–`x31` the caller's. -/
def KR (v : Bool → BitVec 5 → BitVec 64) (b : Bool) (w : BitVec 5 → BitVec 64) : Prop :=
  w 24#5 = mallocLockAddr ∧ w 25#5 = 0x1011000#64 ∧
    ∀ j : BitVec 5, (j = 20#5 ∨ j = 23#5 ∨ 26 ≤ j.toNat) → w j = v b j

theorem KR.upd {v : Bool → BitVec 5 → BitVec 64} {b : Bool} {w : BitVec 5 → BitVec 64}
    (h : KR v b w) (d : BitVec 5) (hd : d.toNat < 20 ∨ d = 21#5 ∨ d = 22#5) (x : BitVec 64) :
    KR v b (upd w d x) := by
  have n24 : (24#5 : BitVec 5) ≠ d := by rintro rfl; simp at hd
  have n25 : (25#5 : BitVec 5) ≠ d := by rintro rfl; simp at hd
  refine ⟨by simp [Q812C.upd, n24, h.1], by simp [Q812C.upd, n25, h.2.1], fun j hj => ?_⟩
  have : j ≠ d := by
    rintro rfl
    rcases hj with rfl | rfl | hj
    · simp at hd
    · simp at hd
    · rcases hd with hd | rfl | rfl <;> first | omega | simp at hj
  simp [Q812C.upd, this]; exact h.2.2 j hj

/-- The allocator values the class choice reads. -/
structure MX (m : Bool → Memory) (AH UB : Nat → BitVec 64) (AV FM : Nat → BitVec 32) : Prop where
  l3 : ∀ b, (m b).read8 (libcAddr + 3#64) = 0#8
  l3r : ∀ b, (m b).canRead (libcAddr + 3#64) 1 = true
  ah : ∀ b c, c < 48 → U64At (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * c)) (AH c)
  ub : ∀ b c, c < 48 → U64At (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * c)) (UB c)
  av : ∀ b c, c < 48 → AH c ≠ 0#64 → U32At (m b) (AH c + 0x18#64) (AV c)
  fm : ∀ b c, c < 48 → AH c ≠ 0#64 → U32At (m b) (AH c + 0x1c#64) (FM c)

/-- The two continuations: the inline claim and `alloc_slot`. -/
def CK (k : State → State) (s : Bool → State) (Q : (Bool → State) → Prop) (E : Bool → State)
    (SP : BitVec 64) (m : Bool → Memory) (v : Bool → BitVec 5 → BitVec 64) (O : Bool → LinuxOsState)
    (req : Nat) (AH : Nat → BitVec 64) : Prop :=
  (∀ (T : Bool → State) (sc : Nat), sc < 48 → req + 4 ≤ 16 * sizeClassUnits sc → AH sc ≠ 0#64 →
    (∀ b, ∃ w : BitVec 5 → BitVec 64, SV (E b) (T b) 0x100c8b0#64 SP (m b) w none (O b) ∧
      w 19#5 = BitVec.ofNat 64 sc ∧ w 22#5 = AH sc ∧ KR v b w) → TR k s T Q) ∧
  (∀ (T : Bool → State) (sc : Nat), sc < 48 → req + 4 ≤ 16 * sizeClassUnits sc →
    (∀ b, ∃ w : BitVec 5 → BitVec 64, SV (E b) (T b) 0x100ca50#64 SP (m b) w none (O b) ∧
      w 19#5 = BitVec.ofNat 64 sc ∧ KR v b w) → TR k s T Q)

theorem units_mono : ∀ c, c < 47 → sizeClassUnits c ≤ sizeClassUnits (c + 1) := by decide

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {req : Nat}
    {AH UB : Nat → BitVec 64} {AV FM : Nat → BitVec 32}

/-- `0x100c820`–`0x100c844`: the lock test, `x24`, `x25`, and `x22 = AH sc`. -/
theorem lockRun {sc : Nat} (hS : ∀ b, SV (E b) (S b) 0x100c820#64 SP (m b) (v b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (M : MX m AH UB AV FM)
    (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c848#64 SP (m b) w none (O b) ∧ w 1#5 = mallocCtxAddr ∧
      w 22#5 = AH sc ∧ w 21#5 = BitVec.ofNat 64 sc ∧ w 19#5 = v b 19#5 ∧
      w 24#5 = mallocLockAddr ∧ w 25#5 = 0x1011000#64 ∧
      ∀ j : BitVec 5, (j = 20#5 ∨ j = 23#5 ∨ 26 ≤ j.toNat) → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stJ hS hlt 0xb820 .nop 0x100c824#64 rfl (fun b => by rw [x_nop, (hS b).pc]; rfl) (fun T hT => ?_)
  refine stR hT hlt 0xb824 (.adr false (.gpr 0#5) 0x4754#64) 0x100c828#64 0#5
    (fun _ => libcAddr) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb828 (.adr true (.gpr 24#5) 0x5000#64) 0x100c82c#64 24#5
    (fun _ => mallocLockAddr) rfl (fun b => by
      rw [Q772.exec_adrp _ _ _ 0x100c828#64 mallocLockAddr rfl (hT' b).pc (by decide), (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xb82c .W32 .B8 0#5 (.Offset (.gpr 0#5) 3#64) (libcAddr + 3#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT b).regs]) (fun b => M.l3r b) (fun b => by simp [M.l3 b]) (fun T hT' => ?_)
  clear hT
  refine stF hT' hlt 0xb830 (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) 0x100c834#64
    (fun _ => { n := false, z := true, c := false, v := false }) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc]) (fun T hT => ?_)
  clear hT'
  refine sBc hT hlt 0xb834 .NE 0x210#64 0x100c838#64 rfl (by simp) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb838 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 21#5) 0x00a#12 false) 0x100c83c#64 0#5
    (fun _ => BitVec.ofNat 64 (sc + 10)) rfl (fun b => by
      simp [(hT' b).regs, h21 b, (hT' b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb83c (.adr true (.gpr 25#5) 0x5000#64) 0x100c840#64 25#5
    (fun _ => 0x1011000#64) rfl (fun b => by
      rw [Q772.exec_adrp _ _ _ 0x100c83c#64 0x1011000#64 rfl (hT b).pc (by decide), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb840 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 25#5) 0x218#12 false) 0x100c844#64 1#5
    (fun _ => mallocCtxAddr) rfl (fun b => by
      simp [(hT' b).regs, (hT' b).pc, Q812W2.addWC_add]; rfl) (fun T hT => ?_)
  clear hT'
  have hu := fun b => Q812C.u64_read (M.ah b sc hsc)
  refine sLd hT hlt 0xb844 .W64 .X64 22#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (fun _ => AH sc) rfl
    (fun b => by
      simp [(hT b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hu b).2) (fun b => by simp [(hu b).1]) (fun T hT' => ?_)
  clear hT
  refine H T (fun b => ⟨_, ((hT' b).weak).cast (by decide) rfl rfl (fun _ => rfl), by simp, by simp, by simp [h21 b], by simp, by simp, by simp,
    fun j hj => ?_⟩)
  have : j ≠ 22#5 := by rcases hj with rfl | rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have : j ≠ 1#5 := by rcases hj with rfl | rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have : j ≠ 25#5 := by rcases hj with rfl | rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have : j ≠ 0#5 := by rcases hj with rfl | rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have : j ≠ 24#5 := by rcases hj with rfl | rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  simp [*]

end

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {req : Nat}
    {AH UB : Nat → BitVec 64} {AV FM : Nat → BitVec 32}

/-- `cbz x22` at `0x100c8ac`. -/
theorem choiceEnd {sc : Nat} {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c8ac#64 SP (m b) (w b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc) (h22 : ∀ b, w b 22#5 = AH sc)
    (hkr : ∀ b, KR v b (w b)) (hsc : sc < 48) (hfit : req + 4 ≤ 16 * sizeClassUnits sc)
    (H : CK k s Q E SP m v O req AH) : TR k s S Q := by
  by_cases h0 : AH sc = 0#64
  · refine stJ hS hlt 0xb8ac (.cbz .W64 false (.gpr 22#5) 0x1a4#64) 0x100ca50#64 rfl
      (fun b => by simp [(hS b).regs, (hS b).pc, h22 b, h0]) (fun T hT => ?_)
    exact H.2 T sc hsc hfit (fun b => ⟨_, (hT b).weak, h19 b, hkr b⟩)
  · refine stJ hS hlt 0xb8ac (.cbz .W64 false (.gpr 22#5) 0x1a4#64) 0x100c8b0#64 rfl
      (fun b => by simp [(hS b).regs, (hS b).pc, h22 b, h0]) (fun T hT => ?_)
    exact H.1 T sc hsc hfit h0 (fun b => ⟨_, (hT b).weak, h19 b, h22 b, hkr b⟩)

theorem orr1 : ∀ c, c < 48 → c % 2 = 0 →
    BitVec.setWidth 64 (BitVec.ofNat 32 c) ||| 1#64 = BitVec.ofNat 64 (c + 1) := by
  decide

theorem sw_ne {x : BitVec 32} (hx : x ≠ 0#32) : BitVec.setWidth 64 x ≠ 0#64 := by
  intro h; apply hx; apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp at this; simp; omega

/-- The coarse class, from `0x100c870` (`sc` even, `4 ≤ sc ≤ 31`). -/
theorem choiceOdd {sc : Nat} {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c870#64 SP (m b) (w b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (M : MX m AH UB AV FM)
    (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc) (h1 : ∀ b, w b 1#5 = mallocCtxAddr)
    (hkr : ∀ b, KR v b (w b)) (hsc : sc ≤ 31) (hev : sc % 2 = 0)
    (hfit : req + 4 ≤ 16 * sizeClassUnits sc)
    (H : CK k s Q E SP m v O req AH) : TR k s S Q := by
  have hfit' : req + 4 ≤ 16 * sizeClassUnits (sc + 1) := by
    have := units_mono sc (by omega); omega
  refine stR hS hlt 0xb870 (.logicalImm .W32 .ORR (.gpr 2#5) (.gpr 19#5) 0x0000000100000001#64) 0x100c874#64 2#5
    (fun _ => BitVec.ofNat 64 (sc + 1)) rfl (fun b => by
      simp [(hS b).regs, h19 b, (hS b).pc, orr1 sc (by omega) hev]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
  refine stR hT hlt 0xb874 (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 2#5) 0 31) 0x100c878#64 0#5
    (fun _ => BitVec.ofNat 64 (sc + 1)) rfl
    (fun b => by
      have e : (T b).regs.read 2#5 = BitVec.ofNat 64 (sc + 1) := by rw [(hT b).regs]; simp
      rw [x_sxtw _ 0#5 2#5 rfl rfl, e, sxtwV_small _ (by omega), (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb878 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x00a#12 false) 0x100c87c#64 3#5
    (fun _ => BitVec.ofNat 64 (sc + 1 + 10)) rfl (fun b => by
      simp [(hT' b).regs, (hT' b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb87c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x03a#12 false) 0x100c880#64 0#5
    (fun _ => BitVec.ofNat 64 (sc + 1 + 58)) rfl (fun b => by
      simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T hT' => ?_)
  clear hT
  have hu := fun b => Q812C.u64_read (M.ah b (sc + 1) (by omega))
  refine sLd hT' hlt 0xb880 .W64 .X64 22#5 (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * (sc + 1))) (fun _ => AH (sc + 1)) rfl
    (fun b => by
      simp [(hT' b).regs, h1 b, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hu b).2) (fun b => by simp [(hu b).1]) (fun T hT => ?_)
  clear hT'
  have hv := fun b => Q812C.u64_read (M.ub b (sc + 1) (by omega))
  refine sLd hT hlt 0xb884 .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * (sc + 1))) (fun _ => UB (sc + 1)) rfl
    (fun b => by
      simp [(hT b).regs, h1 b, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hv b).2) (fun b => by simp [(hv b).1]) (fun T hT' => ?_)
  clear hT
  -- the usage test, from `0x100c89c` or `0x100c8a0` with `x0 = U`
  have K : ∀ (T : Bool → State) (X : BitVec 64) (U : BitVec 64) (w' : Bool → BitVec 5 → BitVec 64),
      (X = 0x100c89c#64 ∨ X = 0x100c8a0#64) →
      (∀ b, SV (E b) (T b) X SP (m b) (w' b) none (O b)) →
      (∀ b, w' b 0#5 = UB (sc + 1)) → (∀ b, w' b 19#5 = BitVec.ofNat 64 sc) →
      (∀ b, w' b 2#5 = BitVec.ofNat 64 (sc + 1)) → (∀ b, w' b 22#5 = AH (sc + 1)) →
      (∀ b, KR v b (w' b)) →
      (X = 0x100c8a0#64 → U = UB (sc + 1)) → (X = 0x100c89c#64 → U = UB (sc + 1) + 3#64) →
      TR k s T Q := by
    intro T X U w' hX hT h0 h19' h2 h22 hk hU1 hU2
    have G : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100c8a0#64 SP (m b)
        (upd (w' b) 0#5 U) none (O b)) → TR k s T Q := by
      intro T hT
      refine stF hT hlt 0xb8a0 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0x00c#12 false) 0x100c8a4#64
        (fun _ => Q812C.fsub64 U 12#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub64]) (fun T hT' => ?_)
      by_cases hhi : 12 < U.toNat
      · refine sBc hT' hlt 0xb8a4 .HI 0x1ac#64 0x100ca50#64 rfl
          (by unfold Q812C.fsub64; rw [Q812Re.c_hi64]; simp [hhi]) (fun T hT => ?_)
        exact H.2 T sc (by omega) hfit (fun b => ⟨_, (hT b).weak, by simp [h19' b],
          (hk b).upd 0#5 (by decide) _⟩)
      · refine sBc hT' hlt 0xb8a4 .HI 0x1ac#64 0x100c8a8#64 rfl
          (by unfold Q812C.fsub64; rw [Q812Re.c_hi64]; simp [hhi]) (fun T hT => ?_)
        refine stR hT hlt 0xb8a8 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) 0x100c8ac#64 19#5
          (fun _ => BitVec.ofNat 64 (sc + 1)) rfl (fun b => by
            simp [(hT b).regs, h2 b, (hT b).pc]
            congr 1; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
        exact choiceEnd hT' hlt (fun b => by simp) (fun b => by simp [h22 b])
          (fun b => ((hk b).upd 0#5 (by decide) _).upd 19#5 (by decide) _) (by omega) hfit' H
    rcases hX with rfl | rfl
    · refine stR hT hlt 0xb89c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x003#12 false) 0x100c8a0#64 0#5
        (fun _ => U) rfl (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, h0 b, hU2 rfl]) G
    · exact G T (fun b => (hT b).cast rfl rfl rfl (fun j => by
        simp only [Q812C.upd]; split
        · rename_i e; subst e; rw [h0 b, hU1 rfl]
        · rfl))
  by_cases hz : AH (sc + 1) = 0#64
  · refine stJ hT' hlt 0xb888 (.cbz .W64 false (.gpr 22#5) 0x14#64) 0x100c89c#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, hz]) (fun T hT => ?_)
    exact K T _ (UB (sc + 1) + 3#64) _ (Or.inl rfl) (fun b => (hT b).weak) (fun b => by simp) (fun b => by simp [h19 b])
      (fun b => by simp) (fun b => by simp)
      (fun b => ((((hkr b).upd 2#5 (by decide) _).upd 0#5 (by decide) _).upd 3#5 (by decide) _ |>.upd 0#5
        (by decide) _ |>.upd 22#5 (by decide) _ |>.upd 0#5 (by decide) _))
      (fun h => absurd h (by decide)) (fun _ => rfl)
  · refine stJ hT' hlt 0xb888 (.cbz .W64 false (.gpr 22#5) 0x14#64) 0x100c88c#64 rfl
      (fun b => by simp [(hT' b).regs, (hT' b).pc, hz]) (fun T hT => ?_)
    clear hT'
    have ha := fun b => Q812C.u32_read (M.av b (sc + 1) (by omega) hz)
    refine sLd hT hlt 0xb88c .W32 .W32 1#5 (.Offset (.gpr 22#5) 0x18#64) (AH (sc + 1) + 0x18#64)
      (fun _ => BitVec.setWidth 64 (AV (sc + 1))) rfl
      (fun b => by simp [(hT b).regs]) (fun b => (ha b).2) (fun b => by simp [(ha b).1]) (fun T hT' => ?_)
    clear hT
    have kr1 : ∀ b, KR v b (upd (upd (upd (upd (upd (upd (upd (w b) 2#5 (BitVec.ofNat 64 (sc + 1))) 0#5
        (BitVec.ofNat 64 (sc + 1))) 3#5 (BitVec.ofNat 64 (sc + 1 + 10))) 0#5 (BitVec.ofNat 64 (sc + 1 + 58)))
        22#5 (AH (sc + 1))) 0#5 (UB (sc + 1))) 1#5 (BitVec.setWidth 64 (AV (sc + 1)))) := fun b =>
      ((((hkr b).upd 2#5 (by decide) _).upd 0#5 (by decide) _).upd 3#5 (by decide) _ |>.upd 0#5
        (by decide) _ |>.upd 22#5 (by decide) _ |>.upd 0#5 (by decide) _ |>.upd 1#5 (by decide) _)
    by_cases hav : AV (sc + 1) = 0#32
    · refine stJ hT' hlt 0xb890 (.cbz .W32 true (.gpr 1#5) 0x10#64) 0x100c894#64 rfl
        (fun b => by simp [(hT' b).regs, (hT' b).pc, hav]) (fun T hT => ?_)
      clear hT'
      have hf := fun b => Q812C.u32_read (M.fm b (sc + 1) (by omega) hz)
      refine sLd hT hlt 0xb894 .W32 .W32 1#5 (.Offset (.gpr 22#5) 0x1c#64) (AH (sc + 1) + 0x1c#64)
        (fun _ => BitVec.setWidth 64 (FM (sc + 1))) rfl
        (fun b => by simp [(hT b).regs]) (fun b => (hf b).2) (fun b => by simp [(hf b).1]) (fun T hT' => ?_)
      clear hT
      by_cases hfm : FM (sc + 1) = 0#32
      · refine stJ hT' hlt 0xb898 (.cbz .W32 true (.gpr 1#5) 0x8#64) 0x100c89c#64 rfl
          (fun b => by simp [(hT' b).regs, (hT' b).pc, hfm]) (fun T hT => ?_)
        exact K T _ (UB (sc + 1) + 3#64) _ (Or.inl rfl) (fun b => (hT b).weak) (fun b => by simp) (fun b => by simp [h19 b])
          (fun b => by simp) (fun b => by simp) (fun b => (kr1 b).upd 1#5 (by decide) _)
          (fun h => absurd h (by decide)) (fun _ => rfl)
      · refine stJ hT' hlt 0xb898 (.cbz .W32 true (.gpr 1#5) 0x8#64) 0x100c8a0#64 rfl
          (fun b => by simp [(hT' b).regs, (hT' b).pc, hfm, sw_ne hfm]) (fun T hT => ?_)
        exact K T _ (UB (sc + 1)) _ (Or.inr rfl) (fun b => (hT b).weak) (fun b => by simp) (fun b => by simp [h19 b])
          (fun b => by simp) (fun b => by simp) (fun b => (kr1 b).upd 1#5 (by decide) _)
          (fun _ => rfl) (fun h => absurd h (by decide))
    · refine stJ hT' hlt 0xb890 (.cbz .W32 true (.gpr 1#5) 0x10#64) 0x100c8a0#64 rfl
        (fun b => by simp [(hT' b).regs, (hT' b).pc, hav, sw_ne hav]) (fun T hT => ?_)
      exact K T _ (UB (sc + 1)) _ (Or.inr rfl) (fun b => (hT b).weak) (fun b => by simp) (fun b => by simp [h19 b])
        (fun b => by simp) (fun b => by simp) kr1
        (fun _ => rfl) (fun h => absurd h (by decide))

theorem bit0_odd : ∀ c, c < 48 → c % 2 = 1 → (BitVec.ofNat 64 c)[0] = true := by decide
theorem bit0_even : ∀ c, c < 48 → c % 2 = 0 → (BitVec.ofNat 64 c)[0] = false := by decide

theorem le_b4 : ConditionHolds .LE (PState.ofBits4 4#4) = true := by decide
theorem eq_b4 : ConditionHolds .EQ (PState.ofBits4 4#4) = true := by decide

/-- The class choice from `0x100c848`. -/
theorem choiceRun {sc : Nat} {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c848#64 SP (m b) (w b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (M : MX m AH UB AV FM)
    (h1 : ∀ b, w b 1#5 = mallocCtxAddr) (h22 : ∀ b, w b 22#5 = AH sc)
    (h21 : ∀ b, w b 21#5 = BitVec.ofNat 64 sc) (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc)
    (hkr : ∀ b, KR v b (w b)) (hsc : sc < 48) (hfit : req + 4 ≤ 16 * sizeClassUnits sc)
    (H : CK k s Q E SP m v O req AH) : TR k s S Q := by
  have hs31 : (BitVec.ofNat 64 sc).toNat < 2 ^ 31 := by simp; omega
  have e : (BitVec.ofNat 64 sc).toNat = sc := by simp; omega
  refine stF hS hlt 0xb848 (.addSubImm .W64 .SUBS .xzr (.gpr 22#5) 0#12 false) 0x100c84c#64
    (fun _ => Q812C.fsub64 (AH sc) 0#64) rfl
    (fun b => by simp [(hS b).regs, (hS b).pc, Q812C.fsub64, h22 b]) (fun T hT => ?_)
  by_cases hA : AH sc = 0#64
  · refine stF hT hlt 0xb84c (.condCompareImm .W32 true (.gpr 19#5) 3#5 4#4 .EQ) 0x100c850#64
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 sc) 3#64) rfl
      (fun b => by
        have hc : ConditionHolds .EQ (T b).pstate = true := by
          rw [(hT b).fl _ rfl, Q812C.c_eq64]; simp [hA]
        simp only [execInstPure, execCondCompare, hc, if_true]
        simp [(hT b).regs, (hT b).pc, Q812C.fsub32, h19 b]) (fun T hT' => ?_)
    clear hT
    by_cases h3 : sc ≤ 3
    · refine sBc hT' hlt 0xb850 .LE 0x5c#64 0x100c8ac#64 rfl
        (by rw [Q812C.c_le32 (BitVec.ofNat 64 sc) 3#64 hs31 (by decide), e]; simp; omega) (fun T hT => ?_)
      exact choiceEnd (fun b => (hT b).weak) hlt h19 h22 hkr hsc hfit H
    refine sBc hT' hlt 0xb850 .LE 0x5c#64 0x100c854#64 rfl
      (by rw [Q812C.c_le32 (BitVec.ofNat 64 sc) 3#64 hs31 (by decide), e]; simp; omega) (fun T hT => ?_)
    clear hT'
    refine stF hT hlt 0xb854 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 0x01f#12 false) 0x100c858#64
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 sc) 31#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub32, h19 b]) (fun T hT' => ?_)
    clear hT
    have HA : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100ca50#64 SP (m b) (w b) none (O b)) →
        TR k s T Q := fun T hT => H.2 T sc hsc hfit (fun b => ⟨_, hT b, h19 b, hkr b⟩)
    by_cases h31 : sc ≤ 31
    · refine stF hT' hlt 0xb858 (.condCompareImm .W32 true (.gpr 19#5) 6#5 4#4 .LE) 0x100c85c#64
        (fun _ => Q812C.fsub32 (BitVec.ofNat 64 sc) 6#64) rfl
        (fun b => by
          have hc : ConditionHolds .LE (T b).pstate = true := by
            rw [(hT' b).fl _ rfl, Q812C.c_le32 (BitVec.ofNat 64 sc) 31#64 hs31 (by decide), e]; simp; omega
          simp only [execInstPure, execCondCompare, hc, if_true]
          simp [(hT' b).regs, (hT' b).pc, Q812C.fsub32, h19 b]) (fun T hT => ?_)
      clear hT'
      by_cases h6 : sc = 6
      · refine sBc hT hlt 0xb85c .EQ 0x1f4#64 0x100ca50#64 rfl
          (by simp only [ConditionHolds, Q812C.fsub32_z (BitVec.ofNat 64 sc) 6#64 hs31 (by decide), e]; simp; omega)
          (fun T hT' => HA T (fun b => (hT' b).weak))
      refine sBc hT hlt 0xb85c .EQ 0x1f4#64 0x100c860#64 rfl
        (by simp only [ConditionHolds, Q812C.fsub32_z (BitVec.ofNat 64 sc) 6#64 hs31 (by decide), e]; simp; omega) (fun T hT' => ?_)
      clear hT
      by_cases hodd : sc % 2 = 1
      · refine stJ hT' hlt 0xb860 (.tbz .W32 true (.gpr 19#5) 0 0x1f0#64) 0x100ca50#64 rfl
          (fun b => by
            have : (BitVec.ofNat 64 sc)[0] = true := bit0_odd sc hsc hodd
            simp [(hT' b).regs, (hT' b).pc, h19 b, this]) (fun T hT => HA T (fun b => (hT b).weak))
      refine stJ hT' hlt 0xb860 (.tbz .W32 true (.gpr 19#5) 0 0x1f0#64) 0x100c864#64 rfl
        (fun b => by
          have : (BitVec.ofNat 64 sc)[0] = false := bit0_even sc hsc (by omega)
          simp [(hT' b).regs, (hT' b).pc, h19 b, this]) (fun T hT => ?_)
      clear hT'
      refine stR hT hlt 0xb864 (.addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 0x03a#12 false) 0x100c868#64 21#5
        (fun _ => BitVec.ofNat 64 (sc + 58)) rfl (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, h21 b]
          congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T hT' => ?_)
      clear hT
      have hv := fun b => Q812C.u64_read (M.ub b sc hsc)
      refine sLd hT' hlt 0xb868 .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 21#5) .UXTX 3)
        (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (fun _ => UB sc) rfl
        (fun b => by
          simp [(hT' b).regs, h1 b, mallocCtxAddr]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
        (fun b => (hv b).2) (fun b => by simp [(hv b).1]) (fun T hT => ?_)
      clear hT'
      have kr2 : ∀ b, KR v b (upd (upd (w b) 21#5 (BitVec.ofNat 64 (sc + 58))) 0#5 (UB sc)) := fun b =>
        ((hkr b).upd 21#5 (by decide) _).upd 0#5 (by decide) _
      by_cases hu : UB sc = 0#64
      · refine stJ hT hlt 0xb86c (.cbz .W64 true (.gpr 0#5) 0x1e4#64) 0x100c870#64 rfl
          (fun b => by simp [(hT b).regs, (hT b).pc, hu]) (fun T hT' => ?_)
        exact choiceOdd hT' hlt M (fun b => by simp [h19 b]) (fun b => by simp [h1 b]) kr2 h31 (by omega)
          hfit H
      · refine stJ hT hlt 0xb86c (.cbz .W64 true (.gpr 0#5) 0x1e4#64) 0x100ca50#64 rfl
          (fun b => by simp [(hT b).regs, (hT b).pc, hu]) (fun T hT' => ?_)
        exact H.2 T sc hsc hfit (fun b => ⟨_, (hT' b).weak, by simp [h19 b], kr2 b⟩)
    · refine stF hT' hlt 0xb858 (.condCompareImm .W32 true (.gpr 19#5) 6#5 4#4 .LE) 0x100c85c#64
        (fun _ => PState.ofBits4 4#4) rfl
        (fun b => by
          have hc : ConditionHolds .LE (T b).pstate = false := by
            rw [(hT' b).fl _ rfl, Q812C.c_le32 (BitVec.ofNat 64 sc) 31#64 hs31 (by decide), e]; simp; omega
          simp only [execInstPure, execCondCompare, hc]
          simp [(hT' b).pc]) (fun T hT => ?_)
      exact sBc hT hlt 0xb85c .EQ 0x1f4#64 0x100ca50#64 rfl (by rw [eq_b4]; rfl)
        (fun T hT' => HA T (fun b => (hT' b).weak))
  · refine stF hT hlt 0xb84c (.condCompareImm .W32 true (.gpr 19#5) 3#5 4#4 .EQ) 0x100c850#64
      (fun _ => PState.ofBits4 4#4) rfl
      (fun b => by
        have hc : ConditionHolds .EQ (T b).pstate = false := by
          rw [(hT b).fl _ rfl, Q812C.c_eq64]; simp [hA]
        simp only [execInstPure, execCondCompare, hc]
        simp [(hT b).pc]) (fun T hT' => ?_)
    refine sBc hT' hlt 0xb850 .LE 0x5c#64 0x100c8ac#64 rfl (by rw [le_b4]; rfl) (fun T hT => ?_)
    exact choiceEnd (fun b => (hT b).weak) hlt h19 h22 hkr hsc hfit H

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the lowest set bit of `avail_mask`

`-mask & mask` is `1 << ctz32Pure mask` with that bit set (`lsb_ctz`, ported from the upstream
`Pure/SizeClass.lean`), and clearing it is subtracting it (`sub_lsb`).
-/

open Arm64 ChachaPolyCt Mng

set_option linter.unusedVariables false

namespace Q812CI

theorem odd_shift_aux {mask : BitVec 32} (hne : mask ≠ 0#32) :
    ∀ (fuel : Nat) (n : Nat), n + fuel = 32 →
      (∀ j, j < n → mask.getLsbD j = false) →
      ∃ k : Nat, k < 32 ∧ mask.getLsbD k = true ∧
        ∃ m : BitVec 32, m.getLsbD 0 = true ∧ mask = m <<< k
  | 0, n, hsum, hzero => by
    exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hzero i (by omega)]
    simp
  | fuel + 1, n, hsum, hzero => by
    have hlt : n < 32 := by omega
    by_cases hb : mask.getLsbD n = true
    · refine ⟨n, hlt, hb, mask >>> n, ?_, ?_⟩
      · simp [hb]
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_shiftLeft]
        by_cases hin : i < n
        · simp [hin, hzero i hin]
        · have hi32 : decide (i < 32) = true := decide_eq_true hi
          simp only [hin, decide_false, Bool.not_false, hi32, Bool.true_and,
            BitVec.getLsbD_ushiftRight]
          congr 1
          omega
    · have hbf : mask.getLsbD n = false := Bool.eq_false_iff.mpr hb
      exact odd_shift_aux hne fuel (n + 1) (by omega) fun j hjn1 => by
        by_cases hjn : j < n
        · exact hzero j hjn
        · have : j = n := by omega
          subst this; exact hbf

theorem one32_succ (j : Nat) : (1#32 : BitVec 32).getLsbD (j + 1) = false := by
  by_cases hj : j + 1 < 32
  · simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ≤ 2 ^ (j + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem shl1_and_one (x : BitVec 32) : (x <<< 1) &&& 1#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i with
  | zero => simp
  | succ j => simp [one32_succ j]

theorem lsb_odd {m : BitVec 32} (hm : m.getLsbD 0 = true) :
    (0#32 - m) &&& m = 1#32 := by
  have hm_or : m = ((m >>> 1) <<< 1) ||| 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        one32_succ j, hj1, Bool.or_false]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      congr 1
      omega
  have hnot : ~~~m = (~~~(m >>> 1)) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simp [hm]
    | succ j =>
      have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj1]
      have hlt : ¬ (j + 1 < 1) := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
        decide_eq_true (show j + 1 - 1 < 32 by omega)]
      congr 1; congr 1; omega
  have hneg : 0#32 - m = ~~~m + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_not]
    have hlt : m.toNat < 2 ^ 32 := m.isLt
    omega
  rw [hneg, hnot, BitVec.add_eq_or_of_and_eq_zero _ _ (shl1_and_one _)]
  conv => lhs; rhs; rw [hm_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ j =>
    have hj1 : decide (j + 1 < 32) = true := decide_eq_true hi
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, one32_succ j, hj1]

theorem shl_mul_one (x : BitVec 32) (k : Nat) : x <<< k = x * (1#32 <<< k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod]
  simp

theorem neg_shl (m : BitVec 32) (k : Nat) : 0#32 - (m <<< k) = (0#32 - m) <<< k := by
  let p := 1#32 <<< k
  rw [shl_mul_one m k, shl_mul_one (0#32 - m) k]
  have hsum : (0#32 - m) * p + m * p = 0#32 := by
    rw [← BitVec.add_mul]
    have hz : (0#32 - m) + m = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt : m.toNat < 2 ^ 32 := m.isLt
      omega
    rw [hz, BitVec.zero_mul]
  calc
    0#32 - m * p = ((0#32 - m) * p + m * p) - m * p := by rw [hsum]
    _ = (0#32 - m) * p := BitVec.add_sub_cancel _ _

theorem ctz_pow2 {k : Nat} (hk : k < 32) : ctz32Pure (1#32 <<< k) = k := by
  have hfin : ∀ j : Fin 32, ctz32Pure (1#32 <<< j.val) = j.val := by decide
  exact hfin ⟨k, hk⟩

/-- The lowest set bit. -/
theorem lsb_ctz {mask : BitVec 32} (hne : mask ≠ 0#32) :
    (0#32 - mask) &&& mask = 1#32 <<< ctz32Pure mask ∧ mask.getLsbD (ctz32Pure mask) = true ∧
      ctz32Pure mask < 32 := by
  obtain ⟨k, hk, hbit, m, hm0, hmask⟩ :=
    odd_shift_aux hne 32 0 rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
  have hlsb : (0#32 - mask) &&& mask = 1#32 <<< k := by
    rw [hmask, neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hm0]
  have hctz : ctz32Pure mask = k := by
    unfold ctz32Pure ctz32DebruijnIdx
    rw [hlsb]
    have hp := ctz_pow2 hk
    unfold ctz32Pure ctz32DebruijnIdx at hp
    have h1 : (0#32 - (1#32 <<< k)) &&& (1#32 <<< k) = 1#32 <<< k := by
      have hod : (1#32 : BitVec 32).getLsbD 0 = true := rfl
      rw [neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hod]
    rw [h1] at hp
    exact hp
  rw [hctz]
  exact ⟨hlsb, hbit, hk⟩

/-- The de Bruijn index of a single bit, and the table's entry there. -/
theorem deb_pow2 : ∀ k, k < 32 → (((1#32 <<< k) * 0x076be629#32) >>> 27).toNat < 32 ∧
    (debruijn32Bytes.getD (((1#32 <<< k) * 0x076be629#32) >>> 27).toNat 0#8).toNat = k := by
  decide

theorem bit1 {i j : Nat} (hi : i < 32) (hj : j < 32) : (1#32 <<< i).getLsbD j = decide (j = i) := by
  have : ∀ a b : Fin 32, (1#32 <<< a.val).getLsbD b.val = decide (b.val = a.val) := by decide
  exact this ⟨i, hi⟩ ⟨j, hj⟩

/-- Clearing a set bit is subtracting it. -/
theorem sub_bit {x : BitVec 32} {i : Nat} (hi : i < 32) (h : x.getLsbD i = true) :
    x - 1#32 <<< i = x &&& ~~~(1#32 <<< i) := by
  have hand : (x &&& ~~~(1#32 <<< i)) &&& (1#32 <<< i) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, bit1 hi hj, BitVec.getLsbD_zero, hj,
      decide_true, Bool.true_and]
    cases decide (j = i) <;> simp
  have hor : (x &&& ~~~(1#32 <<< i)) ||| (1#32 <<< i) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, bit1 hi hj, hj,
      decide_true, Bool.true_and]
    by_cases e : j = i
    · subst e; simp [h]
    · simp [e]
  have := BitVec.add_eq_or_of_and_eq_zero _ _ hand
  rw [hor] at this
  have e2 := congrArg (· - 1#32 <<< i) this
  simp only [BitVec.add_sub_cancel] at e2
  exact e2.symm

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the epilogue and the stride from the flags word

`epiM`: `0x100cb90`–`0x100cba4`, the restores of `x19`–`x25`, `x29`, `x30` from the frame and the
`ret`. `tStride_pack`: the tail's stride computation from `packMetaFlags` is `groupStride`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The registers after the epilogue. -/
def eR (m : Memory) (B Y : BitVec 64) (u : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd (upd u 19#5 (m.read64 (fa B 2))) 20#5 (m.read64 (fa B 3)))
    21#5 (m.read64 (fa B 4))) 22#5 (m.read64 (fa B 5))) 23#5 (m.read64 (fa B 6))) 24#5
    (m.read64 (fa B 7))) 25#5 (m.read64 (fa B 8))) 29#5 (m.read64 (fa B 0))) 30#5 Y

theorem eR_lo (m : Memory) (B Y : BitVec 64) (u : BitVec 5 → BitVec 64) (j : BitVec 5)
    (hj : j.toNat < 19) : eR m B Y u j = u j := by
  have : ∀ d : BitVec 5, 19 ≤ d.toNat → j ≠ d := fun d hd h => by rw [h] at hj; omega
  unfold eR
  simp only [upd, if_neg (this 30#5 (by decide)), if_neg (this 29#5 (by decide)),
    if_neg (this 25#5 (by decide)), if_neg (this 24#5 (by decide)), if_neg (this 23#5 (by decide)),
    if_neg (this 22#5 (by decide)), if_neg (this 21#5 (by decide)), if_neg (this 20#5 (by decide)),
    if_neg (this 19#5 (by decide))]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {m : Bool → Memory} {u : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- The epilogue and the return to `Y`. -/
theorem epiM {B SP Y : BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100cb90#64 B (m b) (u b) none (O b))
    (hB : B + 0x50#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100cba4#64 ≠ (s b).regs.read 30)
    (hr : ∀ b i, i < 10 → Q772.RwN (m b) (fa B i) 8)
    (hY : ∀ b, (m b).read64 (fa B 1) = Y)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (eR (m b) B Y (u b)) none (O b)) →
      TR k s T Q) :
    TR k s S Q := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := fa_eqs B
  refine stLdp hS hlt hal 0xbb90 19#5 20#5 0x10#64 0x100cb94#64 rfl
    (fun b => by rw [e2]; exact hr b 2 (by omega)) (fun b => by rw [e3]; exact hr b 3 (by omega))
    (fun T hT => ?_)
  refine stLdp hT hlt hal 0xbb94 21#5 22#5 0x20#64 0x100cb98#64 rfl
    (fun b => by rw [e4]; exact hr b 4 (by omega)) (fun b => by rw [e5]; exact hr b 5 (by omega))
    (fun T hT' => ?_)
  clear hT
  refine stLdp hT' hlt hal 0xbb98 23#5 24#5 0x30#64 0x100cb9c#64 rfl
    (fun b => by rw [e6]; exact hr b 6 (by omega)) (fun b => by rw [e7]; exact hr b 7 (by omega))
    (fun T hT => ?_)
  clear hT'
  refine stLdrSp hT hlt hal 0xbb9c 25#5 0x40#64 0x100cba0#64 rfl
    (fun b => by rw [e8]; exact hr b 8 (by omega)) (fun T hT' => ?_)
  clear hT
  refine stLdpPost hT' hlt hal 0xbba0 0x50#64 0x100cba4#64 rfl
    (fun b => by have := hr b 0 (by omega); rwa [← e0] at this)
    (fun b => by rw [e1]; exact hr b 1 (by omega)) (fun T hT => ?_)
  clear hT'
  rw [hB] at hT
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine gst0 hT hle hra 0xbba4 (.ret (.gpr 30#5)) [] (fun b => { T b with pc := Y }) rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [upd]; rw [e1, hY b])
    (fun b => Q812W2.e_nil _ _ _ (hT b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT b
  refine ⟨rfl, h.sp, h.mem, fun j => ?_, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩
  show (T b).regs.read j = _
  rw [h.regs j]
  unfold eR
  rw [e3, e2, e5, e4, e7, e6, e8, e1, hY b,
    show (m b).read64 B = (m b).read64 (fa B 0) by rw [← e0]]
  rfl

end

/-! ## The stride -/

theorem tSc_pack {li sc mp : Nat} (hli : li < 32) (hsc : sc < 64) (hmp : mp < 2 ^ 52) :
    tSc (packMetaFlags li true sc mp) = sc := by
  unfold tSc; rw [Q812C.toNat_pack _ _ _ hmp]; omega

theorem tStride_pack {li sc mp : Nat} (hli : li < 32) (hsc : sc < 64) (hmp : mp < 2 ^ 52)
    (h : sc < 48 ∨ (li = 0 ∧ 0 < mp)) :
    tStride (packMetaFlags li true sc mp) (BitVec.ofNat 16 (sizeClassUnits sc)) =
      groupStride sc li mp := by
  have hp := Q812C.toNat_pack li sc mp hmp
  have hu : sizeClassUnits sc < 2 ^ 16 := by
    have : ∀ c, c < 64 → sizeClassUnits c < 2 ^ 16 := by decide
    exact this sc hsc
  unfold tStride groupStride sizeClassStride UNIT
  rw [hp]
  by_cases h1 : li % 32 ≠ 0 ∨ mp = 0
  · rw [if_pos (by
      rcases h1 with h1 | h1
      · left; omega
      · right; omega)]
    have : sc < 48 := by
      rcases h with h | ⟨h2, h3⟩
      · exact h
      · omega
    rw [if_pos this, if_neg (by
      rcases h1 with h1 | h1
      · simp; omega
      · simp; omega)]
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hu]
  · rw [if_neg (by omega)]
    have e1 : li = 0 := by omega
    have e2 : 0 < mp := by omega
    have : (li + 32 + sc % 64 * 64 + mp * 4096) / 4096 = mp := by omega
    rw [show li % 32 + 32 + sc % 64 * 64 + mp * 4096 = li + 32 + sc % 64 * 64 + mp * 4096 by omega,
      this]
    split
    · rw [if_pos (by simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] <;> omega)]
    · rfl

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim, `0x100c8b0`–`0x100c8f4`

`avail_mask` of the active head `meta` is read; if zero, on to `alloc_slot` at `0x100ca50`; else
its lowest set bit `i = ctz32Pure avail` is cleared in memory, `x25` becomes the context, `w19` the
context's counter, `x21 = x23 = i` (the de Bruijn table), and on to `0x100c8f8`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem t_negW (u : State) (d m : BitVec 5) (y : BitVec 32)
    (hy : u.regs.read m = BitVec.setWidth 64 y) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (0#32 - y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, hm, hy, Q812Re.awc32_res]

theorem t_subW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x - y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, hn, hm, hx, hy, Q812Re.awc32_res]

theorem t_andW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .AND (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]

/-- The flags of a 32-bit `ands`. -/
def fand (r : BitVec 32) : PState := { n := r.msb, z := r == 0#32 }

theorem t_andsW (u : State) (d n m : BitVec 5) (x y : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hy : u.regs.read m = BitVec.setWidth 64 y)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ANDS (.gpr d) (.gpr n) (.gpr m) .LSL 0) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x &&& y)), pstate := (fand (x &&& y)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64, CpuState.setPState, fand,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hm, hx, hy]

theorem wS32 (m : Memory) (a : BitVec 64) (x : BitVec 32) :
    m.writeSized .W32 a (BitVec.setWidth 64 x) = m.write32 a x := by
  simp [Mem.writeSized]

/-- The memory after the claim. -/
def clM (m : Memory) (MT : BitVec 64) (AV : BitVec 32) : Memory :=
  m.write32 (MT + 0x18#64) (AV &&& ~~~(1#32 <<< ctz32Pure AV))

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState} {req : Nat}

theorem inlineRun {sc : Nat} {MT : BitVec 64} {AV Cn : BitVec 32} {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100c8b0#64 SP (m b) (w b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc) (h22 : ∀ b, w b 22#5 = MT) (hkr : ∀ b, KR v b (w b))
    (hav : ∀ b, U32At (m b) (MT + 0x18#64) AV)
    (hctr : AV ≠ 0#32 → ∀ b, U32At (clM (m b) MT AV) (mallocCtxAddr + 0xc#64) Cn)
    (hro : AV ≠ 0#32 → ∀ b, Q812C.RoData (clM (m b) MT AV))
    (hcode : ∀ b, Q772.Code (clM (m b) MT AV))
    (HA : AV = 0#32 → ∀ T : Bool → State, (∀ b, ∃ w' : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100ca50#64 SP (m b) w' none (O b) ∧
      w' 19#5 = BitVec.ofNat 64 sc ∧ KR v b w') → TR k s T Q)
    (H : AV ≠ 0#32 → ∀ T : Bool → State, (∀ b, ∃ w' : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c8f8#64 SP (clM (m b) MT AV) w' none (O b) ∧
      w' 19#5 = BitVec.setWidth 64 Cn ∧ w' 21#5 = BitVec.ofNat 64 (ctz32Pure AV) ∧
      w' 22#5 = MT ∧ w' 23#5 = BitVec.ofNat 64 (ctz32Pure AV) ∧ w' 24#5 = mallocLockAddr ∧
      ∀ j : BitVec 5, (j = 20#5 ∨ 26 ≤ j.toNat) → w' j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have ha := fun b => Q812C.u32_read (hav b)
  refine sLd hS hlt 0xb8b0 .W32 .W32 1#5 (.Offset (.gpr 22#5) 0x18#64) (MT + 0x18#64)
    (fun _ => BitVec.setWidth 64 AV) rfl
    (fun b => by simp [(hS b).regs, h22 b]) (fun b => (ha b).2) (fun b => by simp [(ha b).1])
    (fun T hT => ?_)
  refine stR hT hlt 0xb8b4 (.addSubShift .W32 .SUB (.gpr 2#5) .xzr (.gpr 1#5) .LSL 0) 0x100c8b8#64 2#5
    (fun _ => BitVec.setWidth 64 (0#32 - AV)) rfl (fun b => by
      rw [t_negW _ 2#5 1#5 AV (by rw [(hT b).regs]; simp [upd]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  refine stRF hT' hlt 0xb8b8 (.logicalShift .W32 .ANDS (.gpr 2#5) (.gpr 2#5) (.gpr 1#5) .LSL 0)
    0x100c8bc#64 2#5 (fun _ => BitVec.setWidth 64 ((0#32 - AV) &&& AV))
    (fun _ => fand ((0#32 - AV) &&& AV)) rfl (fun b => by
      rw [t_andsW _ 2#5 2#5 1#5 (0#32 - AV) AV (by rw [(hT' b).regs]; simp [upd])
        (by rw [(hT' b).regs]; simp [upd]) rfl rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  have kr1 : ∀ b, KR v b (upd (upd (upd (w b) 1#5 (BitVec.setWidth 64 AV)) 2#5
      (BitVec.setWidth 64 (0#32 - AV))) 2#5 (BitVec.setWidth 64 ((0#32 - AV) &&& AV))) := fun b =>
    (((hkr b).upd 1#5 (by decide) _).upd 2#5 (by decide) _).upd 2#5 (by decide) _
  by_cases h0 : AV = 0#32
  · refine sBc hT hlt 0xb8bc .EQ 0x194#64 0x100ca50#64 rfl (by simp [fand, h0]) (fun T hT' => ?_)
    exact HA h0 T (fun b => ⟨_, (hT' b).weak, by simp [h19 b], kr1 b⟩)
  obtain ⟨hlsb, hbit, hi32⟩ := lsb_ctz h0
  generalize hi : ctz32Pure AV = i at hlsb hbit hi32 H
  have hLB : (1#32 <<< i : BitVec 32) ≠ 0#32 := by
    intro hz
    have := congrArg (fun x : BitVec 32 => x.getLsbD i) hz
    simp [bit1 hi32 hi32] at this
  have hneg : (0#32 - (1#32 <<< i)) &&& (1#32 <<< i) = 1#32 <<< i := by
    have hod : (1#32 : BitVec 32).getLsbD 0 = true := rfl
    rw [neg_shl, ← BitVec.shiftLeft_and_distrib, lsb_odd hod]
  have hsb := sub_bit hi32 hbit
  obtain ⟨hI32, hK⟩ := deb_pow2 i hi32
  have em : ∀ b, clM (m b) MT AV = (m b).write32 (MT + 0x18#64) (AV &&& ~~~(1#32 <<< i)) := fun b => by
    rw [clM, hi]
  simp only [em] at hctr hro hcode H
  generalize hLBd : 1#32 <<< i = LB at hlsb hLB hneg hsb hI32 hK hctr hro hcode H
  refine sBc hT hlt 0xb8bc .EQ 0x194#64 0x100c8c0#64 rfl (by rw [hlsb]; simp [fand, hLB]) (fun T hT' => ?_)
  clear hT
  rw [hlsb] at hT' kr1
  refine stR hT' hlt 0xb8c0 (.addSubShift .W32 .SUB (.gpr 0#5) .xzr (.gpr 2#5) .LSL 0) 0x100c8c4#64 0#5
    (fun _ => BitVec.setWidth 64 (0#32 - LB)) rfl (fun b => by
      rw [t_negW _ 0#5 2#5 LB (by rw [(hT' b).regs]; simp [upd]) rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb8c4 (.moveWide .W32 .MOVZ (.gpr 4#5) 0xe629#16 0) 0x100c8c8#64 4#5
    (fun _ => 0xe629#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb8c8 (.logicalShift .W32 .AND (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) 0x100c8cc#64 0#5
    (fun _ => BitVec.setWidth 64 ((0#32 - LB) &&& LB)) rfl (fun b => by
      rw [t_andW _ 0#5 0#5 2#5 (0#32 - LB) LB (by rw [(hT' b).regs]; rfl)
        (by rw [(hT' b).regs]; simp [upd]) rfl rfl rfl, (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  rw [hneg] at hT
  refine stR hT hlt 0xb8cc (.moveWide .W32 .MOVK (.gpr 4#5) 0x076b#16 16) 0x100c8d0#64 4#5
    (fun _ => 0x076be629#64) rfl (fun b => by simp [(hT b).pc, (hT b).regs]) (fun T hT' => ?_)
  clear hT
  refine stJ hT' hlt 0xb8d0 .nop 0x100c8d4#64 rfl (fun b => by rw [x_nop, (hT' b).pc]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb8d4 (.adr false (.gpr 3#5) 0xffffffffffff3c64#64) 0x100c8d8#64 3#5
    (fun _ => 0x1000538#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xb8d8 (.addSubImm .W64 .ADD (.gpr 25#5) (.gpr 25#5) 0x218#12 false) 0x100c8dc#64 25#5
    (fun _ => mallocCtxAddr) rfl (fun b => by
      simp [(hT' b).regs, (hT' b).pc, Q812W2.addWC_add, (hkr b).2.1]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb8dc (.addSubShift .W32 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .LSL 0) 0x100c8e0#64 1#5
    (fun _ => BitVec.setWidth 64 (AV - LB)) rfl (fun b => by
      rw [t_subW _ 1#5 1#5 2#5 AV LB (by rw [(hT b).regs]; simp [upd])
        (by rw [(hT b).regs]; simp [upd]) rfl rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  have x4 : (0x076be629#64 : BitVec 64) = BitVec.setWidth 64 (0x076be629#32) := by decide
  refine stR hT' hlt 0xb8e0 (.dataProc3 .W32 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 4#5) .xzr) 0x100c8e4#64 0#5
    (fun _ => BitVec.setWidth 64 (LB * 0x076be629#32)) rfl (fun b => by
      rw [Q812Re.t_madd32 _ 0#5 0#5 4#5 LB 0x076be629#32
        (by rw [(hT' b).regs]; simp [upd]) (by rw [(hT' b).regs]; simp only [upd]; simp) rfl rfl rfl,
        (hT' b).pc]; rfl)
    (fun T hT => ?_)
  clear hT'
  have hrw : ∀ b, Q772.RwN (m b) (MT + 0x18#64) 4 := fun b => Q812C.rwN_of (hav b) 4 (by simp [leBytes32])
  refine sSt hT hlt 0xb8e4 .W32 (.gpr 1#5) (.Offset (.gpr 22#5) 0x18#64) (MT + 0x18#64)
    (fun _ => BitVec.setWidth 64 (AV - LB)) rfl
    (fun b => by simp [(hT b).regs, h22 b]) hrw (fun b => by simp [(hT b).regs])
    (fun b => by rw [wS32, hsb]; exact hcode b) (fun T hT' => ?_)
  clear hT
  have em2 : ∀ b, (m b).writeSized .W32 (MT + 0x18#64) (BitVec.setWidth 64 (AV - LB)) =
      (m b).write32 (MT + 0x18#64) (AV &&& ~~~LB) := fun b => by rw [wS32, hsb]
  simp only [em2] at hT'
  have hc := fun b => Q812C.u32_read (hctr h0 b)
  refine sLd hT' hlt 0xb8e8 .W32 .W32 19#5 (.Offset (.gpr 25#5) 0xc#64) (mallocCtxAddr + 0xc#64)
    (fun _ => BitVec.setWidth 64 Cn) rfl
    (fun b => by simp [(hT' b).regs]) (fun b => (hc b).2) (fun b => by simp [(hc b).1])
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb8ec (.bitfield .W32 .UBFM (.gpr 0#5) (.gpr 0#5) 27 31) 0x100c8f0#64 0#5
    (fun _ => BitVec.setWidth 64 ((LB * 0x076be629#32) >>> 27)) rfl (fun b => by
      rw [Q812Re.t_ubfmLsr32 _ 0#5 0#5 27 (LB * 0x076be629#32)
        (by rw [(hT b).regs]; simp [upd]) (by omega) rfl rfl, (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  generalize hI : ((LB * 0x076be629#32) >>> 27).toNat = I at hI32 hK
  have hIv : BitVec.setWidth 64 ((LB * 0x076be629#32) >>> 27) = BitVec.ofNat 64 I := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← hI]
  rw [hIv] at hT'
  refine sLd hT' hlt 0xb8f0 .W32 .B8 23#5 (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTW 0)
    (0x1000538#64 + BitVec.ofNat 64 I) (fun _ => BitVec.ofNat 64 i) rfl
    (fun b => by
      simp [(hT' b).regs, upd]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (deb_read' (hro h0 b) hI32).2)
    (fun b => by
      have hK' : i = (debruijn32Bytes.getD I 0#8).toNat := hK.symm
      simp [(deb_read' (hro h0 b) hI32).1]; apply BitVec.eq_of_toNat_eq; simp [hK'])
    (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xb8f4 (.logicalImm .W64 .AND (.gpr 21#5) (.gpr 23#5) 0x00000000000000ff#64)
    0x100c8f8#64 21#5 (fun _ => BitVec.ofNat 64 i) rfl (fun b => by
      have e : BitVec.ofNat 64 i &&& 255#64 = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq; simp
        rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      simp [(hT b).regs, (hT b).pc, e])
    (fun T hT' => ?_)
  refine H h0 T (fun b => ⟨_, (hT' b).weak, by simp, by simp, by simp [h22 b], by simp,
    by simp [(hkr b).1], fun j hj => ?_⟩)
  have k := (kr1 b).2.2 j (by rcases hj with hj | hj <;> simp [hj])
  have n : ∀ d : BitVec 5, d.toNat < 26 → d ≠ 20#5 → j ≠ d := by
    intro d hd hd20 h; subst h; rcases hj with hj | hj
    · exact hd20 hj
    · omega
  simp only [upd, if_neg (n 21#5 (by decide) (by decide)), if_neg (n 23#5 (by decide) (by decide)),
    if_neg (n 0#5 (by decide) (by decide)), if_neg (n 19#5 (by decide) (by decide)),
    if_neg (n 1#5 (by decide) (by decide)), if_neg (n 25#5 (by decide) (by decide)),
    if_neg (n 3#5 (by decide) (by decide)), if_neg (n 4#5 (by decide) (by decide)),
    if_neg (n 2#5 (by decide) (by decide))] at k ⊢
  exact k

end

end Q812CI

end
end

section
section
/-!
# q812 level 2: the bridge between `MInv_v3` and the level-2 view (Brief K, items 1, 2, 4)

1. `minv_to_l2` / `l2_to_minv`: `MInv_v3 env L R b n t s` is exactly
   `∃ st rs, StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s ∧ MAcct …`.
2. The run transfer: `heapFrame_of_lowEq` (two runs agreeing outside secrets that lie in live
   bytes and `others` are a `HeapFrame` of each other), `mbody_frame`, `macct_frame`,
   `stateInv`-side facts unchanged; packaged as `mbody_lowEq`, `macct_lowEq`, `minv_lowEq`.
3. Footprints: `mfp_heapCallFp` (`MFp ⊆ HeapCallFp`), `mfp_live` (live bytes are never in
   `MFp`, so an internal call keeps their permissions and bytes), `mfp_nested` (an inner call's
   footprint inside an outer call's, given that the inner state's new regions were unmapped at the
   outer entry), and `MemFrame`/`PermKept` composition.
-/

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812L2

/-! ## 1. `MInv_v3` and `MBody` -/

theorem flightOk_nil (st : MallocngState) : FlightOk st [] :=
  ⟨List.nodup_nil, fun m hm => by cases hm⟩

/-- `MBody` with no `meta` in flight is `MetaAccounted`. -/
theorem mbody_metaAccounted {env : HeapEnv} {L : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s : State} (hb : MBody env L st rs [] s) : MetaAccounted st :=
  hb.2.2.2.2.2.2.2.2.2.1

/-! ## 2. The run transfer -/

/-- Two runs agreeing outside secrets `S` whose memory lies in the live blocks and `others` are a
`HeapFrame` of each other. -/
theorem heapFrame_of_lowEq {env : HeapEnv} {L : Live} {S : Arm64Ct.Secrets} {s₁ s₂ : State}
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (h : Arm64Ct.LowEq S s₁ s₂) :
    HeapFrame env L s₁ s₂ := by
  obtain ⟨-, -, -, -, hp, hv, hm, -, -, htp, -, -, -, -, ho⟩ := h
  obtain ⟨hbs, hbr, -, -, -, -, -, -, -, -, hph⟩ := ho
  refine ⟨fun a => ⟨(hp a).symm, (hv a).symm⟩, fun a hl ho _ => ?_, hbr.symm, hbs.symm,
    hph.symm, htp.symm⟩
  refine (hm a fun hs => ?_).symm
  rcases hS a hs with h' | h'
  · exact hl h'
  · exact ho h'

open Q812Fr2 in
/-- `MBody` is kept by a `HeapFrame` (same pure state, reservations and `meta` slots in flight):
every conjunct reads only permissions, VM metadata, `os.brk`/`os.brkStart` and bytes outside the
live blocks and `others` (allocator regions, the allocator's statics, `libc`, and while
`initDone = 0` the `auxv` vector and seed). -/
theorem mbody_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hsi : StateInv st) (hB : MBody env L st rs fl s)
    (hF : HeapFrame env L s s') : MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hpv _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hpv a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hpv a).1]; exact hrm a h
  have hp : PV s.mem s'.mem := hpv
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  have himg : ∀ a, InImage a → (HeapStatic a ∨ FrozenStatic a) → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hsf
    refine hbytes a ?_ (fun ho => env.others_offImage a ho ha) (Or.inr hsf)
    rintro ⟨e, he, hr⟩
    exact ((hlive.2 e he).2 a hr).2.2 ha
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    himg _ (libc_image (libc_in j x h)) (Or.inr (Or.inr (Or.inl (libc_in j x h))))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha)) (meta_noLive hsi hsep habs ha)
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', hom', hair, hrm', hcnt, hfl, ?_, ?_⟩
  · -- MRep
    obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨ctxRep_tr hp (fun a ha => himg a (heapStatic_image ha) (Or.inl ha)) hctx,
      fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hpv _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · obtain ⟨hnl, htop⟩ := frame_noLive hsi hsep habs hg hy hn
      exact hreg _ (Or.inl htop) hnl
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · -- HeapLive
    refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · -- MStart
    intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hpv a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

/-- `MAcct` reads only permissions and the physical budget. -/
theorem macct_mem {L : Live} {R b n t : Nat} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s s' : State} (h : MAcct L R b n t st rs s) (hp : ∀ a, s'.mem.perm a = s.mem.perm a)
    (hph : s'.physMemAvail = s.physMemAvail) : MAcct L R b n t st rs s' := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, by rw [hph]; exact a4, a5, a6, fun a ha hs => ?_,
    a8, a9⟩
  rw [hp a] at hs; exact a7 a ha hs

theorem macct_frame {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {s s' : State} (h : MAcct L R b n t st rs s)
    (hF : HeapFrame env L s s') : MAcct L R b n t st rs s' :=
  macct_mem h (fun a => (hF.1 a).1) hF.2.2.2.2.1

/-- Run 1's level-2 witnesses serve run 2: `MBody` transfers across `LowEq` with secrets in the
live blocks and `others` (the pure facts `StateInv`, `MExtraInv`, `NoEmptyTrimmed` do not
mention the state). -/
theorem mbody_lowEq {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {S : Arm64Ct.Secrets} {s₁ s₂ : State} (hsi : StateInv st)
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (hlow : Arm64Ct.LowEq S s₁ s₂)
    (hB : MBody env L st rs fl s₁) : MBody env L st rs fl s₂ :=
  mbody_frame hsi hB (heapFrame_of_lowEq hS hlow)

theorem macct_lowEq {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {S : Arm64Ct.Secrets} {s₁ s₂ : State}
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (hlow : Arm64Ct.LowEq S s₁ s₂)
    (h : MAcct L R b n t st rs s₁) : MAcct L R b n t st rs s₂ :=
  macct_frame (env := env) h (heapFrame_of_lowEq hS hlow)

/-- The whole witness tuple of run 1 serves run 2. -/
theorem l2_lowEq {env : HeapEnv} {L : Live} {R b n t : Nat} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {S : Arm64Ct.Secrets} {s₁ s₂ : State}
    (hS : ∀ a, S.mem a → InLive L a ∨ env.others a) (hlow : Arm64Ct.LowEq S s₁ s₂)
    (h : StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s₁ ∧
      MAcct L R b n t st rs s₁) :
    StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s₂ ∧
      MAcct L R b n t st rs s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, mbody_lowEq h.1 hS hlow h.2.2.2.1, macct_lowEq hS hlow h.2.2.2.2⟩

/-! ## 4. Footprints -/

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

/-- A live byte is mapped. -/
theorem live_mapped {env : HeapEnv} {L : Live} {s : State} (hl : HeapLive env L s) {a : BitVec 64}
    (ha : InLive L a) : (s.mem.perm a).isSome ∧ ¬ env.others a ∧ ¬ InImage a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h1, h2, h3⟩ := (hl.2 e he).2 a hr
  refine ⟨?_, h2, h3⟩
  unfold IsRw at h1; rw [h1.1]; rfl

/-- `MFp ⊆ HeapCallFp` (LEVEL2 §7 risk 5): an internal call entered at `s₀` (live blocks `L'`,
pure state `st`, reservations `rs`) inside an allocator call entered at `sC` with live blocks `L`,
when every block of `L` is in `L'` or in the call's `extra` bytes, and `s₀`'s stack pointer is at or
below `sC`'s. Unmapped bytes are not live (`HeapLive`), not `others` (`OthersMapped`); regions are
off `others` and the image (`MSep`). -/
theorem mfp_heapCallFp {env : HeapEnv} {L L' : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ sC : State}
    {extra : BitVec 64 → Prop} (hsep : MSep env st rs) (hlive : HeapLive env L' s₀)
    (hom : OthersMapped env s₀) (hL : ∀ a, InLive L a → InLive L' a ∨ extra a)
    (hsp : s₀.sp.toNat ≤ sC.sp.toNat) {a : BitVec 64} (h : MFp L' st rs fl lo s₀ a) :
    HeapCallFp env L lo sC extra a := by
  rcases h with ⟨hr, hl, -⟩ | hs | ⟨hn, hi⟩ | hst | he
  · obtain ⟨-, -, ho, hi⟩ := hsep.1 a hr
    by_cases hx : extra a
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · refine Or.inl ⟨fun hL0 => ?_, ho, hi⟩
      rcases hL a hL0 with h' | h'
      · exact hl h'
      · exact hx h'
  · exact Or.inr (Or.inl hs)
  · by_cases hx : extra a
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · refine Or.inl ⟨fun hL0 => ?_, fun ho => ?_, hi⟩
      · rcases hL a hL0 with h' | h'
        · have := (live_mapped hlive h').1; rw [hn] at this; exact absurd this (by decide)
        · exact hx h'
      · have := hom a ho; rw [hn] at this; exact absurd this (by decide)
  · exact Or.inr (Or.inr (Or.inl ⟨hst.1, by have := hst.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl he)))

/-- The `MBody` form of `mfp_heapCallFp`. -/
theorem mfp_heapCallFp_body {env : HeapEnv} {L L' : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ sC : State}
    {extra : BitVec 64 → Prop} (hB : MBody env L' st rs fl s₀)
    (hL : ∀ a, InLive L a → InLive L' a ∨ extra a)
    (hsp : s₀.sp.toNat ≤ sC.sp.toNat) {a : BitVec 64} (h : MFp L' st rs fl lo s₀ a) :
    HeapCallFp env L lo sC extra a :=
  mfp_heapCallFp hB.2.1 hB.2.2.2.1 hB.2.2.2.2.2.2.1 hL hsp h

/-- A live byte is never in an internal call's footprint (the stack below `sp` is `others`). -/
theorem mfp_live {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ : State} (hlive : HeapLive env L s₀)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a) {a : BitVec 64} (ha : InLive L a) :
    ¬ MFp L st rs fl lo s₀ a := by
  obtain ⟨hm, ho, hi⟩ := live_mapped hlive ha
  rintro (⟨-, hl, -⟩ | hs | ⟨hn, -⟩ | hst | he)
  · exact hl ha
  · exact hi (Q812Fr2.heapStatic_image hs)
  · rw [hn] at hm; exact absurd hm (by decide)
  · exact ho (hstk a hst)
  · exact hi (errno_image he)

/-- An internal call keeps the permissions, VM metadata and bytes of the live blocks. -/
theorem mcallPost_live {env : HeapEnv} {L : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    (hP : MCallPost env L st rs fl lo s₀ s) (hlive : HeapLive env L s₀)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a) {a : BitVec 64} (ha : InLive L a) :
    s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a ∧
      s.mem.read8 a = s₀.mem.read8 a :=
  hP.2.1 a (mfp_live hlive hstk ha)

/-! ### `MemFrame` and `PermKept` composition -/

theorem memFrame_mono {F G : BitVec 64 → Prop} {s₀ s : State} (h : MemFrame F s₀ s)
    (hFG : ∀ a, F a → G a) : MemFrame G s₀ s := fun a ha => h a (fun hf => ha (hFG a hf))

theorem memFrame_trans {F : BitVec 64 → Prop} {s₀ s₁ s₂ : State} (h₁ : MemFrame F s₀ s₁)
    (h₂ : MemFrame F s₁ s₂) : MemFrame F s₀ s₂ := fun a ha =>
  ⟨(h₂ a ha).1.trans (h₁ a ha).1, (h₂ a ha).2.1.trans (h₁ a ha).2.1,
    (h₂ a ha).2.2.trans (h₁ a ha).2.2⟩

theorem permKept_trans {A : BitVec 64 → Prop} {s₀ s₁ s₂ : State} (h₁ : PermKept A s₀ s₁)
    (h₂ : PermKept A s₁ s₂) : PermKept A s₀ s₂ := fun a ha =>
  ⟨(h₂ a ha).1.trans (h₁ a ha).1, (h₂ a ha).2.trans (h₁ a ha).2⟩

/-- An internal call's `MemFrame` lifted to the enclosing allocator call's footprint. -/
theorem mcallPost_memFrame {env : HeapEnv} {L L' : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s sC : State}
    {extra : BitVec 64 → Prop} (hP : MCallPost env L' st rs fl lo s₀ s)
    (hB : MBody env L' st rs fl s₀) (hL : ∀ a, InLive L a → InLive L' a ∨ extra a)
    (hsp : s₀.sp.toNat ≤ sC.sp.toNat) : MemFrame (HeapCallFp env L lo sC extra) s₀ s :=
  memFrame_mono hP.2.1 (fun _ h => mfp_heapCallFp_body hB hL hsp h)

/-- An internal call keeps the permissions of `others` and of the live blocks `L'` it was given:
the `PermKept` the enclosing allocator call's `HeapCallPost` asks for (with `L'` the enclosing
call's live blocks less the block being released). -/
theorem mcallPost_permKept {env : HeapEnv} {L' : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    {A : BitVec 64 → Prop} (hP : MCallPost env L' st rs fl lo s₀ s) (hlive : HeapLive env L' s₀)
    (hstk : ∀ a, stackBelow lo s₀.sp a → env.others a)
    (hA : ∀ a, A a → env.others a ∨ InLive L' a) : PermKept A s₀ s := fun a ha => by
  rcases hA a ha with h | h
  · exact hP.2.2.1 a h
  · exact ⟨(mcallPost_live hP hlive hstk h).1, (mcallPost_live hP hlive hstk h).2.1⟩

/-- The operating-system clauses of `MCallPost` compose. -/
theorem mcallPost_os {env : HeapEnv} {L : Live} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {lo : BitVec 64} {s₀ s : State}
    (hP : MCallPost env L st rs fl lo s₀ s) :
    s.os.brkStart = s₀.os.brkStart ∧ s.os.fs = s₀.os.fs ∧ s.os.trace = s₀.os.trace ∧
      s.os.sigActions = s₀.os.sigActions ∧ s.os.sigAltStack = s₀.os.sigAltStack ∧
      s.os.sigMask = s₀.os.sigMask ∧ s.os.sigPending = s₀.os.sigPending :=
  hP.2.2.2

end Q812L2

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the call's context and its stop

* `MC`: what both runs have at the entry (`MInv_v3`'s level-2 view with the run-1 witnesses
  `st rs` in both runs, the request, the secrets);
* `QM`: the stop condition `ctCallOut_of_treach` asks;
* `finalM`: `QM` at a return, from the return's machine facts, the two runs' agreement and the
  footprint facts.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- Malloc's postcondition. -/
def MPost (env : HeapEnv) (p : HeapArgs) (s₀ s : State) : Prop :=
  HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
    FreshBlock env.others p.L s.mem (s.regs.read 0) p.req ∧
    MInvZ_v4 env (p.L ++ [(s.regs.read 0, p.req)]) p.R (p.b - mallocPhysCost p.req)
      (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) (s.regs.read 0) p.req s

/-- The stop condition. -/
def QM (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
    ∃ _ : Unit, Arm64Ct.LowEq (heapSecOut p (s false)) (S' false) (S' true) ∧
      ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ MPost env p (s b) (S' b)

/-- The entry context. -/
structure MC (env : HeapEnv) (p : HeapArgs) (s : Bool → State)
    (st : MallocngState) (rs : List (BitVec 64 × Nat)) : Prop where
  pc : ∀ b, (s b).pc = 0x100c75c#64
  run : ∀ b, (s b).status = .Running
  ld : ∀ b, ImageLoaded (s b)
  eok : ∀ b, EnvOk (s b)
  dit : ∀ b, (s b).dit = true
  al : ∀ b, (s b).sp.toNat % 16 = 0
  ra : ∀ b, (s b).regs.read 30 ∈ returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]
  si : StateInv st
  mx : MExtraInv st
  net : NoEmptyTrimmed st
  body : ∀ b, MBody env p.L st rs [] (s b)
  anl : ∀ b, AvailNotLazy (s b) st
  acct : ∀ b, MAcct p.L p.R p.b p.n p.t st rs (s b)
  secm : ∀ a, p.sec.mem a → InLive p.L a ∨ env.others a
  sec0 : ¬ p.sec.regs 0
  sec30 : ¬ p.sec.regs 30
  stk : ∀ b, StackOk p.stackLo (heapStackNeed - 256) (s b)
  oth : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a
  h0 : ∀ b, (s b).regs.read 0 = BitVec.ofNat 64 p.req
  r1 : 1 ≤ p.req
  rR : p.req ≤ p.R
  cb : mallocPhysCost p.req ≤ p.b
  cn : mapCountCost p.req ≤ p.n
  ct : mapByteCost p.req ≤ p.t
  low : Arm64Ct.LowEq p.sec (s false) (s true)

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem MC.sp (c : MC env p s st rs) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem MC.x30 (c : MC env p s st rs) (b : Bool) : (s b).regs.read 30 = (s false).regs.read 30 := by
  cases b
  · rfl
  · exact (c.low.1 30 c.sec30).symm

/-- The os fields a call's `HeapCallPost` keeps. -/
def OsK (o₀ o : LinuxOsState) : Prop :=
  o.brkStart = o₀.brkStart ∧ o.fs = o₀.fs ∧ o.trace = o₀.trace ∧ o.sigActions = o₀.sigActions ∧
    o.sigAltStack = o₀.sigAltStack ∧ o.sigMask = o₀.sigMask ∧ o.sigPending = o₀.sigPending

theorem OsK.refl (o : LinuxOsState) : OsK o o := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem OsK.trans {o₀ o₁ o₂ : LinuxOsState} (h₁ : OsK o₀ o₁) (h₂ : OsK o₁ o₂) : OsK o₀ o₂ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2⟩

/-- `QM` at a return. -/
theorem finalM (c : MC env p s st rs) {E T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState}
    (hEv : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((E b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64)
    (hEtp : ∀ b, (E b).tpidrEl0 = (s b).tpidrEl0)
    (hEf : (E false).fpsr = (E true).fpsr) (hEx : (E false).exclFails = (E true).exclFails)
    (hT : ∀ b, Q812L2.SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (O b))
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 30 → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5) (hr31 : ¬ p.sec.regs 31#5 → r false 31#5 = r true 31#5)
    (hpv : ∀ a, (M false).perm a = (M true).perm a ∧ (M false).vmMeta a = (M true).vmMeta a)
    (hML : ML (heapSecOut p (s false)).mem (M false) (M true))
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hld : ∀ b, ImageLoaded (T b))
    (hek : ∀ b, EnvKept (s b) (T b))
    (hfr : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s b) (fun _ => False)) (s b) (T b))
    (hpk : ∀ b, PermKept (fun a => env.others a ∨ (InLive p.L a ∧ ¬ False)) (s b) (T b))
    (hok : ∀ b, OsK (s b).os (O b))
    (hInv : ∀ b, FreshBlock env.others p.L (M b) (r b 0#5) p.req ∧
      MInvZ_v4 env (p.L ++ [(r b 0#5, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) (r b 0#5) p.req (T b)) :
    QM env p s T := by
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, (), ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h31 : i = 31#5
      · subst h31; exact hr31 hi.1
      by_cases h19 : 19 ≤ i.toNat
      · have : i.toNat ≤ 30 := by
          have := i.isLt
          have : i.toNat ≠ 31 := fun e => h31 (BitVec.eq_of_toNat_eq (by simp [e]))
          omega
        rw [hr false i h19 this, hr true i h19 this]; exact lr i hi.1
      · have : i = 0#5 := hi.2 (by omega)
        subst this; exact hr0
    · rw [(hT false).vregs, (hT true).vregs]
      simp only [heapSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      rw [hEv false i hi.2.1 hi.2.2, hEv true i hi.2.1 hi.2.2]
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem]; exact (hpv a).1
    · rw [(hT false).mem, (hT true).mem]; exact (hpv a).2
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 c.sec30
    · rw [(hT false).tp, (hT true).tp, hEtp false, hEtp true]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr]; exact hEf
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact hEx
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact hos
  · have h := hT b
    have h0 : (T b).regs.read 0 = r b 0#5 := h.regs 0
    have hm : (T b).mem = M b := h.mem
    refine ⟨hek b, by rw [h.dit, c.dit b], ⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => by rw [h.regs]; exact hr b i h1 (by omega),
        fun i h1 h2 => by rw [h.vregs]; exact hEv b i h1 h2⟩, hfr b, hpk b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h.os]; exact (hok b).1
    · rw [h.os]; exact (hok b).2.1
    · rw [h.os]; exact (hok b).2.2.1
    · rw [h.os]; exact (hok b).2.2.2.1
    · rw [h.os]; exact (hok b).2.2.2.2.1
    · rw [h.os]; exact (hok b).2.2.2.2.2.1
    · rw [h.os]; exact (hok b).2.2.2.2.2.2
    · rw [h0, hm]; exact (hInv b).1
    · rw [h0]; exact (hInv b).2

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): from `0x100c8f8` to the return

`tailRet`: `tailA` (`__unlock`, the stride), `tailB` (`enframe`) and `epiM` (the epilogue and
`ret`) in one. `ML.enM`: the two runs' memories agree outside `A` after the same `enframe`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem ML.enf {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (G : BitVec 64)
    (S idx req off : Nat) : ML A (enM G S idx req off m₁) (enM G S idx req off m₂) := by
  unfold enM tM4 tM3 tM2 tM1
  have h1 : ML A (if off = 0 then m₁ else
      ((m₁.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
        (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64)
      (if off = 0 then m₂ else
      ((m₂.writeSized .B8 (tA G S idx 1) 0xffffffe0#64).writeSized .H16 (tA G S idx 2)
        (BitVec.ofNat 64 off)).writeSized .B8 (tA G S idx (16 * off)) 0#64) := by
    split
    · exact h
    · exact ((h.sized _ _ _).sized _ _ _).sized _ _ _
  have h2 := (h1.sized MemWidth.B8 (tA G S idx (16 * off + 1)) (BitVec.ofNat 64 idx)).sized MemWidth.H16
    (tA G S idx (16 * off + 2)) (BitVec.ofNat 64 (idx * (S / 16) + off))
  refine ML.sized ?_ _ _ _
  split
  · exact h2
  · split
    · exact h2.sized _ _ _
    · exact ((h2.sized _ _ _).sized _ _ _).sized _ _ _

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem tailRet {B SP Y MT FL G C : BitVec 64} {Z idx req : Nat} {B3 : BitVec 8} {H16 : BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c8f8#64 B (m b) (v b) none (O b))
    (hB : B + 0x50#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100cba4#64 ≠ (s b).regs.read 30)
    (h19 : ∀ b, v b 19#5 = C) (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 req)
    (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 idx) (h22 : ∀ b, v b 22#5 = MT)
    (h23 : ∀ b, v b 23#5 = BitVec.ofNat 64 idx) (h24 : ∀ b, v b 24#5 = mallocLockAddr)
    (hlk : ∀ b, U32At (m b) mallocLockAddr 0#32)
    (hfl : ∀ b, U64At (m b) (MT + 0x20#64) FL)
    (hro : ∀ b, Q812C.RoData (m b))
    (hsc : (FL.toNat % 32 ≠ 0 ∨ FL.toNat / 4096 = 0) → tSc FL < 48)
    (hZs : tStride FL (BitVec.ofNat 16 (sizeClassUnits (tSc FL))) = Z)
    (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
    (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
    (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
    (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
    (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
    (hZ16 : Z % 16 = 0) (hreq : req + 4 ≤ Z) (hreq1 : 1 ≤ req) (hidx : idx < 32) (hZ : Z < 2 ^ 60)
    (hrem : Z - 4 - req < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
    (hfr : ∀ b i, i < 10 → Q772.RwN (m b) (fa B i) 8)
    (hY : ∀ b, (m b).read64 (fa B 1) = Y)
    (hdis : ∀ c, c < Z → ∀ i, i < 10 → ∀ y, y < 8 → tA G Z idx c ≠ fa B i + BitVec.ofNat 64 y)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) Y SP (enM G Z idx req (tO B3 H16 C Z req) (m b))
        (eR (m b) B Y w) none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * tO B3 H16 C Z req) ∧
      ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat ≠ 30 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine tailA hS hlt h24 h22 hlk hfl hro hsc (fun T hT0 => ?_)
  obtain ⟨w1, hw1⟩ := exW hT0
  have hT := fun b => (hw1 b).1
  have k1 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≠ 30 → w1 b j = v b j := fun b => (hw1 b).2.2
  refine tailB (Z := Z) (idx := idx) (req := req) (B3 := B3) (H16 := H16) (MT := MT) (G := G) (C := C)
    hT hlt (fun b => by rw [(hw1 b).2.1, hZs])
    (fun b => by rw [k1 b 19#5 (by decide) (by decide)]; exact h19 b)
    (fun b => by rw [k1 b 20#5 (by decide) (by decide)]; exact h20 b)
    (fun b => by rw [k1 b 21#5 (by decide) (by decide)]; exact h21 b)
    (fun b => by rw [k1 b 22#5 (by decide) (by decide)]; exact h22 b)
    (fun b => by rw [k1 b 23#5 (by decide) (by decide)]; exact h23 b)
    hG hz hb3 hh hrw hZ16 hreq hidx hZ hrem hGb hMT (fun T hT0 => ?_)
  obtain ⟨w2, hw2⟩ := exW hT0
  have hT2 := fun b => (hw2 b).1
  have hO := tO_le B3 H16 C Z req
  have hfit : 16 * tO B3 H16 C Z req + 4 + req ≤ Z := by
    have := Nat.mul_div_le (Z - req - 4) 16; omega
  have W : ∀ b, Q772.Wrote (RegA G Z idx) (m b) (enM G Z idx req (tO B3 H16 C Z req) (m b)) :=
    fun b => wrote_enM hfit hreq1 (hrw b)
  have hout : ∀ i, i < 10 → ∀ y, y < 8 → ¬ RegA G Z idx (fa B i + BitVec.ofNat 64 y) := by
    rintro i hi y hy ⟨c, hc, e⟩
    exact hdis c hc i hi y hy e.symm
  refine epiM hT2 hB hlt hsp hal hra (fun b i hi => (W b).rwN (hfr b i hi))
    (fun b => by
      rw [Q772.read64_congr (P := fun a => ¬ RegA G Z idx a) (fun a ha => (W b).rd a ha) (fa B 1)
        (fun y hy => hout 1 (by omega) y hy)]
      exact hY b)
    (fun T hT3 => H T (fun b => ⟨w2 b, ?_, (hw2 b).2.1, fun j h1 h2 => ?_⟩))
  · have hr : ∀ i, i < 10 → (enM G Z idx req (tO B3 H16 C Z req) (m b)).read64 (fa B i) =
        (m b).read64 (fa B i) := fun i hi =>
      Q772.read64_congr (P := fun a => ¬ RegA G Z idx a) (fun a ha => (W b).rd a ha) (fa B i)
        (fun y hy => hout i hi y hy)
    have e : eR (enM G Z idx req (tO B3 H16 C Z req) (m b)) B Y (w2 b) = eR (m b) B Y (w2 b) := by
      unfold eR
      rw [hr 2 (by omega), hr 3 (by omega), hr 4 (by omega), hr 5 (by omega), hr 6 (by omega),
        hr 7 (by omega), hr 8 (by omega), hr 0 (by omega)]
    rw [← e]; exact hT3 b
  · rw [(hw2 b).2.2 j h1 h2]; exact k1 b j (by omega) h2

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot to the stop

`finishM`: at `0x100c8f8`, with a slot `idx` of group `g` claimed in the pure state `st'` (the
`ClaimOk` facts, `MBody` of `claimSlot st' gPos idx`, `MGrow` from the entry), the frame intact,
the two runs agreeing outside the output secrets, and the footprint facts from the entry: the tail
runs to the return and `QM` holds there.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {gid idx : Nat} {x : GroupDesc}
theorem clG_li : (clG gid idx x).lastIdx = x.lastIdx := by unfold clG; split <;> rfl
theorem clG_fr : (clG gid idx x).freeable = x.freeable := by unfold clG; split <;> rfl
theorem clG_sc : (clG gid idx x).sc = x.sc := by unfold clG; split <;> rfl
end

theorem rd16_congr {m m' : Memory} {a : BitVec 64} (h0 : m'.read8 a = m.read8 a)
    (h1 : m'.read8 (a + 1#64) = m.read8 (a + 1#64)) : m'.read16 a = m.read16 a := by
  unfold Mem.read16; simp only [BitVec.add_zero, h0, h1]

theorem eR_hi {m : Memory} {B Y : BitVec 64} {u R : BitVec 5 → BitVec 64}
    (h19 : m.read64 (fa B 2) = R 19#5) (h20 : m.read64 (fa B 3) = R 20#5)
    (h21 : m.read64 (fa B 4) = R 21#5) (h22 : m.read64 (fa B 5) = R 22#5)
    (h23 : m.read64 (fa B 6) = R 23#5) (h24 : m.read64 (fa B 7) = R 24#5)
    (h25 : m.read64 (fa B 8) = R 25#5) (h29 : m.read64 (fa B 0) = R 29#5) (h30 : Y = R 30#5)
    (hu : ∀ j : BitVec 5, 26 ≤ j.toNat → j.toNat ≤ 28 → u j = R j) :
    ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → eR m B Y u j = R j := by
  intro j h1 h2
  have key : j.toNat = 19 ∨ j.toNat = 20 ∨ j.toNat = 21 ∨ j.toNat = 22 ∨ j.toNat = 23 ∨
      j.toNat = 24 ∨ j.toNat = 25 ∨ j.toNat = 29 ∨ j.toNat = 30 ∨ (26 ≤ j.toNat ∧ j.toNat ≤ 28) := by
    omega
  have E : ∀ n : Nat, j.toNat = n → j = BitVec.ofNat 5 n := fun n h => by
    apply BitVec.eq_of_toNat_eq; rw [h]; simp; omega
  rcases key with e | e | e | e | e | e | e | e | e | ⟨a, b⟩
  · rw [E 19 e]; unfold eR; simp [upd]; exact h19
  · rw [E 20 e]; unfold eR; simp [upd]; exact h20
  · rw [E 21 e]; unfold eR; simp [upd]; exact h21
  · rw [E 22 e]; unfold eR; simp [upd]; exact h22
  · rw [E 23 e]; unfold eR; simp [upd]; exact h23
  · rw [E 24 e]; unfold eR; simp [upd]; exact h24
  · rw [E 25 e]; unfold eR; simp [upd]; exact h25
  · rw [E 29 e]; unfold eR; simp [upd]; exact h29
  · rw [E 30 e]; unfold eR; simp [upd]; exact h30
  · have ne : ∀ d : BitVec 5, (d.toNat < 26 ∨ 28 < d.toNat) → j ≠ d := fun d hd h => by
      rw [h] at a b; omega
    unfold eR
    simp only [upd, if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)),
      if_neg (ne 25#5 (by decide)), if_neg (ne 24#5 (by decide)), if_neg (ne 23#5 (by decide)),
      if_neg (ne 22#5 (by decide)), if_neg (ne 21#5 (by decide)), if_neg (ne 20#5 (by decide)),
      if_neg (ne 19#5 (by decide))]
    exact hu j a b

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem finishM (c : MC env p s st rs) {E T : Bool → State} {M : Bool → Memory}
    {w : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} {st' : MallocngState}
    {rs' : List (BitVec 64 × Nat)} {gPos idx sc : Nat} {g : GroupDesc}
    (hEv : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((E b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64)
    (hEtp : ∀ b, (E b).tpidrEl0 = (s b).tpidrEl0)
    (hEf : (E false).fpsr = (E true).fpsr) (hEx' : (E false).exclFails = (E true).exclFails)
    (hT : ∀ b, SV (E b) (T b) 0x100c8f8#64 ((s false).sp + 0xffffffffffffffb0#64) (M b) (w b) none (O b))
    (h19 : ∀ b, w b 19#5 = BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter))
    (h20 : ∀ b, w b 20#5 = BitVec.ofNat 64 p.req)
    (h21 : ∀ b, w b 21#5 = BitVec.ofNat 64 idx) (h22 : ∀ b, w b 22#5 = g.metaAddr)
    (h23 : ∀ b, w b 23#5 = BitVec.ofNat 64 idx) (h24 : ∀ b, w b 24#5 = mallocLockAddr)
    (h26 : ∀ b (j : BitVec 5), 26 ≤ j.toNat → j.toNat ≤ 28 → w b j = (s b).regs.read j)
    (h31 : ¬ p.sec.regs 31#5 → w false 31#5 = w true 31#5)
    (hfrm : ∀ b i, i < 9 → (M b).read64 (fa ((s false).sp + 0xffffffffffffffb0#64) i) =
      (pM (s b) ((s false).sp + 0xffffffffffffffb0#64)).read64 (fa ((s false).sp + 0xffffffffffffffb0#64) i))
    (hfw : ∀ b c, c < 80 → IsRw (M b) ((s false).sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 c))
    (hsi' : StateInvTrim st') (hB : ∀ b, MBody env p.L (claimSlot st' gPos idx) rs' [] (T b))
    (hgrow : ∀ b, MGrow st st' rs rs' [] (s b) (T b))
    (hanl : ∀ b, AvailNotLazy (T b) st')
    (hgp : st'.groups[gPos]? = some g) (hgsc : g.sc = sc) (hsc : sc < 48)
    (hfree : ∃ h, g.slots[idx]? = some (.free h)) (hbit : g.availMask.getLsbD idx = true)
    (hstr : p.req + 4 ≤ g.stride) (hEx : MExtraExcept st' g.groupId)
    (htz : ∀ b, TrimmedGroup g → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      (M b).read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8)
    (hthr : p.req ≤ 131051)
    (hpv : ∀ a, (M false).perm a = (M true).perm a ∧ (M false).vmMeta a = (M true).vmMeta a)
    (hML : ML (heapSecOut p (s false)).mem (M false) (M true))
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hld : ∀ b, ImageLoaded (T b)) (hek : ∀ b, EnvKept (s b) (T b))
    (hfr : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s b) (fun _ => False)) (s b) (T b))
    (hpk : ∀ b, PermKept (fun a => env.others a ∨ (InLive p.L a ∧ ¬ False)) (s b) (T b))
    (hok : ∀ b, OsK (s b).os (O b)) :
    TR k s T (QM env p s) := by
  generalize hBd : (s false).sp + 0xffffffffffffffb0#64 = B at hT hfrm hfw
  -- the stack
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal : B.toNat % 16 = 0 := by have := c.al false; omega
  have hB50 : B + 0x50#64 = (s false).sp := by
    apply BitVec.eq_of_toNat_eq
    rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, toNat_add_ofNat B 80 (by omega)]; omega
  have hfB : ∀ c', c' < 80 → stackBelow p.stackLo (s false).sp (B + BitVec.ofNat 64 c') := by
    intro c' hc; unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega)]; omega
  -- the pure facts
  have hg : g ∈ st'.groups := List.mem_of_getElem? hgp
  obtain ⟨h, hs⟩ := hfree
  have hidx : idx < g.slots.length := by
    rcases Nat.lt_or_ge idx g.slots.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hs; cases hs
  have hs' : g.slots[idx] = .free h := by
    rw [List.getElem?_eq_getElem hidx] at hs; exact Option.some.inj hs
  have hcl := claim_eq (idx := idx) hgp (si_ids_T hsi')
  have hBc : ∀ b, MBody env p.L (clS st' g.groupId idx) rs' [] (T b) := fun b => by
    have := hB b; rw [hcl] at this; exact this
  obtain ⟨-, hsep, habs, -⟩ := mbody_cl.1 (hBc false)
  have X : GF env st' rs' p.L g idx := ⟨hsi', hsep, habs, hg, hidx, ⟨h, hs'⟩⟩
  have F := X.F
  have hwf := si_wf_T hsi' g hg
  have hi32 := X.idx32
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hfre : g.freeable = true := hwf.2.2.2.2.2.2.2.1
  have hmp : g.mapPages ≤ 264 := hEx.2.2.1 g hg (by omega)
  have hrl := X.reg_lt
  have hbd := F.bound
  have hGb : g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 := by omega
  -- the representation at `T b`
  have hrep : ∀ b, MRep (T b) (clS st' g.groupId idx) := fun b => (hBc b).1
  have hgr : ∀ b, GroupRep (M b) (clG g.groupId idx g) := fun b => by
    rw [← (hT b).mem]; exact (hrep b).2.2.2.1 _ (cl_mem hg)
  have hctx : ∀ b, CtxRep (M b) (clS st' g.groupId idx) := fun b => by
    rw [← (hT b).mem]; exact (hrep b).1
  have hro : ∀ b, Q812C.RoData (M b) := fun b => by
    rw [← (hT b).mem]; exact Q812C.roData_of_loaded (hld b)
  -- the slot's region
  have hreg : ∀ c', c' < g.stride → Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c') :=
    fun c' hc => regA_in ⟨c', hc, rfl⟩
  have hrw : ∀ b c', c' < g.stride → IsRw (M b) (tA g.groupAddr g.stride idx c') := fun b c' hc => by
    rw [← (hT b).mem]; exact Q812Rq.rw_top (hrep b) (top_cl.2 (X.top (hreg c' hc)))
  have hnsec : ∀ a, Q812Rq.InReg g idx a → ¬ (heapSecOut p (s false)).mem a := by
    intro a ha hm
    rcases hm with hm | hm
    · rcases c.secm a hm with h' | h'
      · exact X.live ha h'
      · exact (X.sep ha).1 h'
    · exact (X.sep ha).1 (c.oth false a hm)
  have hz : ∀ b, (M b).read8 (tA g.groupAddr g.stride idx 0) = 0#8 := fun b => by
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact hidx
    have := free_z (hgr b) hidx' (h := h) (by simp only [clG_slots]; exact hs')
    rwa [clG_addr, clG_stride] at this
  have hb3 : ∀ b, (M b).read8 (tA g.groupAddr g.stride idx 1) =
      (M false).read8 (tA g.groupAddr g.stride idx 1) := fun b => by
    cases b
    · rfl
    · exact (hML _ (hnsec _ (hreg 1 (by have := F.stride; omega)))).symm
  have hh : ∀ b, (M b).read16 (tA g.groupAddr g.stride idx 2) =
      (M false).read16 (tA g.groupAddr g.stride idx 2) := fun b => by
    cases b
    · rfl
    · have e : tA g.groupAddr g.stride idx 2 + 1#64 = tA g.groupAddr g.stride idx 3 := tA_add _ _ _ _ 1
      refine rd16_congr (hML _ (hnsec _ (hreg 2 (by have := F.stride; omega)))).symm ?_
      rw [e]; exact (hML _ (hnsec _ (hreg 3 (by have := F.stride; omega)))).symm
  -- the flags word and the stride
  have hmp52 : g.mapPages < 2 ^ 52 := by omega
  have hfl : ∀ b, U64At (M b) (g.metaAddr + 0x20#64) (packMetaFlags g.lastIdx true g.sc g.mapPages) :=
    fun b => by
      have := (hgr b).2.2.2.2.2.1
      rw [clG_meta, clG_li, clG_fr, clG_sc, clG_mp, hfre] at this; exact this
  have hGa : ∀ b, U64At (M b) (g.metaAddr + 0x10#64) g.groupAddr := fun b => by
    have := (hgr b).2.2.1
    rw [clG_meta, clG_addr] at this; exact this
  have hsc' : tSc (packMetaFlags g.lastIdx true g.sc g.mapPages) = g.sc := tSc_pack hli (by omega) hmp52
  have hZs : tStride (packMetaFlags g.lastIdx true g.sc g.mapPages)
      (BitVec.ofNat 16 (sizeClassUnits (tSc (packMetaFlags g.lastIdx true g.sc g.mapPages)))) =
      g.stride := by
    rw [hsc', tStride_pack hli (by omega) hmp52 (Or.inl (by omega))]; rfl
  have hstr2 : g.stride ≤ 264 * 4096 := by
    have := F.top
    unfold GroupDesc.stride groupStride at *
    rw [if_pos (show g.sc < 48 by omega)] at *
    split
    · omega
    · have : ∀ c', c' < 48 → sizeClassStride c' ≤ 264 * 4096 := by decide
      exact this _ (by omega)
  -- the tail
  have hra : ∀ b, 0x100cba4#64 ≠ (s b).regs.read 30 := fun b h' => by
    have := c.ra b; rw [← h'] at this; revert this; decide
  refine tailRet (Y := (s false).regs.read 30) (MT := g.metaAddr) (Z := g.stride) (idx := idx)
    (req := p.req) (C := BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter))
    (B3 := (M false).read8 (tA g.groupAddr g.stride idx 1))
    (H16 := (M false).read16 (tA g.groupAddr g.stride idx 2))
    hT hB50 hlt (fun b => c.sp b) hal hra h19 h20 h21 h22 h23 h24
    (fun b => (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hfl hro
    (fun _ => by rw [hsc']; omega) hZs hGa hz hb3 (fun _ => hh) hrw (stride16 g) hstr c.r1 hi32
    (by omega) (by omega) hGb
    (fun c' hc y hy e => X.noMeta (hreg c' hc) (by
      rw [← e, BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 y = BitVec.ofNat 64 (16 + y) by
        apply BitVec.eq_of_toNat_eq; simp]
      exact Q812Rq.metaIn_T hsi' hg (by omega)))
    (fun b i hi => fun j hj => by
      rw [fa_add]; exact hfw b _ (by omega))
    (fun b => by rw [hfrm b 1 (by omega), (pM_rd (s b) B).2.1, c.x30 b])
    (fun c' hc i hi y hy e => (X.sep (hreg c' hc)).1 (c.oth false _ (by
      rw [e, fa_add]; exact hfB _ (by omega))))
    (fun U hU0 => ?_)
  obtain ⟨w', hw'⟩ := exW hU0
  generalize hoffd : tO ((M false).read8 (tA g.groupAddr g.stride idx 1))
    ((M false).read16 (tA g.groupAddr g.stride idx 2))
    (BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter)) g.stride p.req = off at hw'
  have hO : off ≤ (g.stride - p.req - 4) / 16 ∧ off < 256 := by rw [← hoffd]; exact tO_le _ _ _ _ _
  have hfit : 16 * off + 4 + p.req ≤ g.stride := by
    have := Nat.mul_div_le (g.stride - p.req - 4) 16; omega
  have W : ∀ b, Q772.Wrote (RegA g.groupAddr g.stride idx) (M b)
      (enM g.groupAddr g.stride idx p.req off (M b)) := fun b => wrote_enM hfit c.r1 (fun c' hc => hrw b c' hc)
  have hU := fun b => (hw' b).1
  have hWT : ∀ b, Q772.Wrote (RegA g.groupAddr g.stride idx) (T b).mem (U b).mem := fun b => by
    rw [(hT b).mem, (hU b).mem]; exact W b
  have hRA : ∀ a, RegA g.groupAddr g.stride idx a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => ⟨X.live (regA_in ha), (X.sep (regA_in ha)).1, (X.sep (regA_in ha)).2⟩
  have C : CL st' g idx p.req off := ⟨hsi', hg, hidx, ⟨h, hs'⟩, hbit, by omega, by omega,
    fun e => by unfold MMAP_THRESHOLD at e; omega, fun e => by unfold MMAP_SC at e; omega, hEx⟩
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hU b).status,
    by rw [(hU b).pc, c.x30 b], by rw [(hU b).sp, c.sp b]⟩)) (finalM c hEv hEtp hEf hEx' (T := U) (M := fun b => enM g.groupAddr g.stride idx p.req off (M b))
    (r := fun b => eR (M b) B ((s false).regs.read 30) (w' b)) (O := O)
    (fun b => by rw [c.x30 b, c.sp b]; exact hU b) ?_ ?_ ?_ ?_ (ML.enf hML _ _ _ _ _) hos ?_ ?_ ?_ ?_ hok ?_)
  · intro b
    have P := pM_rd (s b) B
    exact eR_hi (by rw [hfrm b 2 (by omega)]; exact P.2.2.1) (by rw [hfrm b 3 (by omega)]; exact P.2.2.2.1)
      (by rw [hfrm b 4 (by omega)]; exact P.2.2.2.2.1) (by rw [hfrm b 5 (by omega)]; exact P.2.2.2.2.2.1)
      (by rw [hfrm b 6 (by omega)]; exact P.2.2.2.2.2.2.1) (by rw [hfrm b 7 (by omega)]; exact P.2.2.2.2.2.2.2.1)
      (by rw [hfrm b 8 (by omega)]; exact P.2.2.2.2.2.2.2.2) (by rw [hfrm b 0 (by omega)]; exact P.1)
      (c.x30 b).symm
      (fun j h1 h2 => by rw [(hw' b).2.2 j (by omega) (by omega)]; exact h26 b j h1 (by omega))
  · show eR _ _ _ _ 0#5 = eR _ _ _ _ 0#5
    rw [eR_lo _ _ _ _ _ (by decide), eR_lo _ _ _ _ _ (by decide), (hw' false).2.1, (hw' true).2.1]
  · intro h31'
    have e : ∀ b, eR (M b) B ((s false).regs.read 30) (w' b) 31#5 = w b 31#5 := fun b => by
      unfold eR; simp only [upd]; simp
      exact (hw' b).2.2 31#5 (by decide) (by decide)
    rw [e false, e true]; exact h31 h31'
  · intro a; exact ⟨((W false).perm a).trans ((hpv a).1.trans ((W true).perm a).symm),
      ((W false).vm a).trans ((hpv a).2.trans ((W true).vm a).symm)⟩
  · intro b
    exact Q812W2.imageLoaded_of (hld b) (hWT b) (fun x hx => ⟨by obtain ⟨c', hc, rfl⟩ := hx; rw [(hT b).mem]; exact hrw b c' hc, (hRA x hx).2.2⟩)
  · intro b
    obtain ⟨h1, h2, h3⟩ := hek b
    refine ⟨by rw [(hU b).tp, hEtp b], fun a ha => ?_, fun a ha => ?_⟩
    · rw [(hWT b).perm, (hWT b).vm]; exact h2 a ha
    · rw [(hWT b).rd a (fun hr => (hRA a hr).2.2 (Q812W2.img_frozen ha))]; exact h3 a ha
  · intro b a ha
    have hn : ¬ RegA g.groupAddr g.stride idx a := fun hr => ha (Or.inl (hRA a hr))
    obtain ⟨h1, h2, h3⟩ := hfr b a ha
    exact ⟨((hWT b).perm a).trans h1, ((hWT b).vm a).trans h2, ((hWT b).rd a hn).trans h3⟩
  · intro b a ha
    obtain ⟨h1, h2⟩ := hpk b a ha
    exact ⟨((hWT b).perm a).trans h1, ((hWT b).vm a).trans h2⟩
  · intro b
    have hP : eR (M b) B ((s false).regs.read 30) (w' b) 0#5 =
        g.slotAddr idx + BitVec.ofNat 64 (16 * off) := by
      rw [eR_lo _ _ _ _ _ (by decide), (hw' b).2.1, slot_tA rfl rfl, tA_add]
    have Q := post_slotted (c.acct b) (hgrow b) hsi' C hEx hgp (hB b)
      (fun ht i h1 h2 => by rw [(hT b).mem]; exact htz b ht i h1 h2) (hanl b) (by omega) c.r1 c.cb c.cn c.ct
      (sF := U b) (by rw [(hU b).mem, (hT b).mem]) (by rw [(hU b).os, (hT b).os])
      (by show (U b).os.physMemAvail = (T b).os.physMemAvail; rw [(hU b).os, (hT b).os])
    rw [hP, ← (hU b).mem]
    exact ⟨Q.2, Q.1⟩

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): after `alloc_slot`

`postSlot`: from the return site `0x100ca5c` of `alloc_slot` (`w0 = idx`, `0 ≤ idx < 32`) to
`0x100c8f8`: `w23 = idx`, `x21 = idx`, `w19` the context's counter, `x22` the active `meta` of the
class.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal

theorem ofNat_sw32 (c : Nat) (h : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ctx_off (sc : Nat) (h : sc < 48) :
    mallocCtxAddr + BitVec.ofNat 64 (8 * sc) + 0x50#64 = mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) := by
  unfold mallocCtxAddr
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem sx3 : ∀ sc, sc < 48 →
    BitVec.signExtend 64 (BitVec.ofNat 32 sc) <<< 3 = BitVec.ofNat 64 (8 * sc) := by
  decide

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {u : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem postSlot {idx sc : Nat} {AH : BitVec 64} {CN : BitVec 32}
    (hS : ∀ b, SV (E b) (S b) 0x100ca5c#64 SP (m b) (u b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, u b 0#5 = BitVec.ofNat 64 idx) (hidx : idx < 32)
    (h19 : ∀ b, u b 19#5 = BitVec.ofNat 64 sc) (hsc : sc < 48)
    (h25 : ∀ b, u b 25#5 = 0x1011000#64)
    (hah : ∀ b, U64At (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) AH)
    (hcn : ∀ b, U32At (m b) (mallocCtxAddr + 0xc#64) CN)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c8f8#64 SP (m b) w none (O b) ∧
      w 19#5 = BitVec.setWidth 64 CN ∧ w 21#5 = BitVec.ofNat 64 idx ∧ w 22#5 = AH ∧
      w 23#5 = BitVec.ofNat 64 idx ∧
      ∀ j : BitVec 5, (j = 20#5 ∨ 24 ≤ j.toNat) → w j = u b j) → TR k s T Q) :
    TR k s S Q := by
  refine stR hS hlt 0xba5c (.logicalShift .W32 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0) 0x100ca60#64 23#5
    (fun _ => BitVec.ofNat 64 idx) rfl
    (fun b => by rw [x_movw _ 23#5 0#5 rfl rfl, (hS b).regs, h0 b, ofNat_sw32 idx (by omega), (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine stJ hT hlt 0xba60 (.tbz .W32 true (.gpr 0#5) 31 0x1c#64) 0x100ca64#64 rfl
    (fun b => by
      have e : (BitVec.ofNat 64 idx)[31] = false := by
        have : idx < 2 ^ 31 := by omega
        simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
        exact Nat.testBit_lt_two_pow this
      simp [CpuState.readReg64, CpuState.setPC, CpuState.advancePC, (hT b).regs, (hT b).pc, upd, h0 b, e])
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xba64 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 0x218#12 false) 0x100ca68#64 0#5
    (fun _ => mallocCtxAddr) rfl (fun b => by
      simp [CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, (hT' b).regs, (hT' b).pc, upd, h25 b]; rfl) (fun T hT => ?_)
  clear hT'
  refine stR hT hlt 0xba68 (.bitfield .W64 .SBFM (.gpr 21#5) (.gpr 23#5) 0 31) 0x100ca6c#64 21#5
    (fun _ => BitVec.ofNat 64 idx) rfl
    (fun b => by rw [x_sxtw _ 21#5 23#5 rfl rfl, (hT b).regs]; simp [upd]; rw [sxtwV_small idx (by omega), (hT b).pc]; exact ⟨rfl, rfl⟩)
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xba6c (.addSubExt .W64 .ADD (.gpr 2#5) (.gpr 0#5) (.gpr 19#5) .SXTW 3) 0x100ca70#64 2#5
    (fun _ => mallocCtxAddr + BitVec.ofNat 64 (8 * sc)) rfl (fun b => by
      simp [CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
        CpuState.advancePC, Q812W2.addWC_add, (hT' b).regs, (hT' b).pc, upd, h19 b]
      rw [sx3 sc hsc]) (fun T hT => ?_)
  clear hT'
  have hc := fun b => Q812C.u32_read (hcn b)
  refine sLd hT hlt 0xba70 .W32 .W32 19#5 (.Offset (.gpr 0#5) 0xc#64) (mallocCtxAddr + 0xc#64)
    (fun _ => BitVec.setWidth 64 CN) rfl
    (fun b => by simp [CpuState.readReg64, (hT b).regs, upd]) (fun b => (hc b).2) (fun b => by simp [Q772.ldVal, Mem.readSized, (hc b).1]) (fun T hT' => ?_)
  clear hT
  have ha := fun b => Q812C.u64_read (hah b)
  refine sLd hT' hlt 0xba74 .W64 .X64 22#5 (.Offset (.gpr 2#5) 0x50#64)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (fun _ => AH) rfl
    (fun b => by simp [CpuState.readReg64, (hT' b).regs, upd]; rw [ctx_off sc hsc]) (fun b => (ha b).2)
    (fun b => by simp [Q772.ldVal, Mem.readSized, (ha b).1]) (fun T hT => ?_)
  clear hT'
  refine stJ hT hlt 0xba78 (.b 0xfffffffffffffe80#64) 0x100c8f8#64 rfl
    (fun b => by simp [CpuState.setPC, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine H T (fun b => ⟨_, (hT' b).weak, by simp [upd], by simp [upd], by simp [upd], by simp [upd],
    fun j hj => ?_⟩)
  have n0 : j ≠ 0#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have n2 : j ≠ 2#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have n19 : j ≠ 19#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have n21 : j ≠ 21#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have n22 : j ≠ 22#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  have n23 : j ≠ 23#5 := by rcases hj with rfl | hj <;> first | decide | (rintro rfl; simp at hj)
  simp [upd, n0, n2, n19, n21, n22, n23]

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the call to `alloc_slot`

`slotPath`: at `0x100ca50` (`w19 = sc`, the frame written), `x1 = req`, `w0 = sc`, `bl alloc_slot`
under `ml2_allocSlotOk` (its budgets from `ml2_physRoom`/`ml2_vaRoom` at the entry), then
`postSlot` and `finishM` to the stop.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## State congruences -/

theorem mbody_congr {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (h1 : s'.mem = s.mem) (h2 : s'.os = s.os)
    (h : MBody env L st rs fl s) : MBody env L st rs fl s' := by
  cases s; cases s'
  simp only at h1 h2
  subst h1 h2
  exact h

theorem il_congr {s s' : State} (h1 : s'.mem = s.mem) (h : ImageLoaded s) : ImageLoaded s' := by
  unfold ImageLoaded at *; rw [h1]; exact h

theorem mgrow_congr {st st' : MallocngState} {rs rs' : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s₀ s s₀' s' : State} (h : MGrow st st' rs rs' fl s₀ s)
    (h1 : s₀'.physMemAvail = s₀.physMemAvail) (h2 : ∀ a, s₀'.mem.perm a = s₀.mem.perm a)
    (h3 : s'.physMemAvail = s.physMemAvail) (h4 : ∀ a, s'.mem.perm a = s.mem.perm a) :
    MGrow st st' rs rs' fl s₀' s' := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨by rw [h1, h3]; exact a1, fun a ha => ?_, a3⟩
  rw [h4] at ha
  rcases a2 a ha with h' | h'
  · left; rw [h2]; exact h'
  · right; exact h'

theorem varoom_tr {m m' : Memory} {k k' B : Nat} (hp : ∀ a, m'.perm a = m.perm a) (hk : k' ≤ k)
    (h : VaRoom m k B) : VaRoom m' k' B := by
  obtain ⟨I, T, ⟨ivs, h1, h2, h3⟩, h4⟩ := h
  refine ⟨I, T, ⟨ivs, h1, h2, fun a ha hm => h3 a ha (by rw [← hp]; exact hm)⟩, ?_⟩
  have : k' * B ≤ k * B := Nat.mul_le_mul_right _ hk
  have : (I + k' + 1) * (B + 8192) ≤ (I + k + 1) * (B + 8192) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) : EnvKept s₀ s₂ :=
  ⟨h₂.1.trans h₁.1, fun a ha => ⟨(h₂.2.1 a ha).1.trans (h₁.2.1 a ha).1,
    (h₂.2.1 a ha).2.trans (h₁.2.1 a ha).2⟩, fun a ha => (h₂.2.2 a ha).trans (h₁.2.2 a ha)⟩

theorem pR_lo (u : State) (B : BitVec 64) (req : Nat) (j : BitVec 5)
    (h : j = 23#5 ∨ (26 ≤ j.toNat ∧ j.toNat ≤ 28) ∨ j = 31#5) : pR u B req j = u.regs.read j := by
  have n1 : j ≠ 1#5 := by rcases h with rfl | ⟨a, b⟩ | rfl <;> first | decide | (rintro rfl; simp at a)
  have n29 : j ≠ 29#5 := by rcases h with rfl | ⟨a, b⟩ | rfl <;> first | decide | (rintro rfl; simp at b)
  have n20 : j ≠ 20#5 := by rcases h with rfl | ⟨a, b⟩ | rfl <;> first | decide | (rintro rfl; simp at a)
  have n0 : j ≠ 0#5 := by rcases h with rfl | ⟨a, b⟩ | rfl <;> first | decide | (rintro rfl; simp at a)
  unfold pR; simp [upd, n1, n29, n20, n0]

theorem ahm_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {sc : Nat} (hh : (st.activeRings.getD sc []).head? = some g.groupId) :
    activeHeadMeta st sc = g.metaAddr := by
  unfold activeHeadMeta; rw [hh]; dsimp only
  cases hf : st.groups.find? (fun x => x.groupId == g.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf g hg; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have : x = g := nodup_map_inj (si_ids hsi) hx hg (by simpa using he)
    rw [this]

/-- The secrets at the call: every register but `x0`, `x1`, `x30` (and `x31` unless the caller's),
the flags, the caller's memory secrets and the stack below the entry `sp`. -/

theorem ahm_eq_T {st : MallocngState} (hsi : StateInvTrim st) {g : GroupDesc} (hg : g ∈ st.groups)
    {sc : Nat} (hh : (st.activeRings.getD sc []).head? = some g.groupId) :
    activeHeadMeta st sc = g.metaAddr := by
  unfold activeHeadMeta; rw [hh]; dsimp only
  cases hf : st.groups.find? (fun x => x.groupId == g.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf g hg; simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    have : x = g := nodup_map_inj (si_ids_T hsi) hx hg (by simpa using he)
    rw [this]

/-- The secrets at the call: every register but `x0`, `x1`, `x30` (and `x31` unless the caller's),
the flags, the caller's memory secrets and the stack below the entry `sp`. -/

def secS (p : HeapArgs) (s₀ : State) : Arm64Ct.Secrets :=
  { regs := fun i => i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 30#5 ∧ (i = 31#5 → p.sec.regs i), vlo := p.sec.vlo,
    vhi := p.sec.vhi, flags := True, mem := fun a => p.sec.mem a ∨ stackBelow p.stackLo s₀.sp a }

/-- The call's parameter. -/
def qS (p : HeapArgs) (s₀ : State) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (sc Bv : Nat) :
    MArgs :=
  { sec := secS p s₀, L := p.L, st := st, rs := rs, fl := [], stackLo := p.stackLo, sc := sc,
    req := p.req, gPos := 0, idx := 0, B := Bv }

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem slotPath (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs) {sc : Nat} {S : Bool → State}
    {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (s b) (S b) 0x100ca50#64 ((s false).sp + 0xffffffffffffffb0#64)
      (pM (s b) ((s false).sp + 0xffffffffffffffb0#64)) (w b) none (s b).os)
    (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc)
    (hkr : ∀ b, KR (fun b => pR (s b) ((s false).sp + 0xffffffffffffffb0#64) p.req) b (w b))
    (hsc : sc < 48) (hfit : p.req + 4 ≤ 16 * sizeClassUnits sc) (hthr : p.req ≤ 131051) :
    TR k s S (QM env p s) := by
  generalize hBd : (s false).sp + 0xffffffffffffffb0#64 = B at hS hkr
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal : B.toNat % 16 = 0 := by have := c.al false; omega
  have hFW : ∀ b a, FW B a → stackBelow p.stackLo (s b).sp a := by
    rintro b a ⟨c', hc, rfl⟩
    unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega), c.sp b]; omega
  have hW : ∀ b, Q772.Wrote (FW B) (s b).mem (pM (s b) B) := fun b =>
    pM_wrote (fun c' hc => ((c.stk b).2.2 _ (hFW b _ ⟨c', hc, rfl⟩)).1)
  have hFWo : ∀ b a, FW B a → env.others a ∧ ¬ InImage a := fun b a ha =>
    ⟨c.oth b a (hFW b a ha), ((c.stk b).2.2 a (hFW b a ha)).2⟩
  -- the arguments and the call
  have hw20 : ∀ b, w b 20#5 = BitVec.ofNat 64 p.req := fun b => by
    rw [(hkr b).2.2 20#5 (Or.inl rfl)]; unfold pR; simp [upd]
  refine stR hS hlt 0xba50 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) 0x100ca54#64 1#5
    (fun _ => BitVec.ofNat 64 p.req) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hS b).regs, hw20 b, (hS b).pc]; rfl)
    (fun T hT => ?_)
  refine stR hT hlt 0xba54 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) 0x100ca58#64 0#5
    (fun _ => BitVec.ofNat 64 sc) rfl
    (fun b => by
      rw [x_movw _ 0#5 19#5 rfl rfl, (hT b).regs]; simp only [upd]
      rw [if_neg (by decide), h19 b, ofNat_sw32 sc (by omega), (hT b).pc]; rfl)
    (fun T hT' => ?_)
  clear hT
  refine stR hT' hlt 0xba58 (.bl 0xfffffffffffff3cc#64) 0x100be24#64 30#5 (fun _ => 0x100ca5c#64) rfl
    (fun b => by rw [x_bl, (hT' b).pc]; rfl) (fun T2 hT2 => ?_)
  clear hT'
  -- the budgets
  obtain ⟨hrep0, hsep0, habs0, -⟩ := c.body false
  have hmacc := mbody_metaAccounted (c.body false)
  obtain ⟨Bv, hB1, hB2, -, hB3⟩ := ChachaPolyCt.ml2_vaRoom env p.L p.R p.b p.n p.t st rs (s false)
    c.si c.mx habs0 hsep0 (c.body false).2.2.2.2.2.2.2.1 hmacc (c.acct false) c.cn
  have hph : ∀ b, mallocPhysCost p.req + 8192 ≤ (s b).physMemAvail := fun b =>
    ChachaPolyCt.ml2_physRoom p.L p.R p.b p.n p.t st rs (s b) c.si c.mx habs0 hmacc (c.acct b) p.req c.cb
  have hmpc : mallocPhysCost p.req = 1081344 := by
    unfold mallocPhysCost mmapThreshold; rw [if_pos (by omega)]
  have W2 : ∀ b, Q772.Wrote (FW B) (s b).mem (T2 b).mem := fun b => by rw [(hT2 b).mem]; exact hW b
  have hperm : ∀ b a, (T2 b).mem.perm a = (s false).mem.perm a := fun b a => by
    rw [(W2 b).perm]; cases b
    · rfl
    · exact (c.low.2.2.2.2.1 a).symm
  have hreg2 : ∀ b (j : BitVec 5), (T2 b).regs.read j =
      upd (upd (upd (w b) 1#5 (BitVec.ofNat 64 p.req)) 0#5 (BitVec.ofNat 64 sc)) 30#5 0x100ca5c#64 j :=
    fun b j => (hT2 b).regs j
  have hil2 : ∀ b, ImageLoaded (T2 b) := fun b =>
    Q812W2.imageLoaded_of (c.ld b) (W2 b) (fun x hx => ⟨((c.stk b).2.2 x (hFW b x hx)).1, (hFWo b x hx).2⟩)
  have hHF : ∀ b, HeapFrame env p.L (s b) (T2 b) := fun b =>
    ⟨fun a => ⟨(W2 b).perm a, (W2 b).vm a⟩,
      fun a hl ho _ => (W2 b).rd a (fun hf => ho (hFWo b a hf).1),
      by rw [(hT2 b).os], by rw [(hT2 b).os],
      by show (T2 b).os.physMemAvail = (s b).os.physMemAvail; rw [(hT2 b).os], (hT2 b).tp⟩
  have hB2' : ∀ b, MBody env p.L st rs [] (T2 b) := fun b => mbody_frame c.si (c.body b) (hHF b)
  have hw31 : ∀ b, w b 31#5 = (s b).regs.read 31#5 := fun b => by
    rw [(hkr b).2.2 31#5 (Or.inr (Or.inr (by decide)))]
    exact pR_lo _ _ _ _ (Or.inr (Or.inr rfl))
  refine Arm64Ct.treach_call (ChachaPolyCt.ml2_allocSlotOk_v3 k hk env) (qS p (s false) st rs sc Bv)
    (fun b => (hT2 b).pc) (fun b => (hT2 b).status) hil2 (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_)
    (fun wo U hcs hil hlow hpost => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [(hT2 b).pc, hreg2] at h; simp [upd] at h
    · rw [(hT2 b).status] at h; cases h
    · rw [(hT2 b).status] at h; cases h
  · refine ⟨⟨by rw [(hT2 b).tp]; exact (c.eok b).1, fun a ha => (W2 b).isRw ((c.eok b).2.1 a ha),
      fun a ha => by
        rw [(W2 b).rd a (fun hf => (hFWo b a hf).2 (Q812W2.img_vmlock ha))]; exact (c.eok b).2.2 a ha⟩,
      (hT2 b).dit, by rw [(hT2 b).sp]; exact hal, by rw [hreg2]; simp [upd], ?_⟩
    refine ⟨c.si, anl_vm (fun a => (W2 b).vm a) rfl rfl (c.anl b), c.mx, c.net, hB2' b, ⟨fun a ha => ?_, by simp [qS, secS], fun a ha => ?_⟩,
      by simp [qS, secS], by simp [qS, secS], ⟨?_, ?_, fun a ha => ?_⟩,
      by rw [hreg2]; simp [upd, qS], by rw [hreg2]; simp [upd, qS], hsc, c.r1,
      by show p.req + 4 ≤ sizeClassUnits sc * UNIT; unfold UNIT; omega, ?_, hB1, fun _ => hB2,
      varoom_tr (hperm b) (by simp only [qS]; by_cases hm : metaShort st (slotDepth sc) = true <;> simp [hm]) hB3⟩
    · rcases ha with h | h
      · exact c.secm a h
      · exact Or.inr (c.oth false a h)
    · refine c.oth b a ?_
      simp only [qS] at ha; unfold stackBelow at *; rw [(hT2 b).sp] at ha; have := hlt b; omega
    · show p.stackLo.toNat + (336 + 96 * (1 + (24 - sc))) ≤ (T2 b).sp.toNat
      rw [(hT2 b).sp, hBn]; omega
    · rw [(hT2 b).sp]; omega
    · have hb : stackBelow p.stackLo (s b).sp a := by
        simp only [qS] at ha; unfold stackBelow at *; rw [(hT2 b).sp] at ha; have := hlt b; omega
      have := (c.stk b).2.2 a hb
      exact ⟨(W2 b).isRw this.1, this.2⟩
    · show _ ≤ (T2 b).os.physMemAvail
      rw [(hT2 b).os]
      have := hph b
      change _ ≤ (s b).physMemAvail
      simp only [qS]; by_cases hm : metaShort st (slotDepth sc) = true <;> simp [hm] <;> omega
  · obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hreg2, hreg2]
      simp only [qS, secS, not_and, Decidable.not_not] at hi
      by_cases e0 : i = 0#5
      · subst e0; simp [upd]
      by_cases e1 : i = 1#5
      · subst e1; simp [upd]
      by_cases e30 : i = 30#5
      · subst e30; simp [upd]
      obtain ⟨rfl, h'⟩ := Classical.not_imp.1 (hi e0 e1 e30)
      simp only [upd, if_neg (show (31#5 : BitVec 5) ≠ 30#5 by decide),
        if_neg (show (31#5 : BitVec 5) ≠ 0#5 by decide), if_neg (show (31#5 : BitVec 5) ≠ 1#5 by decide)]
      rw [hw31, hw31]; exact lr 31#5 h'
    · rw [(hT2 false).vregs, (hT2 true).vregs]; exact lvl i hi
    · rw [(hT2 false).vregs, (hT2 true).vregs]; exact lvh i hi
    · rw [(W2 false).perm, (W2 true).perm]; exact lp a
    · rw [(W2 false).vm, (W2 true).vm]; exact lv a
    · rw [(hT2 false).mem, (hT2 true).mem]
      exact pM_ML (A := fun a => p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a)
        (fun a ha => lm a (fun h => ha (Or.inl h))) (fun a hf => Or.inr (hFW false a hf)) a ha
    · rw [(hT2 false).sp, (hT2 true).sp]
    · rw [(hT2 false).pc, (hT2 true).pc]
    · rw [(hT2 false).tp, (hT2 true).tp]; exact ltp
    · rw [(hT2 false).fpsr, (hT2 true).fpsr]; exact lfp
    · rw [(hT2 false).dit, (hT2 true).dit]
    · rw [(hT2 false).excl, (hT2 true).excl]; exact lex
    · rw [(hT2 false).status, (hT2 true).status]
    · rw [(hT2 false).os, (hT2 true).os]; exact los
  · intro v hv' hr
    rw [(hT2 b).sp]
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1]; exact hlt b
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; have := hlt b; omega
    · left; exact h
  -- after the call
  have hP : ∀ b, MCallPost env p.L st rs [] p.stackLo (T2 b) (U b) := fun b => (hpost b).2.2.1
  have hx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 wo.idx := fun b => (hpost b).2.2.2.1
  have hsi' : StateInvTrim wo.st := (hpost false).2.2.2.2.1
  have hBU : ∀ b, MBody env p.L (claimSlot wo.st wo.gPos wo.idx) wo.rs [] (U b) := fun b =>
    (hpost b).2.2.2.2.2.2.1
  have hgr : ∀ b, MGrow st wo.st rs wo.rs [] (T2 b) (U b) := fun b => (hpost b).2.2.2.2.2.2.2.1
  have hcl : ∀ b, ClaimOk sc p.req wo.st wo.gPos wo.idx (U b) := fun b => (hpost b).2.2.2.2.2.2.2.2
  obtain ⟨g, hgp, hgsc, hhead, hfree, hbit, hstr, hEx, -⟩ := hcl false
  have htz : ∀ b, TrimmedGroup g → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      (U b).mem.read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8 := fun b => by
    obtain ⟨g', hgp', -, -, -, -, -, -, htz'⟩ := hcl b
    rw [hgp] at hgp'; cases hgp'
    exact htz'
  have hg : g ∈ wo.st.groups := List.mem_of_getElem? hgp
  have hidx : wo.idx < 32 := by
    obtain ⟨h, hs⟩ := hfree
    have hl : wo.idx < g.slots.length := by
      rcases Nat.lt_or_ge wo.idx g.slots.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hs; cases hs
    have := (gfacts_T (si_wf_T hsi' g hg)).len
    obtain ⟨_, _, _, _, _, h5, _⟩ := si_wf_T hsi' g hg
    omega
  have hAR : ∀ b, AbiReturn (T2 b) (U b) := fun b => (hP b).1
  have hUk : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j =
      upd (upd (upd (w b) 1#5 (BitVec.ofNat 64 p.req)) 0#5 (BitVec.ofNat 64 sc)) 30#5 0x100ca5c#64 j :=
    fun b j h1 h2 => by rw [(hAR b).2.2.2.1 j h1 h2, hreg2]
  have hUw : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = w b j := by
    intro b j h1 h2
    rw [hUk b j h1 h2]
    have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
    have n1 : j ≠ 1#5 := by rintro rfl; simp at h1
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    simp [upd, n0, n1, n30]
  have hU : ∀ b, SV (U b) (U b) 0x100ca5c#64 B (U b).mem (fun j => (U b).regs.read j) none (U b).os :=
    fun b =>
    { pc := by rw [(hAR b).2.1, hreg2]; simp [upd]
      sp := by rw [(hAR b).2.2.1, (hT2 b).sp]
      mem := rfl
      regs := fun j => rfl
      fl := fun _ hp => by cases hp
      vregs := rfl
      status := (hAR b).1
      dit := by rw [(hpost b).2.1, (hT2 b).dit]
      tp := rfl
      fpsr := rfl
      excl := rfl
      os := rfl
      code := Q772.code_of_loaded (hil b) }
  have hctxU : ∀ b, CtxRep (U b).mem (claimSlot wo.st wo.gPos wo.idx) := fun b => (hBU b).1.1
  have hcl_eq := claim_eq (idx := wo.idx) hgp (si_ids_T hsi')
  refine postSlot (idx := wo.idx) (sc := sc) hU hlt hx0 hidx
    (fun b => by rw [hUw b 19#5 (by decide) (by decide)]; exact h19 b) hsc
    (fun b => by rw [hUw b 25#5 (by decide) (by decide)]; exact (hkr b).2.1)
    (fun b => (hctxU b).2.2.2.2.2.2.2.2.2.2.2.1 sc hsc) (fun b => (hctxU b).2.2.1) (fun T3 hT3 => ?_)
  obtain ⟨w3, hw3⟩ := exW hT3
  obtain ⟨lr', lvl', lvh', lf', lp', lv', lm', lsp', lpc', ltp', lfp', ldit', lex', lst', los'⟩ := hlow
  have hnm : ∀ b a, FW B a → ¬ MFp p.L st rs [] p.stackLo (T2 b) a := by
    intro b a ha
    rintro (⟨hr, -, -⟩ | hs | ⟨hn, -⟩ | hst | he)
    · exact (hsep0.1 a hr).2.2.1 (hFWo b a ha).1
    · exact (hFWo b a ha).2 (heapStatic_image hs)
    · have := ((W2 b).isRw ((c.stk b).2.2 a (hFW b a ha)).1).1
      rw [hn] at this; cases this
    · obtain ⟨c', hc, rfl⟩ := ha
      unfold stackBelow at hst; rw [(hT2 b).sp, toNat_add_ofNat _ _ (by omega)] at hst; omega
    · exact (hFWo b a ha).2 (errno_image he)
  have hfrB : ∀ b a, FW B a → (U b).mem.read8 a = (pM (s b) B).read8 a := fun b a ha => by
    rw [((hP b).2.1 a (hnm b a ha)).2.2, (hT2 b).mem]
  have hTU : ∀ b, (T3 b).mem = (U b).mem := fun b => (hw3 b).1.mem
  have hTUo : ∀ b, (T3 b).os = (U b).os := fun b => (hw3 b).1.os
  refine finishM c (E := U) (T := T3) (M := fun b => (U b).mem) (w := w3) (O := fun b => (U b).os)
    (st' := wo.st) (rs' := wo.rs) (gPos := wo.gPos) (idx := wo.idx) (sc := sc) (g := g)
    (fun b i h1 h2 => by rw [(hAR b).2.2.2.2 i h1 h2, (hT2 b).vregs])
    (fun b => by rw [(hpost b).1.1, (hT2 b).tp]) lfp' lex'
    (fun b => by rw [hBd]; exact (hw3 b).1)
    (fun b => by
      rw [(hw3 b).2.1, hcl_eq])
    (fun b => by
      rw [(hw3 b).2.2.2.2.2 20#5 (Or.inl rfl), hUw b 20#5 (by decide) (by decide)]; exact hw20 b)
    (fun b => (hw3 b).2.2.1)
    (fun b => by
      rw [(hw3 b).2.2.2.1, hcl_eq, activeHead_cl]
      exact ahm_eq_T hsi' hg hhead)
    (fun b => (hw3 b).2.2.2.2.1)
    (fun b => by
      rw [(hw3 b).2.2.2.2.2 24#5 (Or.inr (by decide)), hUw b 24#5 (by decide) (by decide)]
      exact (hkr b).1)
    (fun b j h1 h2 => by
      rw [(hw3 b).2.2.2.2.2 j (Or.inr (by omega)), hUw b j (by omega) (by omega),
        (hkr b).2.2 j (Or.inr (Or.inr h1))]
      exact pR_lo _ _ _ _ (Or.inr (Or.inl ⟨h1, h2⟩)))
    (fun h31 => by
      rw [(hw3 false).2.2.2.2.2 31#5 (Or.inr (by decide)), (hw3 true).2.2.2.2.2 31#5 (Or.inr (by decide))]
      exact lr' 31#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, qS, secS, h31]))
    (fun b i hi => by
      rw [hBd]
      exact Q772.read64_congr (P := FW B) (fun a ha => hfrB b a ha) (fa B i)
        (fun j hj => fa_inSet B i (by omega) j hj))
    (fun b c' hc => by
      rw [hBd]
      have hf : FW B (B + BitVec.ofNat 64 c') := ⟨c', hc, rfl⟩
      exact Q772.isRw_congr ⟨((hP b).2.1 _ (hnm b _ hf)).1, ((hP b).2.1 _ (hnm b _ hf)).2.1⟩
        ((W2 b).isRw ((c.stk b).2.2 _ (hFW b _ hf)).1))
    hsi' (fun b => mbody_congr (hTU b) (hTUo b) (hBU b))
    (fun b => mgrow_congr (hgr b) (by show (s b).os.physMemAvail = (T2 b).os.physMemAvail; rw [(hT2 b).os])
      (fun a => ((W2 b).perm a).symm)
      (by show (T3 b).os.physMemAvail = (U b).os.physMemAvail; rw [hTUo b]) (fun a => by rw [hTU b]))
    (fun b => anl_vm (fun a => by rw [hTU b]) rfl rfl (hpost b).2.2.2.2.2.1)
    hgp hgsc hsc hfree hbit hstr hEx htz hthr (fun a => ⟨lp' a, lv' a⟩)
    (fun a ha => lm' a (fun h => ha ?_)) los'
    (fun b => il_congr (hTU b) (hil b))
    (fun b => envKept_trans ⟨(hT2 b).tp, fun a _ => ⟨(W2 b).perm a, (W2 b).vm a⟩,
        fun a ha => (W2 b).rd a (fun hf => (hFWo b a hf).2 (Q812W2.img_frozen ha))⟩
      (envKept_trans (hpost b).1 ⟨(hw3 b).1.tp, fun a _ => by rw [hTU b]; exact ⟨rfl, rfl⟩,
        fun a _ => by rw [hTU b]⟩))
    (fun b => memFrame_trans (fun a ha => ⟨(W2 b).perm a, (W2 b).vm a,
        (W2 b).rd a (fun hf => ha (Or.inr (Or.inr (Or.inl (hFW b a hf)))))⟩)
      (memFrame_trans (mcallPost_memFrame (hP b) (hB2' b) (fun a h => Or.inl h)
        (by rw [(hT2 b).sp]; exact Nat.le_of_lt (hlt b)))
        (fun a _ => by rw [hTU b]; exact ⟨rfl, rfl, rfl⟩)))
    (fun b => permKept_trans (fun a _ => ⟨(W2 b).perm a, (W2 b).vm a⟩)
      (permKept_trans (mcallPost_permKept (hP b) (hB2' b).2.2.2.1
        (fun a ha => c.oth b a (by unfold stackBelow at *; rw [(hT2 b).sp] at ha; have := hlt b; omega))
        (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.1))
        (fun a _ => by rw [hTU b]; exact ⟨rfl, rfl⟩)))
    (fun b => by have := mcallPost_os (hP b); rw [(hT2 b).os] at this; exact this)
  -- the secret memory
  simp only [mSecOut, Arm64Ct.Secrets.afterCall, qS, secS, heapSecOut] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr h
  · right; unfold stackBelow at *; rw [(hT2 false).sp] at h; have := hlt false; omega

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim

The pure facts of the head group of a class with a nonzero `meta` (`headFacts`), the `MBody` of
the claimed state after the `avail_mask` store (`mbody_av`), and `inlinePath`: from `0x100c8b0`,
`inlineRun`, then `slotPath` (empty mask) or `finishM` (claimed slot).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem si_rings {st : MallocngState} (hsi : StateInv st) (sc : Nat) (hsc : sc < st.activeRings.length) :
    ∀ gid ∈ st.activeRings[sc]'hsc, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact (h sc hsc).2.1

theorem si_init {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups) :
    st.initDone = 1 := by
  obtain ⟨h0, _, _, _, _, _, h6, _⟩ := hsi
  rcases Nat.lt_or_ge st.initDone 1 with h | h
  · have := (h6 (by omega)).2.2.2.2.2.1
    rw [this] at hg; cases hg
  · omega

theorem si_len {st : MallocngState} (hsi : StateInv st) : st.activeRings.length = 48 := by
  obtain ⟨_, _, _, _, _, h, _⟩ := hsi
  exact h

/-- The head group of class `sc` when its `meta` is nonzero. -/
theorem head_grp {st : MallocngState} (hsi : StateInv st) {sc : Nat} (hsc : sc < 48)
    (hne : activeHeadMeta st sc ≠ 0#64) :
    ∃ g ∈ st.groups, (st.activeRings.getD sc []).head? = some g.groupId ∧ g.sc = sc := by
  have hl : sc < st.activeRings.length := by rw [si_len hsi]; exact hsc
  have hgd : st.activeRings.getD sc [] = st.activeRings[sc]'hl := by
    simp [List.getD_eq_getElem?_getD, hl]
  cases hh : (st.activeRings.getD sc []).head? with
  | none =>
    unfold activeHeadMeta at hne; rw [hh] at hne; exact absurd rfl hne
  | some gid =>
    have hm : gid ∈ st.activeRings[sc]'hl := by
      rw [← hgd]; exact List.mem_of_mem_head? hh
    obtain ⟨g, hg, h1, h2⟩ := si_rings hsi sc hl gid hm
    exact ⟨g, hg, by rw [h1], h2⟩

/-- A group of class `sc < 48` with a nonzero `avail_mask`: each set bit is a free slot, the
stride holds the class's stride, and the group is not trimmed. -/
theorem avail_facts {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (hsc : g.sc < 48) (hav : g.availMask ≠ 0#32) :
    sizeClassStride g.sc ≤ g.stride ∧ ¬ TrimmedGroup g ∧
      ∀ idx, g.availMask.getLsbD idx = true → ∃ h, g.slots[idx]? = some (.free h) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _, h14, _, _, h17, _, _, h20, _, _, _, h24⟩ :=
    si_wf hsi g hg
  have hs := h14 hsc (Or.inl hav)
  refine ⟨hs, fun ⟨_, hli, hmp, hlt⟩ => ?_, fun idx hb => ?_⟩
  · have := (h12 hmp).2.2.2.1
    rw [hli] at this; omega
  · have h2 := le_of_getLsbD hb
    have hidx : idx < g.slots.length := by
      rw [h17]
      rcases Nat.lt_or_ge idx (g.lastIdx + 1) with h | h
      · exact h
      · have : 2 ^ (g.lastIdx + 1) ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) h
        omega
    have hc := h24 idx hidx
    have hbs : ((g.availMask ||| g.freedMask).getLsbD idx || decide (g.activeIdx < idx)) = true := by
      simp [hb]
    rw [List.getElem?_eq_getElem hidx]
    revert hc
    cases g.slots[idx] with
    | free h => intro _; exact ⟨h, rfl⟩
    | userAlloc aid req off =>
      intro hc; simp only at hc; rw [hbs] at hc; cases hc.1
    | nestedGroup cgid preq off =>
      intro hc; simp only at hc; rw [hbs] at hc; cases hc.1

theorem mextra_ex {st : MallocngState} (mx : MExtraInv st) (net : NoEmptyTrimmed st) (gid : Nat) :
    MExtraExcept st gid :=
  ⟨fun g hg _ he => mx.1 g hg he, fun g1 h1 g2 h2 _ _ e1 e2 hs => mx.2.1 g1 h1 g2 h2 e1 e2 hs,
    mx.2.2, fun g hg _ ht => net g hg ht⟩

theorem u32At_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

theorem bytesAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (W : Q772.Wrote A m m') (h : ∀ i, i < bs.length → ¬ A (a + BitVec.ofNat 64 i))
    (hb : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨W.isRw (hb i hi).1, by rw [W.rd _ (h i hi)]; exact (hb i hi).2⟩

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim to the stop

`inlinePath`: at `0x100c8b0` with the class's head `meta` nonzero: `inlineRun` on its group's
`avail_mask`; an empty mask goes to `alloc_slot` (`slotPath`), a nonempty one claims its lowest set
bit and runs `finishM` with the entry state's pure state.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem avb_of {M : BitVec 64} {i : Nat} (hi : i < 4) : AvB M (M + 0x18#64 + BitVec.ofNat 64 i) :=
  ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

theorem ctx_img {i : Nat} (hi : i < 4) : InImage (mallocCtxAddr + 0xc#64 + BitVec.ofNat 64 i) := by
  have : i < 2 ^ 64 := by omega
  simp only [InImage, InRange, mallocCtxAddr]
  bv_omega

theorem libc3_img : InImage (libcAddr + 3#64) := by
  simp only [InImage, InRange, libcAddr]; bv_omega

/-- `MBody` of the claimed state after the `avail_mask` store, from the entry's. -/
theorem mbody_av {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s s' : State} {gid idx : Nat} (hB : MBody env L st rs [] s) (h1 : st.initDone = 1)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hl : ∀ a, InImage a → s'.mem.read8 a = s.mem.read8 a)
    (hrep : MRep s' (clS st gid idx)) : MBody env L (clS st gid idx) rs [] s' := by
  obtain ⟨-, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hlive' : HeapLive env L s' := ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => by
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨Q772.isRw_congr (hp a) x, y, z⟩⟩⟩
  have hstart' : MStart env L st s' := fun h0 => by rw [h1] at h0; cases h0
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hp _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hp a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hp a).1]; exact hrm a h
  have hl3' : s'.mem.read8 (libcAddr + 3#64) = 0#8 := by rw [hl _ libc3_img]; exact hl3
  have hl48' : readLe s'.mem (libcAddr + 48#64) 8 = 4096 := by
    rw [readLe_congr 8 _ (fun j hj => hl _ (libc_image (libc_in j 48 (by omega))))]; exact hl48
  exact mbody_cl.2 ⟨hrep, hsep, habs, hlive', hstart', hanon', hom', hair, hrm', hcnt, hfl, hl3', hl48'⟩

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem inlinePath (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs) {sc : Nat} {S : Bool → State}
    {w : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (s b) (S b) 0x100c8b0#64 ((s false).sp + 0xffffffffffffffb0#64)
      (pM (s b) ((s false).sp + 0xffffffffffffffb0#64)) (w b) none (s b).os)
    (h19 : ∀ b, w b 19#5 = BitVec.ofNat 64 sc) (h22 : ∀ b, w b 22#5 = activeHeadMeta st sc)
    (hkr : ∀ b, KR (fun b => pR (s b) ((s false).sp + 0xffffffffffffffb0#64) p.req) b (w b))
    (hsc : sc < 48) (hfit : p.req + 4 ≤ 16 * sizeClassUnits sc) (hthr : p.req ≤ 131051)
    (hne : activeHeadMeta st sc ≠ 0#64) :
    TR k s S (QM env p s) := by
  generalize hBd : (s false).sp + 0xffffffffffffffb0#64 = B at hS hkr
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hFW : ∀ b a, FW B a → stackBelow p.stackLo (s b).sp a := by
    rintro b a ⟨c', hc, rfl⟩
    unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega), c.sp b]; omega
  have hW : ∀ b, Q772.Wrote (FW B) (s b).mem (pM (s b) B) := fun b =>
    pM_wrote (fun c' hc => ((c.stk b).2.2 _ (hFW b _ ⟨c', hc, rfl⟩)).1)
  have hFWo : ∀ b a, FW B a → env.others a ∧ ¬ InImage a := fun b a ha =>
    ⟨c.oth b a (hFW b a ha), ((c.stk b).2.2 a (hFW b a ha)).2⟩
  -- the head group
  obtain ⟨g, hg, hhead, hgsc⟩ := head_grp c.si hsc hne
  obtain ⟨gPos, hgp⟩ := List.mem_iff_getElem?.1 hg
  have hMT : activeHeadMeta st sc = g.metaAddr := ahm_eq c.si hg hhead
  obtain ⟨hrep0, hsep0, habs0, -⟩ := c.body false
  have hmeta : ∀ a, AvB g.metaAddr a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := by
    intro a ha
    have hm := avB_in c.si hg ha
    have := hsep0.1 a (Or.inr (Or.inl hm))
    exact ⟨this.2.2.1, this.2.2.2, meta_noLive c.si hsep0 habs0 hm⟩
  have hgr0 : ∀ b, GroupRep (s b).mem g := fun b => (c.body b).1.2.2.2.1 g hg
  have havs : ∀ b, U32At (s b).mem (g.metaAddr + 0x18#64) g.availMask := fun b => (hgr0 b).2.2.2.1
  have hav : ∀ b, U32At (pM (s b) B) (g.metaAddr + 0x18#64) g.availMask := fun b =>
    bytesAt_wrote (hW b) (fun i hi hf => (hmeta _ (avb_of (by simpa [leBytes32] using hi))).1
      (hFWo b _ hf).1) (havs b)
  have hrw4 : ∀ b, Q772.RwN (pM (s b) B) (g.metaAddr + 0x18#64) 4 := fun b i hi =>
    (hav b i (by simp [leBytes32]; exact hi)).1
  have WA : ∀ b, Q772.Wrote (AvB g.metaAddr) (pM (s b) B) (clM (pM (s b) B) g.metaAddr g.availMask) :=
    fun b => Q772.Wrote.w32 _ (fun i hi => avb_of hi) (hrw4 b)
  have WT : ∀ b, Q772.Wrote (fun a => FW B a ∨ AvB g.metaAddr a) (s b).mem
      (clM (pM (s b) B) g.metaAddr g.availMask) := fun b =>
    ((hW b).mono (fun a h => Or.inl h)).trans ((WA b).mono (fun a h => Or.inr h))
  have hnotA : ∀ a, (FW B a ∨ AvB g.metaAddr a) → ¬ InImage a := by
    rintro a (h | h)
    · exact (hFWo false a h).2
    · exact (hmeta a h).2.1
  have hsl : ∀ b, ImageLoaded { s b with mem := clM (pM (s b) B) g.metaAddr g.availMask } := fun b =>
    Q812W2.imageLoaded_of (c.ld b) (WT b) (fun x hx => ⟨by
      rcases hx with h | ⟨j, hj, rfl⟩
      · exact ((c.stk b).2.2 x (hFW b x h)).1
      · have := (havs b j (by simp [leBytes32]; exact hj)).1
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this, hnotA x hx⟩)
  have hctr : ∀ b, U32At (clM (pM (s b) B) g.metaAddr g.availMask) (mallocCtxAddr + 0xc#64)
      (BitVec.ofNat 32 st.mmapCounter) := fun b =>
    bytesAt_wrote (WT b) (fun i hi hA => hnotA _ hA (ctx_img (by simpa [leBytes32] using hi)))
      (c.body b).1.1.2.2.1
  refine inlineRun (E := s) (m := fun b => pM (s b) B) (v := fun b => pR (s b) B p.req)
    (O := fun b => (s b).os) (sc := sc) (MT := g.metaAddr) (AV := g.availMask)
    (Cn := BitVec.ofNat 32 st.mmapCounter) (w := w) hS hlt h19 (fun b => by rw [h22 b, hMT]) hkr hav
    (fun _ (b : Bool) => hctr b) (fun _ (b : Bool) => Q812C.roData_of_loaded (hsl b))
    (fun b => Q772.code_of_loaded (hsl b)) (fun h0 T hT => ?_) (fun h0 T hT => ?_)
  · obtain ⟨w', hw'⟩ := exW hT
    exact slotPath hk c (w := w') (fun b => by rw [hBd]; exact (hw' b).1) (fun b => (hw' b).2.1)
      (fun b => by rw [hBd]; exact (hw' b).2.2) hsc hfit hthr
  obtain ⟨w', hw'⟩ := exW hT
  obtain ⟨hlsbE, hbit, hc32⟩ := lsb_ctz h0
  have hsc' : g.sc < 48 := by rw [hgsc]; exact hsc
  obtain ⟨hstrS, hntrim, hfreeF⟩ := avail_facts c.si hg hsc' h0
  have hinit := si_init c.si hg
  have hcl := claim_eq (idx := ctz32Pure g.availMask) hgp (si_ids c.si)
  have hTm : ∀ b, (T b).mem = clM (pM (s b) B) g.metaAddr g.availMask := fun b => (hw' b).1.mem
  have hTo : ∀ b, (T b).os = (s b).os := fun b => (hw' b).1.os
  have hBT : ∀ b, MBody env p.L (claimSlot st gPos (ctz32Pure g.availMask)) rs [] (T b) := by
    intro b
    have hHF : HeapFrame env p.L (s b) { s b with mem := pM (s b) B } :=
      ⟨fun a => ⟨(hW b).perm a, (hW b).vm a⟩,
        fun a hl ho _ => (hW b).rd a (fun hf => ho (hFWo b a hf).1), rfl, rfl, rfl, rfl⟩
    have hrep1 : MRep { s b with mem := pM (s b) B } st := (mbody_frame c.si (c.body b) hHF).1
    have hr2 := mrep_av (s := { s b with mem := pM (s b) B }) (m' := clM (pM (s b) B) g.metaAddr g.availMask)
      (idx := ctz32Pure g.availMask) c.si hsep0 hgp hrep1
      (fun a => ⟨(WA b).perm a, (WA b).vm a⟩) (fun a ha => (WA b).rd a ha)
      (u32At_w32 _ (hrw4 b))
    rw [hcl] at hr2 ⊢
    refine mbody_av (c.body b) hinit (fun a => by rw [hTm b]; exact ⟨(WT b).perm a, (WT b).vm a⟩)
      (fun a ha => by rw [hTm b]; exact (WT b).rd a (fun h => hnotA a h ha))
      (mrep_congr hr2 (hTm b) (hTo b))
  have hv20 : ∀ b, pR (s b) B p.req 20#5 = BitVec.ofNat 64 p.req := fun b => by unfold pR; simp [upd]
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  refine finishM c (E := s) (T := T) (M := fun b => clM (pM (s b) B) g.metaAddr g.availMask) (w := w')
    (O := fun b => (s b).os) (st' := st) (rs' := rs) (gPos := gPos) (idx := ctz32Pure g.availMask)
    (sc := sc) (g := g) (fun b i _ _ => rfl) (fun b => rfl) lfp lex
    (fun b => by rw [hBd]; exact (hw' b).1) (fun b => (hw' b).2.1)
    (fun b => by rw [(hw' b).2.2.2.2.2.2 20#5 (Or.inl rfl)]; exact hv20 b)
    (fun b => (hw' b).2.2.1) (fun b => (hw' b).2.2.2.1) (fun b => (hw' b).2.2.2.2.1)
    (fun b => (hw' b).2.2.2.2.2.1)
    (fun b j h1 h2 => by
      rw [(hw' b).2.2.2.2.2.2 j (Or.inr h1)]; exact pR_lo _ _ _ _ (Or.inr (Or.inl ⟨h1, h2⟩)))
    (fun h31 => by
      rw [(hw' false).2.2.2.2.2.2 31#5 (Or.inr (by decide)), (hw' true).2.2.2.2.2.2 31#5 (Or.inr (by decide)),
        pR_lo _ _ _ _ (Or.inr (Or.inr rfl)), pR_lo _ _ _ _ (Or.inr (Or.inr rfl))]
      exact lr 31#5 h31)
    (fun b i hi => by
      rw [hBd]
      exact Q772.read64_congr (P := FW B)
        (fun a ha => (WA b).rd a (fun hA => (hmeta a hA).1 (hFWo b a ha).1)) (fa B i)
        (fun j hj => fa_inSet B i (by omega) j hj))
    (fun b c' hc => by rw [hBd]; exact (WT b).isRw ((c.stk b).2.2 _ (hFW b _ ⟨c', hc, rfl⟩)).1)
    c.si hBT
    (fun b => ⟨by show (T b).os.physMemAvail + mPhys st = (s b).os.physMemAvail + mPhys st; rw [hTo b],
      fun a ha => Or.inl (by rw [hTm b, (WT b).perm] at ha; exact ha), fun a h => h, Nat.le_refl _,
      by omega, fun h => absurd h (Nat.lt_irrefl _), hinit, rfl⟩)
    (fun b => anl_vm (fun a => by rw [hTm b]; exact (WT b).vm a) rfl rfl (c.anl b))
    hgp hgsc hsc (hfreeF _ hbit) hbit
    (by have : sizeClassStride g.sc = sizeClassUnits sc * 16 := by rw [hgsc]; rfl
        omega)
    (mextra_ex c.mx c.net _) (fun b ht => absurd ht hntrim) hthr
    (fun a => ⟨by rw [(WT false).perm, (WT true).perm]; exact lp a,
      by rw [(WT false).vm, (WT true).vm]; exact lv a⟩)
    ((pM_ML (B := B) (A := (heapSecOut p (s false)).mem)
      (fun a ha => lm a (fun h => ha (Or.inl h))) (fun a hf => Or.inr (hFW false a hf))).w32 _ _)
    los (fun b => il_congr (hTm b) (hsl b))
    (fun b => ⟨(hw' b).1.tp, fun a ha => by rw [hTm b]; exact ⟨(WT b).perm a, (WT b).vm a⟩,
      fun a ha => by rw [hTm b]; exact (WT b).rd a (fun h => hnotA a h (Q812W2.img_frozen ha))⟩)
    (fun b a ha => by
      rw [hTm b]
      refine ⟨(WT b).perm a, (WT b).vm a, (WT b).rd a ?_⟩
      rintro (h | h)
      · exact ha (Or.inr (Or.inr (Or.inl (hFW b a h))))
      · exact ha (Or.inl ⟨(hmeta a h).2.2, (hmeta a h).1, (hmeta a h).2.1⟩))
    (fun b a _ => by rw [hTm b]; exact ⟨(WT b).perm a, (WT b).vm a⟩)
    (fun b => OsK.refl _)

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): from the entry

`mcOf`: the entry context `MC` from `CtCall`'s precondition (run 1's level-2 witnesses serve both
runs). `mxOf`: the context words `lockRun`/`choiceRun` read. `mallocMain`: the prologue, the size
check, `size_to_class`, `__lock`, the class choice, then `inlinePath` or `slotPath`; requests
above `131051` go to the size-class-63 path, taken here as the hypothesis `BigK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The head group of class `c`. -/
def hgOf (st : MallocngState) (c : Nat) : Option GroupDesc :=
  match (st.activeRings.getD c []).head? with
  | none => none
  | some gid => st.groups.find? (fun g => g.groupId == gid)

def avOf (st : MallocngState) (c : Nat) : BitVec 32 :=
  match hgOf st c with
  | some g => g.availMask
  | none => 0#32

def fmOf (st : MallocngState) (c : Nat) : BitVec 32 :=
  match hgOf st c with
  | some g => g.freedMask
  | none => 0#32

theorem hgOf_some {st : MallocngState} {c : Nat} (hne : activeHeadMeta st c ≠ 0#64) :
    ∃ g ∈ st.groups, hgOf st c = some g ∧ activeHeadMeta st c = g.metaAddr := by
  unfold activeHeadMeta at hne ⊢; unfold hgOf
  cases hh : (st.activeRings.getD c []).head? with
  | none => rw [hh] at hne; exact absurd rfl hne
  | some gid =>
    rw [hh] at hne; dsimp only at hne ⊢
    cases hf : st.groups.find? (fun g => g.groupId == gid) with
    | none => rw [hf] at hne; exact absurd rfl hne
    | some g => exact ⟨g, List.mem_of_find?_eq_some hf, rfl, rfl⟩

theorem ctx_img2 {x : Nat} (hx : x < 0x400) : InImage (mallocCtxAddr + BitVec.ofNat 64 x) := by
  unfold InImage InRange
  rw [toNat_add_ofNat mallocCtxAddr x (by show 0x1011218 + x < 2 ^ 64; omega)]
  show 0x1000000 ≤ 0x1011218 + x ∧ 0x1011218 + x < 0x1000000 + 0x12000
  omega

theorem libc3_wi (i : Nat) (hi : i < 1) : InWritableImage (libcAddr + 3#64 + BitVec.ofNat 64 i) := by
  have : i = 0 := by omega
  subst this
  unfold InWritableImage InRange libcAddr; decide

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

/-- The context words at the memory after the prologue. -/
theorem mxOf (c : MC env p s st rs) {B : BitVec 64} {m : Bool → Memory}
    (hW : ∀ b, Q772.Wrote (FW B) (s b).mem (m b))
    (hFWo : ∀ a, FW B a → env.others a ∧ ¬ InImage a) :
    MX m (activeHeadMeta st) (fun c => st.usageByClass.getD c 0#64) (avOf st) (fmOf st) := by
  have hctx : ∀ b, CtxRep (s b).mem st := fun b => (c.body b).1.1
  have himg : ∀ (b : Bool) a, InImage a → (m b).read8 a = (s b).mem.read8 a := fun b a ha =>
    (hW b).rd a (fun hf => (hFWo a hf).2 ha)
  have hmeta : ∀ (b : Bool) (g : GroupDesc), g ∈ st.groups → ∀ y, y < 40 →
      (m b).read8 (g.metaAddr + BitVec.ofNat 64 y) = (s b).mem.read8 (g.metaAddr + BitVec.ofNat 64 y) :=
    fun b g hg y hy => (hW b).rd _ (fun hf => by
      have hm := Q812Rq.metaIn c.si hg hy
      exact ((c.body false).2.1.1 _ (Or.inr (Or.inl hm))).2.2.1 (hFWo _ hf).1)
  refine ⟨fun b => ?_, fun b => ?_, fun b c' hc => ?_, fun b c' hc => ?_, fun b c' hc hne => ?_,
    fun b c' hc hne => ?_⟩
  · rw [himg b _ libc3_img]; exact (c.body b).2.2.2.2.2.2.2.2.2.2.2.1
  · exact Q772.canRead_rw (fun i hi => (hW b).isRw ((c.eok b).2.1 _ (libc3_wi i hi)))
  · refine bytesAt_wrote (hW b) (fun i hi hf => (hFWo _ hf).2 ?_) ((hctx b).2.2.2.2.2.2.2.2.2.2.2.1 c' hc)
    have : i < 8 := by simpa [leBytes64] using hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctx_img2 (by omega)
  · refine bytesAt_wrote (hW b) (fun i hi hf => (hFWo _ hf).2 ?_)
      ((hctx b).2.2.2.2.2.2.2.2.2.2.2.2.1 c' hc)
    have : i < 8 := by simpa [leBytes64] using hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ctx_img2 (by omega)
  · obtain ⟨g, hg, hh, he⟩ := hgOf_some hne
    have h4 := ((c.body b).1.2.2.2.1 g hg).2.2.2.1
    unfold avOf; rw [hh, he]
    intro i hi
    have hi4 : i < 4 := by simpa [leBytes32] using hi
    have e : g.metaAddr + 0x18#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (24 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨(hW b).isRw (h4 i hi).1, ?_⟩
    rw [e, hmeta b g hg _ (by omega), ← e]; exact (h4 i hi).2
  · obtain ⟨g, hg, hh, he⟩ := hgOf_some hne
    have h5 := ((c.body b).1.2.2.2.1 g hg).2.2.2.2.1
    unfold fmOf; rw [hh, he]
    intro i hi
    have hi4 : i < 4 := by simpa [leBytes32] using hi
    have e : g.metaAddr + 0x1c#64 + BitVec.ofNat 64 i = g.metaAddr + BitVec.ofNat 64 (28 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨(hW b).isRw (h5 i hi).1, ?_⟩
    rw [e, hmeta b g hg _ (by omega), ← e]; exact (h5 i hi).2

end

theorem mbc_ge (req : Nat) : req ≤ mapByteCost req := by
  unfold mapByteCost mmapThreshold
  split
  · omega
  · have : req + 20 ≤ Arm64.pageAlignUp (req + 20) := by
      unfold Arm64.pageAlignUp
      generalize hx : req + 20 = x
      show x ≤ (x + 4095) / 4096 * 4096
      have := Nat.lt_div_mul_add (a := x + 4095) (b := 4096) (by omega)
      omega
    omega

/-- The size-class-63 continuation: from `0x100c93c` (after the prologue, `x20 = req`) to the
stop. -/
def BigK (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State) : Prop :=
  ∀ T : Bool → State, (∀ b, SV (s b) (T b) 0x100c93c#64 ((s false).sp + 0xffffffffffffffb0#64)
    (pM (s b) ((s false).sp + 0xffffffffffffffb0#64))
    (pR (s b) ((s false).sp + 0xffffffffffffffb0#64) p.req) none (s b).os) → TR k s T (QM env p s)

/-- `BigK` for every entry context with a request above `131051`. -/
def BigAll (k : State → State) (env : HeapEnv) : Prop :=
  ∀ (p : HeapArgs) (s : Bool → State) (st : MallocngState) (rs : List (BitVec 64 × Nat)),
    MC env p s st rs → 131051 < p.req → BigK k env p s

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem MC.req48 (c : MC env p s st rs) : p.req < 2 ^ 48 := by
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := c.acct false
  unfold HeapVaFits VaFits at a8
  have := mbc_ge p.req
  have := c.ct
  omega

theorem mallocMain (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs)
    (hbig : 131051 < p.req → BigK k env p s) : TR k s s (QM env p s) := by
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : ((s false).sp + 0xffffffffffffffb0#64).toNat = (s false).sp.toNat - 80 := by
    rw [show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hFW : ∀ b a, FW ((s false).sp + 0xffffffffffffffb0#64) a → stackBelow p.stackLo (s b).sp a := by
    rintro b a ⟨c', hc, rfl⟩
    unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega), c.sp b, hBn]; omega
  have hWf : ∀ b c', c' < 80 → IsRw (s b).mem ((s false).sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 c') :=
    fun b c' hc => ((c.stk b).2.2 _ (hFW b _ ⟨c', hc, rfl⟩)).1
  refine proRun (SP0 := (s false).sp) (req := p.req) (fun b => Q772.code_of_loaded (c.ld b)) c.run c.dit
    c.pc (fun b => c.sp b) (c.al false) (by omega)
    (fun b h => by have := c.ra b; rw [← h] at this; revert this; decide) c.h0 c.req48 hWf
    (fun T hT => ?_)
  generalize hBd : (s false).sp + 0xffffffffffffffb0#64 = B at hT hFW hWf hBn
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hW : ∀ b, Q772.Wrote (FW B) (s b).mem (pM (s b) B) := fun b => pM_wrote (hWf b)
  have hFWo : ∀ a, FW B a → env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨c.oth false a (hFW false a ha), ((c.stk false).2.2 a (hFW false a ha)).2⟩
  by_cases hsm : p.req ≤ 131051
  · simp only [if_pos hsm] at hT
    have M := mxOf c hW hFWo
    have hro : ∀ b, Q812C.RoData (pM (s b) B) := fun b =>
      Q812C.roData_of_loaded (s := { s b with mem := pM (s b) B })
        (Q812W2.imageLoaded_of (c.ld b) (hW b) (fun x hx => by
          obtain ⟨c', hc, rfl⟩ := hx; exact ⟨hWf b c' hc, (hFWo _ ⟨c', hc, rfl⟩).2⟩))
    refine clsM (E := s) (m := fun b => pM (s b) B) (v := fun b => pR (s b) B p.req)
      (O := fun b => (s b).os) (ps := fun _ => none) hT hlt hro
      (fun b => by unfold pR; simp [upd]) hsm (fun T sc hsc hfit hT1 => ?_)
    obtain ⟨w1, hw1⟩ := exW hT1
    refine lockRun (sc := sc) (fun b => (hw1 b).1) hlt M (fun b => (hw1 b).2.2.1) (by omega)
      (fun T hT2 => ?_)
    obtain ⟨w2, hw2⟩ := exW hT2
    have hkr : ∀ b, KR (fun b => pR (s b) B p.req) b (w2 b) := fun b => by
      refine ⟨(hw2 b).2.2.2.2.2.1, (hw2 b).2.2.2.2.2.2.1, fun j hj => ?_⟩
      rw [(hw2 b).2.2.2.2.2.2.2 j hj]
      refine (hw1 b).2.2.2 j ?_ ?_
      · rcases hj with rfl | rfl | hj
        · decide
        · decide
        · omega
      · rintro rfl
        rcases hj with h | h | h
        · cases h
        · cases h
        · simp at h
    refine choiceRun (sc := sc) (v := fun b => pR (s b) B p.req) (fun b => (hw2 b).1) hlt M
      (fun b => (hw2 b).2.1) (fun b => (hw2 b).2.2.1) (fun b => (hw2 b).2.2.2.1)
      (fun b => by rw [(hw2 b).2.2.2.2.1]; exact (hw1 b).2.1) hkr (by omega) hfit
      ⟨fun T sc hsc hfit hne hT3 => ?_, fun T sc hsc hfit hT3 => ?_⟩
    · obtain ⟨w3, hw3⟩ := exW hT3
      exact inlinePath hk c (fun b => by rw [hBd]; exact (hw3 b).1) (fun b => (hw3 b).2.1)
        (fun b => (hw3 b).2.2.1) (fun b => by rw [hBd]; exact (hw3 b).2.2.2) hsc hfit hsm hne
    · obtain ⟨w3, hw3⟩ := exW hT3
      exact slotPath hk c (fun b => by rw [hBd]; exact (hw3 b).1) (fun b => (hw3 b).2.1)
        (fun b => by rw [hBd]; exact (hw3 b).2.2) hsc hfit hsm
  · simp only [if_neg hsm] at hT
    subst hBd
    exact hbig (by omega) T hT

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the claimed slot to the stop, any class

`postG` and `finishG`: `post_slotted` and `finishM` for a group of class `< 48` or `63` (the
size-class-63 path claims slot 0 of its freshly mapped group).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem postG {env : HeapEnv} {L : Live} {R b n t : Nat} {st0 st : MallocngState}
    {rs0 rs : List (BitVec 64 × Nat)} {s0 s sF : State} {g : GroupDesc} {gPos idx req off : Nat}
    (hacct : MAcct L R b n t st0 rs0 s0) (hgrow : MGrow st0 st rs0 rs [] s0 s)
    (hsi : StateInv st) (C : CL st g idx req off) (hEx : MExtraExcept st g.groupId)
    (hgp : st.groups[gPos]? = some g)
    (hB : MBody env L (claimSlot st gPos idx) rs [] s)
    (htz : (g.sc = MMAP_SC ∨ TrimmedGroup g) → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      s.mem.read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8)
    (hanl : AvailNotLazy s st) (hreq : 1 ≤ req) (hcost : mallocPhysCost req ≤ b) (hn : 2 ≤ n) (ht : mapByteCost req ≤ t)
    (hmem : sF.mem = enM g.groupAddr g.stride idx req off s.mem) (hos : sF.os = s.os)
    (hph : sF.physMemAvail = s.physMemAvail) :
    MInvZ_v4 env (L ++ [(g.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) R
        (b - mallocPhysCost req) (n - mapCountCost req) (t - mapByteCost req)
        (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) req sF ∧
      FreshBlock env.others L sF.mem (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) req := by
  have hcl := claim_eq (idx := idx) hgp (si_ids hsi)
  have hB' := hB
  rw [hcl] at hB'
  obtain ⟨hrep', hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ :=
    mbody_cl.1 hB'
  have hrep : MRep s (claimSlot st gPos idx) := hB.1
  have X : GF env st rs L g idx := ⟨hsi, hsep, habs, C.hg, C.hidx, C.hfree⟩
  have hl := X.reg_lt
  have hbd := X.F.bound
  have hGb : g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 := by omega
  have hrw : ∀ c, c < g.stride → IsRw s.mem (tA g.groupAddr g.stride idx c) := fun c hc =>
    Q812Rq.rw_top hrep' (top_cl.2 (X.top (regA_in ⟨c, hc, rfl⟩)))
  have hfit : 16 * off + 4 + req ≤ g.stride := by have := C.hfit; omega
  have hz : s.mem.read8 (tA g.groupAddr g.stride idx 0) = 0#8 := by
    obtain ⟨h, hs⟩ := C.hfree
    have hgr := hrep'.2.2.2.1 _ (cl_mem C.hg)
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact C.hidx
    have := free_z hgr hidx' (h := h) (by simp only [clG_slots]; exact hs)
    rwa [clG_addr, clG_stride] at this
  have W := wrote_enM (m := s.mem) (G := g.groupAddr) (idx := idx) hfit hreq hrw
  have hrep2 := X.enM_mrep hgp hrep hrw hz hfit hreq
  -- the block
  have hpA : ∀ i, g.slotAddr idx + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 i =
      tA g.groupAddr g.stride idx (4 + 16 * off + i) := by
    intro i; rw [slot_tA rfl rfl, tA_add, tA_add, Nat.add_assoc]
  have hpT : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
      g.groupAddr.toNat + 12 + idx * g.stride + (4 + 16 * off) := by
    have := hpA 0
    rw [BitVec.add_zero] at this
    rw [this]; unfold tA; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hPv : PV s.mem sF.mem := fun a => by rw [hmem]; exact ⟨W.perm a, W.vm a⟩
  have hout : ∀ a, ¬ Q812Rq.InReg g idx a → sF.mem.read8 a = s.mem.read8 a :=
    fun a ha => by rw [hmem]; exact W.rd a (fun h => ha (regA_in h))
  have hblk : ∀ i, i < req → Q812Rq.InReg g idx
      (g.slotAddr idx + BitVec.ofNat 64 (16 * off) + BitVec.ofNat 64 i) := fun i hi => by
    rw [hpA]; exact regA_in ⟨_, by omega, rfl⟩
  generalize hpdef : g.slotAddr idx + BitVec.ofNat 64 (16 * off) = p at hpA hpT hblk ⊢
  have hbyte : ∀ a, InRange p req a → Q812Rq.InReg g idx a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := inR_off ha (by omega)
    exact hblk i hi
  have hreg1 : InMRegion st rs p := by
    have := hblk 0 hreq; rw [BitVec.add_zero] at this
    exact Or.inl (X.top this)
  have hreg2 : InMRegion st rs (p + BitVec.ofNat 64 (req - 1)) := Or.inl (X.top (hblk _ (by omega)))
  have hp16 := (hsep.1 _ hreg1).1
  have hp48 := (hsep.1 _ hreg2).2.1
  rw [toNat_add_ofNat _ _ (by omega)] at hp48
  have hbytes : ∀ a, InRange p req a → IsRw sF.mem a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => by
      have hr := hbyte a ha
      exact ⟨isRw_tr hPv (Q812Rq.rw_top hrep' (top_cl.2 (X.top hr))), X.live hr, (X.sep hr).1,
        (X.sep hr).2⟩
  have hga : g.groupAddr.toNat % 16 = 0 := (si_wf hsi g C.hg).2.2.2.2.1
  have hfresh : FreshBlock env.others L sF.mem p req := by
    refine ⟨fun h0 => by rw [h0] at hp16; simp at hp16, by omega, ?_, by omega, hbytes⟩
    have := stride16 g
    rw [hpT]
    have : (idx * g.stride) % 16 = 0 := by rw [Nat.mul_mod, this]; simp
    omega
  refine ⟨?_, hfresh⟩
  have hsiF := stateInv_cm C
  have hexF := mextra_cm C hEx
  have habsF : MAbs (cmS st g.groupId idx req off) (L ++ [(p, req)]) := by
    rw [← hpdef]; exact mabs_cm C habs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgrow
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
  have hlibc : ∀ a, InImage a → sF.mem.read8 a = s.mem.read8 a :=
    fun a ha => hout a (fun hr => (X.sep hr).2 ha)
  refine ⟨cmS st g.groupId idx req off, rs, hsiF, hexF, net_cm C hEx,
    mrep_congr hrep2 (by rw [hmem]) hos, msep_cm hsep, habsF, ?_, ?_, ?_, ?_, ?_, ?_,
    anl_vm (fun a => (hPv a).2) rfl rfl hanl, ?_⟩
  · -- HeapLive
    refine ⟨List.pairwise_append.2 ⟨hlive.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
    · intro e he f hf a hae haf
      rw [List.mem_singleton] at hf; subst hf
      exact X.live (hbyte a haf) ⟨e, he, hae⟩
    · intro e he
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · obtain ⟨h1, h2⟩ := hlive.2 e he
        exact ⟨h1, fun a ha => ⟨isRw_tr hPv (h2 a ha).1, (h2 a ha).2⟩⟩
      · exact ⟨show p.toNat + req ≤ 2 ^ 48 by omega, fun a ha => ⟨(hbytes a ha).1, (hbytes a ha).2.2⟩⟩
  · -- MStart
    intro h0
    have : (cmS st g.groupId idx req off).initDone = st.initDone := rfl
    omega
  · -- MAcct
    have hL := sum_cnt L
    have hL' := sum_cnt (L ++ [(p, req)])
    refine ⟨Bh, Nh, Th, I0, T0, ivs, ?_, ?_, ?_, ?_, a5, a6, ?_, a8, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
    · rw [hL']; simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [mapCountCost] at *; omega
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
    · rw [mPhys_cm, hph]
      have := mPhys_cl st g.groupId idx
      omega
    · intro a ha hs
      rw [(hPv a).1] at hs
      rcases g2 a hs with h0 | h1
      · rcases a7 a ha h0 with h | h
        · exact Or.inl h
        · exact Or.inr (reg_cm.2 (g3 a h))
      · exact Or.inr (reg_cm.2 h1)
    · show 101 * (st.metaAreas.length - 1) ≤ 24 * Nh + 48
      have hgc := ChachaPolyCt.ml2_groupCount _ _ hsiF hexF habsF
      rw [len_cm] at hgc
      simp only [List.length_append, List.length_cons, List.length_nil] at hgc
      simp only [mapCountCost] at hL a2
      by_cases hlt : st0.metaAreas.length < st.metaAreas.length
      · have := g6 hlt
        simp only [List.length_nil] at this
        omega
      · omega
  · -- libc + 3
    rw [hlibc _ (libc_image (by simp only [InRange, libcAddr]; bv_omega))]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc _ (libc_image (by
      have := libc_in j 48 (by omega)
      rw [add_ofNat_add] at this ⊢
      exact this)))]
    exact hl48
  · -- MExtra3
    refine ⟨manon_cm (fun x hx hm i hi => by
        rw [Q812X3.isAnon_congr (hPv _).2]; exact hanon x hx hm i hi),
      fun a h => by rw [(hPv a).1]; exact hom a h, hair,
      fun a h => by rw [(hPv a).1]; exact hrm a h, ?_⟩
    show 101 * st.metaAreas.length = (cmS st g.groupId idx req off).groups.length +
      st.freeMetaRing.length + st.availMetaCount
    rw [len_cm]; simp only [List.length_nil] at hcnt; omega
  · -- ZeroFresh
    have hold : ∀ x ∈ st.groups, ∀ j (hj : j < x.slots.length) aid o,
        x.slots[j] = .userAlloc aid req o → x.slotAddr j + BitVec.ofNat 64 (16 * o) = p → False := by
      intro x hx j hj aid o hs he
      have hm := mem_ub hx hj hs
      rw [he] at hm
      have hL := (List.Perm.mem_iff habs).2 hm
      have hb0 := hblk 0 hreq
      rw [BitVec.add_zero] at hb0
      exact X.live hb0 ⟨_, hL, show InRange p req p by unfold InRange; omega⟩
    intro y hy j hj aid o hs he hsc
    obtain ⟨x, hx, rfl⟩ := mem_cm hy
    by_cases hxg : x.groupId = g.groupId
    · have := C.eq hx hxg
      subst this
      simp only [cmG_self, List.getElem_set] at hs
      rw [cmG_self] at he hsc
      by_cases hjx : idx = j
      · subst hjx
        simp only [if_true, SlotStatus.userAlloc.injEq] at hs
        obtain ⟨-, -, rfl⟩ := hs
        have hwx := si_wf hsi x C.hg
        have hlm : x.lastIdx = 0 ∧ 0 < x.mapPages := by
          rcases hsc with h | h
          · exact ⟨(hwx.2.2.2.2.2.2.2.2.2.1 h).1, (hwx.2.2.2.2.2.2.2.2.2.1 h).2.1⟩
          · exact ⟨h.2.1, h.2.2.1⟩
        have hlast := hlm.1
        have hidx0 : idx = 0 := by have := X.F.len; have := C.hidx; omega
        subst hidx0
        intro i hi
        rw [hpA i, hmem, rd_enM hGb hfit (by omega)]
        have hR : tRem x.stride req off = x.stride - 4 - 16 * off - req := rfl
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hmp := hlm.2
        have hfp : fpLen x = x.mapPages * 4096 := by unfold fpLen; simp [hmp]
        have := htz hsc (12 + 0 * x.stride + (4 + 16 * off + i)) (by omega) (by omega)
        unfold tA; exact this
      · rw [if_neg hjx] at hs
        exact (hold x hx j (by rw [cmG_len] at hj; exact hj) aid o hs (by
          rw [← he]; unfold GroupDesc.slotAddr GroupDesc.stride groupStride; rfl)).elim
    · simp only [cmG_ne hxg] at hs
      rw [cmG_ne hxg] at he
      exact (hold x hx j (by rw [cmG_ne hxg] at hj; exact hj) aid o hs he).elim


section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem finishG (c : MC env p s st rs) {E T : Bool → State} {M : Bool → Memory}
    {w : Bool → BitVec 5 → BitVec 64} {O : Bool → LinuxOsState} {st' : MallocngState}
    {rs' : List (BitVec 64 × Nat)} {gPos idx : Nat} {g : GroupDesc}
    (hEv : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((E b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64)
    (hEtp : ∀ b, (E b).tpidrEl0 = (s b).tpidrEl0)
    (hEf : (E false).fpsr = (E true).fpsr) (hEx' : (E false).exclFails = (E true).exclFails)
    (hT : ∀ b, SV (E b) (T b) 0x100c8f8#64 ((s false).sp + 0xffffffffffffffb0#64) (M b) (w b) none (O b))
    (h19 : ∀ b, w b 19#5 = BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter))
    (h20 : ∀ b, w b 20#5 = BitVec.ofNat 64 p.req)
    (h21 : ∀ b, w b 21#5 = BitVec.ofNat 64 idx) (h22 : ∀ b, w b 22#5 = g.metaAddr)
    (h23 : ∀ b, w b 23#5 = BitVec.ofNat 64 idx) (h24 : ∀ b, w b 24#5 = mallocLockAddr)
    (h26 : ∀ b (j : BitVec 5), 26 ≤ j.toNat → j.toNat ≤ 28 → w b j = (s b).regs.read j)
    (h31 : ¬ p.sec.regs 31#5 → w false 31#5 = w true 31#5)
    (hfrm : ∀ b i, i < 9 → (M b).read64 (fa ((s false).sp + 0xffffffffffffffb0#64) i) =
      (pM (s b) ((s false).sp + 0xffffffffffffffb0#64)).read64 (fa ((s false).sp + 0xffffffffffffffb0#64) i))
    (hfw : ∀ b c, c < 80 → IsRw (M b) ((s false).sp + 0xffffffffffffffb0#64 + BitVec.ofNat 64 c))
    (hsi' : StateInv st') (hB : ∀ b, MBody env p.L (claimSlot st' gPos idx) rs' [] (T b))
    (hgrow : ∀ b, MGrow st st' rs rs' [] (s b) (T b))
    (hanl : ∀ b, AvailNotLazy (T b) st')
    (hgp : st'.groups[gPos]? = some g) (hsc : g.sc < 48 ∨ g.sc = MMAP_SC)
    (hfree : ∃ h, g.slots[idx]? = some (.free h)) (hbit : g.availMask.getLsbD idx = true)
    (hstr : p.req + 4 ≤ g.stride) (hEx : MExtraExcept st' g.groupId)
    (htz : ∀ b, (g.sc = MMAP_SC ∨ TrimmedGroup g) → ∀ i, 16 ≤ i → i < g.mapPages * 4096 →
      (M b).read8 (g.groupAddr + BitVec.ofNat 64 i) = 0#8)
    (hthr : MMAP_THRESHOLD ≤ p.req → g.sc = MMAP_SC)
    (h63 : g.sc = MMAP_SC → g.mapPages * 4096 - (p.req + 20) < 4096)
    (hmp52 : g.mapPages < 2 ^ 52) (hZ60 : g.stride < 2 ^ 60) (hrem : g.stride - 4 - p.req < 2 ^ 31)
    (hpv : ∀ a, (M false).perm a = (M true).perm a ∧ (M false).vmMeta a = (M true).vmMeta a)
    (hML : ML (heapSecOut p (s false)).mem (M false) (M true))
    (hos : Arm64Ct.OsLowEq (O false) (O true))
    (hld : ∀ b, ImageLoaded (T b)) (hek : ∀ b, EnvKept (s b) (T b))
    (hfr : ∀ b, MemFrame (HeapCallFp env p.L p.stackLo (s b) (fun _ => False)) (s b) (T b))
    (hpk : ∀ b, PermKept (fun a => env.others a ∨ (InLive p.L a ∧ ¬ False)) (s b) (T b))
    (hok : ∀ b, OsK (s b).os (O b)) :
    TR k s T (QM env p s) := by
  generalize hBd : (s false).sp + 0xffffffffffffffb0#64 = B at hT hfrm hfw
  -- the stack
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal : B.toNat % 16 = 0 := by have := c.al false; omega
  have hB50 : B + 0x50#64 = (s false).sp := by
    apply BitVec.eq_of_toNat_eq
    rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, toNat_add_ofNat B 80 (by omega)]; omega
  have hfB : ∀ c', c' < 80 → stackBelow p.stackLo (s false).sp (B + BitVec.ofNat 64 c') := by
    intro c' hc; unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega)]; omega
  -- the pure facts
  have hg : g ∈ st'.groups := List.mem_of_getElem? hgp
  obtain ⟨h, hs⟩ := hfree
  have hidx : idx < g.slots.length := by
    rcases Nat.lt_or_ge idx g.slots.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hs; cases hs
  have hs' : g.slots[idx] = .free h := by
    rw [List.getElem?_eq_getElem hidx] at hs; exact Option.some.inj hs
  have hcl := claim_eq (idx := idx) hgp (si_ids hsi')
  have hBc : ∀ b, MBody env p.L (clS st' g.groupId idx) rs' [] (T b) := fun b => by
    have := hB b; rw [hcl] at this; exact this
  obtain ⟨-, hsep, habs, -⟩ := mbody_cl.1 (hBc false)
  have X : GF env st' rs' p.L g idx := ⟨hsi', hsep, habs, hg, hidx, ⟨h, hs'⟩⟩
  have F := X.F
  have hwf := si_wf hsi' g hg
  have hi32 := X.idx32
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hfre : g.freeable = true := hwf.2.2.2.2.2.2.2.1
  have hsc64 : g.sc < 64 := by unfold MMAP_SC at hsc; omega
  have h63w := hwf.2.2.2.2.2.2.2.2.2.1
  have hlm63 : g.sc = MMAP_SC → g.lastIdx = 0 ∧ 0 < g.mapPages := fun h => ⟨(h63w h).1, (h63w h).2.1⟩
  have hrl := X.reg_lt
  have hbd := F.bound
  have hGb : g.groupAddr.toNat + 12 + idx * g.stride + g.stride < 2 ^ 64 := by omega
  -- the representation at `T b`
  have hrep : ∀ b, MRep (T b) (clS st' g.groupId idx) := fun b => (hBc b).1
  have hgr : ∀ b, GroupRep (M b) (clG g.groupId idx g) := fun b => by
    rw [← (hT b).mem]; exact (hrep b).2.2.2.1 _ (cl_mem hg)
  have hctx : ∀ b, CtxRep (M b) (clS st' g.groupId idx) := fun b => by
    rw [← (hT b).mem]; exact (hrep b).1
  have hro : ∀ b, Q812C.RoData (M b) := fun b => by
    rw [← (hT b).mem]; exact Q812C.roData_of_loaded (hld b)
  -- the slot's region
  have hreg : ∀ c', c' < g.stride → Q812Rq.InReg g idx (tA g.groupAddr g.stride idx c') :=
    fun c' hc => regA_in ⟨c', hc, rfl⟩
  have hrw : ∀ b c', c' < g.stride → IsRw (M b) (tA g.groupAddr g.stride idx c') := fun b c' hc => by
    rw [← (hT b).mem]; exact Q812Rq.rw_top (hrep b) (top_cl.2 (X.top (hreg c' hc)))
  have hnsec : ∀ a, Q812Rq.InReg g idx a → ¬ (heapSecOut p (s false)).mem a := by
    intro a ha hm
    rcases hm with hm | hm
    · rcases c.secm a hm with h' | h'
      · exact X.live ha h'
      · exact (X.sep ha).1 h'
    · exact (X.sep ha).1 (c.oth false a hm)
  have hz : ∀ b, (M b).read8 (tA g.groupAddr g.stride idx 0) = 0#8 := fun b => by
    have hidx' : idx < (clG g.groupId idx g).slots.length := by rw [clG_slots]; exact hidx
    have := free_z (hgr b) hidx' (h := h) (by simp only [clG_slots]; exact hs')
    rwa [clG_addr, clG_stride] at this
  have hb3 : ∀ b, (M b).read8 (tA g.groupAddr g.stride idx 1) =
      (M false).read8 (tA g.groupAddr g.stride idx 1) := fun b => by
    cases b
    · rfl
    · exact (hML _ (hnsec _ (hreg 1 (by have := F.stride; omega)))).symm
  have hh : ∀ b, (M b).read16 (tA g.groupAddr g.stride idx 2) =
      (M false).read16 (tA g.groupAddr g.stride idx 2) := fun b => by
    cases b
    · rfl
    · have e : tA g.groupAddr g.stride idx 2 + 1#64 = tA g.groupAddr g.stride idx 3 := tA_add _ _ _ _ 1
      refine rd16_congr (hML _ (hnsec _ (hreg 2 (by have := F.stride; omega)))).symm ?_
      rw [e]; exact (hML _ (hnsec _ (hreg 3 (by have := F.stride; omega)))).symm
  -- the flags word and the stride
  have hfl : ∀ b, U64At (M b) (g.metaAddr + 0x20#64) (packMetaFlags g.lastIdx true g.sc g.mapPages) :=
    fun b => by
      have := (hgr b).2.2.2.2.2.1
      rw [clG_meta, clG_li, clG_fr, clG_sc, clG_mp, hfre] at this; exact this
  have hGa : ∀ b, U64At (M b) (g.metaAddr + 0x10#64) g.groupAddr := fun b => by
    have := (hgr b).2.2.1
    rw [clG_meta, clG_addr] at this; exact this
  have hsc' : tSc (packMetaFlags g.lastIdx true g.sc g.mapPages) = g.sc := tSc_pack hli hsc64 hmp52
  have hZs : tStride (packMetaFlags g.lastIdx true g.sc g.mapPages)
      (BitVec.ofNat 16 (sizeClassUnits (tSc (packMetaFlags g.lastIdx true g.sc g.mapPages)))) =
      g.stride := by
    rw [hsc', tStride_pack hli hsc64 hmp52 (hsc.imp id hlm63)]; rfl
  -- the tail
  have hra : ∀ b, 0x100cba4#64 ≠ (s b).regs.read 30 := fun b h' => by
    have := c.ra b; rw [← h'] at this; revert this; decide
  refine tailRet (Y := (s false).regs.read 30) (MT := g.metaAddr) (Z := g.stride) (idx := idx)
    (req := p.req) (C := BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter))
    (B3 := (M false).read8 (tA g.groupAddr g.stride idx 1))
    (H16 := (M false).read16 (tA g.groupAddr g.stride idx 2))
    hT hB50 hlt (fun b => c.sp b) hal hra h19 h20 h21 h22 h23 h24
    (fun b => (hctx b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hfl hro
    (fun hp => by
      rw [hsc']
      rcases hsc with h | h
      · exact h
      · exfalso
        have e := Q812C.toNat_pack g.lastIdx g.sc g.mapPages hmp52
        have h1 := (h63w h).1
        have h2 := (h63w h).2.1
        have h' : g.sc = 63 := h
        rcases hp with hp | hp <;> omega) hZs hGa hz hb3 (fun _ => hh) hrw (stride16 g) hstr c.r1 hi32
    hZ60 hrem hGb
    (fun c' hc y hy e => X.noMeta (hreg c' hc) (by
      rw [← e, BitVec.add_assoc, show (0x10#64 : BitVec 64) + BitVec.ofNat 64 y = BitVec.ofNat 64 (16 + y) by
        apply BitVec.eq_of_toNat_eq; simp]
      exact Q812Rq.metaIn hsi' hg (by omega)))
    (fun b i hi => fun j hj => by
      rw [fa_add]; exact hfw b _ (by omega))
    (fun b => by rw [hfrm b 1 (by omega), (pM_rd (s b) B).2.1, c.x30 b])
    (fun c' hc i hi y hy e => (X.sep (hreg c' hc)).1 (c.oth false _ (by
      rw [e, fa_add]; exact hfB _ (by omega))))
    (fun U hU0 => ?_)
  obtain ⟨w', hw'⟩ := exW hU0
  generalize hoffd : tO ((M false).read8 (tA g.groupAddr g.stride idx 1))
    ((M false).read16 (tA g.groupAddr g.stride idx 2))
    (BitVec.setWidth 64 (BitVec.ofNat 32 st'.mmapCounter)) g.stride p.req = off at hw'
  have hO : off ≤ (g.stride - p.req - 4) / 16 ∧ off < 256 := by rw [← hoffd]; exact tO_le _ _ _ _ _
  have hfit : 16 * off + 4 + p.req ≤ g.stride := by
    have := Nat.mul_div_le (g.stride - p.req - 4) 16; omega
  have W : ∀ b, Q772.Wrote (RegA g.groupAddr g.stride idx) (M b)
      (enM g.groupAddr g.stride idx p.req off (M b)) := fun b => wrote_enM hfit c.r1 (fun c' hc => hrw b c' hc)
  have hU := fun b => (hw' b).1
  have hWT : ∀ b, Q772.Wrote (RegA g.groupAddr g.stride idx) (T b).mem (U b).mem := fun b => by
    rw [(hT b).mem, (hU b).mem]; exact W b
  have hRA : ∀ a, RegA g.groupAddr g.stride idx a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => ⟨X.live (regA_in ha), (X.sep (regA_in ha)).1, (X.sep (regA_in ha)).2⟩
  have C : CL st' g idx p.req off := ⟨hsi', hg, hidx, ⟨h, hs'⟩, hbit, by omega, by omega,
    hthr, fun e => by have := h63 e; omega, hEx⟩
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨(hU b).status,
    by rw [(hU b).pc, c.x30 b], by rw [(hU b).sp, c.sp b]⟩)) (finalM c hEv hEtp hEf hEx' (T := U) (M := fun b => enM g.groupAddr g.stride idx p.req off (M b))
    (r := fun b => eR (M b) B ((s false).regs.read 30) (w' b)) (O := O)
    (fun b => by rw [c.x30 b, c.sp b]; exact hU b) ?_ ?_ ?_ ?_ (ML.enf hML _ _ _ _ _) hos ?_ ?_ ?_ ?_ hok ?_)
  · intro b
    have P := pM_rd (s b) B
    exact eR_hi (by rw [hfrm b 2 (by omega)]; exact P.2.2.1) (by rw [hfrm b 3 (by omega)]; exact P.2.2.2.1)
      (by rw [hfrm b 4 (by omega)]; exact P.2.2.2.2.1) (by rw [hfrm b 5 (by omega)]; exact P.2.2.2.2.2.1)
      (by rw [hfrm b 6 (by omega)]; exact P.2.2.2.2.2.2.1) (by rw [hfrm b 7 (by omega)]; exact P.2.2.2.2.2.2.2.1)
      (by rw [hfrm b 8 (by omega)]; exact P.2.2.2.2.2.2.2.2) (by rw [hfrm b 0 (by omega)]; exact P.1)
      (c.x30 b).symm
      (fun j h1 h2 => by rw [(hw' b).2.2 j (by omega) (by omega)]; exact h26 b j h1 (by omega))
  · show eR _ _ _ _ 0#5 = eR _ _ _ _ 0#5
    rw [eR_lo _ _ _ _ _ (by decide), eR_lo _ _ _ _ _ (by decide), (hw' false).2.1, (hw' true).2.1]
  · intro h31'
    have e : ∀ b, eR (M b) B ((s false).regs.read 30) (w' b) 31#5 = w b 31#5 := fun b => by
      unfold eR; simp only [upd]; simp
      exact (hw' b).2.2 31#5 (by decide) (by decide)
    rw [e false, e true]; exact h31 h31'
  · intro a; exact ⟨((W false).perm a).trans ((hpv a).1.trans ((W true).perm a).symm),
      ((W false).vm a).trans ((hpv a).2.trans ((W true).vm a).symm)⟩
  · intro b
    exact Q812W2.imageLoaded_of (hld b) (hWT b) (fun x hx => ⟨by obtain ⟨c', hc, rfl⟩ := hx; rw [(hT b).mem]; exact hrw b c' hc, (hRA x hx).2.2⟩)
  · intro b
    obtain ⟨h1, h2, h3⟩ := hek b
    refine ⟨by rw [(hU b).tp, hEtp b], fun a ha => ?_, fun a ha => ?_⟩
    · rw [(hWT b).perm, (hWT b).vm]; exact h2 a ha
    · rw [(hWT b).rd a (fun hr => (hRA a hr).2.2 (Q812W2.img_frozen ha))]; exact h3 a ha
  · intro b a ha
    have hn : ¬ RegA g.groupAddr g.stride idx a := fun hr => ha (Or.inl (hRA a hr))
    obtain ⟨h1, h2, h3⟩ := hfr b a ha
    exact ⟨((hWT b).perm a).trans h1, ((hWT b).vm a).trans h2, ((hWT b).rd a hn).trans h3⟩
  · intro b a ha
    obtain ⟨h1, h2⟩ := hpk b a ha
    exact ⟨((hWT b).perm a).trans h1, ((hWT b).vm a).trans h2⟩
  · intro b
    have hP : eR (M b) B ((s false).regs.read 30) (w' b) 0#5 =
        g.slotAddr idx + BitVec.ofNat 64 (16 * off) := by
      rw [eR_lo _ _ _ _ _ (by decide), (hw' b).2.1, slot_tA rfl rfl, tA_add]
    have Q := postG (c.acct b) (hgrow b) hsi' C hEx hgp (hB b)
      (fun ht i h1 h2 => by rw [(hT b).mem]; exact htz b ht i h1 h2) (hanl b) c.r1 c.cb c.cn c.ct
      (sF := U b) (by rw [(hU b).mem, (hT b).mem]) (by rw [(hU b).os, (hT b).os])
      (by show (U b).os.physMemAvail = (T b).os.physMemAvail; rw [(hU b).os, (hT b).os])
    rw [hP, ← (hU b).mem]
    exact ⟨Q.2, Q.1⟩

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): `MBody` across a new mapping

`Mo m m'`: every byte mapped in `m` keeps its cell in `m'` (what a non-fixed `mmap` does:
`mapZero` changes only unmapped cells). `mbody_mo`: the allocator's representation survives it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

/-- Every byte mapped in `m` keeps its cell in `m'`. -/
def Mo (m m' : Memory) : Prop := ∀ a, (m.perm a).isSome → m'.cells a = m.cells a

section
variable {m m' : Memory}

theorem Mo.perm (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.perm a = m.perm a := by
  unfold Mem.perm; rw [h a ha]

theorem Mo.rd (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.read8 a = m.read8 a := by
  unfold Mem.read8; rw [h a ha]

theorem Mo.vm (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.vmMeta a = m.vmMeta a := by
  unfold Mem.vmMeta; rw [h a ha]

theorem Mo.mr (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable; rw [h a ha]

theorem Mo.anon (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : m'.isAnon a = m.isAnon a := by
  unfold Mem.isAnon; rw [h a ha]

theorem Mo.some (h : Mo m m') {a : BitVec 64} (ha : (m.perm a).isSome) : (m'.perm a).isSome := by
  rw [h.perm ha]; exact ha

theorem isSome_of_rw {a : BitVec 64} (ha : IsRw m a) : (m.perm a).isSome := by
  rw [ha.1]; rfl

theorem isSome_of_rd {a : BitVec 64} (ha : IsReadable m a) : (m.perm a).isSome := by
  obtain ⟨⟨p, hp, -⟩, -⟩ := ha; rw [hp]; rfl

theorem Mo.isRw (h : Mo m m') {a : BitVec 64} (ha : IsRw m a) : IsRw m' a := by
  have hs := isSome_of_rw ha
  unfold IsRw at *; rw [h.perm hs, h.mr hs]; exact ha

theorem Mo.isRd (h : Mo m m') {a : BitVec 64} (ha : IsReadable m a) : IsReadable m' a := by
  have hs := isSome_of_rd ha
  unfold IsReadable at *; rw [h.perm hs, h.mr hs]; exact ha

theorem Mo.bytes (h : Mo m m') {a : BitVec 64} {bs : List (BitVec 8)} (hb : BytesAt m a bs) :
    BytesAt m' a bs := fun i hi =>
  ⟨h.isRw (hb i hi).1, by rw [h.rd (isSome_of_rw (hb i hi).1)]; exact (hb i hi).2⟩

theorem Mo.rwAt (h : Mo m m') {a : BitVec 64} {n : Nat} (hb : RwAt m a n) : RwAt m' a n :=
  fun i hi => h.isRw (hb i hi)

theorem Mo.ctx (h : Mo m m') {st : MallocngState} (hc : CtxRep m st) : CtxRep m' st := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20⟩ := hc
  exact ⟨h.bytes c1, h.bytes c2, h.bytes c3, h.bytes c4, h.bytes c5, h.bytes c6, h.bytes c7,
    h.bytes c8, h.bytes c9, h.bytes c10, h.bytes c11, fun sc hsc => h.bytes (c12 sc hsc),
    fun sc hsc => h.bytes (c13 sc hsc), fun i hi => h.bytes (c14 i hi), fun i hi => h.bytes (c15 i hi),
    h.bytes c16, h.bytes c17, h.bytes c18, h.bytes c19, h.bytes c20⟩

theorem Mo.metaArea (h : Mo m m') {sec : BitVec 64} {ma : MetaAreaDesc} (hc : MetaAreaRep m sec ma) :
    MetaAreaRep m' sec ma :=
  ⟨h.rwAt hc.1, h.bytes hc.2.1, fun hn => h.bytes (hc.2.2.1 hn), h.bytes hc.2.2.2⟩

theorem Mo.freeMeta (h : Mo m m') {ring : List (BitVec 64)} {i : Nat} {a : BitVec 64}
    (hc : FreeMetaRep m ring i a) : FreeMetaRep m' ring i a :=
  ⟨h.bytes hc.1, h.bytes hc.2⟩

theorem Mo.prefix (h : Mo m m') {slot : BitVec 64} {off : Nat} {hdr : List (BitVec 8)}
    (hc : SlotPrefixRep m slot off hdr) : SlotPrefixRep m' slot off hdr := by
  unfold SlotPrefixRep at *
  split
  · rw [if_pos ‹_›] at hc; exact h.bytes hc
  · rw [if_neg ‹_›] at hc; exact ⟨h.bytes hc.1, h.bytes hc.2⟩

theorem Mo.suffix (h : Mo m m') {pEnd slotEnd : BitVec 64} {r : Nat}
    (hc : SlotSuffixRep m pEnd slotEnd r) : SlotSuffixRep m' pEnd slotEnd r := by
  unfold SlotSuffixRep at *
  split
  · trivial
  · rw [if_neg ‹_›] at hc
    split
    · rw [if_pos ‹_›] at hc; exact h.bytes hc
    · rw [if_neg ‹_›] at hc
      split
      · rw [if_pos ‹_›] at hc; exact h.bytes hc
      · rw [if_neg ‹_›] at hc; exact ⟨h.bytes hc.1, h.bytes hc.2⟩

theorem Mo.slot (h : Mo m m') {g : GroupDesc} {sl : SlotStatus} {idx : Nat} (hc : SlotRep m g sl idx) :
    SlotRep m' g sl idx := by
  unfold SlotRep at *
  rcases sl with (_ | ⟨b3, off16⟩) | ⟨aid, req, off⟩ | ⟨cg, preq, off⟩
  · exact h.bytes hc
  · exact h.bytes hc
  · exact ⟨h.prefix hc.1, h.suffix hc.2⟩
  · exact ⟨h.prefix hc.1, h.suffix hc.2⟩

theorem Mo.group (h : Mo m m') {g : GroupDesc} (hc : GroupRep m g) : GroupRep m' g := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hc
  refine ⟨h.bytes c1, h.bytes c2, h.bytes c3, h.bytes c4, h.bytes c5, h.bytes c6, h.bytes c7,
    h.isRw c8, by rw [h.rd (isSome_of_rw c8)]; exact c9, h.rwAt c10, fun i hi => h.slot (c11 i hi),
    fun hm => ⟨h.bytes (c12 hm).1, h.rwAt (c12 hm).2⟩, fun h1 h2 => h.bytes (c13 h1 h2)⟩

end

theorem mbody_mo {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hB : MBody env L st rs fl s) (h : Mo s.mem s'.mem)
    (hbrk : s'.os.brk = s.os.brk) (hbrkS : s'.os.brkStart = s.os.brkStart)
    (hlibc : ∀ j, j < 0x68 → (s.mem.perm (libcAddr + BitVec.ofNat 64 j)).isSome) :
    MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hlr : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j hj => by
    rw [add_ofNat_add]; exact h.rd (hlibc _ hj)
  refine ⟨?_, hsep, habs, ?_, ?_, ?_, fun a ha => h.some (hom a ha), hair,
    fun a ha => h.some (hrm a ha), hcnt, hfl, ?_, ?_⟩
  · obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨h.ctx hctx, fun ma hma => h.metaArea (hmas ma hma), fun i hi => h.freeMeta (hfree i hi),
      fun g hg => h.group (hgroups g hg), fun i hi => ?_, by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    rw [h.perm (by rw [hav i hi]; rfl)]; exact hav i hi
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨h.isRw x, y, z⟩
  · intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact h.rd (isSome_of_rd (x5 _ (by omega)))
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlr 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => h.some (henv.1.1 a ha), ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => h.isRd (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => h.isRd ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · intro g hg hm i hi
    have hrw := (hrep.2.2.2.1 g hg).2.2.2.2.2.2.2.2.2.2.2.1 hm |>.2 i hi
    rw [h.anon (isSome_of_rw hrw)]; exact hanon g hg hm i hi
  · have := hlr 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlr 48 j (by omega))]; exact hl48

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the size-class-63 pure state

`seqStep` (upstream's `step_seq`), `g63`/`ins63` (the new single-slot group of class 63 over a
fresh mapping, its `meta` the slot `alloc_meta` returned, appended to the groups) and their
invariants: `StateInv`, `MExtraExcept`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

/-- Upstream's `step_seq`. -/
def seqStep (st : MallocngState) : MallocngState :=
  if st.seq = 255#8 then
    { st with
      unmapSeq := List.replicate 32 0#8
      seq := 1#8 }
  else { st with seq := st.seq + 1#8 }

/-- The new group of class 63: one slot, free, over the mapping `base` of `mp` pages. -/
def g63 (gid : Nat) (mA base : BitVec 64) (mp : Nat) (av : BitVec 32) : GroupDesc :=
  { groupId := gid, metaAddr := mA, groupAddr := base, prevMeta := 0#64, nextMeta := 0#64,
    availMask := av, freedMask := 0#32, lastIdx := 0, freeable := true, sc := 63, mapPages := mp,
    activeIdx := 0, parentSlot := none, nestedBytes := 0, nestingDepth := 0, slots := [.free none] }

/-- `st` with the new group appended (avail mask `av`) and `mmap_counter` incremented. -/
def ins63 (st : MallocngState) (mA base : BitVec 64) (mp : Nat) (av : BitVec 32) : MallocngState :=
  { st with
    mmapCounter := st.mmapCounter + 1
    nextGroupId := st.nextGroupId + 1
    groups := st.groups ++ [g63 st.nextGroupId mA base mp av] }

theorem stateInv_seq {st : MallocngState} (h : StateInv st) : StateInv (seqStep st) := by
  unfold seqStep
  split
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
    exact ⟨c1, c2, c3, by simp, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24, c25, c26, c27, c28⟩
  · exact h

structure P63 (st : MallocngState) (mA base : BitVec 64) (mp : Nat) : Prop where
  hsi : StateInv st
  init : st.initDone = 1
  fl : FlightOk st [mA]
  mp0 : 0 < mp
  b16 : 65536 ≤ base.toNat
  bal : base.toNat % 4096 = 0
  b48 : base.toNat + mp * 4096 ≤ 2 ^ 48

section
variable {st : MallocngState} {mA base : BitVec 64} {mp : Nat} {av : BitVec 32}

theorem mem_ins {y : GroupDesc} (hy : y ∈ (ins63 st mA base mp av).groups) :
    y ∈ st.groups ∨ y = g63 st.nextGroupId mA base mp av := by
  unfold ins63 at hy; simpa using hy

theorem ins_mem {y : GroupDesc} (hy : y ∈ st.groups) : y ∈ (ins63 st mA base mp av).groups := by
  unfold ins63; simp [hy]

theorem g63_mem : g63 st.nextGroupId mA base mp av ∈ (ins63 st mA base mp av).groups := by
  unfold ins63; simp

theorem id_lt (hsi : StateInv st) {y : GroupDesc} (hy : y ∈ st.groups) : y.groupId < st.nextGroupId :=
  (si_wf hsi y hy).1

theorem sc_ins {x : GroupDesc} {j : Nat} {b : Bool} {sl : SlotStatus} (h : Q812Rq.SC st x j b sl) :
    Q812Rq.SC (ins63 st mA base mp av) x j b sl := by
  unfold Q812Rq.SC at h ⊢
  split at h
  · exact h
  · exact h
  · obtain ⟨a1, a2, a3, a4, cg, hcg, rest⟩ := h
    exact ⟨a1, a2, a3, a4, cg, ins_mem hcg, rest⟩

theorem gwf_ins (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (ins63 st mA base mp av) x := by
  have hwf := si_wf hsi x hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24⟩ := hwf
  refine ⟨by show x.groupId < st.nextGroupId + 1; omega, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    rcases mem_ins hg2 with hg2 | rfl
    · exact c23 h1 h2 g2 hg2 h3 h4
    · simp only [g63] at h3; omega
  · intro j hj
    show Q812Rq.SC _ _ j _ _
    exact sc_ins (Q812Rq.sc_of (si_wf hsi x hx) j hj)

theorem ma_addr (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {k : Nat}
    (hk : k < ma.carvedSlots) :
    (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + 24 + 40 * k ∧
      65536 ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧ k < 101 := by
  have hc := si_metaAreas hsi ma hma
  obtain ⟨-, -, h3, h4, h5⟩ := hc
  unfold META_AREA_NSLOTS at h5
  unfold PURE_MMAP_MIN_ADDR PURE_USER_VA_LIMIT at *
  refine ⟨?_, h3, h4, by omega⟩
  rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem gwf_g63 (P : P63 st mA base mp) :
    GroupWf (ins63 st mA base mp 1#32) (g63 st.nextGroupId mA base mp 1#32) := by
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := P.fl.2 mA (by simp)
  have A := ma_addr P.hsi hma hk
  have hst : (g63 st.nextGroupId (ma.base + BitVec.ofNat 64 (24 + 40 * k)) base mp 1#32).stride =
      mp * 4096 - 16 := by
    show groupStride 63 0 mp = _
    unfold groupStride; simp
  have hb := P.b16; have hb2 := P.bal; have hb3 := P.b48; have hm := P.mp0
  refine ⟨by show st.nextGroupId < st.nextGroupId + 1; omega, ?_, ⟨ma, hma, k, hk, rfl⟩, ?_, ?_,
    by show 0 < 32; omega, by show 0 ≤ 0; omega, rfl, Or.inr rfl, fun _ => ⟨rfl, hm, rfl⟩,
    ⟨fun _ => hm, fun _ => rfl⟩, fun _ => ⟨rfl, ?_, ?_, ?_, ?_⟩, fun h => by simp only [g63] at h; omega,
    fun h => by simp only [g63] at h; omega, Or.inr rfl, ⟨fun h => by simp only [g63] at h; omega,
      by show 0 ≤ 48; omega⟩, rfl, ?_, ?_, ?_, by show (0#32 : BitVec 32).toNat < 2 ^ (0 + 1); decide,
    fun idx h1 h2 => by simp only [g63] at h1 h2; omega, fun h => by simp only [g63] at h; omega, ?_⟩
  · intro h; have := A.1; simp only [g63] at h; rw [h] at this; simp at this; omega
  · intro h; have hb' := hb; simp only [g63] at h; rw [h] at hb'; simp at hb'
  · show base.toNat % 16 = 0; omega
  · show PURE_MMAP_MIN_ADDR ≤ base.toNat; unfold PURE_MMAP_MIN_ADDR; omega
  · exact hb2
  · rw [hst]; show 16 + (0 + 1) * (mp * 4096 - 16) ≤ mp * 4096; omega
  · show base.toNat + mp * 4096 ≤ PURE_USER_VA_LIMIT; unfold PURE_USER_VA_LIMIT; omega
  · show (1#32 &&& 0#32 : BitVec 32) = 0#32; decide
  · show (1#32 : BitVec 32).toNat < 2 ^ (0 + 1); decide
  · show (1#32 : BitVec 32).toNat < 2 ^ (0 + 1); decide
  · intro idx hidx
    have : idx = 0 := by simp only [g63, List.length_cons, List.length_nil] at hidx; omega
    subst this
    simp [g63]

theorem fmeta_ins {gid : Nat} (h : ∃ g ∈ st.groups, g.groupId = gid) :
    Q812Rq.fmeta (ins63 st mA base mp av) gid = Q812Rq.fmeta st gid := by
  unfold Q812Rq.fmeta
  show (match (st.groups ++ [g63 st.nextGroupId mA base mp av]).find? (fun x => x.groupId == gid) with
    | some x => x.metaAddr | none => 0#64) = _
  rw [List.find?_append]
  cases hf : st.groups.find? (fun x => x.groupId == gid) with
  | some y => rfl
  | none =>
    obtain ⟨g, hg, he⟩ := h
    have := List.find?_eq_none.1 hf g hg
    simp [he] at this

theorem uids_g63 : userAllocIds (g63 st.nextGroupId mA base mp av) = [] := by
  simp [userAllocIds, g63]

theorem stateInv_ins (P : P63 st mA base mp) : StateInv (ins63 st mA base mp 1#32) := by
  have hsi := P.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := P.hsi
  have hfl := P.fl.2 mA (by simp)
  have hfresh : ∀ y ∈ st.groups, y.groupId ≠ st.nextGroupId := fun y hy => by
    have := id_lt hsi hy; omega
  refine ⟨c1, c2, c3, c4, c5, c6, fun h => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := P.init; simp only [ins63] at h; omega
  · show ((st.groups ++ [g63 st.nextGroupId mA base mp 1#32]).map GroupDesc.groupId).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨c21, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    rw [hb] at e; exact hfresh y hy e
  · show ((st.groups ++ [g63 st.nextGroupId mA base mp 1#32]).map GroupDesc.metaAddr).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨c22, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb] at e; subst e
    exact hfl.2.2 ha
  · intro m hm hm'
    rw [show (ins63 st mA base mp 1#32).groups = st.groups ++ [g63 st.nextGroupId mA base mp 1#32] from rfl,
      List.map_append, List.mem_append] at hm'
    rcases hm' with h | h
    · exact c23 m hm h
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h; exact hfl.2.1 hm
  · intro y hy
    rcases mem_ins hy with hy | rfl
    · exact gwf_ins hsi hy
    · exact gwf_g63 P
  · intro y hy pid pidx hps
    rcases mem_ins hy with hy | rfl
    · obtain ⟨pg, hpg, rest⟩ := c25 y hy pid pidx hps
      exact ⟨pg, ins_mem hpg, rest⟩
    · simp [g63] at hps
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    have hring : ∀ gid ∈ st.activeRings[sc]'hsc, ∃ g ∈ st.groups, g.groupId = gid := fun gid hg => by
      obtain ⟨g, hg, h1, -⟩ := d2 gid hg; exact ⟨g, hg, h1⟩
    refine ⟨d1, fun gid hg => ?_, fun gid hg y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨g, hg, h1, h2⟩ := d2 gid hg
      exact ⟨g, ins_mem hg, h1, h2⟩
    · rcases mem_ins hy with hy | rfl
      · exact d3 gid hg y hy hyi
      · obtain ⟨g, hg', h1⟩ := hring gid (List.mem_of_mem_drop hg)
        exact absurd (h1.trans hyi.symm) (hfresh g hg')
    · rcases mem_ins hy with hy | rfl
      · have := d4 i hi y hy hyi
        have hl : ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (ins63 st mA base mp 1#32))) =
            ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta st)) :=
          List.map_congr_left (fun gid hg => fmeta_ins (hring gid hg))
        show y.prevMeta = ringPrev ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (ins63 st mA base mp 1#32))) i ∧
          y.nextMeta = ringNext ((st.activeRings[sc]'hsc).map (Q812Rq.fmeta (ins63 st mA base mp 1#32))) i
        rw [hl]; exact this
      · obtain ⟨g, hg', h1⟩ := hring _ (List.getElem_mem hi)
        exact absurd (h1.trans hyi.symm) (hfresh g hg')
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨?_, fun y hy h => ?_⟩
    · show ((st.groups ++ [g63 st.nextGroupId mA base mp 1#32]).flatMap userAllocIds).Nodup
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, uids_g63]; simpa using d1
    · rcases mem_ins hy with hy | rfl
      · exact d2 y hy h
      · exact ⟨rfl, rfl, fun h => by simp only [g63] at h; omega⟩
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    refine ⟨e1, fun y hy h => ?_, fun y hy h => ?_, fun y hy h => ?_⟩
    · rcases mem_ins hy with hy | rfl
      · exact e2 y hy h
      · simp [g63] at h
    · rcases mem_ins hy with hy | rfl
      · exact e3 y hy h
      · simp only [g63] at h; omega
    · rcases mem_ins hy with hy | rfl
      · exact e4 y hy h
      · simp only [g63] at h; omega

theorem mextra_ins (mx : MExtraInv st) (net : NoEmptyTrimmed st) :
    MExtraExcept (ins63 st mA base mp av) st.nextGroupId := by
  refine ⟨fun g hg hn he => ?_, fun g1 h1 g2 h2 n1 n2 e1 e2 hs => ?_, fun g hg h => ?_,
    fun g hg hn ht => ?_⟩
  · rcases mem_ins hg with hg | rfl
    · exact mx.1 g hg he
    · exact absurd rfl hn
  · rcases mem_ins h1 with h1 | rfl
    · rcases mem_ins h2 with h2 | rfl
      · exact mx.2.1 g1 h1 g2 h2 e1 e2 hs
      · exact absurd rfl n2
    · exact absurd rfl n1
  · rcases mem_ins hg with hg | rfl
    · exact mx.2.2 g hg h
    · simp only [g63] at h; omega
  · rcases mem_ins hg with hg | rfl
    · exact net g hg ht
    · exact absurd rfl hn

theorem ins_get : (ins63 st mA base mp av).groups[st.groups.length]? =
    some (g63 st.nextGroupId mA base mp av) := by
  simp [ins63]

theorem modify_last {α : Type} (f : α → α) (x : α) :
    ∀ l : List α, (l ++ [x]).modify l.length f = l ++ [f x]
  | [] => by simp [List.modify_zero_cons]
  | a :: l => by
    rw [List.cons_append, List.length_cons, List.modify_succ_cons, modify_last f x l]; rfl

theorem claim_ins : claimSlot (ins63 st mA base mp 1#32) st.groups.length 0 = ins63 st mA base mp 0#32 := by
  unfold claimSlot ins63
  congr 1
  show (st.groups ++ [g63 st.nextGroupId mA base mp 1#32]).modify st.groups.length _ = _
  rw [modify_last]
  simp [g63]

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the context's updates

`ctx_seq` (upstream's `step_seq` on `seq` and `unmap_seq`) and `ctx_cnt` (`mmap_counter`): the
context's representation after the stores. `mbody_gen`: `MBody` after stores into the context
only.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CI

def SeqB (a : BitVec 64) : Prop :=
  InRange (mallocCtxAddr + 0x350#64) 0x20 a ∨ a = mallocCtxAddr + 0x390#64

theorem ctx_seq {m m' : Memory} (hp : PV m m') {st : MallocngState} {q : BitVec 8}
    {u : List (BitVec 8)}
    (hs : ∀ a, HeapStatic a ∧ ¬ SeqB a → m'.read8 a = m.read8 a) (h : CtxRep m st)
    (hq : BytesAt m' (mallocCtxAddr + 0x390#64) [q])
    (hu : ∀ i, i < 32 → BytesAt m' (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) [u.getD i 0#8]) :
    CtxRep m' { st with seq := q, unmapSeq := u } := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), hu,
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), hq,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, SeqB, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    refine ⟨by bv_omega, ?_⟩
    intro hc
    rcases hc with hc | hc
    · bv_omega
    · have := congrArg BitVec.toNat hc; bv_omega

theorem ctx_cnt {m m' : Memory} (hp : PV m m') {st : MallocngState} {n : Nat}
    (hs : ∀ a, HeapStatic a ∧ ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a → m'.read8 a = m.read8 a)
    (h : CtxRep m st) (hn : U32At m' (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 n)) :
    CtxRep m' { st with mmapCounter := n } := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, hn,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64, len_leBytes32, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem libc_ns {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ HeapStatic a := by
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, libcAddr] at *
  bv_omega

/-- `MBody` after stores into the allocator's static data only, with the context's
representation re-established for the updated counters. -/
theorem mbody_gen {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} {q : BitVec 8} {u : List (BitVec 8)} (hsi : StateInv st)
    (hB : MBody env L st rs fl s) (hp : PV s.mem s'.mem)
    (hbrk : s'.os.brk = s.os.brk) (hbrkS : s'.os.brkStart = s.os.brkStart)
    (hrd : ∀ a, ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a)
    (hctx : CtxRep s'.mem { st with seq := q, unmapSeq := u }) :
    MBody env L { st with seq := q, unmapSeq := u } rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hp _).2]; exact hanon g hg hm i hi
  have hreg : ∀ a, InMRegion st rs a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha
    exact hrd a (fun hs => (hsep.1 a ha).2.2.2 (heapStatic_image hs))
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    hrd _ (libc_ns (libc_in j x h))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha))
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', fun a h => by rw [(hp a).1]; exact hom a h, hair,
    fun a h => by rw [(hp a).1]; exact hrm a h, hcnt, hfl, ?_, ?_⟩
  · obtain ⟨hctx0, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨hctx, fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · exact hreg _ (Or.inl (frame_noLive hsi hsep habs hg hy hn).2)
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
      exact hrd _ (fun hs => (henv.2 auxv pairs.length 0 x1 hne).1 _ hin (heapStatic_image hs))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hp a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): `MBody` of the size-class-63 state

After `alloc_meta` returned the `meta` `mA` (in flight) and the inline setup wrote its `mem`,
masks and flags, the group header at the fresh mapping `base`, and `mmap_counter + 1`: `MBody` of
`ins63 st mA base mp 0` (the claimed state) with nothing in flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CI

/-- The bytes the inline setup writes. -/
def WrF (mA base : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ j, j < 24 ∧ a = mA + BitVec.ofNat 64 (16 + j)) ∨ (∃ j, j < 8 ∧ a = base + BitVec.ofNat 64 j) ∨
    InRange (mallocCtxAddr + 0x0c#64) 4 a

structure FinH (env : HeapEnv) (L : Live) (st : MallocngState) (rs : List (BitVec 64 × Nat))
    (mA base : BitVec 64) (mp : Nat) (s s' : State) : Prop where
  P : P63 st mA base mp
  hB : MBody env L st rs [mA] s
  hp : PV s.mem s'.mem
  brk : s'.os.brk = s.os.brk
  brkS : s'.os.brkStart = s.os.brkStart
  hun : ∀ a, ¬ WrF mA base a → s'.mem.read8 a = s.mem.read8 a
  hcn : U32At s'.mem (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 (st.mmapCounter + 1))
  hm0 : U64At s.mem mA 0#64
  hm8 : U64At s.mem (mA + 8#64) 0#64
  hm16 : U64At s'.mem (mA + 16#64) base
  hm24 : U32At s'.mem (mA + 24#64) 0#32
  hm28 : U32At s'.mem (mA + 28#64) 0#32
  hm32 : U64At s'.mem (mA + 32#64) (packMetaFlags 0 true 63 mp)
  hg0 : U64At s'.mem base mA
  hrw : ∀ i, i < mp * 4096 → IsRw s.mem (base + BitVec.ofNat 64 i)
  hz : ∀ i, 8 ≤ i → i < mp * 4096 → s.mem.read8 (base + BitVec.ofNat 64 i) = 0#8
  han : ∀ i, i < mp * 4096 → s.mem.isAnon (base + BitVec.ofNat 64 i) = true
  hfr : ∀ a, InRange base (mp * 4096) a → ¬ InMRegion st rs a ∧ ¬ env.others a ∧ ¬ InImage a

theorem ctxc_img {a : BitVec 64} (h : InRange (mallocCtxAddr + 0x0c#64) 4 a) : InImage a := by
  simp only [InImage, InRange, mallocCtxAddr] at *; bv_omega

theorem libc_nctx {a : BitVec 64} (h : InRange libcAddr 0x68 a) :
    ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a := by
  simp only [InRange, mallocCtxAddr, libcAddr] at *; bv_omega

theorem off_ne (b : BitVec 64) (i j : Nat) (hb : b.toNat + i < 2 ^ 64) (hb' : b.toNat + j < 2 ^ 64)
    (hij : i ≠ j) : b + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  intro e; have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ hb, toNat_add_ofNat _ _ hb'] at this; omega

section
variable {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
  {mA base : BitVec 64} {mp : Nat} {s s' : State}

theorem FinH.geom (X : FinH env L st rs mA base mp s s') :
    ∃ ma ∈ st.metaAreas, ∃ k, k < 101 ∧ mA = ma.base + BitVec.ofNat 64 (24 + 40 * k) ∧
      ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 :=
  meta_geom X.P.hsi (X.P.fl.2 mA (by simp)).1

theorem FinH.inR (X : FinH env L st rs mA base mp s s') {i : Nat} (hi : i < mp * 4096) :
    InRange base (mp * 4096) (base + BitVec.ofNat 64 i) := by
  have := X.P.b48
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem FinH.mwIn (X : FinH env L st rs mA base mp s s') {j : Nat} (hj : j < 24) :
    InMetaArea st (mA + BitVec.ofNat 64 (16 + j)) := by
  obtain ⟨ma, hma, k, hk, e, -, -⟩ := X.geom
  rw [e, add_ofNat_add]; exact inMeta_of X.P.hsi hma (by omega)

/-- A byte of the allocator's regions is written only as a byte of `mA`'s fields. -/
theorem FinH.reg (X : FinH env L st rs mA base mp s s') {a : BitVec 64} (ha : InMRegion st rs a)
    (hw : WrF mA base a) : ∃ j, j < 24 ∧ a = mA + BitVec.ofNat 64 (16 + j) := by
  have hsep := X.hB.2.1
  rcases hw with h | ⟨j, hj, rfl⟩ | h
  · exact h
  · exact absurd ha (X.hfr _ (X.inR (by have := X.P.mp0; omega))).1
  · exact absurd (ctxc_img h) (hsep.1 a ha).2.2.2

theorem FinH.nimg (X : FinH env L st rs mA base mp s s') {a : BitVec 64} (ha : InImage a)
    (hw : WrF mA base a) : InRange (mallocCtxAddr + 0x0c#64) 4 a := by
  have hsep := X.hB.2.1
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
  · exact absurd ha (hsep.1 _ (Or.inr (Or.inl (X.mwIn hj)))).2.2.2
  · exact absurd ha (X.hfr _ (X.inR (by have := X.P.mp0; omega))).2.2
  · exact h

/-- The header bytes of a `meta_area` page are not written. -/
theorem FinH.hdr (X : FinH env L st rs mA base mp s s') {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas)
    {y : Nat} (hy : y < 24) : ¬ WrF mA base (ma.base + BitVec.ofNat 64 y) := by
  intro hw
  obtain ⟨j, hj, e⟩ := X.reg (Or.inr (Or.inl (inMeta_of X.P.hsi hma (by omega)))) hw
  obtain ⟨ma1, -, k, hk, e1, p1, q1⟩ := X.geom
  have := si_metaAreas X.P.hsi ma hma
  unfold PURE_USER_VA_LIMIT at this
  rw [e1, add_ofNat_add] at e
  obtain ⟨-, eo⟩ := page_eq this.2.1 p1 this.2.2.2.1 q1 (by omega) (by omega) e
  omega

/-- A carved `meta` other than `mA` is not written in its first 40 bytes. -/
theorem FinH.other (X : FinH env L st rs mA base mp s s') {M : BitVec 64}
    (hM : ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hne : M ≠ mA) {y : Nat} (hy : y < 40) : ¬ WrF mA base (M + BitVec.ofNat 64 y) := by
  obtain ⟨ma2, hma2, k2, hk2, e2, p2, q2⟩ := meta_geom X.P.hsi hM
  intro hw
  have hin : InMetaArea st (M + BitVec.ofNat 64 y) := by
    rw [e2, add_ofNat_add]; exact inMeta_of X.P.hsi hma2 (by omega)
  obtain ⟨j, hj, e⟩ := X.reg (Or.inr (Or.inl hin)) hw
  obtain ⟨ma1, -, k, hk, e1, p1, q1⟩ := X.geom
  rw [e2, e1, add_ofNat_add, add_ofNat_add] at e
  obtain ⟨eb, eo⟩ := page_eq p2 p1 q2 q1 (by omega) (by omega) e
  apply hne
  rw [e2, e1, eb]; congr 2; omega

theorem FinH.bytes (X : FinH env L st rs mA base mp s s') {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, ¬ WrF mA base (a + BitVec.ofNat 64 i)) (hb : BytesAt s.mem a bs) :
    BytesAt s'.mem a bs :=
  bytesAt_tr X.hp (P := fun a => ¬ WrF mA base a) X.hun h hb

theorem activeHead_ins {av : BitVec 32} (hsi : StateInv st) (sc : Nat) :
    activeHeadMeta (ins63 st mA base mp av) sc = activeHeadMeta st sc := by
  unfold activeHeadMeta
  show (match ((st.activeRings.getD sc []).head?) with
    | none => 0#64
    | some gid => match (st.groups ++ [g63 st.nextGroupId mA base mp av]).find? (fun (g : GroupDesc) => g.groupId == gid) with
      | some g => g.metaAddr | none => 0#64) = _
  cases hh : (st.activeRings.getD sc []).head? with
  | none => rfl
  | some gid =>
    simp only
    rw [List.find?_append]
    cases hf : st.groups.find? (fun x => x.groupId == gid) with
    | some y => rfl
    | none =>
      have hsc : sc < st.activeRings.length := by
        rcases Nat.lt_or_ge sc st.activeRings.length with h | h
        · exact h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hh; simp at hh
      have hm : gid ∈ st.activeRings[sc]'hsc := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc] at hh
        exact List.mem_of_mem_head? hh
      obtain ⟨g, hg, h1, -⟩ := si_rings hsi sc hsc gid hm
      have := List.find?_eq_none.1 hf g hg
      simp [h1] at this

theorem FinH.g63rep (X : FinH env L st rs mA base mp s s') :
    GroupRep s'.mem (g63 st.nextGroupId mA base mp 0#32) := by
  have hmp := X.P.mp0
  have hb48 := X.P.b48
  obtain ⟨ma, hma, k, hk, e1, p1, q1⟩ := X.geom
  have hmN : mA.toNat + 40 ≤ 2 ^ 48 := by
    rw [e1, toNat_add_ofNat _ _ (by omega)]; omega
  have hmw : ∀ y, y < 16 → ¬ WrF mA base (mA + BitVec.ofNat 64 y) := by
    intro y hy hw
    have hin : InMetaArea st (mA + BitVec.ofNat 64 y) := by
      rw [e1, add_ofNat_add]; exact inMeta_of X.P.hsi hma (by omega)
    obtain ⟨j, hj, e⟩ := X.reg (Or.inr (Or.inl hin)) hw
    exact off_ne mA y (16 + j) (by omega) (by omega) (by omega) e
  have hbw : ∀ i, 8 ≤ i → i < mp * 4096 → ¬ WrF mA base (base + BitVec.ofNat 64 i) := by
    intro i h1 h2 hw
    rcases hw with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | h
    · exact (X.hfr _ (X.inR h2)).1 (by rw [e]; exact Or.inr (Or.inl (X.mwIn hj)))
    · exact off_ne base i j (by omega) (by omega) (by omega) e
    · exact (X.hfr _ (X.inR h2)).2.2 (ctxc_img h)
  have hz' : ∀ i, 8 ≤ i → i < mp * 4096 → s'.mem.read8 (base + BitVec.ofNat 64 i) = 0#8 :=
    fun i h1 h2 => by rw [X.hun _ (hbw i h1 h2)]; exact X.hz i h1 h2
  have hrw' : ∀ i, i < mp * 4096 → IsRw s'.mem (base + BitVec.ofNat 64 i) := fun i hi =>
    isRw_tr X.hp (X.hrw i hi)
  have hst : (g63 st.nextGroupId mA base mp 0#32).stride = mp * 4096 - 16 := by
    show groupStride 63 0 mp = _
    unfold groupStride; simp
  refine ⟨X.bytes (fun i hi => hmw i (by simp only [len_leBytes64] at hi; omega)) X.hm0,
    X.bytes (fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]
      exact hmw _ (by simp only [len_leBytes64] at hi; omega)) X.hm8,
    X.hm16, X.hm24, X.hm28, X.hm32, X.hg0, hrw' 8 (by omega), ?_, fun i hi => ?_, fun idx hidx => ?_,
    fun _ => ⟨?_, fun i hi => hrw' i hi⟩, fun h => absurd h (by simp only [g63]; omega)⟩
  · show s'.mem.read8 (base + BitVec.ofNat 64 8) &&& 0x1f#8 = BitVec.ofNat 8 (0 % 32)
    rw [hz' 8 (by omega) (by omega)]; rfl
  · rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, add_ofNat_add]
    exact hrw' _ (by omega)
  · have : idx = 0 := by simp only [g63, List.length_cons, List.length_nil] at hidx; omega
    subst this
    show BytesAt s'.mem ((g63 st.nextGroupId mA base mp 0#32).slotAddr 0 - 4#64) [0#8]
    have e : (g63 st.nextGroupId mA base mp 0#32).slotAddr 0 - 4#64 = base + BitVec.ofNat 64 12 := by
      unfold GroupDesc.slotAddr; simp only [g63, Nat.zero_mul, Nat.add_zero]; bv_omega
    rw [e]
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst this
    rw [BitVec.add_zero]
    exact ⟨hrw' 12 (by omega), hz' 12 (by omega) (by omega)⟩
  · intro i hi
    have : i = 0 := by simp at hi; omega
    subst this
    have e : (g63 st.nextGroupId mA base mp 0#32).groupAddr + BitVec.ofNat 64 (12 +
        ((g63 st.nextGroupId mA base mp 0#32).lastIdx + 1) * (g63 st.nextGroupId mA base mp 0#32).stride) +
        BitVec.ofNat 64 0 = base + BitVec.ofNat 64 (mp * 4096 - 4) := by
      rw [hst]
      show base + BitVec.ofNat 64 (12 + (0 + 1) * (mp * 4096 - 16)) + BitVec.ofNat 64 0 = _
      rw [show 12 + (0 + 1) * (mp * 4096 - 16) = mp * 4096 - 4 by omega]; simp
    rw [e]
    exact ⟨hrw' _ (by omega), hz' _ (by omega) (by omega)⟩

theorem mbody_fin (X : FinH env L st rs mA base mp s s') :
    MBody env L (ins63 st mA base mp 0#32) rs [] s' := by
  have hsi := X.P.hsi
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := X.hB
  have hp := X.hp
  have hmp := X.P.mp0
  have hb48 := X.P.b48
  have hflA := X.P.fl.2 mA (by simp)
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    X.hun _ (fun hw => libc_nctx (libc_in j x h) (X.nimg (libc_image (libc_in j x h)) hw))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a h => by rw [(hp a).1]; exact hom a h, hair,
    fun a h => by rw [(hp a).1]; exact hrm a h, ?_, Q812L2.flightOk_nil _, ?_, ?_⟩
  · obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨?_, fun ma hma => ?_, fun i hi => ?_, fun y hy => ?_,
      fun i hi => by rw [(hp _).1]; exact hav i hi, by rw [X.brk]; exact hb1, by rw [X.brkS]; exact hb2⟩
    · have hc := ctx_cnt hp (n := st.mmapCounter + 1)
        (fun a ha => X.hun a (fun hw => ha.2 (X.nimg (heapStatic_image ha.1) hw))) hctx X.hcn
      dsimp only [CtxRep] at hc ⊢
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
        c20⟩ := hc
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
        fun sc hsc => by rw [activeHead_ins hsi]; exact c12 sc hsc,
        c13, c14, c15, c16, c17, c18, c19, c20⟩
    · have hQ : ∀ y, y < 24 →
          s'.mem.read8 (ma.base + BitVec.ofNat 64 y) = s.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
        fun y hy => X.hun _ (X.hdr hma hy)
      obtain ⟨h1, h2, h3, h4⟩ := hmas ma hma
      exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64] at hi; omega) h2,
        fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64] at hi; omega) (h3 hn),
        bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32] at hi; omega) h4⟩
    · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
      have hne : st.freeMetaRing[i] ≠ mA := fun e => hflA.2.1 (e ▸ hx)
      have hQ : ∀ y, y < 16 → s'.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
          s.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
        fun y hy => X.hun _ (X.other (si_freeMeta hsi _ hx).2 hne (by omega))
      obtain ⟨h1, h2⟩ := hfree i hi
      exact ⟨bytesAt_off0 hp _ hQ (fun j hj => by rw [len_leBytes64] at hj; omega) h1,
        bytesAt_off hp _ hQ 8 (fun j hj => by rw [len_leBytes64] at hj; omega) h2⟩
    · rcases mem_ins hy with hy | rfl
      · have F := gfacts (si_wf hsi y hy)
        refine groupRep_tr hp F (fun z hz hn => X.hun _ (fun hw => ?_))
          (fun z hz => X.hun _ (X.other (si_wf hsi y hy).2.2.1
            (fun e => hflA.2.2 (by rw [← e]; exact List.mem_map_of_mem hy)) hz)) (hgroups y hy)
        obtain ⟨j, hj, e⟩ := X.reg (Or.inl (frame_noLive hsi hsep habs hy hz hn).2) hw
        exact fp_noMeta hsi hsep hy hz (by rw [e]; exact X.mwIn hj)
      · exact X.g63rep
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hsep
    have htop : ∀ a, InTopGroup (ins63 st mA base mp 0#32) a →
        InTopGroup st a ∨ InRange base (mp * 4096) a := by
      rintro a ⟨g, hg, h1, h2⟩
      rcases mem_ins hg with hg | rfl
      · exact Or.inl ⟨g, hg, h1, h2⟩
      · exact Or.inr h2
    refine ⟨fun a ha => ?_, fun g1 h1 g2 h2 p1 p2 hne a ha1 ha2 => ?_, fun a ha => ?_, m4, m5, m6, m7, m8⟩
    · rcases ha with h | h | h | h
      · rcases htop a h with h | h
        · exact m1 a (Or.inl h)
        · have hf := X.hfr a h
          have := X.P.b16
          unfold InRange at h
          exact ⟨by omega, by omega, hf.2.1, hf.2.2⟩
      · exact m1 a (Or.inr (Or.inl h))
      · exact m1 a (Or.inr (Or.inr (Or.inl h)))
      · exact m1 a (Or.inr (Or.inr (Or.inr h)))
    · rcases mem_ins h1 with h1 | rfl <;> rcases mem_ins h2 with h2 | rfl
      · exact m2 g1 h1 g2 h2 p1 p2 hne a ha1 ha2
      · exact (X.hfr a ha2).1 (Or.inl ⟨g1, h1, p1, ha1⟩)
      · exact (X.hfr a ha1).1 (Or.inl ⟨g2, h2, p2, ha2⟩)
      · exact hne rfl
    · rcases htop a ha with h | h
      · exact m3 a h
      · exact ⟨fun hr => (X.hfr a h).1 (Or.inr (Or.inr (Or.inl hr))),
          fun hb => (X.hfr a h).1 (Or.inr (Or.inr (Or.inr hb)))⟩
  · unfold MAbs userBlocks at *
    show L.Perm ((st.groups ++ [g63 st.nextGroupId mA base mp 0#32]).flatMap _)
    rw [List.flatMap_append]
    simpa [g63] using habs
  · refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · intro h0
    have := X.P.init
    simp only [ins63] at h0; omega
  · intro g hg hm i hi
    rw [Q812X3.isAnon_congr (hp _).2]
    rcases mem_ins hg with hg | rfl
    · exact hanon g hg hm i hi
    · exact X.han i hi
  · show 101 * st.metaAreas.length = (st.groups ++ [g63 st.nextGroupId mA base mp 0#32]).length +
      st.freeMetaRing.length + st.availMetaCount + 0
    simp only [List.length_append, List.length_cons, List.length_nil] at hcnt ⊢; omega
  · have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem x_cmn1 (u : State) :
    execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 0x001#12 false) u
      = { u with pstate := (AddWithCarry64 (u.regs.read 0#5) 1#64 false).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem c_eq_cmn1 (x : BitVec 64) (h : x.toNat < 2 ^ 48) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = false := by
  have e : (AddWithCarry64 x 1#64 false).2.z = ((AddWithCarry64 x 1#64 false).1 == 0#64) := rfl
  simp only [ConditionHolds, e, Q812W2.addWC_add]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h'; have := congrArg BitVec.toNat h'
  rw [BitVec.toNat_add] at this; simp at this; omega

theorem x_ands0 (u : State) (h : u.regs.read 0#5 = 0#64) :
    ConditionHolds .NE (execInstPure (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) u).pstate
      = false ∧
    execInstPure (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) u
      = { u with pstate := (execInstPure (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) u).pstate, pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, h]
  rfl

theorem x_cmpi32 (u : State) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x0ff#12 false) u
      = { u with pstate := (AddWithCarry32 ((u.regs.read 0#5).setWidth 32) (~~~(0xff#32)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState]

theorem x_addw1 (u : State) :
    execInstPure (.addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x001#12 false) u
      = { u with regs := u.regs.write 0#5 (((u.regs.read 0#5).setWidth 32 + 1#32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, Q812C.awc32_add]

theorem x_and2 (u : State) :
    execInstPure (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 2#5) 0xfffffffffffff000#64) u
      = { u with regs := u.regs.write 2#5 (u.regs.read 2#5 &&& 0xfffffffffffff000#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_orr2 (u : State) :
    execInstPure (.logicalImm .W64 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000000000000fe0#64) u
      = { u with regs := u.regs.write 2#5 (u.regs.read 2#5 ||| 0xfe0#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem x_addw19 (u : State) :
    execInstPure (.addSubImm .W32 .ADD (.gpr 19#5) (.gpr 1#5) 0x001#12 false) u
      = { u with regs := u.regs.write 19#5 (((u.regs.read 1#5).setWidth 32 + 1#32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, Q812C.awc32_add]

theorem x_movn4 (u : State) :
    execInstPure (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) u
      = { u with regs := u.regs.write 4#5 0xffffffff#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]


section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem x_strbP (u : State) (ea : BitVec 64) (h1 : u.regs.read 1#5 = ea)
    (hw : u.mem.canWrite ea 1 = true) :
    execInstPure (.str .B8 .xzr (.PostIndex (.gpr 1#5) 1#64)) u
      = { u with mem := u.mem.writeSized .B8 ea 0#64, regs := u.regs.write 1#5 (ea + 1#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, CpuState.readReg64, CpuState.writeReg64,
    CpuState.setMem, CpuState.advancePC, h1, hw]

/-- `strb wzr, [x1], #1` at `ea = x1`. -/
theorem sStP (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (ea : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .B8 .xzr (.PostIndex (.gpr 1#5) 1#64)))
    (h1 : ∀ b, v b 1#5 = ea) (hw : ∀ b, IsRw (m b) ea)
    (hcode : ∀ b, Q772.Code ((m b).writeSized .B8 ea 0#64))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized .B8 ea 0#64) (upd (v b) 1#5 (ea + 1#64))
        (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea 1 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hw b)
  have r1 : ∀ b, (S b).regs.read 1#5 = ea := fun b => ((hS b).regs 1#5).trans (h1 b)
  refine gst hS hlt o _ [.memWrite ea 1] _ hdec (fun b => x_strbP (S b) ea (r1 b) (cw b))
    (fun b => ?_) (Q772.clean_write _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  · have d : (S b).dit = true := (hS b).dit
    simp [instEffects, d, isDitCovered, instEffectsBase, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      CpuState.readReg64, r1 b, cw b]
  · have H := hS b
    exact ⟨by rw [H.pc], H.sp, by rw [H.mem], fun j => by
      show ((S b).regs.write 1#5 (ea + 1#64)).read j = _
      rw [rd_wr]; unfold upd; split
      · rfl
      · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, hcode b⟩

/-- `n` bytes zeroed from `A`, one by one. -/
def zz (m : Memory) (A : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8

theorem zz_wrote (m : Memory) (A : BitVec 64) (hrw : ∀ j, j < 32 → IsRw m (A + BitVec.ofNat 64 j)) :
    ∀ n, n ≤ 32 → Q772.Wrote (fun a => ∃ j, j < 32 ∧ a = A + BitVec.ofNat 64 j) m (zz m A n)
  | 0, _ => Q772.Wrote.refl _ _
  | n + 1, hn => by
    have W := zz_wrote m A hrw n (by omega)
    exact W.trans (Q772.Wrote.w8 _ ⟨n, by omega, rfl⟩ (W.isRw (hrw n (by omega))))

theorem upd_upd (f : BitVec 5 → BitVec 64) (d : BitVec 5) (x y : BitVec 64) :
    upd (upd f d x) d y = upd f d y := by
  funext j; unfold upd; split <;> rfl

theorem seqLoop (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (A : BitVec 64) (hA : A.toNat + 32 < 2 ^ 64)
    (hrw : ∀ b j, j < 32 → IsRw (m b) (A + BitVec.ofNat 64 j)) (hc : ∀ b, Q772.Code (m b))
    (h2 : ∀ b, v b 2#5 = A + 0x20#64)
    (h : ∀ (T : Bool → State) (p : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100ca08#64 SP (zz (m b) A 32) (upd (v b) 1#5 (A + 0x20#64)) (p b) (O b)) →
      TR k s T Q) :
    ∀ n i, i + n = 32 → 0 < n → ∀ (S : Bool → State) (ps : Bool → Option PState),
      (∀ b, SV (E b) (S b) 0x100c9fc#64 SP (zz (m b) A i) (upd (v b) 1#5 (A + BitVec.ofNat 64 i)) (ps b) (O b)) →
      TR k s S Q
  | 0, _, _, h0, _, _, _ => absurd h0 (by decide)
  | n + 1, i, hin, _, S, ps, hS => by
    have W := fun b => zz_wrote (m b) A (hrw b) i (by omega)
    refine sStP hS hlt 0xb9fc (A + BitVec.ofNat 64 i) rfl (fun b => by simp [upd])
      (fun b => (W b).isRw (hrw b i (by omega)))
      (fun b => Q812W2.code_wrote (hc b) ((W b).trans (Q772.Wrote.w8 _ ⟨i, by omega, rfl⟩
        ((W b).isRw (hrw b i (by omega))))) (fun a ⟨j, hj, e⟩ => e ▸ hrw b j hj))
      (fun T1 h1 => ?_)
    have e1 : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    simp only [upd_upd, e1] at h1
    refine stF h1 hlt 0xba00 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 1#5) .LSL 0) 0x100ca04#64
      (fun _ => (AddWithCarry64 (A + 0x20#64) (~~~(A + BitVec.ofNat 64 (i + 1))) true).2) rfl
      (fun b => by
        rw [Q812Re.x_cmp64 _ _ _ rfl rfl, (h1 b).regs, (h1 b).regs, (h1 b).pc]
        simp only [upd, if_neg (show (2#5 : BitVec 5) ≠ 1#5 by decide), if_pos, h2 b]; rfl)
      (fun T2 h2' => ?_) (hi := fun e => by cases e)
    by_cases hn : n = 0
    · subst hn
      have e32 : A + BitVec.ofNat 64 (i + 1) = A + 0x20#64 := by rw [show i + 1 = 32 by omega]
      refine stJ h2' hlt 0xba04 (.bCond .NE 0xfffffffffffffff8#64) 0x100ca08#64 rfl
        (fun b => by
          rw [Q812R3S.x_bcN _ _ _ (by rw [(h2' b).fl _ rfl, Q812Re.c_ne64, e32]; simp), (h2' b).pc]; rfl)
        (fun T3 h3 => ?_)
      obtain rfl : i = 31 := by omega
      exact h T3 _ h3
    · have hne : A + 0x20#64 ≠ A + BitVec.ofNat 64 (i + 1) := by
        intro e; have := congrArg BitVec.toNat e
        rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at this
        omega
      refine stJ h2' hlt 0xba04 (.bCond .NE 0xfffffffffffffff8#64) 0x100c9fc#64 rfl
        (fun b => by
          have hc' : ConditionHolds .NE (T2 b).pstate = true := by
            rw [(h2' b).fl _ rfl, Q812Re.c_ne64]; simp [hne]
          simp only [execInstPure, hc', if_true, CpuState.setPC, (h2' b).pc]; rfl)
        (fun T3 h3 => ?_)
      exact seqLoop hlt A hA hrw hc h2 h n (i + 1) (by omega) (by omega) T3 _ h3

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, from `0x100c93c` to `0x100c980`

`preRun`: the `mmap` arguments (`len = req + 20`, read-write, private anonymous), the call of the
`mmap` wrapper (`mmapRunI`), the failure check (not taken), the `need_locks` byte (zero: no lock).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The registers at the `bl mmap`. -/
def aR (v : BitVec 5 → BitVec 64) (req : Nat) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd v 21#5 (BitVec.ofNat 64 (req + 20))) 5#5 0#64) 1#5
    (BitVec.ofNat 64 (req + 20))) 4#5 0xffffffff#64) 3#5 0x22#64) 2#5 3#64) 0#5 0#64) 30#5 0x100c95c#64

theorem aR_lo (v w : BitVec 5 → BitVec 64) (req : Nat) (i : BitVec 5) (hi : i.toNat ≤ 5) :
    aR v req i = aR w req i := by
  have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by
    have h : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 := by omega
    rcases h with h | h | h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))))
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [aR, upd]

theorem pau_pos (n : Nat) (h : 0 < n) : 0 < pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  have := Nat.div_mul_le_self (n + 4095) 4096
  have : 4096 ≤ n + 4095 := by omega
  have : 1 ≤ (n + 4095) / 4096 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  omega

theorem pau_mod (n : Nat) : pageAlignUp n % 4096 = 0 := by
  unfold pageAlignUp PAGE_SIZE; exact Nat.mul_mod_left _ _

theorem pau_ge (n : Nat) : n ≤ pageAlignUp n := by
  unfold pageAlignUp PAGE_SIZE
  have := Nat.lt_div_mul_add (a := n + 4095) (b := 4096) (by omega)
  omega

theorem pau_lt (n : Nat) : pageAlignUp n < n + 4096 := by
  unfold pageAlignUp PAGE_SIZE
  have := Nat.div_mul_le_self (n + 4095) 4096
  omega

/-- A read-write placement with the budget: memory `mapZero`, the budget less `size`. -/
theorem mmapRW (u : State) (x : BitVec 64) (size : Nat) (hs : size ≤ u.physMemAvail) :
    (execMmapAt u x size MMAP_PROT_RW).mem = u.mem.mapZero x size ∧
    (execMmapAt u x size MMAP_PROT_RW).os = { u.os with physMemAvail := u.physMemAvail - size } := by
  unfold execMmapAt
  rw [if_neg (by decide), if_neg (by simp; omega)]
  exact ⟨rfl, rfl⟩

theorem mo_mapZero (m : Memory) (x : BitVec 64) (size : Nat) : Mo m (m.mapZero x size) := by
  intro a ha
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ha
  show (if (a - x).toNat < size && !(m.perm a).mapped then _ else m.cells a) = _
  rw [if_neg (by rw [hq]; simp [Option.mapped])]

theorem mo_wrapZ (u r : State) (x : BitVec 64) (size : Nat) (hr : r.mem = u.mem.mapZero x size) :
    Mo u.mem (wrapSvcState u r).mem := by
  intro a ha
  rw [Q812Sv.wrap_cells]
  split
  · rfl
  · rw [hr]; exact mo_mapZero u.mem x size a ha

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem preRun (hk : KernelOk k) {S : Bool → State} {req : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c93c#64 B (m b) (v b) none (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a) (hWi : ∀ a, Win B 0x40 a → ¬ InImage a)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 req) (hreq : req < 2 ^ 48)
    (hgap : ∀ b, ∃ base, ValidMmapAddr (m b) base (pageAlignUp (req + 20)))
    (hph : ∀ b, pageAlignUp (req + 20) ≤ (O b).physMemAvail)
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (hl3 : ∀ b, IsRw (m b) (libcAddr + 3#64) ∧ (m b).read8 (libcAddr + 3#64) = 0#8)
    (h : ∀ (T U : Bool → State) (M : Bool → Memory) (x : BitVec 64) (pp : Bool → Option PState),
      (∀ b, Q772.Wrote (Win B 0x40) (m b) (U b).mem) →
      (∀ b, (U b).os = O b) →
      (∀ b, ValidMmapAddr (U b).mem x (pageAlignUp (req + 20)) ∧
        k (U b) = execMmapAt (U b) x (pageAlignUp (req + 20)) MMAP_PROT_RW) →
      (∀ b, Q772.Wrote (Win B 0x40) (wrapSvcState (U b) (k (U b))).mem (M b)) →
      (∀ b, SV (E b) (T b) 0x100c980#64 B (M b)
        (upd (upd (upd (upd (mmRegsI (aR (v b) req) (aR (v false) req) x) 19#5 x) 0#5 libcAddr) 24#5
          0x1011000#64) 0#5 0#64) (pp b) (k (U b)).os) → TR k s T Q) :
    TR k s S Q := by
  have e20 : BitVec.ofNat 64 req + BitVec.setWidth 64 0x014#12 = BitVec.ofNat 64 (req + 20) := by
    rw [BitVec.ofNat_add]; rfl
  -- add x21, x20, #0x14
  refine stR hS hlt 0xb93c (.addSubImm .W64 .ADD (.gpr 21#5) (.gpr 20#5) 0x014#12 false) 0x100c940#64 21#5
    (fun _ => BitVec.ofNat 64 (req + 20)) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hS b).regs, h20 b, e20, (hS b).pc]; rfl) (fun T1 h1 => ?_)
  -- movz x5, #0
  refine stR h1 hlt 0xb940 (.moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0) 0x100c944#64 5#5
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (h1 b).pc]; rfl) (fun T2 h2 => ?_)
  -- mov x1, x21
  refine stR h2 hlt 0xb944 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0) 0x100c948#64 1#5
    (fun _ => BitVec.ofNat 64 (req + 20)) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (h2 b).regs, (h2 b).pc]; simp [upd]) (fun T3 h3 => ?_)
  -- movn w4, #0
  refine stR h3 hlt 0xb948 (.moveWide .W32 .MOVN (.gpr 4#5) 0x0000#16 0) 0x100c94c#64 4#5
    (fun _ => 0xffffffff#64) rfl (fun b => by rw [x_movn4, (h3 b).pc]; rfl) (fun T4 h4 => ?_)
  -- movz w3, #0x22
  refine stR h4 hlt 0xb94c (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0022#16 0) 0x100c950#64 3#5
    (fun _ => 0x22#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (h4 b).pc]; rfl) (fun T5 h5 => ?_)
  -- movz w2, #3
  refine stR h5 hlt 0xb950 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0003#16 0) 0x100c954#64 2#5
    (fun _ => 3#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- movz x0, #0
  refine stR h6 hlt 0xb954 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100c958#64 0#5
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (h6 b).pc]; rfl) (fun T7 h7 => ?_)
  -- bl mmap
  refine stR h7 hlt 0xb958 (.bl 0x00000000000007bc#64) 0x100d114#64 30#5 (fun _ => 0x100c95c#64) rfl
    (fun b => by rw [x_bl, (h7 b).pc]; rfl) (fun T8 h8 => ?_)
  have e1 : (aR (v false) req 1#5).toNat = req + 20 := by
    simp [aR, upd]; omega
  refine mmapRunI (av := aR (v false) req) (r := 0x100c95c#64) hk h8 hlt hal hB hW
    (fun b i hi => aR_lo _ _ _ i hi) (fun b => by simp [aR, upd]) (by simp [aR, upd])
    (by rw [e1]; omega) (by rw [e1]; omega) (by simp [aR, upd]; decide) (Or.inl (by simp [aR, upd]; rfl))
    (Or.inl (by simp [aR, upd]; rfl)) (fun b => by rw [e1]; exact hgap b)
    (fun _ b => by rw [e1]; exact hph b) hpe hve hpo (fun T U M x WU hUr hUo PL WM hT => ?_)
  have e2 : sxtwV (zx (aR (v false) req 2#5)) = MMAP_PROT_RW := by simp [aR, upd]; rfl
  rw [e1, e2] at PL
  have x48 : x.toNat < 2 ^ 48 := by
    obtain ⟨-, -, -, -, h5v, -⟩ := (PL false).1
    unfold USER_VA_LIMIT at h5v
    have := pau_pos (req + 20) (by omega)
    omega
  have hMo : ∀ b, Mo (U b).mem (wrapSvcState (U b) (k (U b))).mem := fun b =>
    mo_wrapZ _ _ x _ (by rw [(PL b).2]; exact (mmapRW _ _ _ (by
      show _ ≤ (U b).os.physMemAvail; rw [hUo b]; exact hph b)).1)
  have hL : ∀ b, IsRw (M b) (libcAddr + 3#64) ∧ (M b).read8 (libcAddr + 3#64) = 0#8 := fun b => by
    have ni : ¬ Win B 0x40 (libcAddr + 3#64) := fun hw => hWi _ hw libc3_img
    have r1 := (WU b).isRw (hl3 b).1
    refine ⟨(WM b).isRw ((hMo b).isRw r1), ?_⟩
    rw [(WM b).rd _ ni, (hMo b).rd (isSome_of_rw r1), (WU b).rd _ ni]; exact (hl3 b).2
  -- mov x19, x0
  refine stR hT hlt 0xb95c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100c960#64 19#5
    (fun _ => x) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp [mmRegsI, upd]) (fun T1 h1 => ?_)
  -- cmn x0, #1
  refine stF h1 hlt 0xb960 (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 0x001#12 false) 0x100c964#64
    (fun _ => (AddWithCarry64 x 1#64 false).2) rfl
    (fun b => by rw [x_cmn1, (h1 b).regs, (h1 b).pc]; simp [mmRegsI, upd])
    (fun T2 h2 => ?_) (hi := fun e => by cases e)
  -- b.eq (not taken)
  refine stJ h2 hlt 0xb964 (.bCond .EQ 0xc8#64) 0x100c968#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h2 b).fl _ rfl]; exact c_eq_cmn1 x x48), (h2 b).pc]; rfl)
    (fun T3 h3 => ?_)
  -- nop
  refine stJ h3 hlt 0xb968 .nop 0x100c96c#64 rfl (fun b => by rw [x_nop, (h3 b).pc]; rfl) (fun T4 h4 => ?_)
  -- adr x0, libc
  refine stR h4 hlt 0xb96c (.adr false (.gpr 0#5) 0x460c#64) 0x100c970#64 0#5 (fun _ => libcAddr) rfl
    (fun b => by rw [x_adr _ _ _ rfl, (h4 b).pc]; rfl) (fun T5 h5 => ?_)
  -- adrp x24
  refine stR h5 hlt 0xb970 (.adr true (.gpr 24#5) 0x5000#64) 0x100c974#64 24#5 (fun _ => 0x1011000#64) rfl
    (fun b => by rw [x_adrp _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- ldrb w0, [x0, #3]
  refine sLd h6 hlt 0xb974 .W32 .B8 0#5 (.Offset (.gpr 0#5) 3#64) (libcAddr + 3#64) (fun _ => 0#64) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h6 b).regs, upd])
    (fun b => Q772.canRead_rw (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simpa using (hL b).1))
    (fun b => by simp [Q772.ldVal, Mem.readSized, (hL b).2]) (fun T7 h7 => ?_)
  -- ands wzr, w0, #0xff
  have r0 : ∀ b, (T7 b).regs.read 0#5 = 0#64 := fun b => by rw [(h7 b).regs]; simp [upd]
  refine stF h7 hlt 0xb978 (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) 0x100c97c#64
    (fun b => (execInstPure (.logicalImm .W32 .ANDS .xzr (.gpr 0#5) 0x000000ff000000ff#64) (T7 b)).pstate) rfl
    (fun b => by rw [(x_ands0 (T7 b) (r0 b)).2, (h7 b).pc]; rfl)
    (fun T8 h8 => ?_) (hi := fun e => by cases e)
  -- b.ne (not taken)
  refine stJ h8 hlt 0xb97c (.bCond .NE 0x6c#64) 0x100c980#64 rfl
    (fun b => by
      rw [Q812R3S.x_bcN _ _ _ (by rw [(h8 b).fl _ rfl]; exact (x_ands0 (T7 b) (r0 b)).1), (h8 b).pc]; rfl)
    (fun T9 h9 => ?_)
  exact h T9 U M x _ WU hUo PL WM h9

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, `step_seq` (`0x100c980`–`0x100c99c`)

`seqRun`: the `seq` byte at `ctx + 0x390` is read; below `255` it is incremented; at `255` the 32
bytes of `unmap_seq` (`ctx + 0x350`) are zeroed (`seqLoop`) and `seq` is set to `1`. Then the
state is at the `bl alloc_meta`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem q255 (q : BitVec 8) : ((q.setWidth 64).setWidth 32 = 0xff#32) ↔ q = 255#8 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
    simp at this; have := q.isLt; simp; omega
  · rintro rfl; rfl

theorem q_inc (q : BitVec 8) :
    BitVec.truncate 8 (((q.setWidth 64).setWidth 32 + 1#32).setWidth 64) = q + 1#8 := by
  apply BitVec.eq_of_toNat_eq
  have := q.isLt
  simp [BitVec.toNat_add]

theorem ctx350 (i : Nat) :
    mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 i = mallocCtxAddr + BitVec.ofNat 64 (0x350 + i) := by
  rw [show (0x350#64 : BitVec 64) = BitVec.ofNat 64 0x350 from rfl, add_ofNat_add]

theorem zz_rd (m : Memory) (A : BitVec 64) (hA : A.toNat + 32 < 2 ^ 64) :
    ∀ n, n ≤ 32 → ∀ i, i < n → (zz m A n).read8 (A + BitVec.ofNat 64 i) = 0#8
  | 0, _, i, hi => absurd hi (by omega)
  | n + 1, hn, i, hi => by
    show ((zz m A n).write8 (A + BitVec.ofNat 64 n) 0#8).read8 _ = _
    rw [Q772.read8_write8]
    split
    · rfl
    · have hin : i ≠ n := by
        rintro rfl; rename_i h; exact h rfl
      exact zz_rd m A hA n (by omega) i (by omega)

theorem seqB_350 {j : Nat} (hj : j < 32) : SeqB (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j) := by
  left; simp only [InRange, mallocCtxAddr] at *; bv_omega

theorem ctx390_ne {j : Nat} (hj : j < 32) :
    mallocCtxAddr + 0x390#64 ≠ mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j := by
  rw [ctx350]; intro e; have := congrArg BitVec.toNat e
  simp [mallocCtxAddr] at this; omega

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem seqRun {S : Bool → State} {pp : Bool → Option PState} {q : BitVec 8}
    (hS : ∀ b, SV (E b) (S b) 0x100c980#64 SP (m b) (v b) (pp b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hq : ∀ b, IsRw (m b) (mallocCtxAddr + 0x390#64) ∧ (m b).read8 (mallocCtxAddr + 0x390#64) = q)
    (hu : ∀ b j, j < 32 → IsRw (m b) (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j))
    (h : ∀ (T : Bool → State) (M : Bool → Memory) (w : Bool → BitVec 5 → BitVec 64)
      (pp' : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100c99c#64 SP (M b) (w b) (pp' b) (O b)) →
      (∀ b j, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 → w b j = v b j) →
      (∀ b, w b 25#5 = 0x1011000#64) →
      (∀ b, Q772.Wrote SeqB (m b) (M b)) →
      (∀ b, (M b).read8 (mallocCtxAddr + 0x390#64) = if q = 255#8 then 1#8 else q + 1#8) →
      (q = 255#8 → ∀ b i, i < 32 → (M b).read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) = 0#8) →
      (q ≠ 255#8 → ∀ b a, a ≠ mallocCtxAddr + 0x390#64 → (M b).read8 a = (m b).read8 a) →
      (∀ b, w b 0#5 = w false 0#5) → TR k s T Q) :
    TR k s S Q := by
  have hc : ∀ b, Q772.Code (m b) := fun b => (hS b).code
  -- adrp x25
  refine stR hS hlt 0xb980 (.adr true (.gpr 25#5) 0x5000#64) 0x100c984#64 25#5 (fun _ => 0x1011000#64) rfl
    (fun b => by rw [x_adrp _ _ _ rfl, (hS b).pc]; rfl) (fun T1 h1 => ?_)
  -- add x2, x25, #0x218
  refine stR h1 hlt 0xb984 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 25#5) 0x218#12 false) 0x100c988#64 2#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (h1 b).regs, (h1 b).pc]; simp [upd]; rfl) (fun T2 h2 => ?_)
  -- ldrb w0, [x2, #0x390]
  refine sLd h2 hlt 0xb988 .W32 .B8 0#5 (.Offset (.gpr 2#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => q.setWidth 64) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h2 b).regs, upd])
    (fun b => Q772.canRead_rw (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simpa using (hq b).1))
    (fun b => by
      simp only [Q772.ldVal, Mem.readSized, (hq b).2]
      apply BitVec.eq_of_toNat_eq; have := q.isLt; simp) (fun T3 h3 => ?_)
  -- subs wzr, w0, #0xff
  refine stF h3 hlt 0xb98c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x0ff#12 false) 0x100c990#64
    (fun _ => (AddWithCarry32 ((q.setWidth 64).setWidth 32) (~~~(0xff#32)) true).2) rfl
    (fun b => by rw [x_cmpi32, (h3 b).regs, (h3 b).pc]; simp [upd])
    (fun T4 h4 => ?_) (hi := fun e => by cases e)
  have hcnd : ConditionHolds .EQ (AddWithCarry32 ((q.setWidth 64).setWidth 32) (~~~(0xff#32)) true).2 =
      decide (q = 255#8) := by
    rw [Q812Re.c_eq32]; exact decide_eq_decide.2 (q255 q)
  by_cases hq255 : q = 255#8
  · -- b.eq taken
    refine stJ h4 hlt 0xb990 (.bCond .EQ 0x64#64) 0x100c9f4#64 rfl
      (fun b => by
        rw [Q812R3S.x_bcT _ _ _ (by rw [(h4 b).fl _ rfl, hcnd]; simp [hq255]), (h4 b).pc]; rfl)
      (fun T5 h5 => ?_)
    -- add x1, x2, #0x350
    refine stR h5 hlt 0xb9f4 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 2#5) 0x350#12 false) 0x100c9f8#64 1#5
      (fun _ => mallocCtxAddr + 0x350#64) rfl
      (fun b => by rw [x_addi _ _ _ _ rfl rfl, (h5 b).regs, (h5 b).pc]; simp [upd]) (fun T6 h6 => ?_)
    -- add x2, x2, #0x370
    refine stR h6 hlt 0xb9f8 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x370#12 false) 0x100c9fc#64 2#5
      (fun _ => mallocCtxAddr + 0x350#64 + 0x20#64) rfl
      (fun b => by
        rw [x_addi _ _ _ _ rfl rfl, show (T6 b).regs.read 2#5 = mallocCtxAddr by rw [(h6 b).regs]; simp [upd],
          (h6 b).pc]; rfl) (fun T7 h7 => ?_)
    have hA : (mallocCtxAddr + 0x350#64).toNat + 32 < 2 ^ 64 := by simp [mallocCtxAddr]
    refine seqLoop (v := fun b j => (T7 b).regs.read j) hlt (mallocCtxAddr + 0x350#64) hA hu hc
      (fun b => by rw [(h7 b).regs]; simp [upd]) (fun T8 p8 h8 => ?_)
      32 0 rfl (by decide) T7 _
      (fun b => (h7 b).cast rfl rfl rfl (fun j => by
        rw [← (h7 b).regs]; unfold upd; split
        · subst_vars; rw [(h7 b).regs]; simp [upd]
        · rfl))
    -- add x0, x25, #0x218
    refine stR h8 hlt 0xba08 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 0x218#12 false) 0x100ca0c#64 0#5
      (fun _ => mallocCtxAddr) rfl
      (fun b => by
        rw [x_addi _ _ _ _ rfl rfl, show (T8 b).regs.read 25#5 = 0x1011000#64 by
          rw [(h8 b).regs]; simp [upd, (h7 b).regs], (h8 b).pc]; rfl) (fun T9 h9 => ?_)
    -- movz w1, #1
    refine stR h9 hlt 0xba0c (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0001#16 0) 0x100ca10#64 1#5
      (fun _ => 1#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (h9 b).pc]; rfl) (fun T10 h10 => ?_)
    have W32 := fun b => zz_wrote (m b) (mallocCtxAddr + 0x350#64) (hu b) 32 (Nat.le_refl _)
    have r390 : ∀ b, IsRw (zz (m b) (mallocCtxAddr + 0x350#64) 32) (mallocCtxAddr + 0x390#64) :=
      fun b => (W32 b).isRw (hq b).1
    -- strb w1, [x0, #0x390]
    refine sSt h10 hlt 0xba10 .B8 (.gpr 1#5) (.Offset (.gpr 0#5) 0x390#64) (mallocCtxAddr + 0x390#64)
      (fun _ => 1#64) rfl
      (fun b => by simp [evalAddrMode, CpuState.readReg64, (h10 b).regs, upd])
      (fun b i hi => by have : i = 0 := by simpa using hi
                        subst this; simpa using r390 b)
      (fun b => by simp [CpuState.readReg64, (h10 b).regs, upd])
      (fun b => Q772.code_write8 _ (Q812W2.code_wrote (hc b) (W32 b) (fun a ⟨j, hj, e⟩ => e ▸ hu b j hj))
        (r390 b))
      (fun T11 h11 => ?_)
    -- b 0x100c99c
    refine stJ h11 hlt 0xba14 (.b 0xffffffffffffff88#64) 0x100c99c#64 rfl
      (fun b => by rw [x_b, (h11 b).pc]; rfl) (fun T12 h12 => ?_)
    refine h T12 _ _ _ h12 (fun b j a0 a1 a2 a25 => by simp [upd, a0, a1, a2, a25, (h7 b).regs])
      (fun b => by simp [upd, (h7 b).regs]) (fun b => ?_) (fun b => ?_) (fun _ b i hi => ?_) (fun h' => absurd hq255 h') (fun b => ?_)
    · exact ((W32 b).mono (fun a ⟨j, hj, e⟩ => e ▸ seqB_350 hj)).trans
        (Q772.Wrote.w8 _ (Or.inr rfl) (r390 b))
    · show ((zz (m b) _ 32).write8 _ _).read8 _ = _
      rw [Q772.read8_write8, if_pos rfl, if_pos hq255]; rfl
    · show ((zz (m b) _ 32).write8 _ _).read8 _ = _
      rw [← ctx350, Q772.read8_write8, if_neg (fun e => ctx390_ne hi e.symm)]
      exact zz_rd _ _ hA 32 (Nat.le_refl _) i hi
    · simp [upd]
  · -- b.eq not taken
    refine stJ h4 hlt 0xb990 (.bCond .EQ 0x64#64) 0x100c994#64 rfl
      (fun b => by
        rw [Q812R3S.x_bcN _ _ _ (by rw [(h4 b).fl _ rfl, hcnd]; simp [hq255]), (h4 b).pc]; rfl)
      (fun T5 h5 => ?_)
    -- add w0, w0, #1
    refine stR h5 hlt 0xb994 (.addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100c998#64 0#5
      (fun _ => ((q.setWidth 64).setWidth 32 + 1#32).setWidth 64) rfl
      (fun b => by rw [x_addw1, (h5 b).regs, (h5 b).pc]; simp [upd]) (fun T6 h6 => ?_)
    -- strb w0, [x2, #0x390]
    refine sSt h6 hlt 0xb998 .B8 (.gpr 0#5) (.Offset (.gpr 2#5) 0x390#64) (mallocCtxAddr + 0x390#64)
      (fun _ => ((q.setWidth 64).setWidth 32 + 1#32).setWidth 64) rfl
      (fun b => by simp [evalAddrMode, CpuState.readReg64, (h6 b).regs, upd])
      (fun b i hi => by have : i = 0 := by simpa using hi
                        subst this; simpa using (hq b).1)
      (fun b => by simp [CpuState.readReg64, (h6 b).regs, upd])
      (fun b => Q772.code_write8 _ (hc b) (hq b).1)
      (fun T7 h7 => ?_)
    refine h T7 _ _ _ h7 (fun b j a0 a1 a2 a25 => by simp [upd, a0, a1, a2, a25])
      (fun b => by simp [upd]) (fun b => Q772.Wrote.w8 _ (Or.inr rfl) (hq b).1) (fun b => ?_)
      (fun h' => absurd h' hq255) (fun _ b a ha => ?_) (fun b => by simp [upd])
    · show ((m b).write8 _ _).read8 _ = _
      rw [Q772.read8_write8, if_pos rfl, if_neg hq255]; exact q_inc q
    · show ((m b).write8 _ _).read8 _ = _
      rw [Q772.read8_write8, if_neg ha]

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, the group's setup (`0x100c9a0`–`0x100c9e4`)

`setRun`: after `alloc_meta` returned `mA ≠ 0`, `m->mem = base`, `base->meta = m`,
`m->freed_mask = 0`, `ctx.mmap_counter += 1`, `m->avail_mask = 0`, `m->last_idx/freeable/sizeclass/
maplen`, then `b 0x100c8f8`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem u64At_w64 {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

theorem inR_self {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) {i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem inR_sub {a : BitVec 64} {x n N : Nat} (h : a.toNat + N < 2 ^ 64) (hx : x + n ≤ N) {c : BitVec 64}
    (hc : InRange (a + BitVec.ofNat 64 x) n c) : InRange a N c := by
  unfold InRange at *; rw [toNat_add_ofNat _ _ (by omega)] at hc; omega

theorem inR_dis {a : BitVec 64} {x n y m : Nat} (h : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64)
    (hy : y + m ≤ 64) (hd : x + n ≤ y ∨ y + m ≤ x) {c : BitVec 64}
    (hc : InRange (a + BitVec.ofNat 64 x) n c) : ¬ InRange (a + BitVec.ofNat 64 y) m c := by
  unfold InRange at *; rw [toNat_add_ofNat _ _ (by omega)] at hc ⊢; omega

/-- Bytes of two disjoint sets are distinct. -/
theorem ne_of_dis {P R : BitVec 64 → Prop} (hPR : ∀ a, P a → ¬ R a) {a ea : BitVec 64} {n m : Nat}
    (ha : ∀ i, i < n → P (a + BitVec.ofNat 64 i)) (he : ∀ j, j < m → R (ea + BitVec.ofNat 64 j)) :
    ∀ i, i < n → ∀ j, j < m → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j :=
  fun i hi j hj e => hPR _ (ha i hi) (e ▸ he j hj)

theorem x_cbzN0 (u : State) (off : BitVec 64) (h : u.regs.read 0#5 ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr 0#5) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, h, CpuState.advancePC]

theorem ws32 (m : Memory) (a x : BitVec 64) : m.writeSized .W32 a x = m.write32 a (x.truncate 32) := rfl

/-- The `maplen`/flags word the code computes. -/
def fl63 (req : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64 ||| 0xfe0#64

/-- The memory after the setup's stores. -/
def setM (m : Memory) (mA base : BitVec 64) (cnt req : Nat) : Memory :=
  ((((((m.writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32 (mA + 28#64) 0#64).writeSized
    .W32 (mallocCtxAddr + 0x0c#64) (BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1)))).writeSized .W32
    (mA + 24#64) 0#64).writeSized .X64 (mA + 32#64) (fl63 req))

theorem keep64 {m : Memory} {a v : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (hb : U64At m a v)
    (h : ∀ i, i < 8 → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    U64At (m.writeSized sz ea x) a v :=
  bytesAt_wS sz ea x hb (fun i hi => h i (by simpa [leBytes64] using hi))

theorem keep32 {m : Memory} {a : BitVec 64} {v : BitVec 32} (sz : MemWidth) (ea x : BitVec 64)
    (hb : U32At m a v)
    (h : ∀ i, i < 4 → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    U32At (m.writeSized sz ea x) a v :=
  bytesAt_wS sz ea x hb (fun i hi => h i (by simpa [leBytes32] using hi))

theorem inR_self' {a : BitVec 64} {x n : Nat} (h : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64) :
    ∀ i, i < n → InRange (a + BitVec.ofNat 64 x) n (a + BitVec.ofNat 64 x + BitVec.ofNat 64 i) :=
  fun i hi => inR_self (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hi

/-- Two windows of `mA`'s first 64 bytes. -/
theorem ne_in {a : BitVec 64} {x n y m : Nat} (h : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64)
    (hy : y + m ≤ 64) (hd : x + n ≤ y ∨ y + m ≤ x) :
    ∀ i, i < n → ∀ j, j < m →
      a + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 y + BitVec.ofNat 64 j :=
  ne_of_dis (P := InRange (a + BitVec.ofNat 64 x) n) (R := InRange (a + BitVec.ofNat 64 y) m)
    (fun c hc => inR_dis h hx hy hd hc) (inR_self' h hx) (inR_self' h hy)

theorem wrF_A {mA base : BitVec 64} {x n : Nat} (hx : 16 ≤ x) (hn : x + n ≤ 40) :
    Q772.InSet (WrF mA base) (mA + BitVec.ofNat 64 x) n := fun i hi =>
  Or.inl ⟨x - 16 + i, by omega, by rw [add_ofNat_add, show x + i = 16 + (x - 16 + i) by omega]⟩

theorem rwN_A {m : Memory} {mA : BitVec 64} (hrA : ∀ i, i < 24 → IsRw m (mA + BitVec.ofNat 64 (16 + i)))
    {x n : Nat} (hx : 16 ≤ x) (hn : x + n ≤ 40) : Q772.RwN m (mA + BitVec.ofNat 64 x) n := fun i hi => by
  rw [add_ofNat_add, show x + i = 16 + (x - 16 + i) by omega]; exact hrA _ (by omega)

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem setRun {S : Bool → State} {mA base : BitVec 64} {req cnt : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c9a0#64 SP (m b) (v b) none (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = mA) (hm0 : mA ≠ 0#64) (h19 : ∀ b, v b 19#5 = base)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 req) (h25 : ∀ b, v b 25#5 = 0x1011000#64)
    (hmA : mA.toNat + 64 < 2 ^ 64) (hbs : base.toNat + 8 < 2 ^ 64)
    (hrA : ∀ b i, i < 24 → IsRw (m b) (mA + BitVec.ofNat 64 (16 + i)))
    (hrB : ∀ b i, i < 8 → IsRw (m b) (base + BitVec.ofNat 64 i))
    (hcn : ∀ b, U32At (m b) (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 cnt))
    (dAB : ∀ a, InRange mA 64 a → ¬ InRange base 8 a)
    (dAC : ∀ a, InRange mA 64 a → ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a)
    (dBC : ∀ a, InRange base 8 a → ¬ InRange (mallocCtxAddr + 0x0c#64) 4 a)
    (h : ∀ (T : Bool → State) (M : Bool → Memory) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T b) 0x100c8f8#64 SP (M b) (w b) none (O b)) →
      (∀ b, w b 19#5 = BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1))) → (∀ b, w b 21#5 = 0#64) →
      (∀ b, w b 22#5 = mA) → (∀ b, w b 23#5 = 0#64) →
      (∀ b j, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 19#5 → j ≠ 21#5 → j ≠ 22#5 → j ≠ 23#5 → w b j = v b j) →
      (∀ b, Q772.Wrote (WrF mA base) (m b) (M b)) →
      (∀ b, U64At (M b) (mA + 16#64) base) → (∀ b, U64At (M b) base mA) →
      (∀ b, U32At (M b) (mA + 28#64) 0#32) →
      (∀ b, U32At (M b) (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 (cnt + 1))) →
      (∀ b, U32At (M b) (mA + 24#64) 0#32) → (∀ b, U64At (M b) (mA + 32#64) (fl63 req)) →
      (∀ b, M b = setM (m b) mA base cnt req) → TR k s T Q) :
    TR k s S Q := by
  have hc : ∀ b, Q772.Code (m b) := fun b => (hS b).code
  have hCt : (mallocCtxAddr + 0x0c#64).toNat + 4 < 2 ^ 64 := by decide
  have hWr : ∀ b a, WrF mA base a → IsRw (m b) a := fun b a ha => by
    rcases ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | hr
    · exact hrA b j hj
    · exact hrB b j hj
    · have : ∃ j, j < 4 ∧ a = mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 j := by
        refine ⟨(a - (mallocCtxAddr + 0x0c#64)).toNat, ?_, (add_ofNat_sub _ _).symm⟩
        unfold InRange at hr; simp only [BitVec.toNat_sub]; omega
      obtain ⟨j, hj, rfl⟩ := this
      exact ((hcn b) j (by simp [leBytes32]; omega)).1
  have iB : Q772.InSet (WrF mA base) base 8 := fun i hi => Or.inr (Or.inl ⟨i, hi, rfl⟩)
  have iC : Q772.InSet (WrF mA base) (mallocCtxAddr + 0x0c#64) 4 := fun i hi =>
    Or.inr (Or.inr (inR_self hCt hi))
  have rC : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x0c#64) 4 := fun b i hi =>
    hWr b _ (iC i hi)
  -- the words written
  have dA : ∀ {x n y m' : Nat}, x + n ≤ 64 → y + m' ≤ 64 → (x + n ≤ y ∨ y + m' ≤ x) →
      ∀ i, i < n → ∀ j, j < m' →
        mA + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ mA + BitVec.ofNat 64 y + BitVec.ofNat 64 j :=
    fun hx hy hd => ne_in hmA hx hy hd
  have dAb : ∀ {x n : Nat}, x + n ≤ 64 → ∀ i, i < n → ∀ j, j < 8 →
      mA + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := fun {x n} hx =>
    ne_of_dis (P := InRange (mA + BitVec.ofNat 64 x) n) (R := InRange base 8)
      (fun c hc hr => dAB c (inR_sub hmA hx hc) hr) (inR_self' hmA hx) (fun j hj => inR_self hbs hj)
  have dAc : ∀ {x n : Nat}, x + n ≤ 64 → ∀ i, i < n → ∀ j, j < 4 →
      mA + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 j :=
    fun {x n} hx =>
    ne_of_dis (P := InRange (mA + BitVec.ofNat 64 x) n) (R := InRange (mallocCtxAddr + 0x0c#64) 4)
      (fun c hc hr => dAC c (inR_sub hmA hx hc) hr) (inR_self' hmA hx) (fun j hj => inR_self hCt hj)
  have dbA : ∀ {y m' : Nat}, y + m' ≤ 64 → ∀ i, i < 8 → ∀ j, j < m' →
      base + BitVec.ofNat 64 i ≠ mA + BitVec.ofNat 64 y + BitVec.ofNat 64 j := fun {y m'} hy =>
    ne_of_dis (P := InRange base 8) (R := InRange (mA + BitVec.ofNat 64 y) m')
      (fun c hc hr => dAB c (inR_sub hmA hy hr) hc) (fun j hj => inR_self hbs hj) (inR_self' hmA hy)
  have dbc : ∀ i, i < 8 → ∀ j, j < 4 → base + BitVec.ofNat 64 i ≠ mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 j :=
    ne_of_dis (P := InRange base 8) (R := InRange (mallocCtxAddr + 0x0c#64) 4)
      (fun c hc hr => dBC c hc hr) (fun j hj => inR_self hbs hj) (fun j hj => inR_self hCt hj)
  have dcA : ∀ {y m' : Nat}, y + m' ≤ 64 → ∀ i, i < 4 → ∀ j, j < m' →
      mallocCtxAddr + 0x0c#64 + BitVec.ofNat 64 i ≠ mA + BitVec.ofNat 64 y + BitVec.ofNat 64 j :=
    fun {y m'} hy =>
    ne_of_dis (P := InRange (mallocCtxAddr + 0x0c#64) 4) (R := InRange (mA + BitVec.ofNat 64 y) m')
      (fun c hc hr => dAC c (inR_sub hmA hy hr) hc) (fun j hj => inR_self hCt hj) (inR_self' hmA hy)
  have e32 : (BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1))).truncate 32 = BitVec.ofNat 32 (cnt + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  -- mov x22, x0
  refine stR hS hlt 0xb9a0 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) 0x100c9a4#64 22#5
    (fun _ => mA) rfl (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hS b).regs, h0 b, (hS b).pc]; rfl)
    (fun T1 h1 => ?_)
  -- cbz x0 (not taken)
  refine stJ h1 hlt 0xb9a4 (.cbz .W64 false (.gpr 0#5) 0x74#64) 0x100c9a8#64 rfl
    (fun b => by rw [x_cbzN0 _ _ (by rw [(h1 b).regs]; simp [upd, h0 b, hm0]), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_)
  -- add x0, x25, #0x218
  refine stR h2 hlt 0xb9a8 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5) 0x218#12 false) 0x100c9ac#64 0#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by
      rw [x_addi _ _ _ _ rfl rfl, show (T2 b).regs.read 25#5 = 0x1011000#64 by rw [(h2 b).regs]; simp [upd, h25 b],
        (h2 b).pc]; rfl) (fun T3 h3 => ?_)
  -- str x19, [x22, #16]
  have W1 : ∀ b, Q772.Wrote (WrF mA base) (m b) ((m b).writeSized .X64 (mA + 16#64) base) := fun b =>
    Q772.Wrote.w64 _ (wrF_A (x := 16) (n := 8) (by omega) (by omega)) (rwN_A (hrA b) (x := 16) (n := 8) (by omega) (by omega))
  refine sSt h3 hlt 0xb9ac .X64 (.gpr 19#5) (.Offset (.gpr 22#5) 0x10#64) (mA + 16#64) (fun _ => base) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h3 b).regs, upd])
    (fun b => rwN_A (hrA b) (x := 16) (n := 8) (by omega) (by omega))
    (fun b => by simp [CpuState.readReg64, (h3 b).regs, upd, h19 b])
    (fun b => Q812W2.code_wrote (hc b) (W1 b) (hWr b)) (fun T4 h4 => ?_)
  -- str x22, [x19]
  have W2 : ∀ b, Q772.Wrote (WrF mA base) (m b)
      (((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA) := fun b =>
    (W1 b).trans (Q772.Wrote.w64 _ iB ((W1 b).rwN (fun i hi => hrB b i hi)))
  refine sSt h4 hlt 0xb9b0 .X64 (.gpr 22#5) (.Offset (.gpr 19#5) 0x0#64) base (fun _ => mA) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h4 b).regs, upd, h19 b])
    (fun b => (W1 b).rwN (fun i hi => hrB b i hi))
    (fun b => by simp [CpuState.readReg64, (h4 b).regs, upd])
    (fun b => Q812W2.code_wrote (hc b) (W2 b) (hWr b)) (fun T5 h5 => ?_)
  -- movz x1, #0x1013
  refine stR h5 hlt 0xb9b4 (.moveWide .W64 .MOVZ (.gpr 1#5) 0x1013#16 0) 0x100c9b8#64 1#5
    (fun _ => 0x1013#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (h5 b).pc]; rfl) (fun T6 h6 => ?_)
  -- add x2, x20, x1
  refine stR h6 hlt 0xb9b8 (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 20#5) (.gpr 1#5) .LSL 0) 0x100c9bc#64 2#5
    (fun _ => BitVec.ofNat 64 req + 0x1013#64) rfl
    (fun b => by rw [x_addr _ _ _ _ rfl rfl rfl, (h6 b).regs, (h6 b).regs, (h6 b).pc]; simp [upd, h20 b])
    (fun T7 h7 => ?_)
  -- str wzr, [x22, #0x1c]
  have W3 : ∀ b, Q772.Wrote (WrF mA base) (m b)
      ((((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32 (mA + 28#64) 0#64) :=
    fun b => (W2 b).trans (Q772.Wrote.w32 _ (wrF_A (x := 28) (n := 4) (by omega) (by omega))
      ((W2 b).rwN (rwN_A (hrA b) (x := 28) (n := 4) (by omega) (by omega))))
  refine sSt h7 hlt 0xb9bc .W32 .xzr (.Offset (.gpr 22#5) 0x1c#64) (mA + 28#64) (fun _ => 0#64) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h7 b).regs, upd])
    (fun b => (W2 b).rwN (rwN_A (hrA b) (x := 28) (n := 4) (by omega) (by omega)))
    (fun b => by simp [CpuState.readReg64])
    (fun b => Q812W2.code_wrote (hc b) (W3 b) (hWr b)) (fun T8 h8 => ?_)
  -- ldr w1, [x0, #0xc]
  have hcn3 : ∀ b, U32At ((((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32
      (mA + 28#64) 0#64) (mallocCtxAddr + 0x0c#64) (BitVec.ofNat 32 cnt) := fun b => by
    refine keep32 _ _ _ (keep32 _ _ _ (keep32 _ _ _ (hcn b) ?_) ?_) ?_
    · exact dcA (y := 16) (m' := 8) (by omega)
    · exact fun i hi j hj e => dbc j hj i hi e.symm
    · exact dcA (y := 28) (m' := 4) (by omega)
  refine sLd h8 hlt 0xb9c0 .W32 .W32 1#5 (.Offset (.gpr 0#5) 0xc#64) (mallocCtxAddr + 0x0c#64)
    (fun _ => (BitVec.ofNat 32 cnt).setWidth 64) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h8 b).regs, upd])
    (fun b => (Q812C.u32_read (hcn3 b)).2)
    (fun b => by
      simp only [Q772.ldVal, Mem.readSized, (Q812C.u32_read (hcn3 b)).1]
      apply BitVec.eq_of_toNat_eq; simp) (fun T9 h9 => ?_)
  -- and x2, x2, #~0xfff ; orr x2, x2, #0xfe0
  refine stR h9 hlt 0xb9c4 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 2#5) 0xfffffffffffff000#64) 0x100c9c8#64 2#5
    (fun _ => (BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) rfl
    (fun b => by rw [x_and2, (h9 b).regs, (h9 b).pc]; simp [upd]) (fun T10 h10 => ?_)
  refine stR h10 hlt 0xb9c8 (.logicalImm .W64 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000000000000fe0#64) 0x100c9cc#64 2#5
    (fun _ => fl63 req) rfl
    (fun b => by rw [x_orr2, (h10 b).regs, (h10 b).pc]; simp [upd]; rfl) (fun T11 h11 => ?_)
  -- movz x21, #0
  refine stR h11 hlt 0xb9cc (.moveWide .W64 .MOVZ (.gpr 21#5) 0x0000#16 0) 0x100c9d0#64 21#5
    (fun _ => 0#64) rfl (fun b => by rw [x_movz _ _ _ rfl, (h11 b).pc]; rfl) (fun T12 h12 => ?_)
  -- add w19, w1, #1
  refine stR h12 hlt 0xb9d0 (.addSubImm .W32 .ADD (.gpr 19#5) (.gpr 1#5) 0x001#12 false) 0x100c9d4#64 19#5
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1))) rfl
    (fun b => by
      rw [x_addw19, (h12 b).regs, (h12 b).pc]; simp only [upd]; simp
      rw [BitVec.ofNat_add]) (fun T13 h13 => ?_)
  -- movz w23, #0
  refine stR h13 hlt 0xb9d4 (.moveWide .W32 .MOVZ (.gpr 23#5) 0x0000#16 0) 0x100c9d8#64 23#5
    (fun _ => 0#64) rfl (fun b => by rw [x_movz32 _ _ _ rfl, (h13 b).pc]; rfl) (fun T14 h14 => ?_)
  -- str w19, [x0, #0xc]
  have W4 : ∀ b, Q772.Wrote (WrF mA base) (m b)
      (((((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32 (mA + 28#64) 0#64).writeSized
        .W32 (mallocCtxAddr + 0x0c#64) (BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1)))) :=
    fun b => (W3 b).trans (Q772.Wrote.w32 _ iC ((W3 b).rwN (rC b)))
  refine sSt h14 hlt 0xb9d8 .W32 (.gpr 19#5) (.Offset (.gpr 0#5) 0xc#64) (mallocCtxAddr + 0x0c#64)
    (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1))) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h14 b).regs, upd])
    (fun b => (W3 b).rwN (rC b))
    (fun b => by simp [CpuState.readReg64, (h14 b).regs, upd])
    (fun b => Q812W2.code_wrote (hc b) (W4 b) (hWr b)) (fun T15 h15 => ?_)
  -- str wzr, [x22, #0x18]
  have W5 : ∀ b, Q772.Wrote (WrF mA base) (m b)
      ((((((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32 (mA + 28#64) 0#64).writeSized
        .W32 (mallocCtxAddr + 0x0c#64) (BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1)))).writeSized .W32
        (mA + 24#64) 0#64) :=
    fun b => (W4 b).trans (Q772.Wrote.w32 _ (wrF_A (x := 24) (n := 4) (by omega) (by omega))
      ((W4 b).rwN (rwN_A (hrA b) (x := 24) (n := 4) (by omega) (by omega))))
  refine sSt h15 hlt 0xb9dc .W32 .xzr (.Offset (.gpr 22#5) 0x18#64) (mA + 24#64) (fun _ => 0#64) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h15 b).regs, upd])
    (fun b => (W4 b).rwN (rwN_A (hrA b) (x := 24) (n := 4) (by omega) (by omega)))
    (fun b => by simp [CpuState.readReg64])
    (fun b => Q812W2.code_wrote (hc b) (W5 b) (hWr b)) (fun T16 h16 => ?_)
  -- str x2, [x22, #0x20]
  have W6 : ∀ b, Q772.Wrote (WrF mA base) (m b)
      (((((((m b).writeSized .X64 (mA + 16#64) base).writeSized .X64 base mA).writeSized .W32 (mA + 28#64) 0#64).writeSized
        .W32 (mallocCtxAddr + 0x0c#64) (BitVec.setWidth 64 (BitVec.ofNat 32 (cnt + 1)))).writeSized .W32
        (mA + 24#64) 0#64).writeSized .X64 (mA + 32#64) (fl63 req)) :=
    fun b => (W5 b).trans (Q772.Wrote.w64 _ (wrF_A (x := 32) (n := 8) (by omega) (by omega))
      ((W5 b).rwN (rwN_A (hrA b) (x := 32) (n := 8) (by omega) (by omega))))
  refine sSt h16 hlt 0xb9e0 .X64 (.gpr 2#5) (.Offset (.gpr 22#5) 0x20#64) (mA + 32#64) (fun _ => fl63 req) rfl
    (fun b => by simp [evalAddrMode, CpuState.readReg64, (h16 b).regs, upd])
    (fun b => (W5 b).rwN (rwN_A (hrA b) (x := 32) (n := 8) (by omega) (by omega)))
    (fun b => by simp [CpuState.readReg64, (h16 b).regs, upd])
    (fun b => Q812W2.code_wrote (hc b) (W6 b) (hWr b)) (fun T17 h17 => ?_)
  -- b 0x100c8f8
  refine stJ h17 hlt 0xb9e4 (.b 0xffffffffffffff14#64) 0x100c8f8#64 rfl
    (fun b => by rw [x_b, (h17 b).pc]; rfl) (fun T18 h18 => ?_)
  refine h T18 _ _ h18 (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b => by simp [upd])
    (fun b => by simp [upd]) (fun b j a0 a1 a2 a19 a21 a22 a23 => by simp [upd, a0, a1, a2, a19, a21, a22, a23])
    W6 (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => rfl)
  · exact keep64 _ _ _ (keep64 _ _ _ (keep64 _ _ _ (keep64 _ _ _ (keep64 _ _ _
      (u64At_w64 (rwN_A (hrA b) (x := 16) (n := 8) (by omega) (by omega)))
      (dAb (x := 16) (n := 8) (by omega))) (dA (x := 16) (n := 8) (y := 28) (m' := 4) (by omega) (by omega) (by omega)))
      (dAc (x := 16) (n := 8) (by omega))) (dA (x := 16) (n := 8) (y := 24) (m' := 4) (by omega) (by omega) (by omega)))
      (dA (x := 16) (n := 8) (y := 32) (m' := 8) (by omega) (by omega) (by omega))
  · exact keep64 _ _ _ (keep64 _ _ _ (keep64 _ _ _ (keep64 _ _ _
      (u64At_w64 ((W1 b).rwN (fun i hi => hrB b i hi)))
      (dbA (y := 28) (m' := 4) (by omega))) dbc) (dbA (y := 24) (m' := 4) (by omega)))
      (dbA (y := 32) (m' := 8) (by omega))
  · exact keep32 _ _ _ (keep32 _ _ _ (keep32 _ _ _
      (u32At_w32 0#32 ((W2 b).rwN (rwN_A (hrA b) (x := 28) (n := 4) (by omega) (by omega))))
      (dAc (x := 28) (n := 4) (by omega))) (dA (x := 28) (n := 4) (y := 24) (m' := 4) (by omega) (by omega) (by omega)))
      (dA (x := 28) (n := 4) (y := 32) (m' := 8) (by omega) (by omega) (by omega))
  · refine keep32 _ _ _ (keep32 _ _ _ ?_ (dcA (y := 24) (m' := 4) (by omega)))
      (dcA (y := 32) (m' := 8) (by omega))
    rw [ws32, e32]; exact u32At_w32 _ ((W3 b).rwN (rC b))
  · exact keep32 _ _ _ (u32At_w32 0#32 ((W4 b).rwN (rwN_A (hrA b) (x := 24) (n := 4) (by omega) (by omega))))
      (dA (x := 24) (n := 4) (y := 32) (m' := 8) (by omega) (by omega) (by omega))
  · exact u64At_w64 ((W5 b).rwN (rwN_A (hrA b) (x := 32) (n := 8) (by omega) (by omega)))

end

end Q812CI

end
end

section
section
open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812CI

theorem and_hi (x : BitVec 64) : (x &&& 0xfffffffffffff000#64).toNat = x.toNat / 4096 * 4096 := by
  have h1 : x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
    ext i hi
    simp [BitVec.getElem_ushiftRight]
    have hc : (18446744073709547520#64)[i] = decide (12 ≤ i) := by
      simp only [BitVec.getElem_eq_testBit_toNat]
      simp only [BitVec.toNat_ofNat]
      rw [show 18446744073709547520 % 2 ^ 64 = (2 ^ 52 - 1) * 2 ^ 12 by decide,
        Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
      simp; omega
    rw [hc]
    by_cases h : i < 12
    · simp [h]
    · have e : 12 + (i - 12) = i := by omega
      simp [h, e, BitVec.getLsbD_eq_getElem hi]; omega
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem fl63_pack (req : Nat) (h : req < 2 ^ 48) :
    fl63 req = packMetaFlags 0 true 63 (pageAlignUp (req + 20) / 4096) := by
  have hmp : pageAlignUp (req + 20) / 4096 = (req + 4115) / 4096 := by
    unfold pageAlignUp PAGE_SIZE
    rw [Nat.mul_div_cancel _ (by decide)]
  have e1 : (BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 ((req + 4115) / 4096) <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    rw [and_hi, BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  unfold fl63 packMetaFlags
  rw [e1, hmp]
  have : BitVec.ofNat 64 (0 % 32) ||| (if true = true then 0x20#64 else 0#64) |||
      (BitVec.ofNat 64 (63 % 64) <<< 6) = 0xfe0#64 := by decide
  simp only [ite_true] at this ⊢
  rw [this, BitVec.or_comm]

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, memory facts

`mapZero` cell by cell, the `svc` wrapper over a `mapZero`, and the low equality through it.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem mz_cells (m : Memory) (x a : BitVec 64) (n : Nat) :
    (m.mapZero x n).cells a = if (a - x).toNat < n ∧ m.perm a = none then
      some (some (Perm.rw, (VmMeta.defaultMeta : LinuxVmMeta)), 0#8) else m.cells a := by
  unfold Mem.mapZero
  dsimp only
  cases h : m.perm a <;> simp

theorem mz_old {m : Memory} {x a : BitVec 64} {n : Nat} (h : ¬ ((a - x).toNat < n ∧ m.perm a = none)) :
    (m.mapZero x n).cells a = m.cells a := by
  rw [mz_cells, if_neg h]

theorem mz_new {m : Memory} {x a : BitVec 64} {n : Nat} (h1 : (a - x).toNat < n) (h2 : m.perm a = none) :
    (m.mapZero x n).read8 a = 0#8 ∧ IsRw (m.mapZero x n) a ∧ (m.mapZero x n).isAnon a = true ∧
      (m.mapZero x n).isLazyFree a = false := by
  have e := mz_cells m x a n
  rw [if_pos ⟨h1, h2⟩] at e
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Mem.read8; rw [e]
  · unfold Mem.perm; rw [e]
  · unfold Mem.metaReadable; rw [e]; rfl
  · unfold Mem.isAnon; rw [e]; rfl
  · unfold Mem.isLazyFree; rw [e]; rfl

theorem mz_rd (m : Memory) (x a : BitVec 64) (n : Nat) :
    (m.mapZero x n).read8 a = if (a - x).toNat < n ∧ m.perm a = none then 0#8 else m.read8 a := by
  by_cases h : (a - x).toNat < n ∧ m.perm a = none
  · rw [if_pos h]; exact (mz_new h.1 h.2).1
  · rw [if_neg h]; unfold Mem.read8; rw [mz_old h]

theorem mz_lazy {m : Memory} (x a : BitVec 64) (n : Nat) (h : m.isLazyFree a = false) :
    (m.mapZero x n).isLazyFree a = false := by
  by_cases h' : (a - x).toNat < n ∧ m.perm a = none
  · exact (mz_new h'.1 h'.2).2.2.2
  · unfold Mem.isLazyFree at h ⊢; rw [mz_old h']; exact h

theorem wrapZ_eq (u r : State) (x : BitVec 64) (n : Nat) (hr : r.mem = u.mem.mapZero x n) :
    (wrapSvcState u r).mem = u.mem.mapZero x n := by
  cases hm : (wrapSvcState u r).mem with
  | mk c =>
  cases hz : u.mem.mapZero x n with
  | mk c' =>
  congr 1
  funext a
  have e1 : c a = (wrapSvcState u r).mem.cells a := by rw [hm]
  have e2 : c' a = (u.mem.mapZero x n).cells a := by rw [hz]
  rw [e1, e2, Q812Sv.wrap_cells, hr]
  split
  · rename_i hf
    have : u.mem.perm a ≠ none := by intro h; rw [h] at hf; cases hf
    rw [mz_old (fun h => this h.2)]
  · rfl

theorem ml_mz {A : BitVec 64 → Prop} {m₁ m₂ : Memory} (h : ML A m₁ m₂) (hp : ∀ a, m₁.perm a = m₂.perm a)
    (x : BitVec 64) (n : Nat) : ML A (m₁.mapZero x n) (m₂.mapZero x n) := by
  intro a ha
  rw [mz_rd, mz_rd, hp a]
  split
  · rfl
  · exact h a ha

theorem pv_mz {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a ∧ m₁.vmMeta a = m₂.vmMeta a)
    (x : BitVec 64) (n : Nat) (a : BitVec 64) :
    (m₁.mapZero x n).perm a = (m₂.mapZero x n).perm a ∧
      (m₁.mapZero x n).vmMeta a = (m₂.mapZero x n).vmMeta a := by
  by_cases h : (a - x).toNat < n ∧ m₁.perm a = none
  · have h' : (a - x).toNat < n ∧ m₂.perm a = none := ⟨h.1, by rw [← (hp a).1]; exact h.2⟩
    unfold Mem.perm Mem.vmMeta
    rw [mz_cells, if_pos h, mz_cells, if_pos h']; exact ⟨rfl, rfl⟩
  · have h' : ¬ ((a - x).toNat < n ∧ m₂.perm a = none) := by rw [← (hp a).1]; exact h
    unfold Mem.perm Mem.vmMeta at *
    rw [mz_old h, mz_old h']; exact hp a

theorem libc_wi {j : Nat} (hj : j < 0x68) : InWritableImage (libcAddr + BitVec.ofNat 64 j) := by
  have : j < 2 ^ 64 := by omega
  right; simp only [InRange, libcAddr]; bv_omega

theorem seqB_wi {a : BitVec 64} (h : SeqB a) : InWritableImage a := by
  right
  rcases h with h | rfl
  · simp only [InRange, mallocCtxAddr] at *; bv_omega
  · simp only [InRange, mallocCtxAddr]; bv_omega

theorem seqB_static {a : BitVec 64} (h : SeqB a) : HeapStatic a := by
  left
  rcases h with h | rfl
  · simp only [InRange, mallocCtxAddr] at *; bv_omega
  · simp only [InRange, mallocCtxAddr]; bv_omega

theorem seqStep_eq (st : MallocngState) :
    seqStep st = { st with seq := (if st.seq = 255#8 then 1#8 else st.seq + 1#8), unmapSeq := (if st.seq = 255#8 then List.replicate 32 0#8 else st.unmapSeq) } := by
  unfold seqStep; split <;> rfl

/-- `MBody` through the size-class-63 prefix: frame writes (`A`, in `others`), the `mapZero`, frame
writes again, then the sequence-number update. -/
theorem mbody_s1 {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {s u : State} {A : BitVec 64 → Prop} {m1 m3 : Memory} {x : BitVec 64} {n : Nat}
    (hsi : StateInv st) (hB : MBody env L st rs [] s) (heok : EnvOk s)
    (hA : ∀ a, A a → env.others a)
    (h1 : Q772.Wrote A s.mem m1) (h3 : Q772.Wrote A (m1.mapZero x n) m3) (h4 : Q772.Wrote SeqB m3 u.mem)
    (hq : u.mem.read8 (mallocCtxAddr + 0x390#64) = if st.seq = 255#8 then 1#8 else st.seq + 1#8)
    (hz : st.seq = 255#8 → ∀ i, i < 32 → u.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i)) = 0#8)
    (hn : st.seq ≠ 255#8 → ∀ a, a ≠ mallocCtxAddr + 0x390#64 → u.mem.read8 a = m3.read8 a)
    (hbrk : u.os.brk = s.os.brk) (hbrkS : u.os.brkStart = s.os.brkStart) :
    MBody env L (seqStep st) rs [] u := by
  have B1 : MBody env L st rs [] { s with mem := m1 } :=
    mbody_frame hsi hB ⟨fun a => ⟨h1.perm a, h1.vm a⟩, fun a hl ho _ => h1.rd a (fun ha => ho (hA a ha)),
      rfl, rfl, rfl, rfl⟩
  have B2 : MBody env L st rs [] { s with mem := m1.mapZero x n, os := u.os } :=
    mbody_mo B1 (mo_mapZero m1 x n) hbrk hbrkS (fun j hj => by
      show (m1.perm _).isSome; rw [h1.perm]; exact isSome_of_rw (heok.2.1 _ (libc_wi hj)))
  have B3 : MBody env L st rs [] { s with mem := m3, os := u.os } :=
    mbody_frame hsi B2 ⟨fun a => ⟨h3.perm a, h3.vm a⟩, fun a hl ho _ => h3.rd a (fun ha => ho (hA a ha)),
      rfl, rfl, rfl, rfl⟩
  have hp : PV m3 u.mem := fun a => ⟨h4.perm a, h4.vm a⟩
  have hctx : CtxRep m3 st := B3.1.1
  have c14 := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c16 := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e0 : ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y := fun y => by simp
  have hs : ∀ a, HeapStatic a ∧ ¬ SeqB a → u.mem.read8 a = m3.read8 a := fun a h => h4.rd a h.2
  have hq' : BytesAt u.mem (mallocCtxAddr + 0x390#64) [if st.seq = 255#8 then 1#8 else st.seq + 1#8] := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    refine ⟨h4.isRw (c16 0 (by simp)).1, ?_⟩
    rw [e0, hq]; rfl
  have hu' : ∀ i, i < 32 → BytesAt u.mem (mallocCtxAddr + BitVec.ofNat 64 (0x350 + i))
      [(if st.seq = 255#8 then List.replicate 32 0#8 else st.unmapSeq).getD i 0#8] := by
    intro i hi j hj
    simp only [List.length_cons, List.length_nil] at hj
    have : j = 0 := by omega
    subst this
    refine ⟨h4.isRw (c14 i hi 0 (by simp)).1, ?_⟩
    rw [e0, List.getElem_cons_zero]
    by_cases e : st.seq = 255#8
    · rw [if_pos e, hz e i hi, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]; rfl
    · rw [if_neg e, hn e _ ?_]
      · have := (c14 i hi 0 (by simp)).2
        rw [e0, List.getElem_cons_zero] at this
        exact this
      · simp only [mallocCtxAddr]; intro h'; have := congrArg BitVec.toNat h'; bv_omega
  have hc := ctx_seq hp hs hctx hq' hu'
  rw [seqStep_eq]
  refine mbody_gen hsi (s := { s with mem := m3, os := u.os }) B3 hp rfl rfl (fun a ha => h4.rd a
    (fun h => ha (seqB_static h))) hc

theorem inR_of_sub {x a : BitVec 64} {n : Nat} (h : (a - x).toNat < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n a := by
  unfold InRange
  have := x.isLt; have := a.isLt
  rw [BitVec.toNat_sub] at h
  by_cases hax : x.toNat ≤ a.toNat
  · have : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = a.toNat - x.toNat := by
      rw [show 2 ^ 64 - x.toNat + a.toNat = (a.toNat - x.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (2 ^ 64 - x.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    omega

theorem sub_of_inR {x a : BitVec 64} {n : Nat} (h : InRange x n a) : (a - x).toNat < n ∧
    x + BitVec.ofNat 64 (a - x).toNat = a := by
  unfold InRange at h
  refine ⟨?_, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  rw [BitVec.toNat_sub]
  have := x.isLt
  rw [show 2 ^ 64 - x.toNat + a.toNat = (a.toNat - x.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem anon_some {m : Memory} {a : BitVec 64} (h : m.isAnon a = true) : (m.perm a).isSome := by
  unfold Mem.isAnon at h; unfold Mem.perm
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rw [hc] at h <;> first | cases h | rfl

/-- The allocator's regions are mapped. -/
theorem mreg_mapped {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} (hB : MBody env L st rs fl s) {a : BitVec 64}
    (ha : InMRegion st rs a) : (s.mem.perm a).isSome := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, -⟩ := hB
  rcases ha with ⟨g, hg, hm, hr⟩ | hma | hres | hbrk
  · obtain ⟨h1, h2⟩ := sub_of_inR hr
    have := hanon g hg hm _ h1
    rw [h2] at this
    exact anon_some this
  · exact hrm a (hsep.2.2.2.2.2.1 a hma)
  · exact hrm a (Or.inl hres)
  · exact hrm a (Or.inr hbrk)

/-- A range of at least `0x20000` unmapped bytes, page-aligned, misses the image: it would hold
`0x1000000` (read-only data) or `mallocCtxAddr` (`.bss`). -/
theorem nimg_region {m : Memory} {x : BitVec 64} {n : Nat} (hro : Q812C.RoData m)
    (hctx : (m.perm mallocCtxAddr).isSome) (hv : ∀ a, InRange x n a → m.perm a = none)
    (hn : 0x20000 ≤ n) (hx : x.toNat + n ≤ 2 ^ 48) (hal : x.toNat % 4096 = 0) {a : BitVec 64}
    (ha : InRange x n a) : ¬ InImage a := by
  intro hi
  unfold InImage InRange at hi
  unfold InRange at ha
  have e0 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e0] at hi
  by_cases h : x.toNat ≤ 0x1000000
  · have h1 := hv 0x1000000#64 (by unfold InRange; rw [e0]; omega)
    obtain ⟨q, hq, -⟩ := (hro 0 (by decide)).1
    have : (0x1000000#64 : BitVec 64) + BitVec.ofNat 64 0 = 0x1000000#64 := by decide
    rw [this, h1] at hq; cases hq
  · have h1 := hv mallocCtxAddr (by
      unfold InRange; show x.toNat ≤ 0x1011218 ∧ 0x1011218 < x.toNat + n; omega)
    rw [h1] at hctx; cases hctx

theorem il_mo {s s' : State} (h : ImageLoaded s) (hm : Mo s.mem s'.mem) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    have hs : (s.mem.perm (r.start + BitVec.ofNat 64 i)).isSome := by rw [a]; rfl
    refine ⟨(hm.perm hs).trans a, ?_, (hm.rd hs).trans c⟩
    exact Q812W2.mr_of (hm.perm hs) (hm.vm hs) b
  · obtain ⟨a, b, c⟩ := h.2 i hi
    have hs : (s.mem.perm (gotAddr + BitVec.ofNat 64 i)).isSome := by rw [a]; rfl
    exact ⟨(hm.perm hs).trans a, Q812W2.mr_of (hm.perm hs) (hm.vm hs) b, (hm.rd hs).trans c⟩

theorem il_wr {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s) (w : Q772.Wrote A s.mem s'.mem)
    (hA : ∀ x, A x → IsRw s.mem x ∧ ¬ InGot x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, Q812W2.mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro hx
    have e : r.perm = Perm.rw := Option.some.inj (a.symm.trans (hA _ hx).1.1)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, Q812W2.mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro hx
    apply (hA _ hx).2
    unfold InGot gotLen at *
    rw [toNat_add_ofNat _ _ (by unfold gotAddr; simp; omega)]
    omega

theorem seqB_ngot {a : BitVec 64} (h : SeqB a) : ¬ InGot a := by
  have : InWritableImage a := seqB_wi h
  unfold InGot gotAddr gotLen
  rcases h with h | rfl
  · simp only [InRange, mallocCtxAddr] at *; bv_omega
  · simp only [InRange, mallocCtxAddr]; bv_omega

theorem seqB_nfrozen {a : BitVec 64} (h : SeqB a) : ¬ FrozenStatic a := by
  intro hf
  have h' : InRange (mallocCtxAddr + 0x350#64) 0x20 a ∨ a = mallocCtxAddr + 0x390#64 := h
  rcases hf with hf | hf | hf | ⟨hf, -⟩
  · exact seqB_ngot h hf
  · simp only [InRange, mallocCtxAddr, libcAddr] at *; rcases h' with h' | rfl <;> bv_omega
  · simp only [InVmlock, InRange, mallocCtxAddr, vmlockAddr] at *; rcases h' with h' | rfl <;> bv_omega
  · simp only [InThreadDesc, InRange, mallocCtxAddr, tpAddr, threadDescAddr] at *; rcases h' with h' | rfl <;> bv_omega

theorem seq_groups (st : MallocngState) : (seqStep st).groups = st.groups := by
  unfold seqStep; split <;> rfl

theorem mreg_seq {st : MallocngState} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} :
    InMRegion (seqStep st) rs a ↔ InMRegion st rs a := by
  unfold seqStep; split <;> exact Iff.rfl

theorem mreg_ins {st : MallocngState} {rs : List (BitVec 64 × Nat)} {mA base : BitVec 64} {mp : Nat}
    {av : BitVec 32} {a : BitVec 64} (h : InMRegion st rs a) : InMRegion (ins63 st mA base mp av) rs a := by
  rcases h with ⟨g, hg, h1, h2⟩ | h | h | h
  · exact Or.inl ⟨g, ins_mem hg, h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem mreg_new {st : MallocngState} {rs : List (BitVec 64 × Nat)} {mA base : BitVec 64} {mp : Nat}
    {av : BitVec 32} {a : BitVec 64} (hm : 0 < mp) (h : InRange base (mp * 4096) a) :
    InMRegion (ins63 st mA base mp av) rs a :=
  Or.inl ⟨_, g63_mem, hm, h⟩

theorem mPhys_ins (st : MallocngState) (mA base : BitVec 64) (mp : Nat) (av : BitVec 32) :
    mPhys (ins63 st mA base mp av) = mPhys st + mp * 4096 := by
  unfold mPhys ins63
  simp [List.map_append, List.sum_append, GroupDesc.physBytes, g63]
  omega

theorem mx_groups {st st' : MallocngState} (h : st'.groups = st.groups) (hx : MExtraInv st) :
    MExtraInv st' := by
  unfold MExtraInv at *; rw [h]; exact hx

theorem net_groups {st st' : MallocngState} (h : st'.groups = st.groups) (hx : NoEmptyTrimmed st) :
    NoEmptyTrimmed st' := by
  unfold NoEmptyTrimmed at *; rw [h]; exact hx

theorem nrb_seq (st : MallocngState) : nextReserveBytes (seqStep st) = nextReserveBytes st := by
  unfold seqStep; split <;> rfl

theorem pau_mono {a b : Nat} (h : a ≤ b) : pageAlignUp a ≤ pageAlignUp b := by
  unfold pageAlignUp PAGE_SIZE
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

theorem ml_wrote {A W : BitVec 64 → Prop} {m₁ m₂ m₁' m₂' : Memory} (h : ML A m₁ m₂)
    (w₁ : Q772.Wrote W m₁ m₁') (w₂ : Q772.Wrote W m₂ m₂') (hW : ∀ a, W a → A a) : ML A m₁' m₂' := by
  intro a ha
  rw [w₁.rd a (fun h' => ha (hW a h')), w₂.rd a (fun h' => ha (hW a h'))]
  exact h a ha

section
variable {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
  {mA base : BitVec 64} {mp : Nat} {s s' : State}

theorem FinH.nw (X : FinH env L st rs mA base mp s s') {i : Nat} (h8 : 8 ≤ i) (hi : i < mp * 4096) :
    ¬ WrF mA base (base + BitVec.ofNat 64 i) := by
  have hb := X.P.b48
  rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩ | h)
  · apply (X.hfr _ (X.inR hi)).1; rw [e]; exact Or.inr (Or.inl (X.mwIn hj))
  · exact off_ne base i j (by omega) (by omega) (by omega) e
  · exact (X.hfr _ (X.inR hi)).2.2 (ctxc_img h)

theorem FinH.zero (X : FinH env L st rs mA base mp s s') {i : Nat} (h8 : 8 ≤ i) (hi : i < mp * 4096) :
    s'.mem.read8 (base + BitVec.ofNat 64 i) = 0#8 := by
  rw [X.hun _ (X.nw h8 hi)]; exact X.hz i h8 hi

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, from `0x100c93c` to `alloc_meta`

`big1`: the `mmap` of the group (`preRun`), the sequence number (`seqRun`), the `bl` to
`__malloc_alloc_meta`; the facts at its entry are `E63`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The secrets at the `alloc_meta` call: every register but `x0`, `x30` (and `x31` unless the
caller's), the flags, the caller's memory secrets and the stack below the entry `sp`. -/
def secA (p : HeapArgs) (s₀ : State) : Arm64Ct.Secrets :=
  { regs := fun i => i ≠ 0#5 ∧ i ≠ 30#5 ∧ (i = 31#5 → p.sec.regs i), vlo := p.sec.vlo,
    vhi := p.sec.vhi, flags := True, mem := fun a => p.sec.mem a ∨ stackBelow p.stackLo s₀.sp a }

theorem ctx390_wi : InWritableImage (mallocCtxAddr + 0x390#64) := by
  right; simp only [InRange, mallocCtxAddr]; bv_omega

theorem ctx350_wi {j : Nat} (hj : j < 32) : InWritableImage (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j) := by
  have : j < 2 ^ 64 := by omega
  right; simp only [InRange, mallocCtxAddr]; bv_omega

theorem ctx_wi : InWritableImage mallocCtxAddr := by
  right; simp only [InRange, mallocCtxAddr]; bv_omega

theorem vml_wi {a : BitVec 64} (h : InVmlock a) : InWritableImage a := by
  right; simp only [InVmlock, InRange, vmlockAddr] at *; bv_omega

theorem fw_nwin {B a : BitVec 64} (hB : B.toNat + 80 < 2 ^ 64) (h : FW B a) : ¬ Win B 0x40 a := by
  obtain ⟨c, hc, rfl⟩ := h
  unfold Win; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem seq_avail (st : MallocngState) : (seqStep st).availMetaAreas = st.availMetaAreas ∧
    (seqStep st).availMetaAreaBrk = st.availMetaAreaBrk := by
  unfold seqStep; split <;> exact ⟨rfl, rfl⟩

theorem wi_img {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  rcases h with h | h <;> (simp only [InImage, InRange] at *; bv_omega)

/-- The facts at the entry of `__malloc_alloc_meta` on the size-class-63 path. -/
structure E63 (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (st : MallocngState)
    (rs : List (BitVec 64 × Nat)) (B x : BitVec 64) (Bv : Nat) (T : Bool → State) : Prop where
  pc : ∀ b, (T b).pc = 0x100bb2c#64
  sp : ∀ b, (T b).sp = B
  run : ∀ b, (T b).status = .Running
  dit : ∀ b, (T b).dit = true
  tp : ∀ b, (T b).tpidrEl0 = (s b).tpidrEl0
  vr : ∀ b, (T b).vregs = (s b).vregs
  fpsr : ∀ b, (T b).fpsr = (s b).fpsr
  excl : ∀ b, (T b).exclFails = (s b).exclFails
  r30 : ∀ b, (T b).regs.read 30#5 = 0x100c9a0#64
  r19 : ∀ b, (T b).regs.read 19#5 = x
  r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 p.req
  r24 : ∀ b, (T b).regs.read 24#5 = 0x1011000#64
  r25 : ∀ b, (T b).regs.read 25#5 = 0x1011000#64
  rhi : ∀ b (j : BitVec 5), 26 ≤ j.toNat → j.toNat ≤ 28 → (T b).regs.read j = (s b).regs.read j
  r31 : ∀ b, (T b).regs.read 31#5 = (s b).regs.read 31#5
  r0 : (T false).regs.read 0#5 = (T true).regs.read 0#5
  fwRd : ∀ b a, FW B a → (T b).mem.read8 a = (pM (s b) B).read8 a
  fwRw : ∀ b a, FW B a → IsRw (T b).mem a
  old : ∀ b a, ¬ InRange x (pageAlignUp (p.req + 20)) a →
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a
  oldRd : ∀ b a, ¬ InRange x (pageAlignUp (p.req + 20)) a → ¬ FW B a → ¬ Win B 0x40 a → ¬ SeqB a →
    (T b).mem.read8 a = (s b).mem.read8 a
  new : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → (s b).mem.perm a = none ∧ IsRw (T b).mem a ∧
    (T b).mem.read8 a = 0#8 ∧ (T b).mem.isAnon a = true
  nimg : ∀ a, InRange x (pageAlignUp (p.req + 20)) a → ¬ InImage a
  x16 : 65536 ≤ x.toNat
  xal : x.toNat % 4096 = 0
  x48 : x.toNat + pageAlignUp (p.req + 20) ≤ 2 ^ 48
  body : ∀ b, MBody env p.L (seqStep st) rs [] (T b)
  anl : ∀ b, AvailNotLazy (T b) (seqStep st)
  il : ∀ b, ImageLoaded (T b)
  eok : ∀ b, EnvOk (T b)
  low : Arm64Ct.LowEq (secA p (s false)) (T false) (T true)
  os : ∀ b, (T b).os = { (s b).os with physMemAvail := (s b).os.physMemAvail - pageAlignUp (p.req + 20) }
  phys : ∀ b, pageAlignUp (p.req + 20) + 16384 + 8192 ≤ (s b).os.physMemAvail
  va : ∀ b, VaRoom (T b).mem 1 Bv
  bv1 : 1081344 ≤ Bv
  bv2 : nextReserveBytes st ≤ Bv
  winRd : ∀ b a, Win B 0x40 a → stackBelow p.stackLo (s b).sp a

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem big1 (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs) (hbig : 131051 < p.req) {S : Bool → State}
    {B : BitVec 64} (hBd : (s false).sp + 0xffffffffffffffb0#64 = B)
    (hS : ∀ b, SV (s b) (S b) 0x100c93c#64 B (pM (s b) B) (pR (s b) B p.req) none (s b).os)
    (h : ∀ (T : Bool → State) (x : BitVec 64) (Bv : Nat), E63 env p s st rs B x Bv T →
      TR k s T (QM env p s)) :
    TR k s S (QM env p s) := by
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal : B.toNat % 16 = 0 := by have := c.al false; omega
  have hFW : ∀ b a, FW B a → stackBelow p.stackLo (s b).sp a := by
    rintro b a ⟨c', hc, rfl⟩
    unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega), c.sp b]; omega
  have hWin : ∀ b a, Win B 0x40 a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; unfold Win at ha; unfold stackBelow; rw [c.sp b]; omega
  have hSt : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a ∧ ¬ InImage a ∧ IsRw (s b).mem a :=
    fun b a ha => ⟨c.oth b a ha, ((c.stk b).2.2 a ha).2, ((c.stk b).2.2 a ha).1⟩
  have hW : ∀ b, Q772.Wrote (FW B) (s b).mem (pM (s b) B) := fun b =>
    pM_wrote (fun c' hc => (hSt b _ (hFW b _ ⟨c', hc, rfl⟩)).2.2)
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
  have hperm0 : ∀ b a, (s b).mem.perm a = (s false).mem.perm a := fun b a => by
    cases b
    · rfl
    · exact (lp a).symm
  -- the budgets
  obtain ⟨hrep0, hsep0, habs0, -⟩ := c.body false
  have hmacc := mbody_metaAccounted (c.body false)
  obtain ⟨Bv, hB1, hB2, hB4, hB3⟩ := ChachaPolyCt.ml2_vaRoom env p.L p.R p.b p.n p.t st rs (s false)
    c.si c.mx habs0 hsep0 (c.body false).2.2.2.2.2.2.2.1 hmacc (c.acct false) c.cn
  have hph : ∀ b, mallocPhysCost p.req + 8192 ≤ (s b).os.physMemAvail := fun b =>
    ChachaPolyCt.ml2_physRoom p.L p.R p.b p.n p.t st rs (s b) c.si c.mx habs0 hmacc (c.acct b) p.req c.cb
  have hmpc : mallocPhysCost p.req = pageAlignUp (p.req + 20) + 16384 := by
    unfold mallocPhysCost mmapThreshold; rw [if_neg (by omega)]
  have hszB : pageAlignUp (p.req + 20) ≤ Bv := Nat.le_trans (pau_mono (by have := c.rR; omega)) hB4
  have hreq := c.req48
  have hsz0 := pau_pos (p.req + 20) (by omega)
  have hszm := pau_mod (p.req + 20)
  have hszg := pau_ge (p.req + 20)
  have hszl := pau_lt (p.req + 20)
  have hva2 : ∀ b, VaRoom (s b).mem 2 Bv := fun b => varoom_tr (fun a => hperm0 b a) (Nat.le_refl _) hB3
  refine preRun (E := s) (m := fun b => pM (s b) B) (v := fun b => pR (s b) B p.req) (O := fun b => (s b).os)
    (req := p.req) hk hS hlt hal (by omega)
    (fun b a ha => (hW b).isRw (hSt b a (hWin b a ha)).2.2) (fun a ha => (hSt false a (hWin false a ha)).2.1)
    (fun b => by unfold pR; simp [upd]) hreq
    (fun b => ChachaPolyCt.ml2_vaRoomGap _ 1 Bv _
      (varoom_tr (fun a => (hW b).perm a) (Nat.le_refl _) (hva2 b)) hsz0 hszm hszB)
    (fun b => by have := hph b; rw [hmpc] at this; show _ ≤ (s b).os.physMemAvail; omega)
    (fun a => by rw [(hW false).perm, (hW true).perm]; exact lp a)
    (fun a => by rw [(hW false).vm, (hW true).vm]; exact lv a)
    los.2.2.2.2.2.2.2.2.2.2
    (fun b => ⟨(hW b).isRw ((c.eok b).2.1 _ (libc_wi (j := 3) (by decide))), by
      rw [(hW b).rd _ (fun hf => (hSt b _ (hFW b _ hf)).2.1 libc3_img)]
      exact (c.body b).2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun T1 U M1 x pp hWU hUo hU hWM hT1 => ?_)
  -- after the `mmap`
  have hph' : ∀ b, pageAlignUp (p.req + 20) ≤ (U b).physMemAvail := fun b => by
    show _ ≤ (U b).os.physMemAvail
    rw [hUo b]; have := hph b; rw [hmpc] at this; omega
  have hwz : ∀ b, (wrapSvcState (U b) (k (U b))).mem = (U b).mem.mapZero x (pageAlignUp (p.req + 20)) :=
    fun b => wrapZ_eq _ _ _ _ (by rw [(hU b).2]; exact (mmapRW (U b) x _ (hph' b)).1)
  have hO1 : ∀ b, (k (U b)).os =
      { (s b).os with physMemAvail := (s b).os.physMemAvail - pageAlignUp (p.req + 20) } := fun b => by
    rw [(hU b).2, (mmapRW (U b) x _ (hph' b)).2]
    unfold CpuState.physMemAvail; rw [hUo b]
  have hWM' : ∀ b, Q772.Wrote (Win B 0x40) ((U b).mem.mapZero x (pageAlignUp (p.req + 20))) (M1 b) :=
    fun b => by rw [← hwz b]; exact hWM b
  have hW1 : ∀ b, Q772.Wrote (fun a => FW B a ∨ Win B 0x40 a) (s b).mem (U b).mem := fun b =>
    ((hW b).mono (fun a h => Or.inl h)).trans ((hWU b).mono (fun a h => Or.inr h))
  have hV := fun b => (hU b).1
  have hx16 : 65536 ≤ x.toNat := (hV false).2.2.1
  have hxal : x.toNat % 4096 = 0 := (hV false).2.2.2.1
  have hx48 : x.toNat + pageAlignUp (p.req + 20) ≤ 2 ^ 48 := (hV false).2.2.2.2.1
  have hun : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → (s b).mem.perm a = none := fun b a ha => by
    rw [← (hW1 b).perm]; exact Q812R3S.canMap_none (hV b).2.2.2.2.2 (sub_of_inR ha).1
  have hrg : ∀ a, (a - x).toNat < pageAlignUp (p.req + 20) → InRange x (pageAlignUp (p.req + 20)) a :=
    fun a h => inR_of_sub h (by omega)
  -- the bytes the code writes are mapped at the entry
  have hnA : ∀ b a, (s b).mem.perm a = none → ¬ FW B a ∧ ¬ Win B 0x40 a ∧ ¬ SeqB a := by
    intro b a hn
    refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
    · have := (hSt b a (hFW b a hf)).2.2.1; rw [hn] at this; cases this
    · have := (hSt b a (hWin b a hf)).2.2.1; rw [hn] at this; cases this
    · have := ((c.eok b).2.1 a (seqB_wi hf)).1; rw [hn] at this; cases this
  have hmzR : ∀ b a, ((s b).mem.perm a).isSome →
      ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).cells a = (U b).mem.cells a := fun b a ha =>
    mz_old (fun h' => by rw [← (hW1 b).perm, h'.2] at ha; cases ha)
  have hmzO : ∀ b a, ¬ InRange x (pageAlignUp (p.req + 20)) a →
      ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).cells a = (U b).mem.cells a := fun b a ha =>
    mz_old (fun h' => ha (hrg a h'.1))
  have hM1rw : ∀ b a, IsRw (s b).mem a → IsRw (M1 b) a := fun b a ha =>
    (hWM' b).isRw (Mo.isRw (mo_mapZero _ _ _) ((hW1 b).isRw ha))
  have hM1rd : ∀ b a, ((s b).mem.perm a).isSome → ¬ FW B a → ¬ Win B 0x40 a →
      (M1 b).read8 a = (s b).mem.read8 a := fun b a ha h1 h2 => by
    rw [(hWM' b).rd a h2]
    unfold Mem.read8; rw [hmzR b a ha]
    exact (hW1 b).rd a (fun h => h.elim h1 h2)
  have himgS : ∀ b a, InImage a → ¬ FW B a ∧ ¬ Win B 0x40 a := fun b a ha =>
    ⟨fun hf => (hSt b a (hFW b a hf)).2.1 ha, fun hf => (hSt b a (hWin b a hf)).2.1 ha⟩
  refine seqRun (q := st.seq) hT1 hlt (fun b => ⟨hM1rw b _ ((c.eok b).2.1 _ ctx390_wi), ?_⟩)
    (fun b j hj => hM1rw b _ ((c.eok b).2.1 _ (ctx350_wi hj)))
    (fun T2 M2 w2 pp2 hT2 hwo hw25 hWS hq' hz hn hw0 => ?_)
  · have hr := (c.body b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by simp)
    have e0 : mallocCtxAddr + 0x390#64 + BitVec.ofNat 64 0 = mallocCtxAddr + 0x390#64 := by simp
    rw [e0] at hr
    have hi := ctx390_wi
    rw [hM1rd b _ (isSome_of_rw hr.1) (himgS b _ (wi_img hi)).1 (himgS b _ (wi_img hi)).2]
    exact hr.2
  refine stR hT2 hlt 0xb99c (.bl 0xfffffffffffff190#64) 0x100bb2c#64 30#5 (fun _ => 0x100c9a0#64) rfl
    (fun b => by rw [x_bl, (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  clear hT2
  have hM2 : ∀ b, (T3 b).mem = M2 b := fun b => (hT3 b).mem
  have hreg : ∀ b j, (T3 b).regs.read j = upd (w2 b) 30#5 0x100c9a0#64 j := fun b j => (hT3 b).regs j
  have hw : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 → j ≠ 30#5 →
      (T3 b).regs.read j = upd (upd (upd (upd (mmRegsI (aR (pR (s b) B p.req) p.req)
        (aR (pR (s false) B p.req) p.req) x) 19#5 x) 0#5 libcAddr) 24#5 0x1011000#64) 0#5 0#64 j := by
    intro b j h0 h1 h2 h25 h30
    rw [hreg]; simp only [upd]; rw [if_neg h30]; exact hwo b j h0 h1 h2 h25
  have hB80 : B.toNat + 80 < 2 ^ 64 := by omega
  have hnew1 : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → (M1 b).read8 a = 0#8 ∧ IsRw (M1 b) a ∧
      (M1 b).isAnon a = true := by
    intro b a ha
    have hn := hun b a ha
    obtain ⟨n1, n2, n3⟩ := hnA b a hn
    have hU : (U b).mem.perm a = none := by rw [(hW1 b).perm]; exact hn
    have := mz_new (sub_of_inR ha).1 hU
    exact ⟨by rw [(hWM' b).rd a n2]; exact this.1, (hWM' b).isRw this.2.1,
      by rw [Q812X3.isAnon_congr ((hWM' b).vm a)]; exact this.2.2.1⟩
  have hold : ∀ b a, ¬ InRange x (pageAlignUp (p.req + 20)) a →
      (T3 b).mem.perm a = (s b).mem.perm a ∧ (T3 b).mem.vmMeta a = (s b).mem.vmMeta a := by
    intro b a ha
    have e1 : ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).perm a = (U b).mem.perm a := by
      unfold Mem.perm; rw [hmzO b a ha]
    have e2 : ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).vmMeta a = (U b).mem.vmMeta a := by
      unfold Mem.vmMeta; rw [hmzO b a ha]
    rw [hM2, (hWS b).perm, (hWS b).vm, (hWM' b).perm, (hWM' b).vm, e1, e2, (hW1 b).perm, (hW1 b).vm]
    exact ⟨rfl, rfl⟩
  have hpvU : ∀ a, (U false).mem.perm a = (U true).mem.perm a ∧ (U false).mem.vmMeta a = (U true).mem.vmMeta a :=
    fun a => by rw [(hW1 false).perm, (hW1 true).perm, (hW1 false).vm, (hW1 true).vm]; exact ⟨lp a, lv a⟩
  have hpvT : ∀ b a, (T3 b).mem.perm a = ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).perm a ∧
      (T3 b).mem.vmMeta a = ((U b).mem.mapZero x (pageAlignUp (p.req + 20))).vmMeta a := fun b a => by
    rw [hM2, (hWS b).perm, (hWS b).vm, (hWM' b).perm, (hWM' b).vm]; exact ⟨rfl, rfl⟩
  have ML1 : ML (secA p (s false)).mem (M1 false) (M1 true) := by
    have m0 : ML (secA p (s false)).mem (pM (s false) B) (pM (s true) B) :=
      pM_ML (B := B) (A := (secA p (s false)).mem) (fun a ha => lm a (fun h => ha (Or.inl h)))
        (fun a hf => Or.inr (hFW false a hf))
    have m1 : ML (secA p (s false)).mem (U false).mem (U true).mem :=
      ml_wrote m0 (hWU false) (hWU true) (fun a h => Or.inr (hWin false a h))
    have m2 := ml_mz m1 (fun a => (hpvU a).1) x (pageAlignUp (p.req + 20))
    exact ml_wrote m2 (hWM' false) (hWM' true) (fun a h => Or.inr (hWin false a h))
  have hOsL : Arm64Ct.OsLowEq (T3 false).os (T3 true).os := by
    rw [(hT3 false).os, (hT3 true).os, hO1, hO1]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := los
    exact ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, by
      show (s false).os.physMemAvail - _ = (s true).os.physMemAvail - _; rw [o11]⟩
  refine h T3 x Bv
    { pc := fun b => (hT3 b).pc
      sp := fun b => (hT3 b).sp
      run := fun b => (hT3 b).status
      dit := fun b => (hT3 b).dit
      tp := fun b => (hT3 b).tp
      vr := fun b => (hT3 b).vregs
      fpsr := fun b => (hT3 b).fpsr
      excl := fun b => (hT3 b).excl
      r30 := fun b => by rw [hreg]; simp [upd]
      r19 := fun b => by
        rw [hw b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [upd]
      r20 := fun b => by
        rw [hw b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [upd, mmRegsI, aR, pR]
      r24 := fun b => by
        rw [hw b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [upd]
      r25 := fun b => by rw [hreg]; simp only [upd]; rw [if_neg (by decide)]; exact hw25 b
      rhi := fun b j h1 h2 => by
        have : j = 26#5 ∨ j = 27#5 ∨ j = 28#5 := by bv_omega
        rcases this with rfl | rfl | rfl <;>
          (rw [hw b _ (by decide) (by decide) (by decide) (by decide) (by decide)]
           simp [upd, mmRegsI, aR, pR])
      r31 := fun b => by
        rw [hw b 31#5 (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [upd, mmRegsI, aR, pR]
      r0 := by
        rw [hreg, hreg]; simp only [upd]; rw [if_neg (by decide), if_neg (by decide), hw0 true]
      fwRd := fun b a ha => by
        have hm := isSome_of_rw (hSt b a (hFW b a ha)).2.2
        rw [hM2, (hWS b).rd a (fun h => (hSt b a (hFW b a ha)).2.1 (wi_img (seqB_wi h))),
          (hWM' b).rd a (fw_nwin hB80 ha)]
        unfold Mem.read8; rw [hmzR b a hm]
        exact (hWU b).rd a (fw_nwin hB80 ha)
      fwRw := fun b a ha => by rw [hM2]; exact (hWS b).isRw (hM1rw b a (hSt b a (hFW b a ha)).2.2)
      old := hold
      oldRd := fun b a h0 h1 h2 h3 => by
        rw [hM2, (hWS b).rd a h3, (hWM' b).rd a h2]
        unfold Mem.read8; rw [hmzO b a h0]
        exact (hW1 b).rd a (fun h => h.elim h1 h2)
      new := fun b a ha => ⟨hun b a ha, by rw [hM2]; exact (hWS b).isRw (hnew1 b a ha).2.1,
        by rw [hM2, (hWS b).rd a (hnA b a (hun b a ha)).2.2]; exact (hnew1 b a ha).1,
        by rw [hM2, Q812X3.isAnon_congr ((hWS b).vm a)]; exact (hnew1 b a ha).2.2⟩
      nimg := fun a ha => nimg_region (Q812C.roData_of_loaded (c.ld false))
        (isSome_of_rw ((c.eok false).2.1 _ ctx_wi)) (hun false) (by omega) hx48 hxal ha
      x16 := hx16
      xal := hxal
      x48 := hx48
      body := fun b => mbody_s1 (s := s b) (u := T3 b) (A := fun a => FW B a ∨ Win B 0x40 a) c.si (c.body b)
        (c.eok b) (fun a h => h.elim (fun h' => (hSt b a (hFW b a h')).1) (fun h' => (hSt b a (hWin b a h')).1))
        (hW1 b) ((hWM' b).mono (fun a h => Or.inr h)) (by rw [hM2]; exact hWS b) (by rw [hM2]; exact hq' b)
        (fun e i hi => by rw [hM2]; exact hz e b i hi) (fun e a ha => by rw [hM2]; exact hn e b a ha)
        (by rw [(hT3 b).os, hO1]) (by rw [(hT3 b).os, hO1])
      anl := fun b => by
        have a1 : AvailNotLazy { s b with mem := (U b).mem } st :=
          anl_vm (fun a => (hW1 b).vm a) rfl rfl (c.anl b)
        exact anl_vm (s := { s b with mem := (U b).mem.mapZero x (pageAlignUp (p.req + 20)) })
          (fun a => (hpvT b a).2) (seq_avail st).1 (seq_avail st).2 (fun i hi => mz_lazy _ _ _ (a1 i hi))
      il := fun b => by
        have i1 : ImageLoaded { s b with mem := (U b).mem } := Q812W2.imageLoaded_of (c.ld b) (hW1 b)
          (fun y hy => hy.elim (fun h' => ⟨(hSt b y (hFW b y h')).2.2, (hSt b y (hFW b y h')).2.1⟩)
            (fun h' => ⟨(hSt b y (hWin b y h')).2.2, (hSt b y (hWin b y h')).2.1⟩))
        have i2 : ImageLoaded { s b with mem := (U b).mem.mapZero x (pageAlignUp (p.req + 20)) } :=
          il_mo i1 (mo_mapZero _ _ _)
        have i3 : ImageLoaded { s b with mem := M1 b } := Q812W2.imageLoaded_of i2 (hWM' b)
          (fun y hy => ⟨Mo.isRw (mo_mapZero _ _ _) ((hW1 b).isRw (hSt b y (hWin b y hy)).2.2),
            (hSt b y (hWin b y hy)).2.1⟩)
        exact il_congr (hM2 b) (il_wr (s' := { s b with mem := M2 b }) i3 (hWS b)
          (fun y hy => ⟨hM1rw b y ((c.eok b).2.1 y (seqB_wi hy)), seqB_ngot hy⟩))
      eok := fun b => ⟨by rw [(hT3 b).tp]; exact (c.eok b).1,
        fun a ha => by rw [hM2]; exact (hWS b).isRw (hM1rw b a ((c.eok b).2.1 a ha)),
        fun a ha => by
          have hi := Q812W2.img_vmlock ha
          rw [hM2, (hWS b).rd a (fun h => seqB_nfrozen h (Or.inr (Or.inr (Or.inl ha)))),
            hM1rd b a (isSome_of_rw ((c.eok b).2.1 a (vml_wi ha))) (himgS b a hi).1 (himgS b a hi).2]
          exact (c.eok b).2.2 a ha⟩
      low := ⟨fun i hi => ?_, fun i hi => by rw [(hT3 false).vregs, (hT3 true).vregs]; exact lvl i hi,
        fun i hi => by rw [(hT3 false).vregs, (hT3 true).vregs]; exact lvh i hi, fun h => absurd trivial h,
        fun a => by rw [(hpvT false a).1, (hpvT true a).1]; exact (pv_mz hpvU x _ a).1,
        fun a => by rw [(hpvT false a).2, (hpvT true a).2]; exact (pv_mz hpvU x _ a).2,
        fun a ha => ?_, by rw [(hT3 false).sp, (hT3 true).sp], by rw [(hT3 false).pc, (hT3 true).pc],
        by rw [(hT3 false).tp, (hT3 true).tp]; exact ltp, by rw [(hT3 false).fpsr, (hT3 true).fpsr]; exact lfp,
        by rw [(hT3 false).dit, (hT3 true).dit], by rw [(hT3 false).excl, (hT3 true).excl]; exact lex,
        by rw [(hT3 false).status, (hT3 true).status], hOsL⟩
      os := fun b => by rw [(hT3 b).os, hO1]
      phys := fun b => by have := hph b; rw [hmpc] at this; omega
      va := fun b => ChachaPolyCt.ml2_vaRoomStep (s b).mem (T3 b).mem 1 1 Bv (hva2 b)
        ⟨[(x, pageAlignUp (p.req + 20))], by simp, by simp [hszB], fun a ha => by
          by_cases hr : InRange x (pageAlignUp (p.req + 20)) a
          · exact Or.inr ⟨_, List.mem_singleton_self _, hr⟩
          · left; rw [← (hold b a hr).1]; exact ha⟩
      bv1 := hB1
      bv2 := hB2
      winRd := hWin }
  · -- the registers
    simp only [secA, not_and, Decidable.not_not] at hi
    by_cases e0 : i = 0#5
    · subst e0; rw [hreg, hreg]; simp only [upd]; rw [if_neg (by decide), if_neg (by decide), hw0 true]
    by_cases e30 : i = 30#5
    · subst e30; rw [hreg, hreg]; simp [upd]
    obtain ⟨rfl, h'⟩ := Classical.not_imp.1 (hi e0 e30)
    rw [hw false 31#5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hw true 31#5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [upd, mmRegsI, aR, pR]
    simp
    exact lr 31#5 h'
  · -- the memory
    by_cases hs : SeqB a
    · by_cases e : a = mallocCtxAddr + 0x390#64
      · subst e; rw [hM2, hM2, hq' false, hq' true]
      · by_cases e255 : st.seq = 255#8
        · rcases hs with hs | rfl
          · obtain ⟨h1, h2⟩ := sub_of_inR hs
            rw [← h2, add_ofNat_add, hM2, hM2, hz e255 false _ h1, hz e255 true _ h1]
          · exact absurd rfl e
        · rw [hM2, hM2, hn e255 false a e, hn e255 true a e]; exact ML1 a ha
    · rw [hM2, hM2, (hWS false).rd a hs, (hWS true).rd a hs]; exact ML1 a ha

end

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): size class 63, `alloc_meta` to the stop

`big2`: from `E63` at the entry of `__malloc_alloc_meta` (under `ml2_allocMetaOk_v3`), the
setup of the new group (`setRun`) and `finishG`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The parameter of the `alloc_meta` call. -/
def qA (p : HeapArgs) (s₀ : State) (st : MallocngState) (rs : List (BitVec 64 × Nat)) (Bv : Nat) : MArgs :=
  { sec := secA p s₀, L := p.L, st := seqStep st, rs := rs, fl := [], stackLo := p.stackLo, sc := 63, req := p.req, gPos := 0, idx := 0, B := Bv }

theorem got_img {a : BitVec 64} (h : InGot a) : InImage a := by
  unfold InGot gotAddr gotLen at h; unfold InImage InRange
  have e : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e] at h; rw [e2]; omega

theorem ctxc_ngot {a : BitVec 64} (h : InRange (mallocCtxAddr + 0x0c#64) 4 a) : ¬ InGot a := by
  unfold InGot gotAddr gotLen; simp only [InRange, mallocCtxAddr] at *; bv_omega

theorem ctxc_nfrozen {a : BitVec 64} (h : InRange (mallocCtxAddr + 0x0c#64) 4 a) : ¬ FrozenStatic a := by
  rintro (hf | hf | hf | ⟨hf, -⟩)
  · exact ctxc_ngot h hf
  · simp only [InRange, mallocCtxAddr, libcAddr] at *; bv_omega
  · simp only [InVmlock, InRange, mallocCtxAddr, vmlockAddr] at *; bv_omega
  · simp only [InThreadDesc, InRange, mallocCtxAddr, tpAddr, threadDescAddr] at *; bv_omega

theorem ctxc_static {a : BitVec 64} (h : InRange (mallocCtxAddr + 0x0c#64) 4 a) : HeapStatic a := by
  left; simp only [InRange, mallocCtxAddr] at *; bv_omega

theorem mPhys_seq (st : MallocngState) : mPhys (seqStep st) = mPhys st := by
  unfold seqStep; split <;> rfl

theorem seq_misc (st : MallocngState) : (seqStep st).metaAreas = st.metaAreas ∧
    (seqStep st).nextAllocId = st.nextAllocId := by
  unfold seqStep; split <;> exact ⟨rfl, rfl⟩

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {k : State → State}

theorem big2 (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs) (hbig : 131051 < p.req) {T3 : Bool → State}
    {B x : BitVec 64} {Bv : Nat} (hBd : (s false).sp + 0xffffffffffffffb0#64 = B)
    (E : E63 env p s st rs B x Bv T3) : TR k s T3 (QM env p s) := by
  have hk0 := (c.stk false).1
  have hk1 := (c.stk false).2.1
  unfold heapStackNeed at hk0
  have hBn : B.toNat = (s false).sp.toNat - 80 := by
    rw [← hBd, show (0xffffffffffffffb0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      toNat_subc (s false).sp 80 (by omega) (by decide) (by decide)]
  have hlt : ∀ b, B.toNat < (s b).sp.toNat := fun b => by rw [c.sp b]; omega
  have hal : B.toNat % 16 = 0 := by have := c.al false; omega
  have hFW : ∀ b a, FW B a → stackBelow p.stackLo (s b).sp a := by
    rintro b a ⟨c', hc, rfl⟩
    unfold stackBelow; rw [toNat_add_ofNat _ _ (by omega), c.sp b]; omega
  have hSt : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a ∧ ¬ InImage a ∧ IsRw (s b).mem a :=
    fun b a ha => ⟨c.oth b a ha, ((c.stk b).2.2 a ha).2, ((c.stk b).2.2 a ha).1⟩
  have hreq := c.req48
  have hsz0 := pau_pos (p.req + 20) (by omega)
  have hszm := pau_mod (p.req + 20)
  have hszg := pau_ge (p.req + 20)
  have hszl := pau_lt (p.req + 20)
  have hx48 := E.x48
  have hmp : pageAlignUp (p.req + 20) / 4096 * 4096 = pageAlignUp (p.req + 20) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hszm)
  -- the new mapping `R`
  have hRun : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → (s b).mem.perm a = none := fun b a ha =>
    (E.new b a ha).1
  have hmapS : ∀ b a, ((s b).mem.perm a).isSome → ¬ InRange x (pageAlignUp (p.req + 20)) a := fun b a hm hr => by
    rw [hRun b a hr] at hm; cases hm
  have hrwT : ∀ b a, IsRw (s b).mem a → IsRw (T3 b).mem a := fun b a ha =>
    Q772.isRw_congr (E.old b a (hmapS b a (isSome_of_rw ha))) ha
  have r30 : ∀ b, (T3 b).regs.read (30 : BitVec 5) = 0x100c9a0#64 := E.r30
  -- the call
  refine Arm64Ct.treach_call (ChachaPolyCt.ml2_allocMetaOk_v3 k hk env) (qA p (s false) st rs Bv)
    (fun b => E.pc b) (fun b => E.run b) E.il (fun b => ?_) (fun b => ?_) E.low (fun b => ?_)
    (fun wo U hcs hil hlow hpost => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [E.pc b, r30 b] at h; exact absurd h (by decide)
    · rw [E.run b] at h; cases h
    · rw [E.run b] at h; cases h
  · refine ⟨E.eok b, E.dit b, by rw [E.sp b]; exact hal, by rw [r30 b]; simp, stateInv_seq c.si, E.anl b,
      E.body b, ⟨fun a ha => ?_, by simp [qA, secA], fun a ha => ?_⟩, ⟨?_, ?_, fun a ha => ?_⟩,
      fun _ => ⟨?_, by have := E.bv1; simp only [qA]; omega, by simp only [qA]; rw [nrb_seq]; exact E.bv2,
        E.va b⟩⟩
    · rcases ha with h | h
      · exact c.secm a h
      · exact Or.inr (c.oth false a h)
    · refine c.oth b a ?_
      simp only [qA] at ha; unfold stackBelow at *; rw [E.sp b] at ha; have := hlt b; omega
    · show p.stackLo.toNat + 336 ≤ (T3 b).sp.toNat
      rw [E.sp b, hBn]; omega
    · rw [E.sp b]; omega
    · have hb : stackBelow p.stackLo (s b).sp a := by
        simp only [qA] at ha; unfold stackBelow at *; rw [E.sp b] at ha; have := hlt b; omega
      exact ⟨hrwT b a (hSt b a hb).2.2, (hSt b a hb).2.1⟩
    · show 8192 ≤ (T3 b).os.physMemAvail
      rw [E.os b]; have := E.phys b
      show 8192 ≤ (s b).os.physMemAvail - pageAlignUp (p.req + 20); omega
  · intro v hv' hr
    rw [E.sp b]
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1]; exact hlt b
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; have := hlt b; omega
    · left; exact h
  -- after the call
  obtain ⟨lr', lvl', lvh', lf', lp', lv', lm', lsp', lpc', ltp', lfp', ldit', lex', lst', los'⟩ := hlow
  have hP : ∀ b, MCallPost env p.L (seqStep st) rs [] p.stackLo (T3 b) (U b) := fun b => (hpost b).2.2.1
  have hx0 : ∀ b, (U b).regs.read 0#5 = (U false).regs.read 0#5 := fun b => by
    cases b
    · rfl
    · exact (lr' 0#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, qA, secA])).symm
  generalize hmA : (U false).regs.read 0#5 = mA at hx0
  have hx0' : ∀ b, (U b).regs.read (0 : BitVec 5) = mA := hx0
  have hsi' : StateInv wo.st := (hpost false).2.2.2.1
  have hanlU : ∀ b, AvailNotLazy (U b) wo.st := fun b => (hpost b).2.2.2.2.1
  have hBU : ∀ b, MBody env p.L wo.st wo.rs [mA] (U b) := fun b => by
    have := (hpost b).2.2.2.2.2.1; rw [hx0' b] at this; exact this
  have hgr : ∀ b, MGrow (seqStep st) wo.st rs wo.rs [mA] (T3 b) (U b) := fun b => by
    have := (hpost b).2.2.2.2.2.2.1; rw [hx0' b] at this; exact this
  have hsame : AllocMetaSame (seqStep st) wo.st := (hpost false).2.2.2.2.2.2.2.2.1
  have hm0 : ∀ b, U64At (U b).mem mA 0#64 := fun b => by
    have := (hpost b).2.2.2.2.2.2.2.2.2.1; rw [hx0' b] at this; exact this
  have hm8 : ∀ b, U64At (U b).mem (mA + 8#64) 0#64 := fun b => by
    have := (hpost b).2.2.2.2.2.2.2.2.2.2.1; rw [hx0' b] at this; exact this
  have hreg : ∀ b a, InMRegion wo.st wo.rs a → InMRegion (seqStep st) rs a ∨ (T3 b).mem.perm a = none :=
    fun b => (hpost b).2.2.2.2.2.2.2.2.2.2.2
  have hAR : ∀ b, AbiReturn (T3 b) (U b) := fun b => (hP b).1
  have hUw : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = (T3 b).regs.read j :=
    fun b j h1 h2 => (hAR b).2.2.2.1 j h1 h2
  -- the new mapping is outside the call's footprint
  have hnF : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → ¬ MFp p.L (seqStep st) rs [] p.stackLo (T3 b) a := by
    intro b a ha
    rintro (⟨hr, -, -⟩ | hs | ⟨hn, -⟩ | hst | he)
    · rw [mreg_seq] at hr
      have := mreg_mapped (c.body b) hr; rw [hRun b a ha] at this; cases this
    · exact E.nimg a ha (heapStatic_image hs)
    · have := (E.new b a ha).2.1.1; rw [hn] at this; cases this
    · have hb : stackBelow p.stackLo (s b).sp a := by
        unfold stackBelow at *; rw [E.sp b] at hst; have := hlt b; omega
      have := isSome_of_rw (hSt b a hb).2.2; rw [hRun b a ha] at this; cases this
    · exact E.nimg a ha (errno_image he)
  have hRU : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → (U b).mem.perm a = (T3 b).mem.perm a ∧
      (U b).mem.vmMeta a = (T3 b).mem.vmMeta a ∧ (U b).mem.read8 a = (T3 b).mem.read8 a :=
    fun b a ha => (hP b).2.1 a (hnF b a ha)
  have hRrw : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → IsRw (U b).mem a := fun b a ha =>
    Q772.isRw_congr ⟨(hRU b a ha).1, (hRU b a ha).2.1⟩ (E.new b a ha).2.1
  have hRnot : ∀ a, InRange x (pageAlignUp (p.req + 20)) a → ¬ InMRegion wo.st wo.rs a := by
    intro a ha hr
    rcases hreg false a hr with h | h
    · rw [mreg_seq] at h
      have := mreg_mapped (c.body false) h; rw [hRun false a ha] at this; cases this
    · have := (E.new false a ha).2.1.1; rw [h] at this; cases this
  have hxi : ∀ i, i < pageAlignUp (p.req + 20) → InRange x (pageAlignUp (p.req + 20)) (x + BitVec.ofNat 64 i) :=
    fun i hi => by unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
  -- the `meta`
  have hfl : FlightOk wo.st [mA] := (hBU false).2.2.2.2.2.2.2.2.2.2.1
  have hmsep : MSep env wo.st wo.rs := (hBU false).2.1
  have hmabs : MAbs wo.st p.L := (hBU false).2.2.1
  obtain ⟨ma, hma, kk, hkk, emA, hal4, hlim⟩ := meta_geom hsi' (hfl.2 mA (by simp)).1
  have hmeta : ∀ j, j < 64 → InMetaArea wo.st (mA + BitVec.ofNat 64 j) := fun j hj => by
    rw [emA, add_ofNat_add]; exact inMeta_of hsi' hma (by omega)
  have hmA0 : mA + BitVec.ofNat 64 0 = mA := by simp
  have hmA16 : 65536 ≤ mA.toNat := by
    have := (hmsep.1 _ (Or.inr (Or.inl (hmeta 0 (by decide))))).1; rw [hmA0] at this; exact this
  have hmAt : mA.toNat + 64 < 2 ^ 64 := by
    rw [emA, toNat_add_ofNat _ _ (by omega)]; omega
  have hinMA : ∀ a, InRange mA 64 a → InMetaArea wo.st a := fun a ha => by
    obtain ⟨h1, h2⟩ := sub_of_inR ha; rw [← h2]; exact hmeta _ h1
  have hMnimg : ∀ a, InMetaArea wo.st a → ¬ InImage a ∧ ¬ env.others a ∧ ¬ InLive p.L a := fun a ha =>
    ⟨(hmsep.1 a (Or.inr (Or.inl ha))).2.2.2, (hmsep.1 a (Or.inr (Or.inl ha))).2.2.1,
      meta_noLive hsi' hmsep hmabs ha⟩
  have hrA : ∀ b i, i < 24 → IsRw (U b).mem (mA + BitVec.ofNat 64 (16 + i)) := fun b i hi => by
    have := ((hBU b).1.2.1 ma hma).1 (24 + 40 * kk + (16 + i)) (by omega)
    rw [emA, add_ofNat_add]; exact this
  -- `setRun` from the return
  have hU : ∀ b, SV (U b) (U b) 0x100c9a0#64 B (U b).mem (fun j => (U b).regs.read j) none (U b).os := fun b =>
    { pc := by rw [(hAR b).2.1, r30 b]
      sp := by rw [(hAR b).2.2.1, E.sp b]
      mem := rfl
      regs := fun j => rfl
      fl := fun _ hp => by cases hp
      vregs := rfl
      status := (hAR b).1
      dit := by rw [(hpost b).2.1, E.dit b]
      tp := rfl
      fpsr := rfl
      excl := rfl
      os := rfl
      code := Q772.code_of_loaded (hil b) }
  have hCt : (mallocCtxAddr + 0x0c#64).toNat + 4 < 2 ^ 64 := by decide
  refine setRun (mA := mA) (base := x) (req := p.req) (cnt := wo.st.mmapCounter) hU hlt hx0
    (fun h0 => by rw [h0] at hmA16; simp at hmA16)
    (fun b => by rw [hUw b 19#5 (by decide) (by decide)]; exact E.r19 b)
    (fun b => by rw [hUw b 20#5 (by decide) (by decide)]; exact E.r20 b)
    (fun b => by rw [hUw b 25#5 (by decide) (by decide)]; exact E.r25 b) hmAt (by omega) hrA
    (fun b i hi => hRrw b _ (hxi i (by omega))) (fun b => (hBU b).1.1.2.2.1)
    (fun a h1 h2 => hRnot a (by unfold InRange at *; omega) (Or.inr (Or.inl (hinMA a h1))))
    (fun a h1 h2 => (hMnimg a (hinMA a h1)).1 (ctxc_img h2))
    (fun a h1 h2 => E.nimg a (by unfold InRange at *; omega) (ctxc_img h2))
    (fun T4 M4 w4 hT4 h19' h21 h22 h23 hwo4 hWF hU16 hUb hU28 hcn' hU24 hU32 hMeq => ?_)
  -- the new group
  have hgrp : wo.st.groups = st.groups := by rw [hsame.1, seq_groups]
  have hmp0 : 0 < pageAlignUp (p.req + 20) / 4096 := Nat.pos_of_ne_zero (fun h => by rw [h] at hmp; omega)
  have P : P63 wo.st mA x (pageAlignUp (p.req + 20) / 4096) :=
    { hsi := hsi'
      init := (hgr false).2.2.2.2.2.2.1
      fl := hfl
      mp0 := hmp0
      b16 := E.x16
      bal := E.xal
      b48 := by rw [hmp]; exact hx48 }
  have hRin : ∀ b a, InRange x (pageAlignUp (p.req + 20)) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun b a hr => ⟨fun hl => (by
        have := (live_mapped (c.body b).2.2.2.1 hl).1; rw [hRun b a hr] at this; cases this),
      fun ho => (by have := (c.body b).2.2.2.2.2.2.1 a ho; rw [hRun b a hr] at this; cases this), E.nimg a hr⟩
  have X : ∀ b, FinH env p.L wo.st wo.rs mA x (pageAlignUp (p.req + 20) / 4096) (U b) (T4 b) := fun b =>
    { P := P
      hB := hBU b
      hp := fun a => by rw [(hT4 b).mem]; exact ⟨(hWF b).perm a, (hWF b).vm a⟩
      brk := by rw [(hT4 b).os]
      brkS := by rw [(hT4 b).os]
      hun := fun a ha => by rw [(hT4 b).mem]; exact (hWF b).rd a ha
      hcn := by rw [(hT4 b).mem]; exact hcn' b
      hm0 := hm0 b
      hm8 := hm8 b
      hm16 := by rw [(hT4 b).mem]; exact hU16 b
      hm24 := by rw [(hT4 b).mem]; exact hU24 b
      hm28 := by rw [(hT4 b).mem]; exact hU28 b
      hm32 := by rw [(hT4 b).mem, ← fl63_pack p.req hreq]; exact hU32 b
      hg0 := by rw [(hT4 b).mem]; exact hUb b
      hrw := fun i hi => hRrw b _ (hxi i (by omega))
      hz := fun i h8 hi => by
        rw [(hRU b _ (hxi i (by omega))).2.2]; exact (E.new b _ (hxi i (by omega))).2.2.1
      han := fun i hi => by
        rw [Q812X3.isAnon_congr (hRU b _ (hxi i (by omega))).2.1]; exact (E.new b _ (hxi i (by omega))).2.2.2
      hfr := fun a ha => by
        rw [hmp] at ha
        exact ⟨hRnot a ha, (hRin b a ha).2.1, (hRin b a ha).2.2⟩ }
  have hBT : ∀ b, MBody env p.L (ins63 wo.st mA x (pageAlignUp (p.req + 20) / 4096) 0#32) wo.rs [] (T4 b) :=
    fun b => mbody_fin (X b)
  -- the frame
  have hnm : ∀ b a, FW B a → ¬ MFp p.L (seqStep st) rs [] p.stackLo (T3 b) a := by
    intro b a ha
    rintro (⟨hr, -, -⟩ | hs | ⟨hn, -⟩ | hst | he)
    · rw [mreg_seq] at hr
      exact ((c.body b).2.1.1 a hr).2.2.1 (hSt b a (hFW b a ha)).1
    · exact (hSt b a (hFW b a ha)).2.1 (heapStatic_image hs)
    · have := (E.fwRw b a ha).1; rw [hn] at this; cases this
    · obtain ⟨c', hc, rfl⟩ := ha
      unfold stackBelow at hst; rw [E.sp b, toNat_add_ofNat _ _ (by omega)] at hst; omega
    · exact (hSt b a (hFW b a ha)).2.1 (errno_image he)
  have hnw : ∀ (b : Bool) a, FW B a → ¬ WrF mA x a := by
    intro b a ha
    rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h)
    · exact (hMnimg _ (hmeta (16 + j) (by omega))).2.1 (hSt b _ (hFW b _ ha)).1
    · have := isSome_of_rw (hSt b _ (hFW b _ ha)).2.2
      rw [hRun b _ (hxi j (by omega))] at this; cases this
    · exact (hSt b a (hFW b a ha)).2.1 (ctxc_img h)
  have hWFin : ∀ b a, WrF mA x a → HeapCallFp env p.L p.stackLo (s b) (fun _ => False) a := by
    intro b a hw
    rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
    · have m := hmeta (16 + j) (by omega)
      exact Or.inl ⟨(hMnimg _ m).2.2, (hMnimg _ m).2.1, (hMnimg _ m).1⟩
    · exact Or.inl (hRin b _ (hxi j (by omega)))
    · exact Or.inr (Or.inl (ctxc_static h))
  have hne26 : ∀ (j : BitVec 5) (n : Nat), n < 26 → 26 ≤ j.toNat → j ≠ BitVec.ofNat 5 n := by
    intro j n hn hj e; subst e; simp at hj; omega

  obtain ⟨lr0, lvl0, lvh0, lf0, lp0, lv0, lm0, lsp0, lpc0, ltp0, lfp0, ldit0, lex0, lst0, los0⟩ := c.low
  refine finishG c (E := U) (T := T4) (M := M4) (w := w4) (O := fun b => (U b).os)
    (st' := ins63 wo.st mA x (pageAlignUp (p.req + 20) / 4096) 1#32) (rs' := wo.rs)
    (gPos := wo.st.groups.length) (idx := 0)
    (g := g63 wo.st.nextGroupId mA x (pageAlignUp (p.req + 20) / 4096) 1#32)
    (fun b i h1 h2 => by rw [(hAR b).2.2.2.2 i h1 h2, E.vr b])
    (fun b => by rw [(hpost b).1.1, E.tp b]) lfp' lex'
    (fun b => by rw [hBd]; exact hT4 b)
    h19'
    (fun b => by
      rw [hwo4 b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hUw b 20#5 (by decide) (by decide)]
      exact E.r20 b)
    h21 h22 h23
    (fun b => by
      rw [hwo4 b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hUw b 24#5 (by decide) (by decide)]
      exact E.r24 b)
    (fun b j h1 h2 => by
      rw [hwo4 b j (hne26 j 0 (by omega) h1) (hne26 j 1 (by omega) h1) (hne26 j 2 (by omega) h1)
        (hne26 j 19 (by omega) h1) (hne26 j 21 (by omega) h1) (hne26 j 22 (by omega) h1)
        (hne26 j 23 (by omega) h1), hUw b j (by omega) (by omega)]
      exact E.rhi b j h1 h2)
    (fun h31 => by
      rw [hwo4 false 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hwo4 true 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact lr' 31#5 (by simp [mSecOut, Arm64Ct.Secrets.afterCall, qA, secA, h31]))
    (fun b i hi => by
      rw [hBd]
      exact Q772.read64_congr (P := FW B)
        (fun a ha => by
          rw [(hWF b).rd a (hnw b a ha), ((hP b).2.1 a (hnm b a ha)).2.2]; exact E.fwRd b a ha)
        (fa B i) (fun j hj => fa_inSet B i (by omega) j hj))
    (fun b c' hc => by
      rw [hBd]
      have hf : FW B (B + BitVec.ofNat 64 c') := ⟨c', hc, rfl⟩
      exact (hWF b).isRw (Q772.isRw_congr ⟨((hP b).2.1 _ (hnm b _ hf)).1, ((hP b).2.1 _ (hnm b _ hf)).2.1⟩
        (E.fwRw b _ hf)))
    (stateInv_ins P) (fun b => by rw [claim_ins]; exact hBT b)
    (fun b => ?_)
    (fun b => anl_vm (fun a => by rw [(hT4 b).mem]; exact (hWF b).vm a) rfl rfl (hanlU b))
    ins_get (Or.inr rfl) ⟨none, rfl⟩ (show (1#32 : BitVec 32).getLsbD 0 = true by decide)
    (by show p.req + 4 ≤ pageAlignUp (p.req + 20) / 4096 * 4096 - 16; omega)
    (mextra_ins (mx_groups hgrp c.mx) (net_groups hgrp c.net))
    (fun b _ i h1 h2 => by rw [← (hT4 b).mem]; exact (X b).zero (by omega) h2)
    (fun _ => rfl)
    (fun _ => by show pageAlignUp (p.req + 20) / 4096 * 4096 - (p.req + 20) < 4096; omega)
    (by show pageAlignUp (p.req + 20) / 4096 < 2 ^ 52; omega)
    (by show pageAlignUp (p.req + 20) / 4096 * 4096 - 16 < 2 ^ 60; omega)
    (by show pageAlignUp (p.req + 20) / 4096 * 4096 - 16 - 4 - p.req < 2 ^ 31; omega)
    (fun a => ⟨by rw [(hWF false).perm, (hWF true).perm]; exact lp' a,
      by rw [(hWF false).vm, (hWF true).vm]; exact lv' a⟩)
    ?_ los'
    (fun b => il_wr (s := U b) (s' := T4 b) (hil b) (by rw [(hT4 b).mem]; exact hWF b) (fun y hy => by
      rcases hy with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h
      · exact ⟨hrA b j hj, fun hg => (hMnimg _ (hmeta (16 + j) (by omega))).1 (got_img hg)⟩
      · exact ⟨hRrw b _ (hxi j (by omega)), fun hg => E.nimg _ (hxi j (by omega)) (got_img hg)⟩
      · obtain ⟨h1, h2⟩ := sub_of_inR h
        refine ⟨?_, ctxc_ngot h⟩
        rw [← h2]; exact ((hBU b).1.1.2.2.1 _ (by rw [len_leBytes32]; exact h1)).1))
    (fun b => envKept_trans
      ⟨E.tp b, fun a ha => E.old b a (fun hr => E.nimg a hr ha),
        fun a ha => E.oldRd b a (fun hr => E.nimg a hr (Q812W2.img_frozen ha))
          (fun hf => (hSt b a (hFW b a hf)).2.1 (Q812W2.img_frozen ha))
          (fun hw => (hSt b a (E.winRd b a hw)).2.1 (Q812W2.img_frozen ha)) (fun hs => seqB_nfrozen hs ha)⟩
      (envKept_trans (hpost b).1 ⟨(hT4 b).tp, fun a _ => by rw [(hT4 b).mem]; exact ⟨(hWF b).perm a, (hWF b).vm a⟩,
        fun a ha => by
          rw [(hT4 b).mem]
          refine (hWF b).rd a ?_
          rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | h)
          · exact (hMnimg _ (hmeta (16 + j) (by omega))).1 (Q812W2.img_frozen ha)
          · exact E.nimg _ (hxi j (by omega)) (Q812W2.img_frozen ha)
          · exact ctxc_nfrozen h ha⟩))
    (fun b => memFrame_trans
      (fun a ha => by
        have hnR : ¬ InRange x (pageAlignUp (p.req + 20)) a := fun hr => ha (Or.inl (hRin b a hr))
        exact ⟨(E.old b a hnR).1, (E.old b a hnR).2,
          E.oldRd b a hnR (fun hf => ha (Or.inr (Or.inr (Or.inl (hFW b a hf)))))
            (fun hw => ha (Or.inr (Or.inr (Or.inl (E.winRd b a hw))))) (fun hs => ha (Or.inr (Or.inl (seqB_static hs))))⟩)
      (memFrame_trans (mcallPost_memFrame (hP b) (E.body b) (fun a h => Or.inl h)
        (by rw [E.sp b]; exact Nat.le_of_lt (hlt b)))
        (fun a ha => by
          rw [(hT4 b).mem]
          exact ⟨(hWF b).perm a, (hWF b).vm a, (hWF b).rd a (fun hw => ha (hWFin b a hw))⟩)))
    (fun b => permKept_trans
      (fun a ha => by
        have hm : ((s b).mem.perm a).isSome := by
          rcases ha with ho | ⟨hl, -⟩
          · exact (c.body b).2.2.2.2.2.2.1 a ho
          · exact (live_mapped (c.body b).2.2.2.1 hl).1
        exact E.old b a (hmapS b a hm))
      (permKept_trans (mcallPost_permKept (hP b) (E.body b).2.2.2.1
        (fun a ha => c.oth b a (by unfold stackBelow at *; rw [E.sp b] at ha; have := hlt b; omega))
        (fun a h => by rcases h with h | h; exact Or.inl h; exact Or.inr h.1))
        (fun a _ => by rw [(hT4 b).mem]; exact ⟨(hWF b).perm a, (hWF b).vm a⟩)))
    (fun b => OsK.trans (by rw [E.os b]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (mcallPost_os (hP b)))
  · -- `MGrow` from the entry
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hgr b
    have hsm := seq_misc st
    refine ⟨?_, fun a ha => ?_, fun a ha => mreg_ins (g3 a (mreg_seq.2 ha)), ?_, ?_, fun h => ?_, g7, ?_⟩
    · show (T4 b).os.physMemAvail + _ = (s b).os.physMemAvail + _
      rw [(hT4 b).os, mPhys_ins, hmp]
      have := E.phys b
      unfold CpuState.physMemAvail at g1
      rw [E.os b, mPhys_seq] at g1
      dsimp only at g1
      omega
    · rw [(hT4 b).mem, (hWF b).perm] at ha
      rcases g2 a ha with h | h
      · by_cases hr : InRange x (pageAlignUp (p.req + 20)) a
        · right; exact mreg_new hmp0 (by rw [hmp]; exact hr)
        · left; rw [← (E.old b a hr).1]; exact h
      · right; exact mreg_ins h
    · rw [← hsm.1]; exact g4
    · rw [← hsm.1]; exact g5
    · have h' := g6 (by rw [hsm.1]; exact h)
      rw [hsm.1] at h'
      simp only [ins63, List.length_append, List.length_cons, List.length_nil] at h' ⊢
      omega
    · show wo.st.nextAllocId = _; rw [g8, hsm.2]
  · -- the secret memory
    rw [hMeq false, hMeq true]
    unfold setM
    have h0 : ML (heapSecOut p (s false)).mem (U false).mem (U true).mem := by
      intro a ha
      refine lm' a (fun h => ha ?_)
      simp only [mSecOut, Arm64Ct.Secrets.afterCall, qA, secA, heapSecOut] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · right; unfold stackBelow at *; rw [E.sp false] at h; have := hlt false; omega
    exact ((((((h0.sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _).sized _ _ _)
end
end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): the entry

`malloc_treach`: from the precondition of `minv_mallocImplZOk_nested_v3` to `mallocMain`, given the
size-class-63 continuation `BigAll` (requests above `131051`). `mallocImplZ_small` (the contract
with `p.req ≤ 131051` added to the precondition) is unconditional; `mallocImplZ_of_big` gives the
full contract from `BigAll`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

/-- The entry context from the precondition (the run-`false` invariant transferred to run
`true` by `l2_lowEq`). -/
theorem mcOf {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hpc : ∀ b, (s b).pc = 0x100c75c#64) (hrun : ∀ b, (s b).status = .Running)
    (hld : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
      (s b).regs.read 30 ∈ returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64] ∧
      ((MInv_v4 env p.L p.R p.b p.n p.t (s b) ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) (s b) ∧
          ∀ a, stackBelow p.stackLo (s b).sp a → env.others a) ∧
        (s b).regs.read 0 = BitVec.ofNat 64 p.req ∧
        1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
        mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t))
    (hlow : Arm64Ct.LowEq p.sec (s false) (s true)) :
    ∃ st rs, MC env p s st rs := by
  obtain ⟨⟨hmi, hsecm, hs0, hs30, -, -⟩, -, hr1, hrR, hcb, hcn, hct⟩ := (hpre false).2.2.2.2
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨x1, x2, x3, x4, x5⟩, hanl⟩ := hmi
  have hl2 : StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env p.L st rs [] (s false) ∧
      MAcct p.L p.R p.b p.n p.t st rs (s false) :=
    ⟨h1, h2, h3, ⟨h4, h5, h6, h7, h8, x1, x2, x3, x4, x5, flightOk_nil st, h10, h11⟩, h9⟩
  have hl2' := l2_lowEq hsecm hlow hl2
  have hanl' : ∀ b, AvailNotLazy (s b) st := fun b => by
    cases b
    · exact hanl
    · exact anl_vm (fun a => (hlow.2.2.2.2.2.1 a).symm) rfl rfl hanl
  have hb : ∀ b, MBody env p.L st rs [] (s b) ∧ MAcct p.L p.R p.b p.n p.t st rs (s b) := fun b => by
    cases b
    · exact ⟨hl2.2.2.2.1, hl2.2.2.2.2⟩
    · exact ⟨hl2'.2.2.2.1, hl2'.2.2.2.2⟩
  exact ⟨st, rs,
    { pc := hpc, run := hrun, ld := hld, eok := fun b => (hpre b).1, dit := fun b => (hpre b).2.1,
      al := fun b => (hpre b).2.2.1, ra := fun b => (hpre b).2.2.2.1,
      si := hl2.1, mx := hl2.2.1, net := hl2.2.2.1,
      body := fun b => (hb b).1, anl := hanl', acct := fun b => (hb b).2,
      secm := hsecm, sec0 := hs0, sec30 := hs30,
      stk := fun b => (hpre b).2.2.2.2.1.2.2.2.2.1,
      oth := fun b => (hpre b).2.2.2.2.1.2.2.2.2.2,
      h0 := fun b => (hpre b).2.2.2.2.2.1, r1 := hr1, rR := hrR, cb := hcb, cn := hcn, ct := hct,
      low := hlow }⟩

theorem malloc_treach (k : State → State) (hk : KernelOk k) (env : HeapEnv) (hbig : BigAll k env) :
    ∀ (p : HeapArgs) (s : Bool → State), (∀ b, (s b).pc = 0x100c75c#64) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64] ∧
        ((MInv_v4 env p.L p.R p.b p.n p.t (s b) ∧
            (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
            StackOk p.stackLo (heapStackNeed - 256) (s b) ∧
            ∀ a, stackBelow p.stackLo (s b).sp a → env.others a) ∧
          (s b).regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (QM env p s) := by
  intro p s hpc hrun hld _ hpre hlow
  obtain ⟨st, rs, c⟩ := mcOf hpc hrun hld hpre hlow
  exact mallocMain hk c (fun h => hbig p s st rs c h)

/-- The full contract `minv_mallocImplZOk_nested_v3` from the size-class-63 continuation. -/
theorem mallocImplZ_of_big (hB : ∀ k, KernelOk k → ∀ env, BigAll k env) :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInvZ_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) ptr p.req s) := by
  intro k hk env
  unfold Arm64Ct.CtCall
  exact Arm64Ct.ctCallOut_of_treach k (malloc_treach k hk env (hB k hk env))

end Q812CI

end
end

section
section
/-!
# q812 `__libc_malloc_impl` (Brief N): `ChachaPolyCt.minv_mallocImplZOk_nested_v4_dev`

The size-class-63 continuation (`big1`, `big2`) gives `BigAll`, and `mallocImplZ_of_big` the
contract.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812CI

theorem bigPath {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} {k : State → State} (hk : Arm64Ct.KernelOk k) (c : MC env p s st rs)
    (hbig : 131051 < p.req) : BigK k env p s := fun T hT =>
  big1 hk c hbig rfl hT (fun _ _ _ E => big2 hk c hbig rfl E)

theorem bigAll {k : State → State} (hk : Arm64Ct.KernelOk k) (env : HeapEnv) : BigAll k env :=
  fun _ _ _ _ c h => bigPath hk c h

end Q812CI

theorem ChachaPolyCt.minv_mallocImplZOk_nested_v4_dev :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInvZ_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) ptr p.req s) :=
  Q812CI.mallocImplZ_of_big (fun _ hk env => Q812CI.bigAll hk env)

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInvZ_v4 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) ptr p.req s) := by
  apply ChachaPolyCt.minv_mallocImplZOk_nested_v4_dev <;> assumption

end
