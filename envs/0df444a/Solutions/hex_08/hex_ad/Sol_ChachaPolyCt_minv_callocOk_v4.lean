-- Prove2me | solution 1 for ChachaPolyCt.minv_callocOk_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T02:45:09.289717+00:00
-- url     : https://prove2.me/submissions/09b691d5-2b12-4e5b-9825-94c6b268b0a6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_6d.hex_24.Thm_Arm64Ct_runTo_of_reaches
import Theorems.hex_c3.hex_18.Thm_Arm64Ct_runTo_stop
import Theorems.hex_5f.hex_84.Thm_Arm64Ct_lowEq_mono
import Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Theorems.hex_00.hex_d1.Thm_ChachaPolyCt_minv_mallocImplZOk_nested_v4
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

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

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

theorem Fr.rfl' (E : State) : Fr E E := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-- Two ranges, one inside `A` and one outside it, are apart. -/
theorem apart_set {A : BitVec 64 → Prop} {a x : BitVec 64} {n k : Nat} (ha : InSet A a n)
    (hx : ∀ i, i < k → ¬ A (x + BitVec.ofNat 64 i)) : Apart x k a n := by
  intro i hi
  unfold Off
  refine Nat.le_of_not_lt fun h => hx i hi ?_
  have := ha _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this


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

/-- Both runs enter a callee whose return address and stack pointer are those of the outer
call `s`: the callee's return is the outer call's return, and its nested run is the outer
call's. -/
theorem tail {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  have hex : ∀ b, ∃ U tr, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) U tr := fun b =>
    Arm64Ct.runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b)
      (hns b) (hpre b) (hpre b) (Arm64Ct.lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  have eC : ∀ b, Arm64Ct.CallStop (T b) = Arm64Ct.CallStop (s b) := by
    intro b; funext u; unfold Arm64Ct.CallStop; rw [h30 b, hsp b]
  have eN : ∀ b, Arm64Ct.NStop Outer (T b) = Arm64Ct.NStop Outer (s b) := by
    intro b; funext u; unfold Arm64Ct.NStop; rw [eC b, hsp b]
  refine ⟨trs, U, fun b => ?_, heq, h w U (fun b => ?_) (fun b => by cases b <;> assumption)
    hlowU (fun b => by cases b <;> assumption)⟩
  · have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b) (U b) (trs b) (rU b)
    show Arm64Ct.RunTo prog (Arm64Ct.NStop Outer (s b)) (T b) (U b) (trs b)
    rw [← eN b]; exact hn
  · rw [← eC b]; exact Arm64Ct.runTo_stop (rU b)

/-! ## Steps before the tail branch -/

theorem ncs {u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (u.regs.read 30).toNat < 0x100b300) (hpv : 0x100b300 ≤ pcv.toNat) :
    ¬ Arm64Ct.CallStop u u := by
  rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1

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

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp only [execInstPure, CpuState.setPC]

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

theorem x_ldp' (u : State) (d1 d2 : BitVec 5) (off v1 v2 : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hv1 : u.mem.read64 (u.sp + off) = v1) (hv2 : u.mem.read64 (u.sp + off + 8#64) = v2) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := (u.regs.write d1 v1).write d2 v2, pc := u.pc + 4#64 } := by
  rw [x_ldp u d1 d2 off hal hr1 hr2 h1 h2, hv1, hv2]

theorem x_ldpPost' (u : State) (off v1 v2 : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8)
    (hv1 : u.mem.read64 u.sp = v1) (hv2 : u.mem.read64 (u.sp + 8#64) = v2) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := (u.regs.write 29 v1).write 30 v2, sp := u.sp + off, pc := u.pc + 4#64 } := by
  rw [x_ldpPost u off hal hr1 hr2, hv1, hv2]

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

theorem rw_of {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {x : BitVec 64}
    {n : Nat} (h : Q772.InSet (stackBelow lo s.sp) x n) : Q772.RwN s.mem x n :=
  fun i hi => (hS.2.2 _ (h i hi)).1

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

theorem apartT {x a : BitVec 64} (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (hx : x.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64) : Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  rw [BitVec.toNat_sub, Q772.toNat_add_of x i (by omega)]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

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

theorem nns {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (t.regs.read 30).toNat < 0x100b238) (hpv : 0x100b238 ≤ pcv.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

abbrev TR (k : State → State) (s : Bool → State) (S : Bool → State) (Q : (Bool → State) → Prop) :
    Prop :=
  Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q

/-- One instruction, the same in both runs, with the next states given. -/
theorem cst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns (hg b).2.1 (hpc b) (hra b) hpv.1 (hsp b) hpv.2) hx he hc h

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-- `v` with register `d` set to `x`. -/
def upd (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = d then x else v j

/-! ## The leaf's states -/

structure RV (E u : State) (X : BitVec 64) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Option PState) : Prop where
  pc : u.pc = X
  fr : Q772.Fr E u
  mem : u.mem = E.mem
  rv : ∀ j ∈ dom, u.regs.read j = v j
  fl : ∀ p, ps = some p → u.pstate = p

theorem RV.good {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) (hc : Q772.Code E.mem)
    (hr : E.status = .Running) (hd : E.dit = true) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact hc, by rw [h.fr.status]; exact hr, by rw [h.fr.dit]; exact hd⟩

/-- Context of the leaf's run inside `calloc`: the entry states `E` are good, below the `calloc`
entry's stack pointer, inside a `calloc` call entered at `s`. -/
structure LC (s E : Bool → State) : Prop where
  code : ∀ b, Q772.Code (E b).mem
  run : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true
  ra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238
  sp : ∀ b, (E b).sp.toNat ≤ (s b).sp.toNat

theorem LC.good {s E S : Bool → State} (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (h : ∀ b, RV (E b) (S b) X v dom (ps b)) :
    Q772.Good S := fun b => (h b).good (c.code b) (c.run b) (c.dit b)

theorem LC.spS {s E S : Bool → State} (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (h : ∀ b, RV (E b) (S b) X v dom (ps b)) :
    ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [(h b).fr.sp]; exact c.sp b

/-- A register-only, flag-free, effect-free instruction writing `d ≤ 18` with `x`. -/
theorem stW {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (d : BitVec 5) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d x, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (ps b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 18 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((c.good hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  refine ⟨rfl, ?_, H.mem, fun j hj => ?_, fun p hp => H.fl p hp⟩
  · exact ⟨fun j hj => by
      show ((S b).regs.write d x).read j = _
      rw [rd_wr, if_neg (by rintro rfl; omega)]; exact H.fr.regs j hj,
      H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit, H.fr.excl, H.fr.os⟩
  · show ((S b).regs.write d x).read j = upd v d x j
    rw [rd_wr]; unfold upd
    split
    · rfl
    · rcases List.mem_cons.1 hj with h' | h'
      · contradiction
      · exact H.rv j h'

/-- A register-only, effect-free instruction writing `d ≤ 18` with `x` and the flags `p`. -/
theorem stWF {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (d : BitVec 5) (x : BitVec 64) (p : PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d x, pstate := p, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (some p)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 18 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((c.good hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  refine ⟨rfl, ?_, H.mem, fun j hj => ?_, fun p' hp => by cases hp; rfl⟩
  · exact ⟨fun j hj => by
      show ((S b).regs.write d x).read j = _
      rw [rd_wr, if_neg (by rintro rfl; omega)]; exact H.fr.regs j hj,
      H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit, H.fr.excl, H.fr.os⟩
  · show ((S b).regs.write d x).read j = upd v d x j
    rw [rd_wr]; unfold upd
    split
    · rfl
    · rcases List.mem_cons.1 hj with h' | h'
      · contradiction
      · exact H.rv j h'

/-- A compare (flags `p` only). -/
theorem stF {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (p : PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p, pc := X' })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' v dom (some p)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((c.good hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, ⟨H.fr.regs, H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit,
    H.fr.excl, H.fr.os⟩, H.mem, H.rv, fun p' hp => by cases hp; rfl⟩

/-- A branch to `Y` (registers and flags unchanged). -/
theorem stB {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (ps b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine cst X o i [] _ hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS) hx
    (fun b => Q812W2.e_nil _ _ _ ((c.good hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, ⟨H.fr.regs, H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit,
    H.fr.excl, H.fr.os⟩, H.mem, H.rv, H.fl⟩

/-- A load of `sz` bytes at `ea` into `d ≤ 18`, writing `x`. -/
theorem stL {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea x : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (E b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((E b).mem.readSized sz false ea) = x)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) X' (upd v d x) (d :: dom) (ps b)) →
      TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true)
    (hX' : X + 4#64 = X' := by decide)
    (hd : d.toNat ≤ 18 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hd' : (d == 31#5) = false := by
    have : d ≠ 31#5 := by rintro rfl; simp at hd
    simpa using this
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine cst X o _ [.memRead ea sz.bytes]
    (fun b => { S b with regs := (S b).regs.write d x, pc := X' }) hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => ?_) (fun b => ?_) (Q772.clean_read _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea x hd' (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, hX']
  · exact Q772.eff_ldr _ _ w sz _ addr ea ((c.good hS b).2.2) (hal _) (by rw [hea b]) (hrS b)
  · have H := hS b
    refine ⟨rfl, ?_, H.mem, fun j hj => ?_, H.fl⟩
    · exact ⟨fun j hj => by
        show ((S b).regs.write d x).read j = _
        rw [rd_wr, if_neg (by rintro rfl; omega)]; exact H.fr.regs j hj,
        H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit, H.fr.excl, H.fr.os⟩
    · show ((S b).regs.write d x).read j = upd v d x j
      rw [rd_wr]; unfold upd
      split
      · rfl
      · rcases List.mem_cons.1 hj with h' | h'
        · contradiction
        · exact H.rv j h'

end Q812C

namespace Q812C

theorem RV.rd {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) (j : BitVec 5) (hj : j ∈ dom) :
    u.regs.read j = v j := h.rv j hj

theorem RV.flg {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (h : RV E u X v dom (some p)) : u.pstate = p := h.fl p rfl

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

theorem fsub32_c (x y : BitVec 64) (hx : x.toNat < 2^32) (hy : y.toNat < 2^32) :
    (fsub32 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp
  omega


theorem c_gt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GT (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy, fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_ge32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GE (fsub32 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy]

theorem c_lt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LT (fsub32 x y) = decide (x.toNat < y.toNat) := by
  have := fsub32_ge x y hx hy
  simp only [ConditionHolds]
  revert this
  cases (fsub32 x y).n <;> cases (fsub32 x y).v <;> simp <;> omega

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_ne32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .NE (fsub32 x y) = decide (x.toNat ≠ y.toNat) := by
  simp only [ConditionHolds, fsub32_z x y hx hy]; simp

theorem c_ne64 (x y : BitVec 64) : ConditionHolds .NE (fsub64 x y) = decide (x ≠ y) := by
  simp only [ConditionHolds, fsub64_z]; simp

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

/-- A conditional branch, taken. -/
theorem stBt {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (hS : ∀ b, RV (E b) (S b) X v dom (some p))
    (o : Nat) (cond : CondCode) (off : BitVec 64) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hc : ConditionHolds cond p = true)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (some p)) → TR k s T Q)
    (hY : X + off = Y := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q :=
  stB c hS o (.bCond cond off) Y hdec
    (fun b => by
      simp only [execInstPure, (hS b).flg, hc, if_true, CpuState.setPC, (hS b).pc, hY])
    h ha ho h4 hpv (by simp)

/-- A conditional branch, not taken. -/
theorem stBn {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {p : PState} (hS : ∀ b, RV (E b) (S b) X v dom (some p))
    (o : Nat) (cond : CondCode) (off : BitVec 64) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hc : ConditionHolds cond p = false)
    (h : ∀ T : Bool → State, (∀ b, RV (E b) (T b) Y v dom (some p)) → TR k s T Q)
    (hY : X + 4#64 = Y := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q :=
  stB c hS o (.bCond cond off) Y hdec
    (fun b => by
      simp only [execInstPure, (hS b).flg, hc, Bool.false_eq_true, if_false,
        CpuState.advancePC, (hS b).pc, hY])
    h ha ho h4 hpv (by simp)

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

/-- The inputs of the leaf, the same in both runs. -/
structure AZ (m : Memory) (P M F K : BitVec 64) (hb : BitVec 8) (W F16 : BitVec 16) (F8 : BitVec 8)
    (AV FM : BitVec 32) (U : BitVec 16) : Prop where
  r4 : m.read8 (P + 0xfffffffffffffffc#64) = 0#8
  r3 : m.read8 (P + 0xfffffffffffffffd#64) = hb
  r2 : m.read16 (P + 0xfffffffffffffffe#64) = W
  rG : m.read64 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) = M
  rM16 : m.read64 (M + 0x10#64) = P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))
  rF8 : m.read8 (M + 0x20#64) = F8
  rAV : m.read32 (M + 0x18#64) = AV
  rFM : m.read32 (M + 0x1c#64) = FM
  rK1 : m.read64 (0x1011000#64 + 0x218#64) = K
  rK2 : m.read64 ((M &&& 0xfffffffffffff000#64) + 0#64) = K
  rF16 : m.read16 (M + 0x20#64) = F16
  rF : m.read64 (M + 0x20#64) = F
  c4 : m.canRead (P + 0xfffffffffffffffc#64) 1 = true
  c3 : m.canRead (P + 0xfffffffffffffffd#64) 1 = true
  c2 : m.canRead (P + 0xfffffffffffffffe#64) 2 = true
  cG : m.canRead (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) 8 = true
  cM16 : m.canRead (M + 0x10#64) 8 = true
  cF8 : m.canRead (M + 0x20#64) 1 = true
  cAV : m.canRead (M + 0x18#64) 4 = true
  cFM : m.canRead (M + 0x1c#64) 4 = true
  cK1 : m.canRead (0x1011000#64 + 0x218#64) 8 = true
  cK2 : m.canRead ((M &&& 0xfffffffffffff000#64) + 0#64) 8 = true
  cF16 : m.canRead (M + 0x20#64) 2 = true
  cF : m.canRead (M + 0x20#64) 8 = true


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v2 (W : BitVec 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 W <<< 4) = BitVec.ofNat 64 (16 * W.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := W.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem v3 (W : BitVec 16) :
    (AddWithCarry64 (18446744073709551600#64)
      (~~~BitVec.signExtend 64 (BitVec.ofNat 32 (16 * W.toNat))) true).fst
      = 18446744073709551600#64 - BitVec.ofNat 64 (16 * W.toNat) := by
  have := W.isLt
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · unfold AddWithCarry64
    simp
    bv_omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem lsb_shr (AV : BitVec 32) (i : Nat) (hi : i < 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> i))).getLsbD 0
      = AV.getLsbD i := by
  simp [BitVec.getLsbD_setWidth]
  omega

/-- The leaf's result. -/
def azRes (F16 : BitVec 16) (F8 : BitVec 8) (F : BitVec 64) (U : BitVec 16) : BitVec 64 :=
  if F16.toNat / 64 % 64 = 63 ∨ (F16.toNat / 64 % 64 ≤ 47 ∧ F8.toNat % 32 = 0 ∧
      0 < F.toNat / 4096 ∧ F.toNat / 4096 * 4096 - 16 < U.toNat * 16) then 1#64 else 0#64

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem RV.restrict {E u : State} {X : BitVec 64} {v v' : BitVec 5 → BitVec 64}
    {dom dom' : List (BitVec 5)} {ps : Option PState} (h : RV E u X v dom ps)
    (hd : ∀ j ∈ dom', j ∈ dom ∧ v j = v' j) : RV E u X v' dom' none :=
  ⟨h.pc, h.fr, h.mem, fun j hj => by rw [h.rv j (hd j hj).1, (hd j hj).2], fun _ hp => by cases hp⟩

theorem and4032 (n : Nat) : n &&& 4032 = (n / 64 % 64) * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (64 : Nat) = 2^6 by rfl, Nat.testBit_mul_two_pow]
  by_cases h : 6 ≤ i
  · have e : (4032 : Nat).testBit i = decide (i < 12) := by
      rcases Nat.lt_or_ge i 12 with h' | h'
      · have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [decide_eq_false (Nat.not_lt.mpr h')]
        apply Nat.testBit_lt_two_pow
        calc 4032 < 2 ^ 12 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h'
    rw [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [h, decide_true, Bool.true_and]
    rw [show i - 6 + 6 = i by omega]
    by_cases h2 : i < 12
    · simp [h2, show i - 6 < 6 by omega]
    · simp [h2, show ¬ i - 6 < 6 by omega]
  · have e : (4032 : Nat).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [e, h]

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

theorem awc_m1 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).fst = x - 1#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega
theorem sbfm_small (n : Nat) (h : n < 2^31) :
    (BitVec.ofNat 64 n &&& 4294967295#64 |||
        (if (BitVec.ofNat 64 n)[31] = true then 18446744073709551615#64 else 0#64) &&&
          18446744069414584320#64) = BitVec.ofNat 64 n := by
  have h31 : (BitVec.ofNat 64 n)[31] = false := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp
    exact Nat.testBit_lt_two_pow (by omega)
  rw [h31]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  rw [show (4294967295 : Nat) = 2^32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem mul_small (a : Nat) (U : BitVec 16) (h : a * U.toNat < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a * BitVec.setWidth 32 U) = BitVec.ofNat 64 (a * U.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := U.isLt
  simp [BitVec.toNat_mul]
  generalize a * U.toNat = x at *; omega
theorem add_small (p : Nat) (U : BitVec 16) (h : U.toNat + p < 2^32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 U + BitVec.ofNat 32 p) = BitVec.ofNat 64 (U.toNat + p) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]; omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem ofNat_sub1 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2^64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem se16 (W : BitVec 16) : BitVec.signExtend 64 (BitVec.setWidth 32 W) = BitVec.setWidth 64 W := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.msb_eq_decide]; simp; have := W.isLt; omega

theorem azRet {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hT : ∀ b, RV (E b) (T b) 0x100ccec#64 v dom (ps b)) {r : BitVec 64} (h0 : 0#5 ∈ dom)
    (hr : v 0#5 = r) (h30 : ∀ b, (E b).regs.read 30 = 0x100b2e8#64)
    (H : ∀ T : Bool → State, (∀ b, RV (E b) (T b) 0x100b2e8#64 (fun _ => r) [0#5] none) →
      TR k s T Q) : TR k s T Q :=
  stB c hT 0xbcec (.ret (.gpr 30#5)) 0x100b2e8#64 rfl
    (fun b => by simp [(hT b).fr.regs 30#5 (by decide), (hT b).pc]; exact h30 b)
    (fun T hT => H T (fun b => (hT b).restrict (fun j hj => by
      simp at hj; subst hj; exact ⟨h0, hr⟩)))

/-- The registers live at `0x100cc9c` on the small-class path. -/
def vB (F : BitVec 64) (F8 : BitVec 8) (sc : Nat) : BitVec 5 → BitVec 64 := fun j =>
  if j = 1#5 then F else if j = 3#5 then 0x1000000#64 else if j = 5#5 then BitVec.setWidth 64 F8
  else BitVec.ofNat 64 sc

theorem azB {k : State → State} {s E T : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {F : BitVec 64} {F16 : BitVec 16} {F8 : BitVec 8} {U : BitVec 16}
    (hsc : F16.toNat / 64 % 64 ≤ 47)
    (hT : ∀ b, RV (E b) (T b) 0x100cc9c#64 (vB F F8 (F16.toNat / 64 % 64)) [1#5, 3#5, 5#5, 6#5] none)
    (hU : ∀ b, (E b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (E b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    (h30 : ∀ b, (E b).regs.read 30 = 0x100b2e8#64)
    (H : ∀ T : Bool → State, (∀ b, RV (E b) (T b) 0x100b2e8#64 (fun _ => azRes F16 F8 F U) [0#5] none) →
      TR k s T Q) :
    TR k s T Q := by
  refine stW c hT 0xbc9c 0x100cca0#64 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x4d8#12 false) 3#5
    0x10004d8#64 rfl (fun b => by simp [(hT b).rd, (hT b).pc, vB]; rfl) (fun T hT => ?_)
  refine stF c hT 0xbca0 0x100cca4#64 (.logicalImm .W64 .ANDS .xzr (.gpr 5#5) 0x1f#64)
    (flog (BitVec.setWidth 64 F8 &&& 0x1f#64)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, flog, vB, upd]) (fun T hT => ?_)
  refine stW c hT 0xbca4 0x100cca8#64 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0000#16 0) 0#5 0#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stL c hT 0xbca8 0x100ccac#64 .W32 .H16 2#5 (.RegOffset (.gpr 3#5) (.gpr 6#5) .UXTX 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) _ rfl
    (fun b => by
      simp [(hT b).rd, vB, upd]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hU b).2)
    (fun b => by simp [(hU b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbcac 0x100ccb0#64 (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 60 15) 2#5
    (BitVec.ofNat 64 (U.toNat * 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).rd, (hT b).pc, upd]; congr 1
      have e : U.toNat &&& 65535 = U.toNat := by
        rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt U.isLt
      have e0 : U.toNat % 18446744073709551616 = U.toNat := Nat.mod_eq_of_lt (by have := U.isLt; omega)
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq, e0, e])
    (fun T hT => ?_)
  by_cases h8 : F8.toNat % 32 = 0
  · refine stBn c hT 0xbcb0 .NE 0x3c#64 0x100ccb4#64 rfl
      (by rw [c_ne_log, v1, h8]; rfl) (fun T hT => ?_)
    refine stF c hT 0xbcb4 0x100ccb8#64 (.logicalImm .W64 .ANDS .xzr (.gpr 1#5) 0xfffffffffffff000#64)
      (flog (F &&& 0xfffffffffffff000#64)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, flog, vB, upd]) (fun T hT => ?_)
    have hpg := toNat_page F
    by_cases hm : F.toNat / 4096 = 0
    · refine stBt c hT 0xbcb8 .EQ 0x34#64 0x100ccec#64 rfl
        (by rw [c_eq_log]; simp only [decide_eq_true_eq]; apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm])
        (fun T hT => ?_)
      exact azRet c hT (by simp) (by simp [upd, azRes]; omega) h30 H
    · refine stBn c hT 0xbcb8 .EQ 0x34#64 0x100ccbc#64 rfl
        (by rw [c_eq_log]; simp only [decide_eq_false_iff_not]; intro h0; rw [h0] at hpg; simp at hpg; omega)
        (fun T hT => ?_)
      refine stW c hT 0xbcbc 0x100ccc0#64 (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64) 1#5
        (F &&& 0xfffffffffffff000#64) rfl (fun b => by simp [(hT b).rd, (hT b).pc, vB, upd]) (fun T hT => ?_)
      refine stW c hT 0xbcc0 0x100ccc4#64 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 0x010#12 false) 1#5
        (BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16)) rfl
        (fun b => by
          simp [(hT b).rd, (hT b).pc, upd, awc_m16]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, BitVec.toNat_and, and_page _ F.isLt]; have := F.isLt; omega)
        (fun T hT => ?_)
      refine stF c hT 0xbcc4 0x100ccc8#64 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0)
        (fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16)) (BitVec.ofNat 64 (U.toNat * 16))) rfl
        (fun b => by simp [(hT b).rd, (hT b).pc, fsub64, upd]) (fun T hT => ?_)
      refine stW c hT 0xbcc8 0x100cccc#64 (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .CS) 0#5
        (if F.toNat / 4096 * 4096 - 16 < U.toNat * 16 then 1#64 else 0#64) rfl
        (fun b => by
          simp [(hT b).rd, (hT b).pc, (hT b).flg]
          rw [fsub64_c]; congr 1
          have h1 : (BitVec.ofNat 64 (F.toNat / 4096 * 4096 - 16)).toNat = F.toNat / 4096 * 4096 - 16 := by
            simp; have := F.isLt; omega
          have h2 : (BitVec.ofNat 64 (U.toNat * 16)).toNat = U.toNat * 16 := by
            simp; have := U.isLt; omega
          rw [h1, h2]
          by_cases h : F.toNat / 4096 * 4096 - 16 < U.toNat * 16
          · rw [if_neg (by simp; omega), if_pos h]; rfl
          · rw [if_pos (by simp; omega), if_neg h]; rfl) (fun T hT => ?_)
      refine stB c hT 0xbccc (.b 0x20#64) 0x100ccec#64 rfl
        (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
      exact azRet c hT (by simp) (by
        simp only [upd, azRes, if_true]; split <;> split <;> first | rfl | (exfalso; omega)) h30 H
  · refine stBt c hT 0xbcb0 .NE 0x3c#64 0x100ccec#64 rfl
      (by
        rw [c_ne_log, v1]; simp only [decide_eq_true_eq]; intro h; apply h8
        have := congrArg BitVec.toNat h; simp at this; omega) (fun T hT => ?_)
    exact azRet c hT (by simp) (by simp [upd, azRes]; omega) h30 H

theorem az_run {k : State → State} {s E : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {AV FM : BitVec 32} {U : BitVec 16}
    (hE : ∀ b, RV (E b) (E b) 0x100cbb4#64 (fun _ => P) [0#5] none)
    (hA : ∀ b, AZ (E b).mem P M F K hb W F16 F8 AV FM U)
    (hP : P &&& 0xf#64 = 0#64)
    (hli : hb.toNat % 32 ≤ F8.toNat % 32)
    (hav : AV.getLsbD (hb.toNat % 32) = false) (hfm : FM.getLsbD (hb.toNat % 32) = false)
    (hF8 : F8.toNat = F.toNat % 256) (hF16 : F16.toNat = F.toNat % 65536)
    (hsc : F16.toNat / 64 % 64 ≤ 47 ∨ F16.toNat / 64 % 64 = 63)
    (hA63 : F16.toNat / 64 % 64 = 63 → 0 < F.toNat / 4096 ∧ W.toNat + 1 ≤ F.toNat / 4096 * 256)
    (hB : F16.toNat / 64 % 64 ≤ 47 →
      (∀ b, (E b).mem.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (E b).mem.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true) ∧
      1 ≤ U.toNat ∧ U.toNat ≤ 8191 ∧ (hb.toNat % 32) * U.toNat ≤ W.toNat ∧
      W.toNat < (hb.toNat % 32) * U.toNat + U.toNat ∧
      (0 < F.toNat / 4096 → W.toNat + 1 ≤ F.toNat / 4096 * 256))
    (h30 : ∀ b, (E b).regs.read 30 = 0x100b2e8#64)
    (H : ∀ T : Bool → State, (∀ b, RV (E b) (T b) 0x100b2e8#64 (fun _ => azRes F16 F8 F U) [0#5] none) →
      TR k s T Q) :
    TR k s E Q := by
  refine stWF c hE 0xbbb4 0x100cbb8#64 (.logicalImm .W64 .ANDS (.gpr 4#5) (.gpr 0#5) 0xf#64) 4#5 _ _ rfl
    (fun b => by simp [(hE b).rd, (hE b).pc]; exact ⟨rfl, rfl⟩) (fun T hT => ?_)
  refine stB c hT 0xbbb8 (.bCond .NE 0x54#64) 0x100cbbc#64 rfl
    (fun b => by simp [(hT b).flg, (hT b).pc, hP]) (fun T hT => ?_)
  refine stL c hT 0xbbbc 0x100cbc0#64 .W32 .B8 3#5 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).c4) (fun b => by simp [(hA b).r4]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbbc0 0x100cbc4#64 .W32 .B8 1#5 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).c3) (fun b => by simp [(hA b).r3]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbbc4 0x100cbc8#64 .W32 .H16 2#5 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).c2) (fun b => by simp [(hA b).r2]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbbc8 0x100cbcc#64 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x0000001f0000001f#64) 1#5
    (BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [v1]) (fun T hT => ?_)
  refine stB c hT 0xbbcc (.cbz .W32 false (.gpr 3#5) 0x20#64) 0x100cbec#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbbec 0x100cbf0#64 (.bitfield .W32 .UBFM (.gpr 3#5) (.gpr 2#5) 28 27) 3#5
    (BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; rw [v2]) (fun T hT => ?_)
  refine stW c hT 0xbbf0 0x100cbf4#64 (.moveWide .W64 .MOVN (.gpr 4#5) 0xf#16 0) 4#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stW c hT 0xbbf4 0x100cbf8#64 (.addSubExt .W64 .SUB (.gpr 3#5) (.gpr 4#5) (.gpr 3#5) .SXTW 0) 3#5
    (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [v3]) (fun T hT => ?_)
  refine stW c hT 0xbbf8 0x100cbfc#64 (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 3#5) .LSL 0) 4#5
    (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, Q812W2.addWC_add]) (fun T hT => ?_)
  refine stL c hT 0xbbfc 0x100cc00#64 .W64 .X64 0#5 (.RegOffset (.gpr 0#5) (.gpr 3#5) .UXTX 0) _ M rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cG) (fun b => by simp [(hA b).rG]) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbc00 0x100cc04#64 .W64 .X64 3#5 (.Offset (.gpr 0#5) 0x10#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cM16) (fun b => by simp [(hA b).rM16]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbc04 0x100cc08#64 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0)
    (fsub64 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)))
      (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)))) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stB c hT 0xbc08 (.bCond .EQ 0x10#64) 0x100cc18#64 rfl
    (fun b => by simp [(hT b).flg, (hT b).pc, fsub64_z]) (fun T hT => ?_)
  refine stL c hT 0xbc18 0x100cc1c#64 .W32 .B8 5#5 (.Offset (.gpr 0#5) 0x20#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cF8) (fun b => by simp [(hA b).rF8]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbc1c 0x100cc20#64 (.logicalImm .W32 .AND (.gpr 3#5) (.gpr 5#5) 0x0000001f0000001f#64) 3#5
    (BitVec.ofNat 64 (F8.toNat % 32)) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rw [v1]) (fun T hT => ?_)
  refine stF c hT 0xbc20 0x100cc24#64 (.addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 3#5) .LSL 0)
    (fsub32 (BitVec.ofNat 64 (hb.toNat % 32)) (BitVec.ofNat 64 (F8.toNat % 32))) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bi : (BitVec.ofNat 64 (hb.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have bl : (BitVec.ofNat 64 (F8.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  refine stBn c hT 0xbc24 .GT 0xffffffffffffffe8#64 0x100cc28#64 rfl
    (by rw [c_gt32 _ _ bi bl]; simp; omega) (fun T hT => ?_)
  refine stL c hT 0xbc28 0x100cc2c#64 .W32 .W32 3#5 (.Offset (.gpr 0#5) 0x18#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cAV) (fun b => by simp [(hA b).rAV]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbc2c 0x100cc30#64 (.dataProc2 .W32 .LSRV (.gpr 3#5) (.gpr 3#5) (.gpr 1#5)) 3#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  have hi32 : hb.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  refine stB c hT 0xbc30 (.tbz .W32 true (.gpr 3#5) 0 0xffffffffffffffdc#64) 0x100cc34#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, lsb_shr _ _ hi32, hav]) (fun T hT => ?_)
  refine stL c hT 0xbc34 0x100cc38#64 .W32 .W32 3#5 (.Offset (.gpr 0#5) 0x1c#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cFM) (fun b => by simp [(hA b).rFM]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbc38 0x100cc3c#64 (.dataProc2 .W32 .LSRV (.gpr 3#5) (.gpr 3#5) (.gpr 1#5)) 3#5 _ rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]; rfl) (fun T hT => ?_)
  refine stB c hT 0xbc3c (.tbz .W32 true (.gpr 3#5) 0 0xffffffffffffffd0#64) 0x100cc40#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, lsb_shr _ _ hi32, hfm]) (fun T hT => ?_)
  refine stW c hT 0xbc40 0x100cc44#64 (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 0#5) 0xfffffffffffff000#64) 3#5
    (M &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stW c hT 0xbc44 0x100cc48#64 (.adr true (.gpr 4#5) 0x5000#64) 4#5 0x1011000#64 rfl
    (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
  refine stL c hT 0xbc48 0x100cc4c#64 .W64 .X64 4#5 (.Offset (.gpr 4#5) 0x218#64) _ K rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cK1) (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK1) (fun T hT => ?_) (fun _ => rfl)
  refine stL c hT 0xbc4c 0x100cc50#64 .W64 .X64 3#5 (.Offset (.gpr 3#5) 0#64) _ K rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cK2) (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK2) (fun T hT => ?_) (fun _ => rfl)
  refine stF c hT 0xbc50 0x100cc54#64 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 4#5) .LSL 0)
    (fsub64 K K) rfl (fun b => by simp [(hT b).rd, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine stBn c hT 0xbc54 .NE 0xffffffffffffffb8#64 0x100cc58#64 rfl
    (by rw [c_ne64]; simp) (fun T hT => ?_)
  refine stL c hT 0xbc58 0x100cc5c#64 .W32 .H16 3#5 (.Offset (.gpr 0#5) 0x20#64) _ _ rfl
    (fun b => by simp [(hT b).rd]) (fun b => (hA b).cF16) (fun b => by simp [(hA b).rF16]; rfl) (fun T hT => ?_) (fun _ => rfl)
  refine stW c hT 0xbc5c 0x100cc60#64 (.bitfield .W64 .UBFM (.gpr 4#5) (.gpr 3#5) 6 11) 4#5
    (BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; rw [v_sc]) (fun T hT => ?_)
  refine stF c hT 0xbc60 0x100cc64#64 (.addSubImm .W32 .SUBS .xzr (.gpr 4#5) 0x2f#12 false)
    (fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) 47#64) rfl
    (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bsc : (BitVec.ofNat 64 (F16.toNat / 64 % 64)).toNat < 2 ^ 31 := by simp; omega
  have b47 : (47#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  rcases hsc with hsc | hsc
  · -- size class ≤ 47
    obtain ⟨hU, hU1, hU2, hW1, hW2, hmp⟩ := hB hsc
    refine stBn c hT 0xbc64 .HI 0x6c#64 0x100cc68#64 rfl
      (by rw [c_hi32 _ _ bsc b47]; simp; omega) (fun T hT => ?_)
    have hi31 : hb.toNat % 32 ≤ 31 := by omega
    refine stW c hT 0xbc68 0x100cc6c#64 (.adr true (.gpr 3#5) 0xffffffffffff4000#64) 3#5 0x1000000#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine stW c hT 0xbc6c 0x100cc70#64 (.addSubImm .W64 .ADD (.gpr 7#5) (.gpr 3#5) 0x4d8#12 false) 7#5
      0x10004d8#64 rfl (fun b => by simp [(hT b).rd, (hT b).pc, upd]; rfl) (fun T hT => ?_)
    refine stW c hT 0xbc70 0x100cc74#64 (.bitfield .W64 .SBFM (.gpr 6#5) (.gpr 4#5) 0 31) 6#5
      (BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).rd, (hT b).pc, upd]; rw [sbfm_small _ (by omega)])
      (fun T hT => ?_)
    refine stL c hT 0xbc74 0x100cc78#64 .W32 .H16 4#5 (.RegOffset (.gpr 7#5) (.gpr 4#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) _ rfl
      (fun b => by
        simp [(hT b).rd, upd]; rw [se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hU b).2)
      (fun b => by simp [(hU b).1]; rfl) (fun T hT => ?_) (fun _ => rfl)
    refine stW c hT 0xbc78 0x100cc7c#64 (.dataProc3 .W32 .MADD (.gpr 1#5) (.gpr 1#5) (.gpr 4#5) .xzr) 1#5
      (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, upd]
        rw [mul_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbc7c 0x100cc80#64 (.addSubShift .W32 .SUBS .xzr (.gpr 2#5) (.gpr 1#5) .LSL 0)
      (fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32, upd]) (fun T hT => ?_)
    have bW : (BitVec.setWidth 64 W).toNat < 2 ^ 31 := by simp; have := W.isLt; omega
    have bI : (BitVec.ofNat 64 (hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have bI2 : (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)).toNat < 2 ^ 31 := by
      simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine stBn c hT 0xbc80 .LT 0xffffffffffffff8c#64 0x100cc84#64 rfl
      (by rw [c_lt32 _ _ bW bI]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine stW c hT 0xbc84 0x100cc88#64 (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 4#5) (.gpr 1#5) .LSL 0) 1#5
      (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, upd, awc32_add]
        rw [add_small _ _ (by have := Nat.mul_le_mul hi31 hU2; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbc88 0x100cc8c#64 (.addSubShift .W32 .SUBS .xzr (.gpr 2#5) (.gpr 1#5) .LSL 0)
      (fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (U.toNat + hb.toNat % 32 * U.toNat))) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32, upd]) (fun T hT => ?_)
    refine stBn c hT 0xbc8c .GE 0xffffffffffffff80#64 0x100cc90#64 rfl
      (by rw [c_ge32 _ _ bW bI2]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine stL c hT 0xbc90 0x100cc94#64 .W64 .X64 1#5 (.Offset (.gpr 0#5) 0x20#64) _ F rfl
      (fun b => by simp [(hT b).rd, upd]) (fun b => (hA b).cF) (fun b => by simp [(hA b).rF]) (fun T hT => ?_) (fun _ => rfl)
    refine stF c hT 0xbc94 0x100cc98#64 (.logicalImm .W64 .ANDS .xzr (.gpr 1#5) 0xfffffffffffff000#64)
      (flog (F &&& 0xfffffffffffff000#64)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, flog, upd]) (fun T hT => ?_)
    have hpg := toNat_page F
    by_cases hm : F.toNat / 4096 = 0
    · refine stBn c hT 0xbc98 .NE 0x58#64 0x100cc9c#64 rfl
        (by
          rw [c_ne_log]; simp only [decide_eq_false_iff_not, ne_eq, Decidable.not_not]
          apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm])
        (fun T hT => ?_)
      exact azB c hsc (fun b => (hT b).restrict (fun j hj => by
        simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> simp [upd, vB])) hU h30 H
    · refine stBt c hT 0xbc98 .NE 0x58#64 0x100ccf0#64 rfl
        (by rw [c_ne_log]; simp only [decide_eq_true_eq]; intro h0; rw [h0] at hpg; simp at hpg; omega)
        (fun T hT => ?_)
      refine stW c hT 0xbcf0 0x100ccf4#64 (.logicalImm .W64 .AND (.gpr 0#5) (.gpr 1#5) 0xfffffffffffff000#64) 0#5
        (F &&& 0xfffffffffffff000#64) rfl (fun b => by simp [(hT b).rd, (hT b).pc, upd]) (fun T hT => ?_)
      refine stW c hT 0xbcf4 0x100ccf8#64 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 4 63) 0#5
        (BitVec.ofNat 64 (F.toNat / 4096 * 256)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).rd, (hT b).pc, upd]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, and_page _ F.isLt]
          have := F.isLt; omega) (fun T hT => ?_)
      refine stW c hT 0xbcf8 0x100ccfc#64 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0#5
        (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) rfl
        (fun b => by
          simp [(hT b).rd, (hT b).pc, awc_m1, upd]
          rw [ofNat_sub1 _ (by omega) (by have := F.isLt; omega)]) (fun T hT => ?_)
      refine stF c hT 0xbcfc 0x100cd00#64 (.addSubExt .W64 .SUBS .xzr (.gpr 0#5) (.gpr 2#5) .SXTW 0)
        (fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) (BitVec.setWidth 64 W)) rfl
        (fun b => by simp [(hT b).rd, (hT b).pc, fsub64, se16, upd]) (fun T hT => ?_)
      refine stBn c hT 0xbd00 .CC 0xffffffffffffff0c#64 0x100cd04#64 rfl
        (by
          rw [c_cc64]; simp; have := W.isLt; have := F.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
      refine stB c hT 0xbd04 (.b 0xffffffffffffff98#64) 0x100cc9c#64 rfl
        (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
      exact azB c hsc (fun b => (hT b).restrict (fun j hj => by
        simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> simp [upd, vB])) hU h30 H
  · -- size class 63
    obtain ⟨hmp, hW⟩ := hA63 hsc
    refine stBt c hT 0xbc64 .HI 0x6c#64 0x100ccd0#64 rfl
      (by rw [c_hi32 _ _ bsc b47]; simp; omega) (fun T hT => ?_)
    refine stW c hT 0xbcd0 0x100ccd4#64 (.logicalImm .W32 .AND (.gpr 3#5) (.gpr 3#5) 0x00000fc000000fc0#64) 3#5
      4032#64 rfl (fun b => by
        simp [(hT b).rd, (hT b).pc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and, and4032]; omega) (fun T hT => ?_)
    refine stF c hT 0xbcd4 0x100ccd8#64 (.addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0xfc0#12 false)
      (fsub32 4032#64 4032#64) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub32]) (fun T hT => ?_)
    refine stBn c hT 0xbcd8 .NE 0xffffffffffffff34#64 0x100ccdc#64 rfl
      (by rw [c_ne32 _ _ (by decide) (by decide)]; simp) (fun T hT => ?_)
    refine stL c hT 0xbcdc 0x100cce0#64 .W64 .X64 0#5 (.Offset (.gpr 0#5) 0x20#64) _ F rfl
      (fun b => by simp [(hT b).rd]) (fun b => (hA b).cF) (fun b => by simp [(hA b).rF]) (fun T hT => ?_) (fun _ => rfl)
    refine stF c hT 0xbce0 0x100cce4#64 (.logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0xfffffffffffff000#64)
      (flog (F &&& 0xfffffffffffff000#64)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, flog]) (fun T hT => ?_)
    have hpg := toNat_page F
    refine stBt c hT 0xbce4 .NE 0x24#64 0x100cd08#64 rfl
      (by rw [c_ne_log]; simp only [decide_eq_true_eq]; intro h0; rw [h0] at hpg; simp at hpg; omega)
      (fun T hT => ?_)
    refine stW c hT 0xbd08 0x100cd0c#64 (.logicalImm .W64 .AND (.gpr 0#5) (.gpr 0#5) 0xfffffffffffff000#64) 0#5
      (F &&& 0xfffffffffffff000#64) rfl (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine stW c hT 0xbd0c 0x100cd10#64 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 4 63) 0#5
      (BitVec.ofNat 64 (F.toNat / 4096 * 256)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).rd, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, and_page _ F.isLt]
        have := F.isLt; omega) (fun T hT => ?_)
    refine stW c hT 0xbd10 0x100cd14#64 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0#5
      (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) rfl
      (fun b => by
        simp [(hT b).rd, (hT b).pc, awc_m1]
        rw [ofNat_sub1 _ (by omega) (by have := F.isLt; omega)]) (fun T hT => ?_)
    refine stF c hT 0xbd14 0x100cd18#64 (.addSubExt .W64 .SUBS .xzr (.gpr 0#5) (.gpr 2#5) .SXTW 0)
      (fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) (BitVec.setWidth 64 W)) rfl
      (fun b => by simp [(hT b).rd, (hT b).pc, fsub64, se16]) (fun T hT => ?_)
    refine stBt c hT 0xbd18 .CS 0xffffffffffffffd0#64 0x100cce8#64 rfl
      (by
        rw [c_cs64]; simp; have := W.isLt; have := F.isLt
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega) (fun T hT => ?_)
    refine stW c hT 0xbce8 0x100ccec#64 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0) 0#5 1#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T hT => ?_)
    refine stB c hT 0xbcec (.ret (.gpr 30#5)) 0x100b2e8#64 rfl
      (fun b => by simp [(hT b).fr.regs 30#5 (by decide), (hT b).pc]; exact h30 b)
      (fun T hT => ?_)
    exact H T (fun b => (hT b).restrict (fun j hj => by
      simp at hj; subst hj; simp [upd, azRes, hsc]))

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

theorem si_ids {st : MallocngState} (hsi : StateInv st) : (st.groups.map GroupDesc.groupId).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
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

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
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

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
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

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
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

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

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

theorem le16 (v : BitVec 16) : v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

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

theorem bytesAt_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (j : Nat) : BytesAt m (a + BitVec.ofNat 64 j) (bs.drop j) := by
  intro i hi
  rw [add_ofNat_add]
  simp only [List.length_drop] at hi
  have := h (j + i) (by omega)
  rw [List.getElem_drop]; exact this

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

theorem u16_read {m : Memory} {a : BitVec 64} {v : BitVec 16} (h : BytesAt m a (leBytes16 v)) :
    m.read16 a = v ∧ m.canRead a 2 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (Nat.le_refl _))⟩
  unfold Mem.read16
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le16 v

theorem u8_read {m : Memory} {a : BitVec 64} {v : BitVec 8} {bs : List (BitVec 8)}
    (h : BytesAt m a (v :: bs)) : m.read8 a = v ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 1 (by simp))⟩
  have := (h 0 (by simp)).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  exact this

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

theorem units_big : ∀ sc, sc < 48 → 28 ≤ sc → 292 ≤ sizeClassUnits sc := by
  decide

theorem units_27 : sizeClassUnits 27 = 255 := by decide

/-! ## Facts of a group -/

theorem si_trim {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28⟩ := hsi
  exact h28.2.2.1

theorem si_ma {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := hsi
  exact h18

theorem stride_mod (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

/-- The inputs of the leaf and the facts it needs, for a user block of `g`. -/
structure AZF (m : Memory) (st : MallocngState) (g : GroupDesc) (idx req off : Nat) : Prop where
  az : AZ m (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) g.metaAddr
    (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) st.secret
    (ibHdrByte idx ((g.stride - 4) - (16 * off + req)))
    (BitVec.ofNat 16 (idx * (g.stride / 16) + off))
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 8 8 ++
      (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 8)
    g.availMask g.freedMask (BitVec.ofNat 16 (sizeClassUnits g.sc))
  pTo : (g.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
    g.groupAddr.toNat + (16 + idx * g.stride + 16 * off)
  fl : (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).toNat =
    g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096

theorem hdr_at {m : Memory} {g : GroupDesc} {idx aid req off : Nat}
    (h : SlotRep m g (.userAlloc aid req off) idx) :
    BytesAt m (g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64)
      (0#8 :: ibHdrByte idx ((g.stride - 4) - (16 * off + req)) ::
        leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16) + off))) := by
  have hp := h.1
  unfold SlotPrefixRep at hp
  split at hp
  · rename_i h0
    subst h0
    rw [show g.slotAddr idx + BitVec.ofNat 64 (16 * 0) = g.slotAddr idx by simp]
    exact hp
  · exact hp.2

theorem a_fc (P : BitVec 64) : P + 0xfffffffffffffffc#64 = P - 4#64 := by bv_omega
theorem a_fd (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 4#64 + BitVec.ofNat 64 1 := by bv_omega
theorem a_fe (P : BitVec 64) : P + 0xfffffffffffffffe#64 = P - 4#64 + BitVec.ofNat 64 2 := by bv_omega

theorem azf_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) : AZF s.mem st g idx req off := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hma, k, hk, hM⟩, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17,
    _⟩ := hwf
  obtain ⟨gPrev, gNext, gMem, gAv, gFm, gFl, gGrp, _, _, _, gSlots, _⟩ := hrep.2.2.2.1 g hg
  have hsr := gSlots idx hidx
  rw [hs] at hsr
  have hH := hdr_at hsr
  have hmaR := hrep.2.1 ma hma
  have hmaI := si_ma hsi ma hma
  have hctx := hrep.1.1
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  -- the offset in units
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hW : idx * (g.stride / 16) + off < 65536 := by
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      have := Nat.mul_le_mul_right g.stride (show g.lastIdx + 1 ≤ g.lastIdx + 1 from Nat.le_refl _)
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  have hWn : (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat = idx * (g.stride / 16) + off := by
    simp; omega
  have hGa : g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (BitVec.ofNat 16 (idx * (g.stride / 16) + off)).toNat))
      = g.groupAddr := by
    rw [hWn]
    apply BitVec.eq_of_toNat_eq
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    have hb := F.bound
    have hf := F.fp
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
    simp only [BitVec.toNat_ofNat]
    generalize idx * (g.stride / 16) = t at *
    omega
  -- the `meta_area` page
  have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
    unfold META_AREA_NSLOTS at hmaI
    omega
  obtain ⟨rG, cG⟩ := u64_read gGrp
  obtain ⟨rM, cM⟩ := u64_read gMem
  obtain ⟨rAV, cAV⟩ := u32_read gAv
  obtain ⟨rFM, cFM⟩ := u32_read gFm
  obtain ⟨rF, cF⟩ := u64_read gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := u64_low gFl
  obtain ⟨rK, cK⟩ := u64_read hctx
  obtain ⟨rK2, cK2⟩ := u64_read hmaR.2.1
  obtain ⟨r4, c4⟩ := u8_read hH
  obtain ⟨r3, c3⟩ := u8_read (bytesAt_drop hH 1)
  obtain ⟨r2, c2⟩ := u16_read (bytesAt_drop hH 2)
  have eK : (0x1011000#64 + 0x218#64 : BitVec 64) = mallocCtxAddr := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hP, ?_⟩
  · rw [a_fc]; exact r4
  · rw [a_fd]; exact r3
  · rw [a_fe]; exact r2
  · rw [hGa]; exact rG
  · rw [hGa]; exact rM
  · exact rF8
  · exact rAV
  · exact rFM
  · rw [eK]; exact rK
  · rw [hMb, BitVec.add_zero]; exact rK2
  · exact rF16
  · exact rF
  · rw [a_fc]; exact c4
  · rw [a_fd]; exact c3
  · rw [a_fe]; exact c2
  · rw [hGa]; exact cG
  · exact cM
  · exact cF8
  · exact cAV
  · exact cFM
  · rw [eK]; exact cK
  · rw [hMb, BitVec.add_zero]; exact cK2
  · exact cF16
  · exact cF
  · rw [hfr]
    apply toNat_pack
    by_cases h0 : 0 < g.mapPages
    · have := F.bound; unfold fpLen at this; simp only [h0, if_true] at this; omega
    · omega

/-! ## The leaf's numeric hypotheses and its result -/

def zF (g : GroupDesc) : BitVec 64 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
def zHb (g : GroupDesc) (idx req off : Nat) : BitVec 8 := ibHdrByte idx ((g.stride - 4) - (16 * off + req))
def zW (g : GroupDesc) (idx off : Nat) : BitVec 16 := BitVec.ofNat 16 (idx * (g.stride / 16) + off)
def zF16 (g : GroupDesc) : BitVec 16 := (zF g).extractLsb' 8 8 ++ (zF g).extractLsb' 0 8
def zF8 (g : GroupDesc) : BitVec 8 := (zF g).extractLsb' 0 8
def zU (g : GroupDesc) : BitVec 16 := BitVec.ofNat 16 (sizeClassUnits g.sc)

theorem hb_mod (idx r : Nat) : (ibHdrByte idx r).toNat % 32 = idx % 32 := by
  unfold ibHdrByte
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-- The leaf's hypotheses for a user block of `g` (beyond `AZ` and the table reads). -/
structure AZN (g : GroupDesc) (idx req off : Nat) (P : BitVec 64) : Prop where
  hP : P &&& 0xf#64 = 0#64
  hli : (zHb g idx req off).toNat % 32 ≤ (zF8 g).toNat % 32
  hav : g.availMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hfm : g.freedMask.getLsbD ((zHb g idx req off).toNat % 32) = false
  hF8 : (zF8 g).toNat = (zF g).toNat % 256
  hF16 : (zF16 g).toNat = (zF g).toNat % 65536
  hsc : (zF16 g).toNat / 64 % 64 ≤ 47 ∨ (zF16 g).toNat / 64 % 64 = 63
  hA63 : (zF16 g).toNat / 64 % 64 = 63 → 0 < (zF g).toNat / 4096 ∧
    (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256
  hB : (zF16 g).toNat / 64 % 64 ≤ 47 →
    1 ≤ (zU g).toNat ∧ (zU g).toNat ≤ 8191 ∧
    ((zHb g idx req off).toNat % 32) * (zU g).toNat ≤ (zW g idx off).toNat ∧
    (zW g idx off).toNat < ((zHb g idx req off).toNat % 32) * (zU g).toNat + (zU g).toNat ∧
    (0 < (zF g).toNat / 4096 → (zW g idx off).toNat + 1 ≤ (zF g).toNat / 4096 * 256)
  sc : (zF16 g).toNat / 64 % 64 = g.sc
  res : azRes (zF16 g) (zF8 g) (zF g) (zU g) = 1#64 → g.sc = MMAP_SC ∨ TrimmedGroup g

theorem azn_of {s : State} {st : MallocngState} (hsi : StateInv st) (hrep : MRep s st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    AZN g idx req off (g.slotAddr idx + BitVec.ofNat 64 (16 * off)) := by
  have A := azf_of hsi hrep hg hidx hs
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hoff255 : off ≤ 255 := hsl.2.2.1
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hfl : (zF g).toNat = g.lastIdx % 32 + 32 + g.sc % 64 * 64 + g.mapPages * 4096 := A.fl
  have hhb : (zHb g idx req off).toNat % 32 = idx := by
    unfold zHb; rw [hb_mod]; omega
  have hF16 : (zF16 g).toNat = (zF g).toNat % 65536 := f16_toNat _
  have hF8 : (zF8 g).toNat = (zF g).toNat % 256 := by
    unfold zF8; simp [BitVec.extractLsb'_toNat]
  have hscv : g.sc % 64 = g.sc := by rcases h9 with h | h <;> unfold MMAP_SC at * <;> omega
  have hsc : (zF16 g).toNat / 64 % 64 = g.sc := by rw [hF16, hfl]; omega
  have hmp : (zF g).toNat / 4096 = g.mapPages := by rw [hfl]; omega
  have hli8 : (zF8 g).toNat % 32 = g.lastIdx := by rw [hF8, hfl]; omega
  have hU : (zU g).toNat = sizeClassUnits g.sc := by
    unfold zU; simp; rcases h9 with h | h
    · have := (units_le _ h).2; omega
    · unfold MMAP_SC at h; rw [h]; decide
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  -- `W + 1 ≤ mapPages * 256` for a group with its own mapping
  have hWmp : 0 < g.mapPages → (zW g idx off).toNat + 1 ≤ g.mapPages * 256 := by
    intro h0
    have h12' := (h12 h0).2.2.2.1
    have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
    have := Nat.mul_le_mul_right g.stride (show idx + 1 ≤ g.lastIdx + 1 by omega)
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    rw [hWn]
    rw [Nat.add_mul, Nat.one_mul] at this
    generalize idx * (g.stride / 16) = t at *
    omega
  refine ⟨?_, ?_, ?_, ?_, hF8, hF16, ?_, ?_, ?_, hsc, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, A.pTo]
    simp only [BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    omega
  · rw [hhb, hli8]; exact hidxl
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.1
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.2
  · rw [hsc]; rcases h9 with h | h
    · left; omega
    · right; unfold MMAP_SC at h; exact h
  · intro h63
    rw [hsc] at h63
    have := h10 h63
    rw [hmp]
    exact ⟨this.2.1, hWmp this.2.1⟩
  · intro h47
    rw [hsc] at h47
    rw [hU, hhb, hWn, hmp]
    have hu := units_le _ (show g.sc < 48 by omega)
    refine ⟨hu.1, hu.2, ?_, ?_, fun h0 => by rw [← hWn]; exact hWmp h0⟩
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have : idx = 0 := by omega
        subst this; simp
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
    · by_cases hc : g.lastIdx = 0 ∧ 0 < g.mapPages
      · have hst : g.stride = g.mapPages * 4096 - 16 := by
          unfold GroupDesc.stride groupStride
          rw [if_pos (show g.sc < 48 by omega), if_pos (by simp [hc.1, hc.2])]
        have hi0 : idx = 0 := by omega
        subst hi0
        simp only [Nat.zero_mul, Nat.zero_add]
        rcases si_trim hsi g hg (by omega) hc.1 hc.2 with h28 | ⟨h27, h1⟩
        · have := units_big _ (by omega) h28; omega
        · rw [h27, units_27]; rw [hst, h1] at hoff; omega
      · have hst : g.stride = sizeClassUnits g.sc * 16 := by
          unfold GroupDesc.stride groupStride sizeClassStride UNIT
          rw [if_pos (show g.sc < 48 by omega), if_neg (by simpa using hc)]
        rw [hst] at hoff
        rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
  · intro hr
    unfold azRes at hr
    split at hr
    · rename_i hc
      rw [hsc, hli8, hmp, hU] at hc
      rcases hc with hc | ⟨h47, hl0, hm0, hlt⟩
      · left; exact hc
      · right
        refine ⟨by omega, hl0, hm0, ?_⟩
        unfold sizeClassStride UNIT; omega
    · cases hr

/-! ## The leaf's reads in two memories that agree on them -/

theorem canRead_congr {m m' : Memory} (hp : ∀ a, m'.perm a = m.perm a)
    (hv : ∀ a, m'.vmMeta a = m.vmMeta a) : ∀ n a, m'.canRead a n = m.canRead a n := by
  have k1 : ∀ n a, m'.allPerm (·.r) a n = m.allPerm (·.r) a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allPerm; rw [hp a, ih]
  have k2 : ∀ n a, m'.allMetaReadable a n = m.allMetaReadable a n := by
    intro n; induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; unfold Mem.allMetaReadable; rw [metaReadable_eq (hv a), ih]
  intro n a
  unfold Mem.canRead; rw [k1, k2]

theorem rd64_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 8 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem rd32_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 4 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem rd16_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 2 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read16 x = m.read16 x := by
  unfold Mem.read16
  rw [h 0 (by decide), h 1 (by decide)]

theorem rd8_congr {m m' : Memory} {x : BitVec 64}
    (h : ∀ i, i < 1 → m'.read8 (x + BitVec.ofNat 64 i) = m.read8 (x + BitVec.ofNat 64 i)) :
    m'.read8 x = m.read8 x := by
  have := h 0 (by decide); simpa using this

/-- The bytes the leaf reads (the table aside). -/
def RS (P W M : BitVec 64) (a : BitVec 64) : Prop :=
  (∃ i, i < 4 ∧ a = P - 4#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = P + (0xfffffffffffffff0#64 - W) + BitVec.ofNat 64 i) ∨
  (∃ i, i < 24 ∧ a = M + 0x10#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = 0x1011218#64 + BitVec.ofNat 64 i) ∨
  (∃ i, i < 8 ∧ a = (M &&& 0xfffffffffffff000#64) + BitVec.ofNat 64 i)

theorem AZ.transfer {m m' : Memory} {P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16}
    {F8 : BitVec 8} {AV FM : BitVec 32} {U : BitVec 16} (h : AZ m P M F K hb W F16 F8 AV FM U)
    (hp : ∀ a, m'.perm a = m.perm a) (hv : ∀ a, m'.vmMeta a = m.vmMeta a)
    (hr : ∀ a, RS P (BitVec.ofNat 64 (16 * W.toNat)) M a → m'.read8 a = m.read8 a) :
    AZ m' P M F K hb W F16 F8 AV FM U := by
  have cr := canRead_congr hp hv
  have hP : ∀ i, i < 4 → ∀ x, x = P - 4#64 + BitVec.ofNat 64 i → m'.read8 x = m.read8 x :=
    fun i hi x hx => hr x (Or.inl ⟨i, hi, hx⟩)
  have hG : ∀ i, i < 8 → m'.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) = m.read8 (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) +
      BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hM : ∀ j, ∀ i, j + i < 24 → m'.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) =
      m.read8 (M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i) := by
    intro j i hi
    have e : M + BitVec.ofNat 64 (0x10 + j) + BitVec.ofNat 64 i = M + 0x10#64 + BitVec.ofNat 64 (j + i) := by
      rw [add_ofNat_add, add_ofNat_add]; rw [Nat.add_assoc]
    rw [e]; exact hr _ (Or.inr (Or.inr (Or.inl ⟨j + i, hi, rfl⟩)))
  have hK : ∀ i, i < 8 → m'.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) =
      m.read8 (0x1011000#64 + 0x218#64 + BitVec.ofNat 64 i) :=
    fun i hi => hr _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
  have hK2 : ∀ i, i < 8 → m'.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) =
      m.read8 ((M &&& 0xfffffffffffff000#64) + 0#64 + BitVec.ofNat 64 i) := by
    intro i hi; rw [BitVec.add_zero]
    exact hr _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
  have e10 : M + 0x10#64 = M + BitVec.ofNat 64 (0x10 + 0) := rfl
  have e18 : M + 0x18#64 = M + BitVec.ofNat 64 (0x10 + 8) := rfl
  have e1c : M + 0x1c#64 = M + BitVec.ofNat 64 (0x10 + 12) := rfl
  have e20 : M + 0x20#64 = M + BitVec.ofNat 64 (0x10 + 16) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 0 (by decide) _ (by rw [a_fc]; simp)]; exact h.r4
  · rw [hP 1 (by decide) _ (a_fd P)]; exact h.r3
  · rw [rd16_congr (fun i hi => hP (2 + i) (by omega) _ (by rw [a_fe, add_ofNat_add]))]; exact h.r2
  · rw [rd64_congr hG]; exact h.rG
  · rw [e10, rd64_congr (fun i hi => hM 0 i (by omega))]; rw [← e10]; exact h.rM16
  · rw [e20, rd8_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF8
  · rw [e18, rd32_congr (fun i hi => hM 8 i (by omega))]; rw [← e18]; exact h.rAV
  · rw [e1c, rd32_congr (fun i hi => hM 12 i (by omega))]; rw [← e1c]; exact h.rFM
  · rw [rd64_congr hK]; exact h.rK1
  · rw [rd64_congr hK2]; exact h.rK2
  · rw [e20, rd16_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF16
  · rw [e20, rd64_congr (fun i hi => hM 16 i (by omega))]; rw [← e20]; exact h.rF
  all_goals rw [cr]
  · exact h.c4
  · exact h.c3
  · exact h.c2
  · exact h.cG
  · exact h.cM16
  · exact h.cF8
  · exact h.cAV
  · exact h.cFM
  · exact h.cK1
  · exact h.cK2
  · exact h.cF16
  · exact h.cF

/-! ## The leaf's reads are the allocator's or the image's -/

theorem ga_eq {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {idx : Nat} (hidx : idx < g.slots.length) {aid req off : Nat}
    (hs : g.slots[idx] = .userAlloc aid req off) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (zW g idx off).toNat)) = g.groupAddr := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := hwf
  have hsm := stride_mod g
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hq : g.stride = 16 * (g.stride / 16) := by omega
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have e : idx * g.stride = 16 * (idx * (g.stride / 16)) := by
    rw [hq, Nat.mul_left_comm]; simp
  have hWn : (zW g idx off).toNat = idx * (g.stride / 16) + off := by
    unfold zW; simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · have : idx = 0 := by omega
      subst this; simp; have := hsl.2.2.1; omega
  rw [hWn]
  apply BitVec.eq_of_toNat_eq
  have hb := F.bound
  have hf := F.fp
  have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
  rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
  simp only [BitVec.toNat_ofNat]
  generalize idx * (g.stride / 16) = t at *
  omega

theorem rs_pub {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hidx : idx < g.slots.length)
    {aid req off : Nat} (hs : g.slots[idx] = .userAlloc aid req off) :
    ∀ a, RS (g.slotAddr idx + BitVec.ofNat 64 (16 * off))
      (BitVec.ofNat 64 (16 * (zW g idx off).toNat)) g.metaAddr a →
      (¬ InLive L a ∧ ¬ env.others a) ∨ InImage a := by
  have hwf := si_wf hsi g hg
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hmaM, k, hk, hM⟩, _⟩ := hwf
  have hmaI := si_ma hsi ma hmaM
  have hoff : 16 * off + req + 4 ≤ g.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hg hidx off (by omega)
  have hidxl : idx ≤ g.lastIdx := by have := F.len; omega
  have hga := ga_eq hsi hg hidx hs
  have hoth : ∀ a, InMRegion st rs a → ¬ env.others a := fun a h => (hsep.1 a h).2.2.1
  -- a byte of the group's footprint outside every slot interior
  have hfp : ∀ y, y < fpLen g → NIX g y → ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧
      ¬ env.others (g.groupAddr + BitVec.ofNat 64 y) := by
    intro y hy hn
    have := frame_noLive hsi hsep habs hg hy hn
    exact ⟨this.1, hoth _ (Or.inl this.2)⟩
  have hma : ∀ j, j < 40 → InMetaArea st (g.metaAddr + BitVec.ofNat 64 j) := by
    intro j hj
    refine ⟨ma, hmaM, ?_⟩
    unfold PURE_USER_VA_LIMIT META_AREA_NSLOTS at hmaI
    unfold InRange
    rw [hM, add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hmeta : ∀ j, j < 40 → ¬ InLive L (g.metaAddr + BitVec.ofNat 64 j) ∧
      ¬ env.others (g.metaAddr + BitVec.ofNat 64 j) := fun j hj =>
    ⟨meta_noLive hsi hsep habs (hma j hj), hoth _ (Or.inr (Or.inl (hma j hj)))⟩
  intro a ha
  rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · -- the slot header
    left
    have e : g.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64 + BitVec.ofNat 64 i =
        g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off - 4 + i) := by
      apply BitVec.eq_of_toNat_eq
      have := F.bound; have := F.fp
      have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      rw [toNat_add_ofNat g.groupAddr _ (by omega), BitVec.toNat_add, BitVec.toNat_sub, hP]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [e]
    refine hfp _ ?_ ?_
    · have := F.fp; have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by omega)
      omega
    · intro k' hk' o r hsk hin
      have hb := F.slot k' hk' o r hsk
      rcases Nat.lt_trichotomy k' idx with hlt | heq | hgt
      · have := mul_succ_le (S := g.stride) hlt; omega
      · subst heq
        rw [hs] at hsk
        simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hsk
        omega
      · have := mul_succ_le (S := g.stride) hgt; omega
  · -- the group's `meta` pointer
    left
    rw [hga]
    exact hfp i (by have := F.fp; omega) (nix_lt12 (by omega))
  · -- the `meta`
    left
    rw [add_ofNat_add]
    exact hmeta (0x10 + i) (by omega)
  · -- the context's secret
    right
    unfold InImage InRange
    simp [BitVec.toNat_add]; omega
  · -- the `meta_area` check word
    left
    have hMb : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_page, hM, toNat_add_ofNat _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
      unfold META_AREA_NSLOTS at hmaI
      omega
    rw [hMb]
    have hin : InMetaArea st (ma.base + BitVec.ofNat 64 i) := by
      refine ⟨ma, hmaM, ?_⟩
      unfold PURE_USER_VA_LIMIT at hmaI
      unfold InRange
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    exact ⟨meta_noLive hsi hsep habs hin, hoth _ (Or.inr (Or.inl hin))⟩

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the states inside `calloc`'s frame

`CI env p s u sv`: the state `u` runs inside the frame `calloc` (entered at `s`) pushed: the saved
`x29, x30, x19, x20` (and `x21` once saved, `sv`) at the frame's base `Bc s`, the other callee-saved
registers kept, memory changed only in the call's footprint, permissions of `others` and the live
blocks kept, the environment kept. Steps that only write `x0`–`x18` (`RV`) keep it, and so do writes
of `x19`, `x20` (and `x21` once saved).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Return sites -/

theorem callocSites_eq :
    returnSites callocAddr = [0x1004d9c#64, 0x1004f14#64, 0x1004ff0#64, 0x10067f0#64] := by
  decide +kernel

theorem callocSites_lt : ∀ r ∈ returnSites callocAddr, r.toNat < 0x100b238 := by
  rw [callocSites_eq]; intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem memset_tail : ∀ r ∈ returnSites callocAddr, r ∈ returnSites memsetAddr := by
  rw [callocSites_eq]; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

theorem memset_site : (0x100b294#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel

theorem malloc_site : (0x100b25c#64 : BitVec 64) ∈ returnSites mallocAddr := by decide +kernel

/-! ## The frame -/

/-- The base of `calloc`'s frame. -/
def Bc (s : State) : BitVec 64 := s.sp + 0xffffffffffffffd0#64

/-- The secrets inside `calloc` (and at its return): `heapSecOut`. -/
abbrev Sx (p : HeapArgs) (s : State) : Secrets := heapSecOut p s

structure CI (env : HeapEnv) (p : HeapArgs) (s u : State) (sv : Prop) : Prop where
  run : u.status = .Running
  dit : u.dit = true
  ld : ImageLoaded u
  eok : EnvOk u
  ek : EnvKept s u
  sp : u.sp = Bc s
  spn : (Bc s).toNat + 0x30 = s.sp.toNat
  m29 : u.mem.read64 (Bc s) = s.regs.read 29
  m30 : u.mem.read64 (Bc s + 8#64) = s.regs.read 30
  m19 : u.mem.read64 (Bc s + 0x10#64) = s.regs.read 19
  m20 : u.mem.read64 (Bc s + 0x18#64) = s.regs.read 20
  m21 : sv → u.mem.read64 (Bc s + 0x20#64) = s.regs.read 21
  r21 : ¬ sv → u.regs.read 21 = s.regs.read 21
  rcs : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → u.regs.read i = s.regs.read i
  r29 : u.regs.read 29 = Bc s
  vl : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (u.vregs.read i).extractLsb' 0 64 = (s.vregs.read i).extractLsb' 0 64
  mf : MemFrame (HeapCallFp env p.L p.stackLo s (fun _ => False)) s u
  pk : PermKept (fun a => env.others a ∨ (InLive p.L a ∧ ¬ False)) s u
  os : u.os.brkStart = s.os.brkStart ∧ u.os.fs = s.os.fs ∧ u.os.trace = s.os.trace ∧
    u.os.sigActions = s.os.sigActions ∧ u.os.sigAltStack = s.os.sigAltStack ∧
    u.os.sigMask = s.os.sigMask ∧ u.os.sigPending = s.os.sigPending

theorem imageLoaded_mem {u u' : State} (h : u'.mem = u.mem) (hl : ImageLoaded u) :
    ImageLoaded u' := by
  unfold ImageLoaded at *; rw [h]; exact hl

theorem envOk_mem {u u' : State} (hm : u'.mem = u.mem) (ht : u'.tpidrEl0 = u.tpidrEl0)
    (h : EnvOk u) : EnvOk u' := by
  unfold EnvOk at *; rw [hm, ht]; exact h

theorem envKept_mem {s u u' : State} (hm : u'.mem = u.mem) (ht : u'.tpidrEl0 = u.tpidrEl0)
    (h : EnvKept s u) : EnvKept s u' := by
  unfold EnvKept at *; rw [hm, ht]; exact h

/-- Same memory, stack pointer, status, DIT, thread pointer, vector registers, OS state and
registers from `x22` on. -/
theorem CI.same {env : HeapEnv} {p : HeapArgs} {s u u' : State} {sv : Prop} (h : CI env p s u sv)
    (hm : u'.mem = u.mem) (hsp : u'.sp = u.sp) (hst : u'.status = u.status) (hd : u'.dit = u.dit)
    (ht : u'.tpidrEl0 = u.tpidrEl0) (hv : u'.vregs = u.vregs) (ho : u'.os = u.os)
    (hr : ∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat ≤ 29 → (i.toNat = 21 → ¬ sv) →
      u'.regs.read i = u.regs.read i) :
    CI env p s u' sv := by
  refine ⟨by rw [hst]; exact h.run, by rw [hd]; exact h.dit, imageLoaded_mem hm h.ld,
    envOk_mem hm ht h.eok, envKept_mem hm ht h.ek, by rw [hsp]; exact h.sp, h.spn,
    by rw [hm]; exact h.m29, by rw [hm]; exact h.m30, by rw [hm]; exact h.m19,
    by rw [hm]; exact h.m20, fun hs => by rw [hm]; exact h.m21 hs,
    fun hs => by rw [hr 21 (by decide) (by decide) (fun _ => hs)]; exact h.r21 hs,
    fun i h1 h2 => by rw [hr i (by omega) (by omega) (by omega)]; exact h.rcs i h1 h2,
    by rw [hr 29 (by decide) (by decide) (fun h => absurd h (by decide))]; exact h.r29,
    fun i h1 h2 => by rw [hv]; exact h.vl i h1 h2, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [hm]; exact h.mf a ha
  · rw [hm]; exact h.pk a ha
  · rw [ho]; exact h.os

theorem CI.rv {env : HeapEnv} {p : HeapArgs} {s E u : State} {sv : Prop} (h : CI env p s E sv)
    {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Option PState}
    (hr : RV E u X v dom ps) : CI env p s u sv :=
  h.same hr.mem hr.fr.sp hr.fr.status hr.fr.dit hr.fr.tp hr.fr.vregs hr.fr.os
    (fun i h1 _ _ => hr.fr.regs i (by omega))

/-! ## Low equivalence inside the frame -/

theorem lowEq_rv {p : HeapArgs} {s : State} {E u : Bool → State} {X : BitVec 64}
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hl : Arm64Ct.LowEq (Sx p s) (E false) (E true)) (hr : ∀ b, RV (E b) (u b) X v dom (ps b))
    (h0 : 0#5 ∈ dom) : Arm64Ct.LowEq (Sx p s) (u false) (u true) := by
  obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, hsp0, hpc0, htp0, hfp0, hd0, he0, hs0, ho0⟩ := hl
  have F := fun b => (hr b).fr
  have M := fun b => (hr b).mem
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hf => absurd trivial hf,
    fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi' : ¬ ((p.sec.regs i) ∨ (i.toNat ≤ 18 ∧ ¬ i = 0#5)) := hi
    by_cases h18 : i.toNat ≤ 18
    · have : i = 0#5 := Classical.byContradiction fun hne => hi' (Or.inr ⟨h18, hne⟩)
      subst this
      rw [(hr false).rv _ h0, (hr true).rv _ h0]
    · rw [(F false).regs i (by omega), (F true).regs i (by omega)]; exact hr0 i hi
  · rw [(F false).vregs, (F true).vregs]; exact hv0 i hi
  · rw [(F false).vregs, (F true).vregs]; exact hh0 i hi
  · rw [M false, M true]; exact hp0 a
  · rw [M false, M true]; exact hm0 a
  · rw [M false, M true]; exact hb0 a ha
  · rw [(F false).sp, (F true).sp]; exact hsp0
  · rw [(hr false).pc, (hr true).pc]
  · rw [(F false).tp, (F true).tp]; exact htp0
  · rw [(F false).fpsr, (F true).fpsr]; exact hfp0
  · rw [(F false).dit, (F true).dit]; exact hd0
  · rw [(F false).excl, (F true).excl]; exact he0
  · rw [(F false).status, (F true).status]; exact hs0
  · rw [(F false).os, (F true).os]; exact ho0

theorem lowEq_wr {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (d : BitVec 5)
    (x X' : BitVec 64) :
    Arm64Ct.LowEq S { u₁ with regs := u₁.regs.write d x, pc := X' }
      { u₂ with regs := u₂.regs.write d x, pc := X' } := by
  obtain ⟨hr0, rest⟩ := hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := rest
  refine ⟨fun i hi => ?_, a1, a2, a3, a4, a5, a6, a7, rfl, a9⟩
  show (u₁.regs.write d x).read i = (u₂.regs.write d x).read i
  rw [rd_wr, rd_wr]
  split
  · rfl
  · exact hr0 i hi

/-! ## Re-basing a register-only run -/

theorem RV.rebase {E u : State} {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (h : RV E u X v dom ps) (d : BitVec 5) (x X' : BitVec 64) :
    RV { u with regs := u.regs.write d x, pc := X' } { u with regs := u.regs.write d x, pc := X' }
      X' (upd v d x) (d :: dom) none := by
  refine ⟨rfl, Q772.Fr.rfl' _, rfl, fun j hj => ?_, fun _ hp => by cases hp⟩
  show (u.regs.write d x).read j = upd v d x j
  rw [rd_wr]; unfold upd
  split
  · rfl
  · rcases List.mem_cons.1 hj with h' | h'
    · contradiction
    · exact h.rv j h'

theorem RV.self (u : State) (X : BitVec 64) (hpc : u.pc = X) (v : BitVec 5 → BitVec 64)
    (dom : List (BitVec 5)) (hv : ∀ j ∈ dom, u.regs.read j = v j) : RV u u X v dom none :=
  ⟨hpc, Q772.Fr.rfl' _, rfl, hv, fun _ hp => by cases hp⟩

theorem LC.of_CI {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {sv : Bool → Prop}
    (h : ∀ b, CI env p (s b) (E b) (sv b)) (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b238) :
    LC s E :=
  ⟨fun b => Q772.code_of_loaded (h b).ld, fun b => (h b).run, fun b => (h b).dit, hra,
    fun b => by rw [(h b).sp]; have := (h b).spn; omega⟩

/-- One instruction writing any register with the same value in both runs. -/
theorem stX {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (i : Instr) (eff : List Effect) (d : BitVec 5) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d x, pc := X' })
    (he : ∀ b, instEffects (S b) { S b with regs := (S b).regs.write d x, pc := X' } i = eff)
    (hc : Arm64Ct.Clean eff)
    (h : TR k s (fun b => { S b with regs := (S b).regs.write d x, pc := X' }) Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  cst X o i eff _ hdec (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS) hx he hc h ha ho h4 hpv hi

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the prologue and the call of `malloc`

`calloc(req, req2)` pushes its frame (`x29, x30, x19, x20` at `Bc s`), checks the product for
overflow (it does not overflow: `req * req2 ≤ R < 2^48`), and calls `malloc(req * req2)` with
`x19 = req * req2`. After the call (`PM`): the state is inside `calloc`'s frame (`CI`), at
`0x100b25c`, `x0` is the new block, fresh, and `MInvZ_v2` holds with the block appended.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Frame geometry -/

theorem bc_toNat {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) :
    (Bc s).toNat + 0x30 = s.sp.toNat := by
  have h1 := hS.1
  unfold heapStackNeed at h1
  unfold Bc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := s.sp.isLt
  omega

theorem bco {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) (o : Nat)
    (ho : o ≤ 0x30) : (Bc s + BitVec.ofNat 64 o).toNat = (Bc s).toNat + o := by
  have := bc_toNat hS
  have := s.sp.isLt
  exact Q772.toNat_add_of _ _ (by omega)

theorem bset {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) (x : BitVec 64)
    (o : Nat) (hx : x.toNat = (Bc s).toNat + o) (ho : o + 8 ≤ 0x30) :
    Q772.InSet (stackBelow lo s.sp) x 8 := by
  intro i hi
  have h1 := hS.1
  have h2 := hS.2.1
  unfold heapStackNeed at h1
  have hb := bc_toNat hS
  unfold stackBelow
  rw [Q772.toNat_add_of x i (by omega)]
  omega

theorem bsets {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) :
    Q772.InSet (stackBelow lo s.sp) (Bc s) 8 ∧
    Q772.InSet (stackBelow lo s.sp) (Bc s + 8#64) 8 ∧
    Q772.InSet (stackBelow lo s.sp) (Bc s + 0x10#64) 8 ∧
    Q772.InSet (stackBelow lo s.sp) (Bc s + 0x18#64) 8 ∧
    Q772.InSet (stackBelow lo s.sp) (Bc s + 0x20#64) 8 :=
  ⟨bset hS _ 0 (Nat.add_zero _).symm (by omega), bset hS _ 8 (bco hS 8 (by omega)) (by omega),
    bset hS _ 0x10 (bco hS 0x10 (by omega)) (by omega),
    bset hS _ 0x18 (bco hS 0x18 (by omega)) (by omega),
    bset hS _ 0x20 (bco hS 0x20 (by omega)) (by omega)⟩

/-! ## The saved registers

The frame's base is a variable `B` (`= Bc s`) in the states below: the kernel then never compares
`B` with `s.sp` by unfolding the subtraction. -/

def Mc1 (s : State) (B : BitVec 64) : Memory :=
  (s.mem.write64 B (s.regs.read 29)).write64 (B + 8#64) (s.regs.read 30)

def Mc2 (s : State) (B : BitVec 64) : Memory :=
  ((Mc1 s B).write64 (B + 0x10#64) (s.regs.read 19)).write64 (B + 0x18#64) (s.regs.read 20)

theorem wrote_Mc {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {B : BitVec 64}
    (hB : Bc s = B) :
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mc1 s B) ∧
    Q772.Wrote (stackBelow lo s.sp) s.mem (Mc2 s B) := by
  subst hB
  obtain ⟨i0, i8, i10, i18, -⟩ := bsets hS
  have w1 : Q772.Wrote (stackBelow lo s.sp) s.mem (Mc1 s (Bc s)) :=
    Q812W2.wrote_w64' (Q812W2.wrote_w64' (Q772.Wrote.refl _ _) _ _ i0 (Q812W2.rw_of hS i0)) _ _ i8
      (Q812W2.rw_of hS i8)
  exact ⟨w1, Q812W2.wrote_w64' (Q812W2.wrote_w64' w1 _ _ i10 (Q812W2.rw_of hS i10)) _ _ i18
    (Q812W2.rw_of hS i18)⟩

theorem mc_reads {lo : BitVec 64} {s : State} (hS : StackOk lo heapStackNeed s) {B : BitVec 64}
    (hB : Bc s = B) :
    (Mc2 s B).read64 B = s.regs.read 29 ∧
    (Mc2 s B).read64 (B + 8#64) = s.regs.read 30 ∧
    (Mc2 s B).read64 (B + 0x10#64) = s.regs.read 19 ∧
    (Mc2 s B).read64 (B + 0x18#64) = s.regs.read 20 := by
  subst hB
  have hb := bc_toNat hS
  have h2 := hS.2.1
  have l8 : (Bc s + 8#64).toNat = (Bc s).toNat + 8 := bco hS 8 (by omega)
  have l10 : (Bc s + 0x10#64).toNat = (Bc s).toNat + 0x10 := bco hS 0x10 (by omega)
  have l18 : (Bc s + 0x18#64).toNat = (Bc s).toNat + 0x18 := bco hS 0x18 (by omega)
  have ap : ∀ (x a : BitVec 64), (x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) →
      x.toNat + 8 ≤ 2 ^ 64 → a.toNat + 8 ≤ 2 ^ 64 → Q772.Apart x 8 a 8 :=
    fun _ _ h hx ha => Q812W2.apartT h hx ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Mc2 Mc1
    rw [Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_same]
  · unfold Mc2 Mc1
    rw [Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_same]
  · unfold Mc2
    rw [Q772.read64_write64_apart _ _ _ _ (ap _ _ (by omega) (by omega) (by omega)),
      Q772.read64_write64_same]
  · unfold Mc2
    rw [Q772.read64_write64_same]

/-! ## Instructions of the prologue -/

theorem x_cbzW (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

theorem x_cbnzW (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

theorem x_umulh (u : State) (h : (u.regs.read 0).toNat * (u.regs.read 1).toNat < 2 ^ 64) :
    execInstPure (.dataProc3 .W64 .UMULH (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .xzr) u
      = { u with regs := u.regs.write 2 0#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize (u.regs.read 0#5).toNat * (u.regs.read 1#5).toNat = x at *
  rw [Nat.mod_eq_of_lt (show x < 340282366920938463463374607431768211456 by omega),
    Nat.div_eq_of_lt (show x < 18446744073709551616 by omega)]

theorem x_mul (u : State) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr 19#5) (.gpr 1#5) (.gpr 0#5) .xzr) u
      = { u with regs := u.regs.write 19 (u.regs.read 1 * u.regs.read 0), pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC]

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

/-! ## The prologue's states -/

def Rc3 (s : State) (B : BitVec 64) : RegFile := s.regs.write 29 B
def Rc5 (s : State) (B : BitVec 64) : RegFile := (Rc3 s B).write 2 0#64
def Rc7 (s : State) (B : BitVec 64) : RegFile := (Rc5 s B).write 19 (s.regs.read 1 * s.regs.read 0)
def Rc8 (s : State) (B : BitVec 64) : RegFile := (Rc7 s B).write 0 (s.regs.read 1 * s.regs.read 0)
def Rc9 (s : State) (B : BitVec 64) : RegFile := (Rc8 s B).write 30 0x100b25c#64

def c1 (s : State) (B : BitVec 64) : State := { s with mem := Mc1 s B, sp := B, pc := 0x100b23c#64 }
def c2 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc3 s B, mem := Mc1 s B, sp := B, pc := 0x100b240#64 }
def c3 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc3 s B, mem := Mc2 s B, sp := B, pc := 0x100b244#64 }
def c4 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc3 s B, mem := Mc2 s B, sp := B, pc := 0x100b248#64 }
def c5 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc5 s B, mem := Mc2 s B, sp := B, pc := 0x100b24c#64 }
def c6 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc5 s B, mem := Mc2 s B, sp := B, pc := 0x100b250#64 }
def c7 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc7 s B, mem := Mc2 s B, sp := B, pc := 0x100b254#64 }
def c8 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc8 s B, mem := Mc2 s B, sp := B, pc := 0x100b258#64 }
def c9 (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc9 s B, mem := Mc2 s B, sp := B, pc := 0x100b31c#64 }
/-- The entry of `__libc_malloc_impl`. -/
def cT (s : State) (B : BitVec 64) : State :=
  { s with regs := Rc9 s B, mem := Mc2 s B, sp := B, pc := 0x100c75c#64 }

theorem mem_c1 (s : State) (B : BitVec 64) : (c1 s B).mem = Mc1 s B := by unfold c1; rfl
theorem mem_c2 (s : State) (B : BitVec 64) : (c2 s B).mem = Mc1 s B := by unfold c2; rfl
theorem mem_c3 (s : State) (B : BitVec 64) : (c3 s B).mem = Mc2 s B := by unfold c3; rfl
theorem mem_c4 (s : State) (B : BitVec 64) : (c4 s B).mem = Mc2 s B := by unfold c4; rfl
theorem mem_c5 (s : State) (B : BitVec 64) : (c5 s B).mem = Mc2 s B := by unfold c5; rfl
theorem mem_c6 (s : State) (B : BitVec 64) : (c6 s B).mem = Mc2 s B := by unfold c6; rfl
theorem mem_c7 (s : State) (B : BitVec 64) : (c7 s B).mem = Mc2 s B := by unfold c7; rfl
theorem mem_c8 (s : State) (B : BitVec 64) : (c8 s B).mem = Mc2 s B := by unfold c8; rfl
theorem mem_c9 (s : State) (B : BitVec 64) : (c9 s B).mem = Mc2 s B := by unfold c9; rfl
theorem mem_cT (s : State) (B : BitVec 64) : (cT s B).mem = Mc2 s B := by unfold cT; rfl

theorem good_of {S : Bool → State} {M : Bool → Memory} (hm : ∀ b, (S b).mem = M b)
    (hc : ∀ b, Q772.Code (M b)) (hr : ∀ b, (S b).status = .Running) (hd : ∀ b, (S b).dit = true) :
    Q772.Good S := fun b => ⟨by rw [hm b]; exact hc b, hr b, hd b⟩

theorem rc9_read (s : State) (B : BitVec 64) (i : BitVec 5) :
    (Rc9 s B).read i =
      if i = 30#5 then 0x100b25c#64 else if i = 0#5 then s.regs.read 1 * s.regs.read 0
      else if i = 19#5 then s.regs.read 1 * s.regs.read 0 else if i = 2#5 then 0#64
      else if i = 29#5 then B else s.regs.read i := by
  simp only [Rc9, Rc8, Rc7, Rc5, Rc3, rd_wr]
  by_cases h30 : i = 30#5
  · simp [h30]
  by_cases h0 : i = 0#5
  · simp [h0]
  by_cases h19 : i = 19#5
  · simp [h19]
  by_cases h2 : i = 2#5
  · simp [h2]
  simp [h30, h0, h19, h2]

/-- What the prologue uses of an entry state. -/
structure PH (lo : BitVec 64) (s : State) : Prop where
  st : StackOk lo heapStackNeed s
  al : s.sp.toNat % 16 = 0
  dit : s.dit = true
  run : s.status = .Running
  code : Q772.Code s.mem
  pc : s.pc = 0x100b238#64
  x1 : s.regs.read 1 ≠ 0#64
  mul : (s.regs.read 0).toNat * (s.regs.read 1).toNat < 2 ^ 64
  ra : (s.regs.read 30).toNat < 0x100b238

theorem code_c {lo : BitVec 64} {s : State} (h : PH lo s) {B : BitVec 64} (hB : Bc s = B) :
    Q772.Code (Mc1 s B) ∧ Q772.Code (Mc2 s B) :=
  ⟨Q812W2.code_wrote h.code (wrote_Mc h.st hB).1 (fun a ha => (h.st.2.2 a ha).1),
    Q812W2.code_wrote h.code (wrote_Mc h.st hB).2 (fun a ha => (h.st.2.2 a ha).1)⟩

theorem prologue {k : State → State} {lo : BitVec 64} {s : Bool → State}
    {Q : (Bool → State) → Prop} (h : ∀ b, PH lo (s b)) {B : BitVec 64} (hB : ∀ b, Bc (s b) = B)
    (H : TR k s (fun b => cT (s b) B) Q) : TR k s s Q := by
  have hle : ∀ b, B.toNat ≤ (s b).sp.toNat :=
    fun b => by have := bc_toNat (h b).st; rw [hB b] at this; omega
  have hal : ∀ b, B.toNat % 16 = 0 := fun b => by
    have := bc_toNat (h b).st; have := (h b).al; rw [hB b] at *; omega
  have hra := fun b => (h b).ra
  have hc := fun b => code_c (h b) (hB b)
  have bs := fun b => bsets (h b).st
  have hW := fun b => wrote_Mc (h b).st (hB b)
  have r0 : ∀ b, Q772.RwN (s b).mem B 8 := fun b => by
    rw [← hB b]; exact Q812W2.rw_of (h b).st (bs b).1
  have r8 : ∀ b, Q772.RwN (s b).mem (B + 8#64) 8 := fun b => by
    rw [← hB b]; exact Q812W2.rw_of (h b).st (bs b).2.1
  have r10 : ∀ b, Q772.RwN (Mc1 (s b) B) (B + 0x10#64) 8 := fun b => by
    have := (hW b).1.rwN (Q812W2.rw_of (h b).st (bs b).2.2.1); rwa [hB b] at this
  have r18 : ∀ b, Q772.RwN (Mc1 (s b) B) (B + 0x10#64 + 8#64) 8 := fun b => by
    rw [BitVec.add_assoc]
    have := (hW b).1.rwN (Q812W2.rw_of (h b).st (bs b).2.2.2.1); rwa [hB b] at this
  have e0 : ∀ b, (s b).sp + 0xffffffffffffffd0#64 = B := hB
  -- stp x29, x30, [sp, #-0x30]!
  refine cst 0x100b238#64 0xa238
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64))
    [.memWrite B 8, .memWrite (B + 8#64) 8] (fun b => c1 (s b) B) rfl
    (fun b => ⟨(h b).code, (h b).run, (h b).dit⟩) (fun b => (h b).pc) hra (fun _ => Nat.le_refl _)
    (fun b => by
      rw [Q812W2.x_stpPre (s b) _ (Q812W2.spAl _ (h b).al) (by rw [e0 b]; exact r0 b)
        (by rw [e0 b]; exact r8 b), (h b).pc, e0 b]
      unfold c1 Mc1; rfl)
    (fun b => by
      rw [Q812W2.e_stpPre (s b) (c1 (s b) B) _ (h b).dit (Q812W2.spAl _ (h b).al)
        (by rw [e0 b]; exact r0 b) (by rw [e0 b]; exact r8 b), e0 b])
    (Q772.clean_write2 _ _ _ _) ?_
  -- mov x29, sp
  refine cst 0x100b23c#64 0xa23c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) []
    (fun b => c2 (s b) B) rfl
    (good_of (S := fun b => c1 (s b) B) (fun b => mem_c1 (s b) B) (fun b => (hc b).1)
      (fun b => (h b).run) (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [Q812W2.x_movsp]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- stp x19, x20, [sp, #0x10]
  refine cst 0x100b240#64 0xa240
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64))
    [.memWrite (B + 0x10#64) 8, .memWrite (B + 0x10#64 + 8#64) 8]
    (fun b => c3 (s b) B) rfl
    (good_of (S := fun b => c2 (s b) B) (fun b => mem_c2 (s b) B) (fun b => (hc b).1)
      (fun b => (h b).run) (fun b => (h b).dit)) (fun _ => rfl) hra hle
    (fun b => by
      rw [Q812W2.x_stp (c2 (s b) B) 19#5 20#5 0x10#64 (Q812W2.spAl _ (hal b)) (r10 b) (r18 b) rfl rfl]
      unfold c2 c3 Mc2
      simp only [Rc3, rd_wr]
      rw [BitVec.add_assoc]
      rfl)
    (fun b => Q812W2.e_stp (c2 (s b) B) (c3 (s b) B) 19#5 20#5 0x10#64 (h b).dit
        (Q812W2.spAl _ (hal b)) (r10 b) (r18 b))
    (Q772.clean_write2 _ _ _ _) ?_
  have g3 : ∀ X : Bool → State, (∀ b, (X b).mem = Mc2 (s b) B) →
      (∀ b, (X b).status = .Running) → (∀ b, (X b).dit = true) → Q772.Good X :=
    fun X hm hr hd => good_of hm (fun b => (hc b).2) hr hd
  -- cbz x1, 0x100b250 (not taken: x1 ≠ 0)
  refine cst 0x100b244#64 0xa244 (.cbz .W64 false (.gpr 1#5) 0xc#64) []
    (fun b => c4 (s b) B) rfl (g3 _ (fun b => mem_c3 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [x_cbzW (c3 (s b) B) 1#5 _ rfl (h b).x1]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- umulh x2, x0, x1
  refine cst 0x100b248#64 0xa248 (.dataProc3 .W64 .UMULH (.gpr 2#5) (.gpr 0#5) (.gpr 1#5) .xzr) []
    (fun b => c5 (s b) B) rfl (g3 _ (fun b => mem_c4 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [x_umulh (c4 (s b) B) (h b).mul]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- cbnz x2, 0x100b2d0 (not taken: x2 = 0)
  refine cst 0x100b24c#64 0xa24c (.cbz .W64 true (.gpr 2#5) 0x84#64) []
    (fun b => c6 (s b) B) rfl (g3 _ (fun b => mem_c5 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [x_cbnzW (c5 (s b) B) 2#5 _ rfl rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- mul x19, x1, x0
  refine cst 0x100b250#64 0xa250 (.dataProc3 .W64 .MADD (.gpr 19#5) (.gpr 1#5) (.gpr 0#5) .xzr) []
    (fun b => c7 (s b) B) rfl (g3 _ (fun b => mem_c6 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [x_mul]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- mov x0, x19
  refine cst 0x100b254#64 0xa254 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) []
    (fun b => c8 (s b) B) rfl (g3 _ (fun b => mem_c7 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [Q812W2.x_movx _ 0#5 19#5 rfl rfl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- bl malloc
  refine cst 0x100b258#64 0xa258 (.bl 0xc4#64) []
    (fun b => c9 (s b) B) rfl (g3 _ (fun b => mem_c8 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [x_bl]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil ?_
  -- b __libc_malloc_impl
  refine cst 0x100b31c#64 0xa31c (.b 0x1440#64) []
    (fun b => cT (s b) B) rfl (g3 _ (fun b => mem_c9 (s b) B) (fun b => (h b).run)
      (fun b => (h b).dit)) (fun _ => rfl) hra
    hle (fun b => by rw [Q812W2.x_b]; rfl)
    (fun b => Q812W2.e_nil _ _ _ (h b).dit rfl rfl) Q772.clean_nil H

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the call of `malloc`

From the prologue's last state `cT s B` (the entry of `__libc_malloc_impl`, frame base `B`), the
published contract `minv_mallocImplZOk_nested` (`heapStackNeed - 256` stack bytes)
returns at `0x100b25c` in a state `U` with `PM env p s U ptr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## The fields of `cT` -/

/-! ## Facts about the environment -/

theorem envKept_trans {a b c : State} (h1 : EnvKept a b) (h2 : EnvKept b c) : EnvKept a c :=
  ⟨h2.1.trans h1.1, fun x hx => ⟨(h2.2.1 x hx).1.trans (h1.2.1 x hx).1,
    (h2.2.1 x hx).2.trans (h1.2.1 x hx).2⟩, fun x hx => (h2.2.2 x hx).trans (h1.2.2 x hx)⟩

theorem wimg {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h; unfold InImage InRange
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e3 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e4 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [e3, e4] at h; rw [e2]; omega

theorem envOk_kept {a b : State} (h : EnvOk a) (k : EnvKept a b) : EnvOk b :=
  ⟨k.1.trans h.1, fun x hx => Q772.isRw_congr ⟨(k.2.1 x (wimg hx)).1, (k.2.1 x (wimg hx)).2⟩
    (h.2.1 x hx), fun x hx => (k.2.2 x (Or.inr (Or.inr (Or.inl hx)))).trans (h.2.2 x hx)⟩

/-! ## `R < 2^48` -/

/-! ## Entry facts -/

/-! ## After `malloc` -/

end Q812C

end
end

section
section
/-!
# q812 `calloc`: leaving the frame

`QC env p s`: `HeapCallocOk`'s conclusion for the two runs entered at `s`. `BF`: what holds at a
base state inside `calloc`'s frame after `malloc` (the frame, the fresh block, `MInv_v2` with the
block appended). `restore`: the two `ldp` that reload `x19, x20, x29, x30` and pop the frame.
`exitRet`: the return at `0x100b2ec` (the block already zero).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-- The frame's doublewords are read-write in a state inside the frame. -/
theorem CI.frw {env : HeapEnv} {p : HeapArgs} {s u : State} {sv : Prop} (h : CI env p s u sv)
    (hS : StackOk p.stackLo heapStackNeed s) (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a)
    (x : BitVec 64) (o : Nat) (hx : x.toNat = (Bc s).toNat + o) (ho : o + 8 ≤ 0x30) :
    Q772.RwN u.mem x 8 := fun i hi => by
  have hb := bset hS x o hx ho i hi
  exact Q772.isRw_congr (h.pk _ (Or.inl (hoth _ hb))) (hS.2.2 _ hb).1

/-! ## Reloading the saved registers -/

/-! ## Returning: `mov x0, x20; ldp; ldp; ret` -/

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the two runs inside the frame, and the calls of `memset`

`I8`: both runs at a base state inside `calloc`'s frame after `malloc` (`BF`) and low-equivalent
under `heapSecOut`. `stR`: a register write of `x19`/`x20`/`x21`/`x30` then a re-base. `msPre`,
`msPost`: `memset(dst, 0, len)` inside the new block, its precondition and frame. `callMs`: the
inner call at `0x100b290`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

theorem CI.wr' {env : HeapEnv} {p : HeapArgs} {s u : State} {sv : Prop} (h : CI env p s u sv)
    (d : BitVec 5) (x X' : BitVec 64)
    (hd : d = 19#5 ∨ d = 20#5 ∨ (d = 21#5 ∧ sv) ∨ d = 30#5 ∨ d.toNat ≤ 18) :
    CI env p s { u with regs := u.regs.write d x, pc := X' } sv :=
  h.same rfl rfl rfl rfl rfl rfl rfl (fun i h1 h2 h3 => by
    show (u.regs.write d x).read i = _
    rw [rd_wr, if_neg]
    rintro rfl
    rcases hd with rfl | rfl | ⟨rfl, hs⟩ | rfl | hd
    · simp at h1
    · simp at h1
    · exact h3 rfl hs
    · simp at h2
    · omega)

/-! ## `memset(dst, 0, len)` -/

/-- The secrets at a `memset` call: `heapSecOut` with `x0`–`x2` public. -/
def secZ (p : HeapArgs) (s : State) : Secrets :=
  { Sx p s with regs := fun i => (Sx p s).regs i ∧ 3 ≤ i.toNat }

/-- `memset`'s public parameter. -/
def msA (p : HeapArgs) (s : State) (dst : BitVec 64) (len : Nat) : PlainArgs SetArgs :=
  { sec := secZ p s, stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := len } }

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the inner `memset` call at `0x100b290`

`ciU`: the frame facts `CI` survive a `memset` inside the block. `callMs`: `bl memset` at
`0x100b290` with `x0 = dst`, `x1 = 0`, `x2 = len`; at the return `0x100b294` the bytes
`[dst, dst + len)` are zero, the rest of the block unchanged, `x19`–`x29` kept.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the tail call `memset(ptr, 0, len)` (`0x100b300`–`0x100b314`)

`mov x2, x19; mov x0, x20; mov w1, #0; ldp x19, x20; ldp x29, x30; b memset`: with the bytes of the
block from `len` on already zero, `memset` clears the first `len` and returns to `calloc`'s caller.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

end Q812C

end
end

section
section
/-!
# q812 `calloc`: after `malloc` (`0x100b25c`–`0x100b2e8`, `0x100b270`)

`mov x20, x0; cbz x0; adrp x1; ldr w1, [x1, #4]` (`__malloc_replaced`, zero by `CtxRep`);
`cbz w1` to `bl __malloc_allzerop`; `azBlock`: the leaf returns `0`, or `1` and then the block is
already zero (`ZeroFresh` in one run, low equivalence in the other); `cbz w0`: return (`exitRet`)
or `cmp x19, #0xfff; b.ls`: the tail `memset` (`tailMs`) or the page loop (`PL`, proved later).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812C

end
end

section
section
/-!
# q812: `__libc_malloc_impl` over `MInv_v2` from the `MInvZ_v2` contract

`minv_mallocImplZOk_v2` has the same contract with the stronger postcondition `MInvZ_v2` (`MInv_v2`'s
conjuncts in one pure state, and `ZeroFresh`); dropping `ZeroFresh` gives `MInv_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Z

end Q812Z

end
end

section
section
/-!
# q812 `calloc`: from `malloc`'s return to the page loop

`afterMalloc`: from the return of `malloc` at `0x100b25c` (`PM`), `calloc` returns as
`HeapCallocOk` asks, given the page loop's contract `PL` (entered at `0x100b278` when
`req * req2 > 4095` and `__malloc_allzerop` returned `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812C

end
end

section
section
/-!
# q812 `calloc`: steps of the page loop

Exec lemmas for `ldp` from a general register, `str` to the frame; `st21` (`str x21, [sp, #0x20]`:
`x21` saved, the frame's fifth doubleword now holds it), `ld21` (`ldr x21, [sp, #0x20]`: restored),
`stLp` (a pair load inside the block).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C


theorem CI.w21 {env : HeapEnv} {p : HeapArgs} {s u : State} (h : CI env p s u False)
    (hS0 : StackOk p.stackLo heapStackNeed s)
    (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a) (X' : BitVec 64) :
    CI env p s ({ u with mem := u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5), pc := X' } : State) True ∧
    Q772.Wrote (stackBelow p.stackLo s.sp) u.mem (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)) := by
  have hb := bc_toNat hS0
  have h2 := hS0.2.1
  have e20 : (Bc s + 0x20#64).toNat = (Bc s).toNat + 0x20 := bco hS0 0x20 (by omega)
  have hset := bset hS0 (Bc s + 0x20#64) 0x20 e20 (by omega)
  have w : Q772.Wrote (stackBelow p.stackLo s.sp) u.mem
      (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)) :=
    Q772.Wrote.w64 _ hset (h.frw hS0 hoth _ 0x20 e20 (by omega))
  have hap : ∀ (x : BitVec 64) (o : Nat), x.toNat = (Bc s).toNat + o → o + 8 ≤ 0x20 →
      (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 x = u.mem.read64 x :=
    fun x o hx ho =>
      Q772.read64_write64_apart _ _ _ _ (Q772.apart_set
        (A := fun y => (Bc s + 0x20#64).toNat ≤ y.toNat ∧ y.toNat < (Bc s + 0x20#64).toNat + 8)
        (fun i hi => by
          show (Bc s + 0x20#64).toNat ≤ (Bc s + 0x20#64 + BitVec.ofNat 64 i).toNat ∧
            (Bc s + 0x20#64 + BitVec.ofNat 64 i).toNat < (Bc s + 0x20#64).toNat + 8
          rw [Q772.toNat_add_of _ i (by omega)]; omega)
        (fun i hi hA => by
          have hA' : (Bc s + 0x20#64).toNat ≤ (x + BitVec.ofNat 64 i).toNat ∧
            (x + BitVec.ofNat 64 i).toNat < (Bc s + 0x20#64).toNat + 8 := hA
          rw [Q772.toNat_add_of x i (by omega)] at hA'; omega))
  have hrw : ∀ a, stackBelow p.stackLo s.sp a → IsRw u.mem a ∧ ¬ InImage a := fun a ha =>
    ⟨Q772.isRw_congr (h.pk a (Or.inl (hoth a ha))) (hS0.2.2 a ha).1, (hS0.2.2 a ha).2⟩
  have hk : EnvKept u ({ u with mem := u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5), pc := X' } : State) :=
    ⟨rfl, fun a _ => ⟨w.perm a, w.vm a⟩,
      fun a ha => w.rd a (fun hb => (hrw a hb).2 (Q812W2.img_frozen ha))⟩
  have t0 : (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 (Bc s) = s.regs.read 29 := by
    rw [hap (Bc s) 0 (Nat.add_zero _).symm (by omega)]; exact h.m29
  have t8 : (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 (Bc s + 8#64) = s.regs.read 30 := by
    rw [hap _ 8 (bco hS0 8 (by omega)) (by omega)]; exact h.m30
  have t10 : (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 (Bc s + 0x10#64) = s.regs.read 19 := by
    rw [hap _ 0x10 (bco hS0 0x10 (by omega)) (by omega)]; exact h.m19
  have t18 : (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 (Bc s + 0x18#64) = s.regs.read 20 := by
    rw [hap _ 0x18 (bco hS0 0x18 (by omega)) (by omega)]; exact h.m20
  have t20 : (u.mem.write64 (Bc s + 0x20#64) (s.regs.read 21#5)).read64 (Bc s + 0x20#64) = s.regs.read 21#5 := Q772.read64_write64_same _ _ _
  refine ⟨⟨h.run, h.dit, Q812W2.imageLoaded_of h.ld w hrw, envOk_kept h.eok hk,
    envKept_trans h.ek hk, h.sp, h.spn, ?_, ?_, ?_, ?_, fun _ => ?_, fun h' => absurd trivial h',
    h.rcs, h.r29, h.vl, fun a ha => ?_, fun a ha => ?_, h.os⟩, w⟩
  · exact t0
  · exact t8
  · exact t10
  · exact t18
  · exact t20
  · obtain ⟨p1, v1, r1⟩ := h.mf a ha
    exact ⟨(w.perm a).trans p1, (w.vm a).trans v1,
      (w.rd a (fun hs => ha (Or.inr (Or.inr (Or.inl hs))))).trans r1⟩
  · obtain ⟨p1, v1⟩ := h.pk a ha
    exact ⟨(w.perm a).trans p1, (w.vm a).trans v1⟩

/-- `CI` after `ldr x21, [sp, #0x20]`: `x21` holds its entry value again. -/
theorem CI.unsave {env : HeapEnv} {p : HeapArgs} {s u : State} (h : CI env p s u True)
    (X' : BitVec 64) :
    CI env p s ({ u with regs := u.regs.write 21#5 (s.regs.read 21#5), pc := X' } : State) False :=
  ⟨h.run, h.dit, h.ld, h.eok, h.ek, h.sp, h.spn, h.m29, h.m30, h.m19, h.m20, fun hf => hf.elim,
    fun _ => by show (u.regs.write 21#5 _).read 21 = _; rw [rd_wr, if_pos (by decide)]; rfl,
    fun i h1 h2 => by
      show (u.regs.write 21#5 _).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h1)]; exact h.rcs i h1 h2,
    by show (u.regs.write 21#5 _).read 29 = _; rw [rd_wr, if_neg (by decide)]; exact h.r29,
    h.vl, h.mf, h.pk, h.os⟩

end Q812C

end
end

section
section
/-!
# q812 `calloc`: the page loop (`0x100b278`–`0x100b2cc`, `0x100b2fc`)

`pageLoop` proves the contract `PL`: `x19 = ptr + n`, `x2 = x19 & 0xfff`; at the head (`LHP`),
`memset(x19 - x2, 0, x2)`; then the tail `memset` once fewer than a page is left, or a backwards
scan (`SCP`) of the page below for a nonzero 16-byte word.  Both runs read the same (public) block
bytes, so they take the same branches.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812C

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

/-- `MExtra3` depends on memory only through permissions and `isAnon`. -/
theorem mextra3_mem {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hp : ∀ a, s'.mem.perm a = s.mem.perm a) (ha : ∀ a, s'.mem.isAnon a = s.mem.isAnon a) :
    MExtra3 env s' st rs := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  refine ⟨fun g hg hm i hi => ?_, fun a h => ?_, x3, fun a h => ?_, x5⟩
  · rw [ha]; exact x1 g hg hm i hi
  · rw [hp]; exact x2 a h
  · rw [hp]; exact x4 a h

/-- `MExtra3` under a memory change keeping permissions and VM metadata. -/
theorem mextra3_pv {env : HeapEnv} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    MExtra3 env s' st rs :=
  mextra3_mem hx (fun a => (hpv a).1) (fun a => isAnon_congr (hpv a).2)

/-- `MExtra3` under `HeapFrame` (same pure state). -/
theorem mextra3_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    {rs : List (BitVec 64 × Nat)} (hx : MExtra3 env s st rs) (hF : HeapFrame env L s s') :
    MExtra3 env s' st rs :=
  mextra3_pv hx hF.1

/-! ## `MExtra3` under pure-state changes -/

end Q812X3

end
end

section
section
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

theorem z_to_v4 {env : HeapEnv} {L : Live} {R b n t : Nat} {p : BitVec 64} {req : Nat} {s : State}
    (h : MInvZ_v4 env L R b n t p req s) : MInv_v4 env L R b n t s := by
  obtain ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨st, rs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-- `AvailNotLazy` under `HeapFrame` (same pure state). -/
theorem availNotLazy_frame {env : HeapEnv} {L : Live} {s s' : State} {st : MallocngState}
    (hy : AvailNotLazy s st) (hF : HeapFrame env L s s') : AvailNotLazy s' st :=
  availNotLazy_pv hy hF.1

/-! ## `AvailNotLazy` under pure-state changes -/

end Q812X4

end
end

section
section
/-! q812: `MInv_v4` under `HeapFrame` (`ChachaPolyCt.minv_frame_v4`): `Frame2`'s proof for the
`MInv_v2` conjuncts, with `MExtra3` and `AvailNotLazy` kept since permissions and VM metadata are. -/

open ChachaPolyCt Arm64 Mng

open Q812Fr2 in
theorem ChachaPolyCt.minv_frame_v4_dev :
    ∀ env L R b n t s s', MInv_v4 env L R b n t s → HeapFrame env L s s' →
      MInv_v4 env L R b n t s' := by
  intro env L R b n t s s' hI hF
  obtain ⟨st, rs, hsi, hext, hnet, hrep, hsep, habs, hlive, hstart, hacct, hl3, hl48, hx3, hy⟩ := hI
  have hx3' := Q812X3.mextra3_frame hx3 hF
  have hy' := Q812X4.availNotLazy_frame hy hF
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hp : PV s.mem s'.mem := hpv
  -- bytes of the allocator's regions, off the live blocks
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  -- static bytes of the image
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
  refine ⟨st, rs, hsi, hext, hnet, ?_, hsep, habs, ?_, ?_, ?_, ?_, ?_, hx3', hy'⟩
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
  · -- MAcct
    obtain ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacct
    refine ⟨Bh, Nh, Th, I0, T0, ivs, a1, a2, a3, by rw [hphys]; exact a4, a5, a6, fun a ha hs => ?_,
      a8, a9⟩
    rw [(hpv a).1] at hs; exact a7 a ha hs
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

end
end

section
section


end
end

section
section
/-!
# q812 `calloc`: the call of `malloc`

From the prologue's last state `cT s B` (the entry of `__libc_malloc_impl`, frame base `B`), the
published contract `minv_mallocImplZOk_nested_v4` (`heapStackNeed - 256` stack bytes)
returns at `0x100b25c` in a state `U` with `PM env p s U ptr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

/-! ## The fields of `cT` -/

theorem regs_cT (s : State) (B : BitVec 64) : (cT s B).regs = Rc9 s B := by unfold cT; rfl
theorem sp_cT (s : State) (B : BitVec 64) : (cT s B).sp = B := by unfold cT; rfl
theorem pc_cT (s : State) (B : BitVec 64) : (cT s B).pc = 0x100c75c#64 := by unfold cT; rfl
theorem status_cT (s : State) (B : BitVec 64) : (cT s B).status = s.status := by unfold cT; rfl
theorem dit_cT (s : State) (B : BitVec 64) : (cT s B).dit = s.dit := by unfold cT; rfl
theorem tp_cT (s : State) (B : BitVec 64) : (cT s B).tpidrEl0 = s.tpidrEl0 := by unfold cT; rfl
theorem os_cT (s : State) (B : BitVec 64) : (cT s B).os = s.os := by unfold cT; rfl
theorem vregs_cT (s : State) (B : BitVec 64) : (cT s B).vregs = s.vregs := by unfold cT; rfl
theorem pstate_cT (s : State) (B : BitVec 64) : (cT s B).pstate = s.pstate := by unfold cT; rfl
theorem fpsr_cT (s : State) (B : BitVec 64) : (cT s B).fpsr = s.fpsr := by unfold cT; rfl
theorem excl_cT (s : State) (B : BitVec 64) : (cT s B).exclFails = s.exclFails := by unfold cT; rfl
theorem phys_cT (s : State) (B : BitVec 64) : (cT s B).physMemAvail = s.physMemAvail := by
  unfold cT; rfl

theorem x30_cT (s : State) (B : BitVec 64) : (cT s B).regs.read 30 = 0x100b25c#64 := by
  rw [regs_cT, rc9_read]; rfl

/-! ## Facts about the environment -/

theorem envKept_trans {a b c : State} (h1 : EnvKept a b) (h2 : EnvKept b c) : EnvKept a c :=
  ⟨h2.1.trans h1.1, fun x hx => ⟨(h2.2.1 x hx).1.trans (h1.2.1 x hx).1,
    (h2.2.1 x hx).2.trans (h1.2.1 x hx).2⟩, fun x hx => (h2.2.2 x hx).trans (h1.2.2 x hx)⟩

theorem wimg {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h; unfold InImage InRange
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e3 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e4 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [e3, e4] at h; rw [e2]; omega

theorem envOk_kept {a b : State} (h : EnvOk a) (k : EnvKept a b) : EnvOk b :=
  ⟨k.1.trans h.1, fun x hx => Q772.isRw_congr ⟨(k.2.1 x (wimg hx)).1, (k.2.1 x (wimg hx)).2⟩
    (h.2.1 x hx), fun x hx => (k.2.2 x (Or.inr (Or.inr (Or.inl hx)))).trans (h.2.2 x hx)⟩

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  unfold InErrno InRange at h; unfold InImage InRange
  have e1 : errnoAddr.toNat = 0x10110ac := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1] at h; rw [e2]; omega

/-- A byte of `calloc`'s frame (at or above `B`) is outside the footprint of a call entered with
stack pointer `B`. -/
theorem fp_out {env : HeapEnv} {L : Live} {lo B : BitVec 64} {T s : State}
    (hS : StackOk lo heapStackNeed s) (hT : T.sp = B)
    (hoth : ∀ a, stackBelow lo s.sp a → env.others a) {x : BitVec 64}
    (hx : stackBelow lo s.sp x) (hge : B.toNat ≤ x.toNat) :
    ¬ HeapCallFp env L lo T (fun _ => False) x := by
  rintro (⟨-, ho, -⟩ | hs | hb | he | hf)
  · exact ho (hoth x hx)
  · exact (hS.2.2 x hx).2 (heapStatic_image hs)
  · unfold stackBelow at hb; rw [hT] at hb; omega
  · exact (hS.2.2 x hx).2 (errno_image he)
  · exact hf

theorem frame_read {env : HeapEnv} {L : Live} {lo B : BitVec 64} {s T U : State}
    (hS : StackOk lo heapStackNeed s) (hB : Bc s = B)
    (hoth : ∀ a, stackBelow lo s.sp a → env.others a) (hT : T.sp = B)
    (hmf : MemFrame (HeapCallFp env L lo T (fun _ => False)) T U) (x : BitVec 64) (o : Nat)
    (hx : x.toNat = B.toNat + o) (ho : o + 8 ≤ 0x30) : U.mem.read64 x = T.mem.read64 x := by
  have hb := bc_toNat hS
  rw [hB] at hb
  have h2 := hS.2.1
  refine rd64_congr fun i hi => (hmf _ (fp_out hS hT hoth
    (bset hS x o (by rw [hB]; exact hx) ho i hi) ?_)).2.2
  rw [Q772.toNat_add_of x i (by omega)]; omega

/-! ## `R < 2^48` -/

theorem rlt {env : HeapEnv} {L : Live} {R b n t : Nat} {s : State}
    (h : MInv_v4 env L R b n t s) : R < 2 ^ 48 := by
  obtain ⟨st, rs, -, -, -, -, -, -, -, -, hacct, -⟩ := h
  obtain ⟨Bh, Nh, Th, I0, T0, ivs, -, -, -, -, -, -, -, hva, -⟩ := hacct
  unfold HeapVaFits VaFits maxMapBytes at hva
  have hp : R + 20 ≤ Arm64.pageAlignUp (R + 20) := by
    simp only [Arm64.pageAlignUp, Arm64.PAGE_SIZE]; omega
  have hM0 := Nat.le_max_left (Arm64.pageAlignUp (R + 20) + 2 ^ 16)
    (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
  generalize max (Arm64.pageAlignUp (R + 20) + 2 ^ 16) (2 ^ 12 * (Nh + vaReserveCount + 2) + 2 ^ 21)
    = M at hva hM0
  have hM : R + 20 ≤ M := by omega
  have : M ≤ (I0 + (Nh + vaReserveCount) + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  omega

/-! ## Entry facts -/

/-- The parameter of the inner `malloc` call: the caller-saved registers `x1`–`x18` and the stack
below the entry `sp` join the secrets, the request is the product. -/
def secM (S : Secrets) (lo sp : BitVec 64) : Secrets where
  regs i := S.regs i ∨ (1 ≤ i.toNat ∧ i.toNat ≤ 18)
  vlo := S.vlo
  vhi := S.vhi
  flags := S.flags
  mem a := S.mem a ∨ stackBelow lo sp a

def pM (p : HeapArgs) (sp : BitVec 64) : HeapArgs :=
  { p with sec := secM p.sec p.stackLo sp, req := p.req * p.req2 }

/-- `calloc`'s entry facts in one run. -/
structure EB (env : HeapEnv) (p : HeapArgs) (s : State) : Prop where
  pc : s.pc = 0x100b238#64
  run : s.status = .Running
  ld : ImageLoaded s
  eok : EnvOk s
  dit : s.dit = true
  al : s.sp.toNat % 16 = 0
  ra : s.regs.read 30 ∈ returnSites callocAddr
  pre : HeapCallPre MInv_v4 env p s
  x0 : s.regs.read 0 = BitVec.ofNat 64 p.req
  s1 : ¬ p.sec.regs 1
  x1 : s.regs.read 1 = BitVec.ofNat 64 p.req2
  r1 : p.req < 2 ^ 64
  r2 : p.req2 < 2 ^ 64
  n1 : 1 ≤ p.req * p.req2
  nR : p.req * p.req2 ≤ p.R
  cb : mallocPhysCost (p.req * p.req2) ≤ p.b
  cn : mapCountCost (p.req * p.req2) ≤ p.n
  ct : mapByteCost (p.req * p.req2) ≤ p.t

theorem EB.nlt {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    p.req * p.req2 < 2 ^ 48 :=
  Nat.lt_of_le_of_lt h.nR (rlt h.pre.1)

theorem EB.mulv {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) :
    s.regs.read 1 * s.regs.read 0 = BitVec.ofNat 64 (p.req * p.req2) := by
  have := h.nlt
  rw [h.x0, h.x1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.r1, Nat.mod_eq_of_lt h.r2, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem EB.ph {env : HeapEnv} {p : HeapArgs} {s : State} (h : EB env p s) : PH p.stackLo s where
  st := h.pre.2.2.2.2.1
  al := h.al
  dit := h.dit
  run := h.run
  code := Q772.code_of_loaded h.ld
  pc := h.pc
  x1 := by
    rw [h.x1]
    intro h0
    have h2 : p.req2 = 0 := by
      have := congrArg BitVec.toNat h0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.r2] at this
    have := h.n1
    rw [h2, Nat.mul_zero] at this
    omega
  mul := by
    have := h.nlt
    rw [h.x0, h.x1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.r1,
      Nat.mod_eq_of_lt h.r2]
    omega
  ra := callocSites_lt _ h.ra

/-! ## After `malloc` -/

/-- The state `U` at `malloc`'s return inside `calloc` (entered at `s`): inside the frame, at
`0x100b25c`, `x0 = ptr`, `x19 = req * req2`, the block fresh, `MInvZ_v4` with it appended. -/
structure PM (env : HeapEnv) (p : HeapArgs) (s U : State) (ptr : BitVec 64) : Prop where
  ci : CI env p s U False
  pc : U.pc = 0x100b25c#64
  x0 : U.regs.read 0 = ptr
  x19 : U.regs.read 19 = BitVec.ofNat 64 (p.req * p.req2)
  fb : FreshBlock env.others p.L U.mem ptr (p.req * p.req2)
  mz : MInvZ_v4 env (p.L ++ [(ptr, p.req * p.req2)]) p.R (p.b - mallocPhysCost (p.req * p.req2))
    (p.n - mapCountCost (p.req * p.req2)) (p.t - mapByteCost (p.req * p.req2)) ptr
    (p.req * p.req2) U

theorem callMalloc {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} {Q : (Bool → State) → Prop} (E : ∀ b, EB env p (s b))
    (hlow : Arm64Ct.LowEq p.sec (s false) (s true)) {B : BitVec 64} (hB : ∀ b, Bc (s b) = B)
    (H : ∀ (U : Bool → State) (ptr : BitVec 64), (∀ b, PM env p (s b) (U b) ptr) →
      Arm64Ct.LowEq (Sx p (s false)) (U false) (U true) → TR k s U Q) :
    TR k s (fun b => cT (s b) B) Q := by
  have hc := minv_mallocImplZOk_nested_v4 k hk env
  unfold Arm64Ct.CtCall at hc
  have hspe : ∀ b, (s b).sp = (s false).sp := by
    intro b; cases b
    · rfl
    · exact hlow.2.2.2.2.2.2.2.1.symm
  have hS : ∀ b, StackOk p.stackLo heapStackNeed (s b) := fun b => (E b).pre.2.2.2.2.1
  have hoth : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a :=
    fun b => (E b).pre.2.2.2.2.2
  have hW := fun b => (wrote_Mc (hS b) (hB b)).2
  have hWT : ∀ b, Q772.Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (cT (s b) B).mem :=
    fun b => by rw [mem_cT]; exact hW b
  have hni : ∀ b a, stackBelow p.stackLo (s b).sp a → ¬ InImage a := fun b a h => ((hS b).2.2 a h).2
  have hbt := fun b => bc_toNat (hS b)
  have hBn : ∀ b, B.toNat + 0x30 = (s b).sp.toNat := fun b => by rw [← hB b]; exact hbt b
  have hsub : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := fun b a h => by
    have := hBn b; unfold stackBelow at *; omega
  have hpm : ∀ b, (pM p (s false).sp).sec.mem = fun a => p.sec.mem a ∨ stackBelow p.stackLo (s b).sp a :=
    fun b => by rw [hspe b]; rfl
  have hek : ∀ b, EnvKept (s b) (cT (s b) B) := fun b =>
    ⟨tp_cT _ _, fun a _ => ⟨(hWT b).perm a, (hWT b).vm a⟩,
      fun a ha => (hWT b).rd a (fun hb => hni b a hb (Q812W2.img_frozen ha))⟩
  have hTe : ∀ b, EnvOk (cT (s b) B) := fun b => envOk_kept (E b).eok (hek b)
  refine Arm64Ct.treach_call hc (pM p (s false).sp) (fun b => pc_cT _ _)
    (fun b => (status_cT _ _).trans (E b).run)
    (fun b => Q812W2.imageLoaded_of (s' := cT (s b) B) (E b).ld (hWT b) (fun x hx => (hS b).2.2 x hx))
    (fun b => Q812W2.ncs (pcv := 0x100c75c#64) ((status_cT _ _).trans (E b).run) (pc_cT _ _)
      (by rw [x30_cT]; decide) (by decide))
    (fun b => ⟨hTe b, (dit_cT _ _).trans (E b).dit, by rw [sp_cT, ← hB b]; have := hbt b; have := (E b).al; omega,
      by rw [x30_cT]; exact List.mem_append_left _ (List.mem_append_left _ malloc_site), ?_⟩)
    ?_ (fun b => ?_) ?_
  · -- the precondition of `malloc`
    have hcp := (E b).pre
    refine ⟨⟨minv_frame_v4_dev env p.L p.R p.b p.n p.t (s b) _ hcp.1
      ⟨fun a => ⟨(hWT b).perm a, (hWT b).vm a⟩,
        fun a _ hno _ => (hWT b).rd a (fun hb => hno (hoth b a hb)),
        by rw [os_cT], by rw [os_cT], phys_cT _ _, tp_cT _ _⟩, fun a ha => ?_, ?_, ?_, ?_, ?_⟩,
      ?_, (E b).n1, (E b).nR, (E b).cb, (E b).cn, (E b).ct⟩
    · rw [hpm b] at ha
      rcases ha with ha | ha
      · exact hcp.2.1 a ha
      · exact Or.inr (hoth b a ha)
    · rintro (h0 | ⟨h1, -⟩)
      · exact hcp.2.2.1 h0
      · exact absurd h1 (by decide)
    · rintro (h0 | ⟨-, h1⟩)
      · exact hcp.2.2.2.1 h0
      · exact absurd h1 (by decide)
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + (heapStackNeed - 256) ≤ (cT (s b) B).sp.toNat
        rw [sp_cT, ← hB b]; have := hbt b; have := (hS b).1; unfold heapStackNeed at *; omega
      · rw [sp_cT, ← hB b]; have := hbt b; have := (hS b).2.1; omega
      · rw [sp_cT] at ha
        exact ⟨(hWT b).isRw ((hS b).2.2 a (hsub b a ha)).1, ((hS b).2.2 a (hsub b a ha)).2⟩
    · intro a ha
      rw [sp_cT] at ha
      exact hoth b a (hsub b a ha)
    · rw [regs_cT, rc9_read]; exact (E b).mulv
  · -- low equivalence at the entry of `malloc`
    obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, hsp0, -, htp0, hfp0, hd0, he0, hs0, ho0⟩ := hlow
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hf => ?_, fun a => ?_, fun a => ?_,
      fun a ha => ?_, by rw [sp_cT, sp_cT], by rw [pc_cT, pc_cT], by rw [tp_cT, tp_cT]; exact htp0,
      by rw [fpsr_cT, fpsr_cT]; exact hfp0, by rw [dit_cT, dit_cT]; exact hd0,
      by rw [excl_cT, excl_cT]; exact he0, by rw [status_cT, status_cT]; exact hs0,
      by rw [os_cT, os_cT]; exact ho0⟩
    · have hi' : ¬ (p.sec.regs i ∨ (1 ≤ i.toNat ∧ i.toNat ≤ 18)) := hi
      have h0 := hr0 0 (E false).pre.2.2.1
      have h1 := hr0 1 (E false).s1
      rw [regs_cT, regs_cT, rc9_read, rc9_read]
      split
      · rfl
      split
      · rw [h0, h1]
      split
      · rw [h0, h1]
      split
      · rfl
      split
      · rfl
      exact hr0 i (fun h => hi' (Or.inl h))
    · rw [vregs_cT, vregs_cT]; exact hv0 i hi
    · rw [vregs_cT, vregs_cT]; exact hh0 i hi
    · rw [pstate_cT, pstate_cT]; exact hf0 hf
    · rw [(hWT false).perm, (hWT true).perm]; exact hp0 a
    · rw [(hWT false).vm, (hWT true).vm]; exact hm0 a
    · have ha' : ¬ (p.sec.mem a ∨ stackBelow p.stackLo (s false).sp a) := ha
      rw [(hWT false).rd a (fun h => ha' (Or.inr h)),
        (hWT true).rd a (fun h => ha' (Or.inr (by rw [← hspe true]; exact h)))]
      exact hb0 a (fun h => ha' (Or.inl h))
  · -- no state of the call is a stop of `calloc`'s run
    intro u hu hr
    rw [sp_cT]
    rcases hu with ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
    · right; rw [h1]; have := hBn b; omega
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; have := hBn b; omega
    · left; exact h
  · -- after the call
    intro w U hcs hilU hlowU hpost
    have hx0 : ∀ b, (U b).regs.read 0 = (U false).regs.read 0 := by
      intro b; cases b
      · rfl
      · refine (hlowU.1 0 ?_).symm
        rintro ((h0 | ⟨h1, -⟩) | ⟨-, h2⟩)
        · exact (E false).pre.2.2.1 h0
        · exact absurd h1 (by decide)
        · exact h2 rfl
    refine H U ((U false).regs.read 0) (fun b => ?_) ?_
    · obtain ⟨hk1, hd1, ⟨⟨hst, hpc, hsp, hcs', hv⟩, hmf, hpk, ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩,
        hfb, hmz⟩ := hpost b
      have hr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (cT (s b) B).regs.read i :=
        hcs'
      have hmfT : MemFrame (HeapCallFp env p.L p.stackLo (cT (s b) B) (fun _ => False)) (cT (s b) B) (U b) :=
        hmf
      have rd := mc_reads (hS b) (hB b)
      have fr : ∀ (x : BitVec 64) (o : Nat), x.toNat = B.toNat + o → o + 8 ≤ 0x30 →
          (U b).mem.read64 x = (Mc2 (s b) B).read64 x := fun x o hx ho => by
        rw [frame_read (hS b) (hB b) (hoth b) (sp_cT _ _) hmfT x o hx ho, mem_cT]
      have hb2 := (hS b).2.1
      have hBl : B.toNat + 0x30 ≤ 2 ^ 64 := by have := hBn b; omega
      refine ⟨⟨hst, by rw [hd1, dit_cT]; exact (E b).dit, hilU b, envOk_kept (hTe b) hk1,
        envKept_trans (hek b) hk1, by rw [hsp, sp_cT, hB b], hbt b, ?_, ?_, ?_, ?_, fun h => h.elim,
        fun _ => ?_, fun i h1 h2 => ?_, ?_, fun i h1 h2 => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩,
        by rw [hpc, x30_cT], hx0 b, ?_, ?_, ?_⟩
      · rw [hB b, fr B 0 (Nat.add_zero _).symm (by omega)]; exact rd.1
      · rw [hB b, fr _ 8 (Q772.toNat_add_of B 8 (by omega)) (by omega)]; exact rd.2.1
      · rw [hB b, fr _ 0x10 (Q772.toNat_add_of B 0x10 (by omega)) (by omega)]; exact rd.2.2.1
      · rw [hB b, fr _ 0x18 (Q772.toNat_add_of B 0x18 (by omega)) (by omega)]; exact rd.2.2.2
      · rw [hr 21 (by decide) (by decide), regs_cT, rc9_read]; rfl
      · rw [hr i (by omega) (by omega), regs_cT, rc9_read,
          if_neg (by rintro rfl; exact absurd h2 (by decide)),
          if_neg (by rintro rfl; exact absurd h1 (by decide)),
          if_neg (by rintro rfl; exact absurd h1 (by decide)),
          if_neg (by rintro rfl; exact absurd h1 (by decide)),
          if_neg (by rintro rfl; exact absurd h2 (by decide))]
      · rw [hr 29 (by decide) (by decide), regs_cT, rc9_read]; exact (hB b).symm
      · rw [hv i h1 h2, vregs_cT]
      · have hnf : ¬ HeapCallFp env p.L p.stackLo (cT (s b) B) (fun _ => False) a := by
          rintro (h | h | h | h | h)
          · exact ha (Or.inl h)
          · exact ha (Or.inr (Or.inl h))
          · rw [sp_cT] at h; exact ha (Or.inr (Or.inr (Or.inl (hsub b a h))))
          · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact h.elim
        have hns : ¬ stackBelow p.stackLo (s b).sp a := fun h => ha (Or.inr (Or.inr (Or.inl h)))
        obtain ⟨p1, v1, r1⟩ := hmfT a hnf
        exact ⟨p1.trans ((hWT b).perm a), v1.trans ((hWT b).vm a), r1.trans ((hWT b).rd a hns)⟩
      · obtain ⟨p1, v1⟩ := hpk a ha
        exact ⟨p1.trans ((hWT b).perm a), v1.trans ((hWT b).vm a)⟩
      · rw [os_cT] at ho1 ho2 ho3 ho4 ho5 ho6 ho7
        exact ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩
      · rw [hr 19 (by decide) (by decide), regs_cT, rc9_read]; exact (E b).mulv
      · rw [← hx0 b]; exact hfb
      · rw [← hx0 b]; exact hmz
    · refine Arm64Ct.lowEq_mono hlowU ⟨fun i h => ?_, fun i h => h, fun _ h => h, id, fun a h => ?_⟩
      · rcases h with (h | ⟨h1, h2⟩) | h
        · exact Or.inl h
        · exact Or.inr ⟨h2, by rintro rfl; simp at h1⟩
        · exact Or.inr h
      · rcases h with (h | h) | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [sp_cT] at h; exact Or.inr (hsub false a h)

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: leaving the frame

`QC env p s`: `HeapCallocOk`'s conclusion for the two runs entered at `s`. `BF`: what holds at a
base state inside `calloc`'s frame after `malloc` (the frame, the fresh block, `MInv_v4` with the
block appended). `restore`: the two `ldp` that reload `x19, x20, x29, x30` and pop the frame.
`exitRet`: the return at `0x100b2ec` (the block already zero).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

/-- `HeapCallocOk`'s conclusion for the two runs entered at `s`. -/
def QC (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (S' : Bool → State) : Prop :=
  (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ _ : Unit, Arm64Ct.LowEq (heapSecOut p (s false)) (S' false) (S' true) ∧
    ∀ b, EnvKept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧
      (HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) (s b) (S' b) ∧
        FreshBlock env.others p.L (S' b).mem ((S' b).regs.read 0) (p.req * p.req2) ∧
        (∀ a, InRange ((S' b).regs.read 0) (p.req * p.req2) a → (S' b).mem.read8 a = 0#8) ∧
        MInv_v4 env (p.L ++ [((S' b).regs.read 0, p.req * p.req2)]) p.R
          (p.b - mallocPhysCost (p.req * p.req2)) (p.n - mapCountCost (p.req * p.req2))
          (p.t - mapByteCost (p.req * p.req2)) (S' b))

/-- A base state inside `calloc`'s frame after `malloc` returned the block `ptr`. -/
structure BF (env : HeapEnv) (p : HeapArgs) (s E : State) (ptr : BitVec 64) (sv : Prop) : Prop where
  ci : CI env p s E sv
  fb : FreshBlock env.others p.L E.mem ptr (p.req * p.req2)
  mi : MInv_v4 env (p.L ++ [(ptr, p.req * p.req2)]) p.R (p.b - mallocPhysCost (p.req * p.req2))
    (p.n - mapCountCost (p.req * p.req2)) (p.t - mapByteCost (p.req * p.req2)) E

theorem bc_add (s : State) : Bc s + 0x30#64 = s.sp := by
  unfold Bc
  rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 + 0x30#64 : BitVec 64) = 0#64 by decide]
  exact BitVec.add_zero _

theorem BF.rv {env : HeapEnv} {p : HeapArgs} {s E u : State} {ptr : BitVec 64} {sv : Prop}
    (h : BF env p s E ptr sv) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Option PState} (hr : RV E u X v dom ps) : BF env p s u ptr sv :=
  ⟨h.ci.rv hr, by rw [hr.mem]; exact h.fb,
    minv_frame_v4_dev _ _ _ _ _ _ E u h.mi ⟨fun a => by rw [hr.mem]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hr.mem], by rw [hr.fr.os], by rw [hr.fr.os],
      by show u.os.physMemAvail = E.os.physMemAvail; rw [hr.fr.os], hr.fr.tp⟩⟩

theorem lowEq_upd {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (r₁ r₂ : RegFile)
    (x y : BitVec 64) (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (sp : BitVec 64) :
    Arm64Ct.LowEq S { u₁ with regs := r₁, sp := sp, pc := x } { u₂ with regs := r₂, sp := sp, pc := y } ∨ x ≠ y := by
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨-, a1, a2, a3, a4, a5, a6, -, -, a9⟩ := hl
    exact Or.inl ⟨hr, a1, a2, a3, a4, a5, a6, rfl, rfl, a9⟩
  · exact Or.inr hxy

/-! ## Reloading the saved registers -/

/-- `u`'s registers with `x19, x20, x29, x30` reloaded from the entry state `s`. -/
def Rr (u s : State) : RegFile :=
  (((u.regs.write 19 (s.regs.read 19)).write 20 (s.regs.read 20)).write 29 (s.regs.read 29)).write 30
    (s.regs.read 30)

theorem rr_read (u s : State) (i : BitVec 5) :
    (Rr u s).read i = if i = 19#5 ∨ i = 20#5 ∨ i = 29#5 ∨ i = 30#5 then s.regs.read i
      else u.regs.read i := by
  simp only [Rr, rd_wr]
  by_cases h30 : i = 30#5
  · subst h30; simp
  by_cases h29 : i = 29#5
  · subst h29; simp
  by_cases h20 : i = 20#5
  · subst h20; simp
  by_cases h19 : i = 19#5
  · subst h19; simp
  simp [h30, h29, h20, h19]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-- `ldp x19, x20, [sp, #0x10]; ldp x29, x30, [sp], #0x30` at `X`, `X + 4`. -/
theorem restore {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State}
    {Q : (Bool → State) → Prop} {sv : Prop} (hE : ∀ b, EB env p (s b))
    (hB : ∀ b, CI env p (s b) (E b) sv) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    {SP : BitVec 64} (hSP : ∀ b, (s b).sp = SP) (o : Nat)
    (hd1 : decode (Q772.word o) =
      some (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)))
    (hd2 : decode (Q772.word (o + 4)) =
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x30#64)))
    (ha1 : X = 0x1001000#64 + BitVec.ofNat 64 o) (ha2 : X + 4#64 = 0x1001000#64 + BitVec.ofNat 64 (o + 4))
    (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hp1 : 0x100b238 ≤ X.toNat ∧ ¬ InMain X) (hp2 : 0x100b238 ≤ (X + 4#64).toNat ∧ ¬ InMain (X + 4#64))
    (H : TR k s (fun b => { S b with regs := Rr (S b) (s b), sp := SP, pc := X + 4#64 + 4#64 }) Q) :
    TR k s S Q := by
  have c : LC s E := LC.of_CI hB (fun b => callocSites_lt _ (hE b).ra)
  have hS0 : ∀ b, StackOk p.stackLo heapStackNeed (s b) := fun b => (hE b).pre.2.2.2.2.1
  have hoth : ∀ b a, stackBelow p.stackLo (s b).sp a → env.others a :=
    fun b => (hE b).pre.2.2.2.2.2
  have hBe : ∀ b, Bc (s b) = Bc (s false) := fun b => by unfold Bc; rw [hSP b, hSP false]
  have sp1 : ∀ b, (S b).sp = Bc (s b) := fun b => (hS b).fr.sp.trans (hB b).sp
  have hbt := fun b => bc_toNat (hS0 b)
  have hal : ∀ b, (S b).spAligned = true := fun b =>
    Q812W2.spAl _ (by rw [sp1 b]; have := hbt b; have := (hE b).al; omega)
  have hm : ∀ b, (S b).mem = (E b).mem := fun b => (hS b).mem
  have hb2 := fun b => (hS0 b).2.1
  have rw' : ∀ b (x : BitVec 64) (o : Nat), x.toNat = (Bc (s b)).toNat + o → o + 8 ≤ 0x30 →
      Q772.RwN (S b).mem x 8 := fun b x o hx ho => by
    rw [hm b]; exact (hB b).frw (hS0 b) (hoth b) x o hx ho
  have e10 : ∀ b, (Bc (s b) + 0x10#64).toNat = (Bc (s b)).toNat + 0x10 :=
    fun b => bco (hS0 b) 0x10 (by omega)
  have e18 : ∀ b, (Bc (s b) + 0x10#64 + 8#64).toNat = (Bc (s b)).toNat + 0x18 := fun b => by
    rw [BitVec.add_assoc]; exact bco (hS0 b) 0x18 (by omega)
  have e8 : ∀ b, (Bc (s b) + 8#64).toNat = (Bc (s b)).toNat + 8 :=
    fun b => bco (hS0 b) 8 (by omega)
  let T1 : Bool → State := fun b => { S b with
    regs := ((S b).regs.write 19 ((s b).regs.read 19)).write 20 ((s b).regs.read 20),
    pc := X + 4#64 }
  -- ldp x19, x20, [sp, #0x10]
  refine cst X o _ [.memRead (Bc (s false) + 0x10#64) 8, .memRead (Bc (s false) + 0x10#64 + 8#64) 8]
    T1 hd1 (c.good hS) (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => by
      rw [Q812W2.x_ldp' (S b) 19#5 20#5 0x10#64 ((s b).regs.read 19) ((s b).regs.read 20) (hal b)
        (by rw [sp1 b]; exact rw' b _ 0x10 (e10 b) (by omega))
        (by rw [sp1 b]; exact rw' b _ 0x18 (e18 b) (by omega)) rfl rfl
        (by rw [sp1 b, hm b]; exact (hB b).m19)
        (by rw [sp1 b, hm b, BitVec.add_assoc]; exact (hB b).m20), (hS b).pc]
      rfl)
    (fun b => by
      rw [Q812W2.e_ldp (S b) (T1 b) 19#5 20#5 0x10#64 ((c.good hS b).2.2) (hal b)
        (by rw [sp1 b]; exact rw' b _ 0x10 (e10 b) (by omega))
        (by rw [sp1 b]; exact rw' b _ 0x18 (e18 b) (by omega)), sp1 b, hBe b])
    (Q772.clean_read2 _ _ _ _) ?_ ha1 (by omega) h4 hp1 (by simp)
  -- ldp x29, x30, [sp], #0x30
  have sp2 : ∀ b, (T1 b).sp = Bc (s b) := sp1
  have hm2 : ∀ b, (T1 b).mem = (E b).mem := hm
  have hal2 : ∀ b, (T1 b).spAligned = true := hal
  refine cst (X + 4#64) (o + 4) _ [.memRead (Bc (s false)) 8, .memRead (Bc (s false) + 8#64) 8] _
    hd2 (fun b => (c.good hS b)) (fun _ => rfl) c.ra (fun b => c.spS hS b)
    (fun b => by
      rw [Q812W2.x_ldpPost' (T1 b) 0x30#64 ((s b).regs.read 29) ((s b).regs.read 30) (hal2 b)
        (by rw [sp2 b]; exact rw' b _ 0 (Nat.add_zero _).symm (by omega))
        (by rw [sp2 b]; exact rw' b _ 8 (e8 b) (by omega))
        (by rw [sp2 b, hm2 b]; exact (hB b).m29)
        (by rw [sp2 b, hm2 b]; exact (hB b).m30), sp2 b, bc_add, hSP b]
      rfl)
    (fun b => by
      rw [Q812W2.e_ldpPost (T1 b) _ 0x30#64 ((c.good hS b).2.2) (hal2 b)
        (by rw [sp2 b]; exact rw' b _ 0 (Nat.add_zero _).symm (by omega))
        (by rw [sp2 b]; exact rw' b _ 8 (e8 b) (by omega)), sp2 b, hBe b])
    (Q772.clean_read2 _ _ _ _) H ha2 (by omega) (by omega) hp2 (by simp)

/-! ## Returning: `mov x0, x20; ldp; ldp; ret` -/

theorem exitRet {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State}
    {ptr : BitVec 64} (hE : ∀ b, EB env p (s b))
    (hl0 : Arm64Ct.LowEq p.sec (s false) (s true)) (hB : ∀ b, BF env p (s b) (E b) ptr False)
    (hl : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true))
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100b2ec#64 v dom (ps b)) (h20 : ∀ b, (E b).regs.read 20#5 = ptr)
    (hz : ∀ b a, InRange ptr (p.req * p.req2) a → (E b).mem.read8 a = 0#8) :
    TR k s S (QC env p s) := by
  have c : LC s E := LC.of_CI (fun b => (hB b).ci) (fun b => callocSites_lt _ (hE b).ra)
  have hspe : ∀ b, (s b).sp = (s false).sp := by
    intro b; cases b
    · rfl
    · exact hl0.2.2.2.2.2.2.2.1.symm
  refine stW c hS 0xa2ec 0x100b2f0#64 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    0#5 ptr rfl (fun b => by
      rw [Q812W2.x_movx _ 0#5 20#5 rfl rfl, (hS b).fr.regs 20#5 (by decide), h20 b, (hS b).pc]; rfl)
    (fun S1 hS1 => ?_)
  have hl1 : Arm64Ct.LowEq (Sx p (s false)) (S1 false) (S1 true) :=
    lowEq_rv hl hS1 (List.mem_cons_self ..)
  refine restore hE (fun b => (hB b).ci) hS1 hspe 0xa2f0 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by unfold InMain; decide) (by unfold InMain; decide) ?_
  -- ret
  have c1 : LC s E := c
  refine cst 0x100b2f8#64 0xa2f8 (.ret (.gpr 30#5)) [] _ rfl
    (fun b => ⟨by rw [show ({ S1 b with regs := _, sp := (s false).sp, pc := _ } : State).mem = (S1 b).mem from rfl, (hS1 b).mem]; exact c.code b,
      by rw [show ({ S1 b with regs := _, sp := (s false).sp, pc := _ } : State).status = (S1 b).status from rfl, (hS1 b).fr.status]; exact c.run b,
      by rw [show ({ S1 b with regs := _, sp := (s false).sp, pc := _ } : State).dit = (S1 b).dit from rfl, (hS1 b).fr.dit]; exact c.dit b⟩)
    (fun _ => rfl) c.ra (fun b => by
      show (s false).sp.toNat ≤ (s b).sp.toNat
      rw [hspe b]; exact Nat.le_refl _)
    (fun b => x_ret _) (fun b => Q812W2.e_nil _ _ _ (by
      show (S1 b).dit = true
      rw [(hS1 b).fr.dit]; exact c.dit b) rfl rfl) Q772.clean_nil ?_
  -- the return
  have hx30 : (s false).regs.read 30 = (s true).regs.read 30 := hl0.1 30 (hE false).pre.2.2.2.1
  have hfr := fun b => (hS1 b).fr
  have hm := fun b => (hS1 b).mem
  have hx0 : ∀ b, (S1 b).regs.read 0#5 = ptr := fun b => (hS1 b).rv 0#5 (List.mem_cons_self ..)
  have h30 : ∀ b, (Rr (S1 b) (s b)).read 30 = (s b).regs.read 30 := fun b => by
    rw [rr_read, if_pos (by decide)]
  have r0 : ∀ b, (Rr (S1 b) (s b)).read 0 = ptr := fun b => by
    rw [rr_read, if_neg (by decide)]; exact hx0 b
  refine Arm64Ct.treach_done (fun b => Or.inl (Or.inl ⟨?_, ?_, ?_⟩)) ⟨fun b => Or.inl ⟨?_, ?_, ?_⟩,
    imageLoaded_mem (hm false) (hB false).ci.ld, imageLoaded_mem (hm true) (hB true).ci.ld, (), ?_,
    fun b => ?_⟩
  · show (S1 b).status = _; rw [(hfr b).status]; exact c.run b
  · exact h30 b
  · exact (hspe b).symm
  · show (S1 b).status = _; rw [(hfr b).status]; exact c.run b
  · exact h30 b
  · exact (hspe b).symm
  · -- low equivalence
    have hl1' := lowEq_upd hl1 (Rr (S1 false) (s false)) (Rr (S1 true) (s true))
      ((Rr (S1 false) (s false)).read 30) ((Rr (S1 true) (s true)).read 30)
      (fun i hi => ?_) (s false).sp
    · rcases hl1' with h | h
      · exact h
      · exact absurd (by rw [h30, h30]; exact hx30) h
    · rw [rr_read, rr_read]
      split
      · exact hl0.1 i (fun h => hi (Or.inl h))
      · exact hl1.1 i hi
  refine ⟨envKept_mem (hm b) (hfr b).tp (hB b).ci.ek, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (S1 b).dit = _; rw [(hfr b).dit, (c.dit b), (hE b).dit]
  · show (S1 b).status = _; rw [(hfr b).status]; exact c.run b
  · exact h30 b
  · exact (hspe b).symm
  · intro i h1 h2
    show (Rr (S1 b) (s b)).read i = _
    rw [rr_read]
    split
    · rfl
    · rename_i hn
      rw [(hfr b).regs i (by omega)]
      have n19 : i.toNat ≠ 19 := fun h => hn (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))
      have n20 : i.toNat ≠ 20 := fun h => hn (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h])))
      have n29 : i.toNat ≠ 29 :=
        fun h => hn (Or.inr (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))))
      by_cases h21 : i.toNat = 21
      · have : i = 21#5 := by apply BitVec.eq_of_toNat_eq; simp [h21]
        subst this; exact (hB b).ci.r21 id
      · exact (hB b).ci.rcs i (by omega) (by omega)
  · intro i h1 h2
    show ((S1 b).vregs.read i).extractLsb' 0 64 = _
    rw [(hfr b).vregs]; exact (hB b).ci.vl i h1 h2
  · intro a ha
    show _ ∧ _ ∧ (S1 b).mem.read8 a = _
    rw [hm b]; exact (hB b).ci.mf a ha
  · intro a ha
    show (S1 b).mem.perm a = _ ∧ (S1 b).mem.vmMeta a = _
    rw [hm b]; exact (hB b).ci.pk a ha
  · show (S1 b).os.brkStart = _ ∧ _
    rw [(hfr b).os]; exact (hB b).ci.os
  · show FreshBlock env.others p.L (S1 b).mem ((Rr (S1 b) (s b)).read 0) _
    rw [r0 b, hm b]; exact (hB b).fb
  · intro a ha
    revert ha
    show InRange ((Rr (S1 b) (s b)).read 0) _ a → (S1 b).mem.read8 a = _
    rw [r0 b, hm b]; exact hz b a
  · show MInv_v4 env (p.L ++ [((Rr (S1 b) (s b)).read 0, _)]) _ _ _ _ _
    rw [r0 b]
    exact minv_frame_v4_dev _ _ _ _ _ _ _ _ (hB b).mi ⟨fun a => by
        show (S1 b).mem.perm a = _ ∧ (S1 b).mem.vmMeta a = _; rw [hm b]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by show (S1 b).mem.read8 a = _; rw [hm b],
      by show (S1 b).os.brk = _; rw [(hfr b).os], by show (S1 b).os.brkStart = _; rw [(hfr b).os],
      by show (S1 b).os.physMemAvail = _; rw [(hfr b).os]; rfl, (hfr b).tp⟩

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: the two runs inside the frame, and the calls of `memset`

`I8`: both runs at a base state inside `calloc`'s frame after `malloc` (`BF`) and low-equivalent
under `heapSecOut`. `stR`: a register write of `x19`/`x20`/`x21`/`x30` then a re-base. `msPre`,
`msPost`: `memset(dst, 0, len)` inside the new block, its precondition and frame. `callMs`: the
inner call at `0x100b290`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

/-- `calloc`'s entry facts in both runs. -/
structure C8 (env : HeapEnv) (p : HeapArgs) (s : Bool → State) : Prop where
  eb : ∀ b, EB env p (s b)
  l0 : Arm64Ct.LowEq p.sec (s false) (s true)

/-- Both runs at base states inside the frame after `malloc` returned `ptr`. -/
structure I8 (env : HeapEnv) (p : HeapArgs) (s E : Bool → State) (ptr : BitVec 64) (sv : Prop) :
    Prop where
  bf : ∀ b, BF env p (s b) (E b) ptr sv
  lo : Arm64Ct.LowEq (Sx p (s false)) (E false) (E true)

theorem C8.spe {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) :
    ∀ b, (s b).sp = (s false).sp := by
  intro b; cases b
  · rfl
  · exact hc.l0.2.2.2.2.2.2.2.1.symm

theorem C8.st {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) (b : Bool) :
    StackOk p.stackLo heapStackNeed (s b) := (hc.eb b).pre.2.2.2.2.1

theorem C8.oth {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s) (b : Bool) :
    ∀ a, stackBelow p.stackLo (s b).sp a → env.others a := (hc.eb b).pre.2.2.2.2.2

theorem I8.lc {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {ptr : BitVec 64} {sv : Prop}
    (h : I8 env p s E ptr sv) (hc : C8 env p s) : LC s E :=
  LC.of_CI (fun b => (h.bf b).ci) (fun b => callocSites_lt _ (hc.eb b).ra)

theorem I8.rv {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State} {ptr : BitVec 64} {sv : Prop}
    (h : I8 env p s E ptr sv) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b)) (h0 : 0#5 ∈ dom) :
    I8 env p s S ptr sv :=
  ⟨fun b => (h.bf b).rv (hS b), lowEq_rv h.lo hS h0⟩

theorem BF.same {env : HeapEnv} {p : HeapArgs} {s u u' : State} {ptr : BitVec 64} {sv sv' : Prop}
    (h : BF env p s u ptr sv) (hc : CI env p s u' sv') (hm : u'.mem = u.mem) (ho : u'.os = u.os)
    (ht : u'.tpidrEl0 = u.tpidrEl0) : BF env p s u' ptr sv' :=
  ⟨hc, by rw [hm]; exact h.fb,
    minv_frame_v4_dev _ _ _ _ _ _ u u' h.mi ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm], by rw [ho], by rw [ho],
      by show u'.os.physMemAvail = u.os.physMemAvail; rw [ho], ht⟩⟩

theorem I8.wr {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {ptr : BitVec 64} {sv : Prop}
    (h : I8 env p s E ptr sv) (d : BitVec 5) (x X' : BitVec 64)
    (hd : d = 19#5 ∨ d = 20#5 ∨ (d = 21#5 ∧ sv) ∨ d = 30#5 ∨ d.toNat ≤ 18) :
    I8 env p s (fun b => { E b with regs := (E b).regs.write d x, pc := X' }) ptr sv :=
  ⟨fun b => (h.bf b).same ((h.bf b).ci.wr' d x X' hd) rfl rfl rfl, lowEq_wr h.lo d x X'⟩

/-- A register-only, effect-free instruction writing `d` with `x`, then a re-base. -/
theorem stR {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State}
    {Q : (Bool → State) → Prop} {ptr : BitVec 64} {sv : Prop} (hc : C8 env p s)
    (hI : I8 env p s E ptr sv) {X : BitVec 64} {v : BitVec 5 → BitVec 64}
    {dom : List (BitVec 5)} {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (h0 : 0#5 ∈ dom)
    (o : Nat) (X' : BitVec 64) (i : Instr) (d : BitVec 5) (x : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d x, pc := X' })
    (hd : d = 19#5 ∨ d = 20#5 ∨ (d = 21#5 ∧ sv) ∨ d = 30#5 ∨ d.toNat ≤ 18)
    (H : ∀ E' : Bool → State, (∀ b, E' b = { S b with regs := (S b).regs.write d x, pc := X' }) →
      I8 env p s E' ptr sv →
      (∀ b, RV (E' b) (E' b) X' (upd v d x) (d :: dom) none) → TR k s E' Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  have c := hI.lc hc
  exact stX c hS o X' i [] d x hdec hx
    (fun b => Q812W2.e_nil _ _ _ ((c.good hS b).2.2) hcov (hbase _ _)) Q772.clean_nil
    (H _ (fun _ => rfl) ((hI.rv hS h0).wr d x X' hd) (fun b => (hS b).rebase d x X')) ha ho h4 hpv hi

/-! ## `memset(dst, 0, len)` -/

/-- The secrets at a `memset` call: `heapSecOut` with `x0`–`x2` public. -/
def secZ (p : HeapArgs) (s : State) : Secrets :=
  { Sx p s with regs := fun i => (Sx p s).regs i ∧ 3 ≤ i.toNat }

/-- `memset`'s public parameter. -/
def msA (p : HeapArgs) (s : State) (dst : BitVec 64) (len : Nat) : PlainArgs SetArgs :=
  { sec := secZ p s, stackLo := p.stackLo, arg := { dst := dst, c := 0#8, n := len } }

theorem msPre {env : HeapEnv} {p : HeapArgs} {s T : State} {ptr dst : BitVec 64} {len : Nat}
    (h30s : ¬ p.sec.regs 30) (hok : EnvOk T) (hd : T.dit = true) (hal : T.sp.toNat % 16 = 0)
    (h30 : T.regs.read 30 ∈ returnSites memsetAddr)
    (hx0 : T.regs.read 0 = dst) (hx1 : T.regs.read 1 = 0#64)
    (hx2 : T.regs.read 2 = BitVec.ofNat 64 len)
    (hfb : FreshBlock env.others p.L T.mem ptr (p.req * p.req2))
    (hin : ∀ a, InRange dst len a → InRange ptr (p.req * p.req2) a) (hb : dst.toNat + len ≤ 2 ^ 48)
    (hst : StackOk p.stackLo 256 T) (hoth : ∀ a, stackBelow p.stackLo T.sp a → env.others a) :
    EnvOk T ∧ T.dit = true ∧ T.sp.toNat % 16 = 0 ∧ T.regs.read 30 ∈ returnSites memsetAddr ∧
      (PlainPre (msA p s dst len).sec (msA p s dst len).stackLo (setShape (msA p s dst len)) T ∧
        ((T.regs.read 1).setWidth 8 = (msA p s dst len).arg.c ∧
          T.regs.read 2 = len64 (msA p s dst len).arg.n)) := by
  have hF : ∀ a, InBuf (dst, len) a → IsRw T.mem a ∧ ¬ env.others a ∧ ¬ InImage a := fun a ha => by
    obtain ⟨-, -, -, -, h⟩ := hfb
    obtain ⟨h1, -, h3, h4⟩ := h a (hin a ha)
    exact ⟨h1, h3, h4⟩
  refine ⟨hok, hd, hal, h30, ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [setShape])⟩,
    by simp [setShape], by simp [setShape], by simp [setShape], fun i hi h => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hst⟩, ?_, ?_⟩
  · have : i = 0 := by simp [setShape, msA] at hi; omega
    subst this
    simpa [setShape, msA] using hx0
  · have : i.toNat < 3 := by simpa [setShape] using hi
    exact absurd h.2 (by omega)
  · rintro ⟨h | ⟨h1, -⟩, -⟩
    · exact h30s h
    · exact absurd h1 (by decide)
  · intro x hx; simp [setShape, msA] at hx; subst hx
    exact ⟨by show len < 2 ^ 64; omega, by show dst.toNat + len ≤ 2 ^ 64; omega⟩
  · intro x hx; simp [setShape] at hx
  · intro x hx a ha; simp [setShape, msA] at hx; subst hx; exact (hF a ha).1
  · intro x hx a ha hs; simp [setShape, msA] at hx; subst hx; exact (hF a ha).2.1 (hoth a hs)
  · intro x hx a ha hf; simp [setShape, msA] at hx; subst hx
    exact (hF a ha).2.2 (Q812W2.img_frozen hf)
  · show (T.regs.read 1).setWidth 8 = 0#8; rw [hx1]; rfl
  · show T.regs.read 2 = len64 len; rw [hx2]; rfl

theorem msPost {p : HeapArgs} {s T U : State} {dst : BitVec 64} {len : Nat}
    (hpp : PlainPost p.stackLo (setShape (msA p s dst len)) T U) :
    (∀ a, U.mem.perm a = T.mem.perm a ∧ U.mem.vmMeta a = T.mem.vmMeta a) ∧
    (∀ a, ¬ InRange dst len a → ¬ stackBelow p.stackLo T.sp a → U.mem.read8 a = T.mem.read8 a) := by
  obtain ⟨-, hmf, hpk, -⟩ := hpp
  refine ⟨fun a => hpk a trivial, fun a h1 h2 => (hmf a ?_).2.2⟩
  rintro (⟨x, hx, ha⟩ | h)
  · simp [setShape, msA] at hx; subst hx; exact h1 ha
  · exact h2 h

theorem rb_zero {m : Memory} {d : BitVec 64} {len : Nat}
    (h : readBytes m d len = List.replicate len 0#8) (hb : d.toNat + len ≤ 2 ^ 64) :
    ∀ a, InRange d len a → m.read8 a = 0#8 := by
  intro a ha
  obtain ⟨h1, h2⟩ := ha
  have hj : a.toNat - d.toNat < len := by omega
  have e := congrArg (fun l => l[a.toNat - d.toNat]?) h
  simp only [readBytes, List.getElem?_map, List.getElem?_range hj, List.getElem?_replicate, hj,
    if_true, Option.map_some, Option.some.injEq] at e
  have ea : d + BitVec.ofNat 64 (a.toNat - d.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [Q772.toNat_add_of d _ (by have := a.isLt; omega)]
    omega
  rw [ea] at e
  exact e

/-- The secrets at the `memset` call from `heapSecOut` and public `x1`, `x2`. -/
theorem lowEq_z {p : HeapArgs} {s : State} {u₁ u₂ : State} (hl : Arm64Ct.LowEq (Sx p s) u₁ u₂)
    (h0s : ¬ p.sec.regs 0) (h1 : u₁.regs.read 1 = u₂.regs.read 1)
    (h2 : u₁.regs.read 2 = u₂.regs.read 2) :
    Arm64Ct.LowEq (secZ p s) u₁ u₂ := by
  obtain ⟨hr, rest⟩ := hl
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hs : (Sx p s).regs i
  · have h3 : i.toNat < 3 := Nat.lt_of_not_le (fun h3 => hi ⟨hs, h3⟩)
    by_cases e0 : i = 0#5
    · subst e0
      rcases hs with h | ⟨-, h⟩
      · exact absurd h h0s
      · exact absurd rfl h
    by_cases e1 : i = 1#5
    · subst e1; exact h1
    have e2 : i = 2#5 := by
      apply BitVec.eq_of_toNat_eq
      have : i.toNat ≠ 0 := fun h => e0 (BitVec.eq_of_toNat_eq h)
      have : i.toNat ≠ 1 := fun h => e1 (BitVec.eq_of_toNat_eq h)
      show i.toNat = 2; omega
    subst e2; exact h2
  · exact hr i hs

/-- `memset`'s secrets after the call are among `heapSecOut`'s. -/
theorem lowEq_ms {p : HeapArgs} {s T : State} {dst : BitVec 64} {len : Nat} {u₁ u₂ : State}
    (hsp : ∀ a, stackBelow p.stackLo T.sp a → stackBelow p.stackLo s.sp a)
    (hl : Arm64Ct.LowEq (Secrets.afterCall ((msA p s dst len).sec.minusMem
      (InBuf ((msA p s dst len).arg.dst, (msA p s dst len).arg.n))) (fun i => i = 0#5)
      (stackBelow (msA p s dst len).stackLo T.sp)) u₁ u₂) :
    Arm64Ct.LowEq (Sx p s) u₁ u₂ := by
  refine Arm64Ct.lowEq_mono hl ⟨fun i h => ?_, fun i h => ?_, fun _ h => h, id, fun a h => ?_⟩
  · rcases h with ⟨h, -⟩ | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with ⟨h, -⟩ | h
    · exact h
    · exact Or.inr (hsp a h)

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: the inner `memset` call at `0x100b290`

`ciU`: the frame facts `CI` survive a `memset` inside the block. `callMs`: `bl memset` at
`0x100b290` with `x0 = dst`, `x1 = 0`, `x2 = len`; at the return `0x100b294` the bytes
`[dst, dst + len)` are zero, the rest of the block unchanged, `x19`–`x29` kept.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

/-- A frame doubleword is unchanged by a call entered at `Bc s` that writes outside the frame. -/
theorem fb8 {lo : BitVec 64} {s T U : State} (hS : StackOk lo heapStackNeed s)
    (hU : ∀ a, stackBelow lo s.sp a → (Bc s).toNat ≤ a.toNat → U.mem.read8 a = T.mem.read8 a)
    (x : BitVec 64) (o : Nat) (hx : x.toNat = (Bc s).toNat + o) (ho : o + 8 ≤ 0x30) :
    U.mem.read64 x = T.mem.read64 x := by
  have hb := bc_toNat hS
  have h2 := hS.2.1
  refine rd64_congr fun i hi => hU _ (bset hS x o hx ho i hi) ?_
  rw [Q772.toNat_add_of x i (by omega)]; omega

theorem ciU {env : HeapEnv} {p : HeapArgs} {s T U : State} {sv : Prop} {dst : BitVec 64}
    {len : Nat} (hci : CI env p s T sv) (hS0 : StackOk p.stackLo heapStackNeed s)
    (hoth : ∀ a, stackBelow p.stackLo s.sp a → env.others a)
    (habi : AbiReturn T U) (hperm : ∀ a, U.mem.perm a = T.mem.perm a ∧ U.mem.vmMeta a = T.mem.vmMeta a)
    (hfr : ∀ a, ¬ InRange dst len a → ¬ stackBelow p.stackLo T.sp a → U.mem.read8 a = T.mem.read8 a)
    (hblk : ∀ a, InRange dst len a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hld : ImageLoaded U) (hk : EnvKept T U) (hd : U.dit = T.dit) (hos : U.os = T.os) :
    CI env p s U sv := by
  obtain ⟨hst, -, hsp, hcs, hv⟩ := habi
  have hTsp := hci.sp
  have hU : ∀ a, stackBelow p.stackLo s.sp a → (Bc s).toNat ≤ a.toNat →
      U.mem.read8 a = T.mem.read8 a := fun a h1 h2 =>
    hfr a (fun h => (hblk a h).2.1 (hoth a h1)) (by
      rw [hTsp]; unfold stackBelow; omega)
  have hb := bc_toNat hS0
  have h2 := hS0.2.1
  have f := fun x o hx ho => fb8 (T := T) (U := U) hS0 hU x o hx ho
  refine ⟨hst, by rw [hd]; exact hci.dit, hld, envOk_kept hci.eok hk, envKept_trans hci.ek hk,
    by rw [hsp]; exact hTsp, hci.spn, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_, fun i h1 h2 => ?_,
    ?_, fun i h1 h2 => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [f _ 0 (Nat.add_zero _).symm (by omega)]; exact hci.m29
  · rw [f _ 8 (bco hS0 8 (by omega)) (by omega)]; exact hci.m30
  · rw [f _ 0x10 (bco hS0 0x10 (by omega)) (by omega)]; exact hci.m19
  · rw [f _ 0x18 (bco hS0 0x18 (by omega)) (by omega)]; exact hci.m20
  · rw [f _ 0x20 (bco hS0 0x20 (by omega)) (by omega)]; exact hci.m21 h
  · rw [hcs 21 (by decide) (by decide)]; exact hci.r21 h
  · rw [hcs i (by omega) (by omega)]; exact hci.rcs i h1 h2
  · rw [hcs 29 (by decide) (by decide)]; exact hci.r29
  · rw [hv i h1 h2]; exact hci.vl i h1 h2
  · obtain ⟨p1, v1, r1⟩ := hci.mf a ha
    have hns : ¬ stackBelow p.stackLo s.sp a := fun h => ha (Or.inr (Or.inr (Or.inl h)))
    refine ⟨(hperm a).1.trans p1, (hperm a).2.trans v1, (hfr a (fun h => ha ?_) ?_).trans r1⟩
    · exact Or.inl (hblk a h)
    · rw [hTsp]; unfold stackBelow at *; omega
  · obtain ⟨p1, v1⟩ := hci.pk a ha
    exact ⟨(hperm a).1.trans p1, (hperm a).2.trans v1⟩
  · rw [hos]; exact hci.os

theorem callMs {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} {Q : (Bool → State) → Prop} {ptr : BitVec 64} (hc : C8 env p s)
    (hI : I8 env p s E ptr True) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) 0x100b290#64 v dom (ps b))
    (h0 : 0#5 ∈ dom) (h1 : 1#5 ∈ dom) (h2 : 2#5 ∈ dom) {dst : BitVec 64} {len : Nat}
    (hv0 : v 0#5 = dst) (hv1 : v 1#5 = 0#64) (hv2 : v 2#5 = BitVec.ofNat 64 len)
    (hin : ∀ a, InRange dst len a → InRange ptr (p.req * p.req2) a)
    (hb : dst.toNat + len ≤ 2 ^ 48)
    (H : ∀ U : Bool → State, I8 env p s U ptr True → (∀ b, (U b).pc = 0x100b294#64) →
      (∀ b, (U b).regs.read 0 = dst) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (E b).regs.read i) →
      (∀ b a, InRange dst len a → (U b).mem.read8 a = 0#8) →
      (∀ b a, ¬ InRange dst len a → InRange ptr (p.req * p.req2) a →
        (U b).mem.read8 a = (E b).mem.read8 a) →
      TR k s U Q) :
    TR k s S Q := by
  have c := hI.lc hc
  have hg := c.good hS
  refine cst 0x100b290#64 0xa290 (.bl 0x2570#64) []
    (fun b => { S b with regs := (S b).regs.write 30 0x100b294#64, pc := 0x100d800#64 }) rfl hg
    (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => by rw [x_bl, (hS b).pc]; rfl) (fun b => Q812W2.e_nil _ _ _ (hg b).2.2 rfl rfl)
    Q772.clean_nil ?_
  have hm : ∀ b, (S b).mem = (E b).mem := fun b => (hS b).mem
  have hciS : ∀ b, CI env p (s b) (S b) True := fun b => (hI.bf b).ci.rv (hS b)
  have hciT : ∀ b, CI env p (s b) ({ S b with regs := (S b).regs.write 30 0x100b294#64, pc := 0x100d800#64 } : State) True := fun b =>
    (hciS b).wr' 30 _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hTsp : ∀ b, (S b).sp = Bc (s b) := fun b => (hciS b).sp
  have hS0 := hc.st
  have hoth := hc.oth
  have hbt := fun b => bc_toNat (hS0 b)
  have hsub : ∀ b a, stackBelow p.stackLo (Bc (s b)) a → stackBelow p.stackLo (s b).sp a :=
    fun b a h => by have := hbt b; unfold stackBelow at *; omega
  have hfb : ∀ b, FreshBlock env.others p.L (S b).mem ptr (p.req * p.req2) := fun b => by
    rw [hm b]; exact (hI.bf b).fb
  have hblk : ∀ b a, InRange dst len a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun b a ha => by
      obtain ⟨-, -, -, -, h⟩ := hfb b
      obtain ⟨-, h2, h3, h4⟩ := h a (hin a ha)
      exact ⟨h2, h3, h4⟩
  have hr : ∀ b (j : BitVec 5), j ∈ dom → j ≠ 30 →
      ((S b).regs.write 30 0x100b294#64).read j = v j := fun b j hj hne => by
    rw [rd_wr, if_neg hne]; exact (hS b).rv j hj
  have hl1 : Arm64Ct.LowEq (Sx p (s false)) (S false) (S true) := lowEq_rv hI.lo hS h0
  have hc' := (memOk k hk).memset
  unfold PlainCall ChachaPolyCt.CtCall Arm64Ct.CtCall at hc'
  refine Arm64Ct.treach_call hc' (msA p (s false) dst len) (fun b => rfl) (fun b => (hciT b).run)
    (fun b => (hciT b).ld)
    (fun b => Q812W2.ncs (pcv := 0x100d800#64) (hciT b).run rfl
      (by show (((S b).regs.write 30 0x100b294#64).read 30).toNat < _; rw [rd_wr, if_pos rfl]; decide)
      (by decide))
    (fun b => msPre (s := s false) (ptr := ptr) (hc.eb b).pre.2.2.2.1 (hciT b).eok (hciT b).dit
      (by
        show (S b).sp.toNat % 16 = 0
        rw [hTsp b]; have := hbt b; have := (hc.eb b).al; omega)
      (by show ((S b).regs.write 30 0x100b294#64).read 30 ∈ _; rw [rd_wr, if_pos rfl]; exact memset_site)
      (by rw [hr b 0 h0 (by decide)]; exact hv0) (by rw [hr b 1 h1 (by decide)]; exact hv1)
      (by rw [hr b 2 h2 (by decide)]; exact hv2) (hfb b) hin hb
      ⟨by
        show p.stackLo.toNat + 256 ≤ (S b).sp.toNat
        rw [hTsp b]; have := (hS0 b).1; have := hbt b; unfold heapStackNeed at *; omega,
       by show (S b).sp.toNat ≤ 2 ^ 48; rw [hTsp b]; have := (hS0 b).2.1; have := hbt b; omega,
       fun a ha => by
        have ha' : stackBelow p.stackLo (s b).sp a := hsub b a (by rw [← hTsp b]; exact ha)
        exact ⟨Q772.isRw_congr ((hciS b).pk a (Or.inl (hoth b a ha')))
          ((hS0 b).2.2 a ha').1, ((hS0 b).2.2 a ha').2⟩⟩
      (fun a ha => hoth b a (hsub b a (by rw [← hTsp b]; exact ha))))
    (lowEq_z (lowEq_wr hl1 30 _ _) (hc.eb false).pre.2.2.1
      (by show ((S false).regs.write 30 _).read 1 = ((S true).regs.write 30 _).read 1
          rw [hr false 1 h1 (by decide), hr true 1 h1 (by decide)])
      (by show ((S false).regs.write 30 _).read 2 = ((S true).regs.write 30 _).read 2
          rw [hr false 2 h2 (by decide), hr true 2 h2 (by decide)]))
    (fun b => ?_) ?_
  · -- no state of the call is a stop of `calloc`'s run
    intro u hu hrun
    show InMain u.pc ∨ (S b).sp.toNat < u.sp.toNat
    rw [hTsp b]
    have := hbt b
    rcases hu with ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
    · right; rw [h1]; omega
    · rw [hrun] at h1; cases h1
    · rw [hrun] at h1; cases h1
    · right; omega
    · left; exact h
  · -- after the call
    intro w U hcs hilU hlowU hpost
    have hP := fun b => (hpost b).2.2.1
    have hmp := fun b => msPost (hP b)
    have hz := fun b => rb_zero (hpost b).2.2.2.2 (by
      show dst.toNat + len ≤ 2 ^ 64; omega)
    have hU0 : ∀ b, (U b).regs.read 0 = dst := fun b => (hpost b).2.2.2.1
    have hfrU : ∀ b a, ¬ InRange dst len a → InRange ptr (p.req * p.req2) a →
        (U b).mem.read8 a = (E b).mem.read8 a := fun b a h1 h2 => by
      rw [(hmp b).2 a h1 (by
        show ¬ stackBelow p.stackLo (S b).sp a
        intro hs
        obtain ⟨-, -, -, -, h⟩ := hfb b
        exact (h a h2).2.2.1 (hoth b a (hsub b a (by rw [← hTsp b]; exact hs))))]
      show (S b).mem.read8 a = _
      rw [hm b]
    have hciU : ∀ b, CI env p (s b) (U b) True := fun b =>
      ciU (hciT b) (hS0 b) (hoth b) (hP b).1 (hmp b).1 (hmp b).2 (hblk b) (hilU b) (hpost b).1
        (hpost b).2.1 (hP b).2.2.2.1
    refine H U ⟨fun b => ⟨hciU b, ?_, ?_⟩, lowEq_ms (fun a h => hsub false a (by
      show stackBelow p.stackLo (Bc (s false)) a; rw [← hTsp false]; exact h)) hlowU⟩
      (fun b => ?_) hU0 (fun b i h1 h2 => ?_) hz hfrU
    · -- the block stays fresh
      obtain ⟨f1, f2, f3, f4, f5⟩ := (hI.bf b).fb
      refine ⟨f1, f2, f3, f4, fun a ha => ⟨?_, (f5 a ha).2⟩⟩
      exact Q772.isRw_congr ((hmp b).1 a) (by show IsRw (S b).mem a; rw [hm b]; exact (f5 a ha).1)
    · -- `MInv_v4` across the call
      refine minv_frame_v4_dev _ _ _ _ _ _ (E b) (U b) (hI.bf b).mi ⟨fun a => ?_, fun a hl ho _ => ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [(hmp b).1 a |>.1, (hmp b).1 a |>.2]
        show (S b).mem.perm a = _ ∧ (S b).mem.vmMeta a = _
        rw [hm b]; exact ⟨rfl, rfl⟩
      · have hnb : ¬ InRange dst len a := fun h =>
          hl ⟨(ptr, p.req * p.req2), List.mem_append_right _ (List.mem_singleton_self _), hin a h⟩
        rw [(hmp b).2 a hnb (fun hs => ho (hoth b a (hsub b a (by rw [← hTsp b]; exact hs))))]
        show (S b).mem.read8 a = _
        rw [hm b]
      · show (U b).os.brk = (E b).os.brk
        rw [(hP b).2.2.2.1]; show (S b).os.brk = _; rw [(hS b).fr.os]
      · show (U b).os.brkStart = (E b).os.brkStart
        rw [(hP b).2.2.2.1]; show (S b).os.brkStart = _; rw [(hS b).fr.os]
      · show (U b).os.physMemAvail = (E b).os.physMemAvail
        rw [(hP b).2.2.2.1]; show (S b).os.physMemAvail = _; rw [(hS b).fr.os]
      · rw [(hP b).2.2.2.2.1]; exact (hS b).fr.tp
    · rw [(hP b).1.2.1]; show ((S b).regs.write 30 0x100b294#64).read 30 = _; rw [rd_wr]; rfl
    · rw [(hP b).1.2.2.2.1 i h1 h2]
      show ((S b).regs.write 30 0x100b294#64).read i = _
      rw [rd_wr, if_neg (by rintro rfl; simp at h2)]
      exact (hS b).fr.regs i (by omega)

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: the tail call `memset(ptr, 0, len)` (`0x100b300`–`0x100b314`)

`mov x2, x19; mov x0, x20; mov w1, #0; ldp x19, x20; ldp x29, x30; b memset`: with the bytes of the
block from `len` on already zero, `memset` clears the first `len` and returns to `calloc`'s caller.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

theorem x_movz32 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem x_movz64 (u : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm 0) u
      = { u with regs := u.regs.write d (imm.zeroExtend 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

/-- `MInv_v4` and the fresh block across a `memset` inside it. -/
theorem msBF {env : HeapEnv} {p : HeapArgs} {E T U : State} {ptr dst : BitVec 64} {len : Nat}
    (hfb : FreshBlock env.others p.L E.mem ptr (p.req * p.req2))
    (hmi : MInv_v4 env (p.L ++ [(ptr, p.req * p.req2)]) p.R (p.b - mallocPhysCost (p.req * p.req2))
      (p.n - mapCountCost (p.req * p.req2)) (p.t - mapByteCost (p.req * p.req2)) E)
    (hin : ∀ a, InRange dst len a → InRange ptr (p.req * p.req2) a)
    (hm : T.mem = E.mem) (hos : T.os = E.os) (htp : T.tpidrEl0 = E.tpidrEl0)
    (hstk : ∀ a, stackBelow p.stackLo T.sp a → env.others a)
    (hperm : ∀ a, U.mem.perm a = T.mem.perm a ∧ U.mem.vmMeta a = T.mem.vmMeta a)
    (hfr : ∀ a, ¬ InRange dst len a → ¬ stackBelow p.stackLo T.sp a → U.mem.read8 a = T.mem.read8 a)
    (hos' : U.os = T.os) (htp' : U.tpidrEl0 = T.tpidrEl0) :
    FreshBlock env.others p.L U.mem ptr (p.req * p.req2) ∧
    MInv_v4 env (p.L ++ [(ptr, p.req * p.req2)]) p.R (p.b - mallocPhysCost (p.req * p.req2))
      (p.n - mapCountCost (p.req * p.req2)) (p.t - mapByteCost (p.req * p.req2)) U := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfb
  refine ⟨⟨f1, f2, f3, f4, fun a ha => ⟨?_, (f5 a ha).2⟩⟩, ?_⟩
  · exact Q772.isRw_congr (hperm a) (by rw [hm]; exact (f5 a ha).1)
  refine minv_frame_v4_dev _ _ _ _ _ _ E U hmi ⟨fun a => ?_, fun a hl ho _ => ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hperm a).1, (hperm a).2, hm]; exact ⟨rfl, rfl⟩
  · have hnb : ¬ InRange dst len a := fun h =>
      hl ⟨(ptr, p.req * p.req2), List.mem_append_right _ (List.mem_singleton_self _), hin a h⟩
    rw [hfr a hnb (fun hs => ho (hstk a hs)), hm]
  · show U.os.brk = E.os.brk; rw [hos', hos]
  · show U.os.brkStart = E.os.brkStart; rw [hos', hos]
  · show U.os.physMemAvail = E.os.physMemAvail; rw [hos', hos]
  · rw [htp', htp]

theorem tailMs {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s E S : Bool → State} {ptr : BitVec 64} (hc : C8 env p s)
    (hI : I8 env p s E ptr False) {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) 0x100b300#64 v dom (ps b))
    {len : Nat} (h19 : ∀ b, (E b).regs.read 19#5 = BitVec.ofNat 64 len)
    (h20 : ∀ b, (E b).regs.read 20#5 = ptr) (hlen : len ≤ p.req * p.req2)
    (hzr : ∀ b a, InRange ptr (p.req * p.req2) a → ¬ InRange ptr len a → (E b).mem.read8 a = 0#8) :
    TR k s S (QC env p s) := by
  have c := hI.lc hc
  have hS0 := hc.st
  have hoth := hc.oth
  have hspe := hc.spe
  have hfbE := fun b => (hI.bf b).fb
  have hb48 : ptr.toNat + p.req * p.req2 ≤ 2 ^ 48 := (hfbE false).2.2.2.1
  have hin : ∀ a, InRange ptr len a → InRange ptr (p.req * p.req2) a := fun a h => ⟨h.1, by
    have := h.2; omega⟩
  -- mov x2, x19
  refine stW c hS 0xa300 0x100b304#64 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 19#5) .LSL 0)
    2#5 (BitVec.ofNat 64 len) rfl (fun b => by
      rw [Q812W2.x_movx _ 2#5 19#5 rfl rfl, (hS b).fr.regs 19#5 (by decide), h19 b, (hS b).pc]; rfl)
    (fun S1 hS1 => ?_)
  -- mov x0, x20
  refine stW c hS1 0xa304 0x100b308#64 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    0#5 ptr rfl (fun b => by
      rw [Q812W2.x_movx _ 0#5 20#5 rfl rfl, (hS1 b).fr.regs 20#5 (by decide), h20 b, (hS1 b).pc]; rfl)
    (fun S2 hS2 => ?_)
  -- mov w1, #0
  refine stW c hS2 0xa308 0x100b30c#64 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0000#16 0)
    1#5 0#64 rfl (fun b => by rw [x_movz32 _ 1#5 _ rfl, (hS2 b).pc]; rfl)
    (fun S3 hS3 => ?_)
  have hl3 : Arm64Ct.LowEq (Sx p (s false)) (S3 false) (S3 true) :=
    lowEq_rv hI.lo hS3 (by simp)
  have hm := fun b => (hS3 b).mem
  have hfr := fun b => (hS3 b).fr
  have hv : ∀ b (j : BitVec 5), j = 0#5 ∨ j = 1#5 ∨ j = 2#5 → (S3 b).regs.read j =
      if j = 0#5 then ptr else if j = 1#5 then 0#64 else BitVec.ofNat 64 len := by
    intro b j hj
    rcases hj with rfl | rfl | rfl
    · rw [(hS3 b).rv 0#5 (by simp)]; simp [upd]
    · rw [(hS3 b).rv 1#5 (by simp)]; simp [upd]
    · rw [(hS3 b).rv 2#5 (by simp)]; simp [upd]
  refine restore hc.eb (fun b => (hI.bf b).ci) hS3 hspe 0xa30c rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by unfold InMain; decide) (by unfold InMain; decide) ?_
  -- b memset
  have hx30 : (s false).regs.read 30 = (s true).regs.read 30 := hc.l0.1 30 (hc.eb false).pre.2.2.2.1
  have h30 : ∀ b, (Rr (S3 b) (s b)).read 30 = (s b).regs.read 30 := fun b => by
    rw [rr_read, if_pos (by decide)]
  have rj : ∀ b (j : BitVec 5), j = 0#5 ∨ j = 1#5 ∨ j = 2#5 → (Rr (S3 b) (s b)).read j =
      if j = 0#5 then ptr else if j = 1#5 then 0#64 else BitVec.ofNat 64 len := by
    intro b j hj
    rw [rr_read, if_neg (by rcases hj with rfl | rfl | rfl <;> decide)]
    exact hv b j hj
  refine cst 0x100b314#64 0xa314 (.b 0x24ec#64) []
    (fun b => { S3 b with regs := Rr (S3 b) (s b), sp := (s false).sp, pc := 0x100d800#64 }) rfl
    (fun b => ⟨by show Q772.Code (S3 b).mem; rw [hm b]; exact c.code b, by
      show (S3 b).status = _; rw [(hfr b).status]; exact c.run b,
      by show (S3 b).dit = _; rw [(hfr b).dit]; exact c.dit b⟩)
    (fun _ => rfl) c.ra (fun b => by
      show (s false).sp.toNat ≤ (s b).sp.toNat
      rw [hspe b]; exact Nat.le_refl _)
    (fun b => by rw [Q812W2.x_b]; rfl) (fun b => Q812W2.e_nil _ _ _ (by
      show (S3 b).dit = true
      rw [(hfr b).dit]; exact c.dit b) rfl rfl) Q772.clean_nil ?_
  have hc' := (memOk k hk).memset
  unfold PlainCall ChachaPolyCt.CtCall Arm64Ct.CtCall at hc'
  have hTl : Arm64Ct.LowEq (Sx p (s false))
      ({ S3 false with regs := Rr (S3 false) (s false), sp := (s false).sp, pc := 0x100d800#64 } : State)
      ({ S3 true with regs := Rr (S3 true) (s true), sp := (s false).sp, pc := 0x100d800#64 } : State) := by
    have h := lowEq_upd hl3 (Rr (S3 false) (s false)) (Rr (S3 true) (s true)) 0x100d800#64
      0x100d800#64 (fun i hi => ?_) (s false).sp
    · rcases h with h | h
      · exact h
      · exact absurd rfl h
    · rw [rr_read, rr_read]
      split
      · exact hc.l0.1 i (fun h => hi (Or.inl h))
      · exact hl3.1 i hi
  have hb' : ptr.toNat + len ≤ 2 ^ 48 := by omega
  refine Q812W2.tail hc' (msA p (s false) ptr len) (fun b => rfl)
    (fun b => by show (S3 b).status = _; rw [(hfr b).status]; exact c.run b)
    (fun b => imageLoaded_mem (hm b) (hI.bf b).ci.ld)
    (fun b => Q812W2.ncs (pcv := 0x100d800#64) (by show (S3 b).status = _; rw [(hfr b).status]; exact c.run b) rfl
      (by show ((Rr (S3 b) (s b)).read 30).toNat < _; rw [h30 b]; have := callocSites_lt _ (hc.eb b).ra; omega)
      (by decide))
    (fun b => msPre (s := s false) (ptr := ptr) (hc.eb b).pre.2.2.2.1
      (envOk_mem (hm b) (hfr b).tp (hI.bf b).ci.eok)
      (by show (S3 b).dit = true; rw [(hfr b).dit]; exact c.dit b)
      (by show (s false).sp.toNat % 16 = 0; exact (hc.eb false).al)
      (by show (Rr (S3 b) (s b)).read 30 ∈ _; rw [h30 b]; exact memset_tail _ (hc.eb b).ra)
      (by show (Rr (S3 b) (s b)).read 0 = ptr; rw [rj b 0 (Or.inl rfl)]; rfl)
      (by show (Rr (S3 b) (s b)).read 1 = 0#64; rw [rj b 1 (Or.inr (Or.inl rfl))]; rfl)
      (by show (Rr (S3 b) (s b)).read 2 = _; rw [rj b 2 (Or.inr (Or.inr rfl))]; rfl)
      (by show FreshBlock _ _ (S3 b).mem _ _; rw [hm b]; exact hfbE b) hin hb'
      ⟨by
        show p.stackLo.toNat + 256 ≤ (s false).sp.toNat
        have := (hS0 false).1; unfold heapStackNeed at this; omega,
       (hS0 false).2.1,
       fun a ha => by
        have ha' : stackBelow p.stackLo (s b).sp a := by rw [hspe b]; exact ha
        exact ⟨Q772.isRw_congr (by
            show (S3 b).mem.perm a = _ ∧ (S3 b).mem.vmMeta a = _
            rw [hm b]; exact (hI.bf b).ci.pk a (Or.inl (hoth b a ha')))
          ((hS0 b).2.2 a ha').1, ((hS0 b).2.2 a ha').2⟩⟩
      (fun a ha => hoth false a ha))
    (lowEq_z hTl (hc.eb false).pre.2.2.1
      (by show (Rr (S3 false) (s false)).read 1 = (Rr (S3 true) (s true)).read 1
          rw [rj false 1 (Or.inr (Or.inl rfl)), rj true 1 (Or.inr (Or.inl rfl))])
      (by show (Rr (S3 false) (s false)).read 2 = (Rr (S3 true) (s true)).read 2
          rw [rj false 2 (Or.inr (Or.inr rfl)), rj true 2 (Or.inr (Or.inr rfl))]))
    h30 (fun b => (hspe b).symm) ?_
  intro w U hcs hilU hlowU hpost
  refine ⟨hcs, hilU false, hilU true, (), lowEq_ms (fun a h => h) hlowU, fun b => ?_⟩
  obtain ⟨hk1, hd1, hpp, hx0U, hzU⟩ := hpost b
  have hmp := msPost hpp
  obtain ⟨⟨hst, hpc, hsp, hcs', hvv⟩, -, -, hos, htp, -⟩ := hpp
  have hU1 : ∀ a, (U b).mem.perm a = (E b).mem.perm a ∧ (U b).mem.vmMeta a = (E b).mem.vmMeta a :=
    fun a => by
      obtain ⟨x1, x2⟩ := hmp.1 a
      exact ⟨x1.trans (congrArg (fun m : Memory => m.perm a) (hm b)),
        x2.trans (congrArg (fun m : Memory => m.vmMeta a) (hm b))⟩
  have hU2 : ∀ a, ¬ InRange ptr len a → ¬ stackBelow p.stackLo (s b).sp a →
      (U b).mem.read8 a = (E b).mem.read8 a := fun a h1 h2 =>
    (hmp.2 a h1 (by show ¬ stackBelow p.stackLo (s false).sp a; rw [← hspe b]; exact h2)).trans
      (congrArg (fun m : Memory => m.read8 a) (hm b))
  have hUo : (U b).os = (E b).os := hos.trans (hfr b).os
  have hBF := msBF (T := { S3 b with regs := Rr (S3 b) (s b), sp := (s false).sp, pc := 0x100d800#64 })
    (hfbE b) (hI.bf b).mi hin (hm b) (hfr b).os (hfr b).tp (fun a h => hoth false a h) hmp.1 hmp.2
    hos htp
  have hblk : ∀ a, InRange ptr len a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => by
      obtain ⟨-, -, -, -, h⟩ := hfbE b
      obtain ⟨-, h2, h3, h4⟩ := h a (hin a ha)
      exact ⟨h2, h3, h4⟩
  have hblk' : ∀ a, InRange ptr (p.req * p.req2) a → ¬ env.others a := fun a ha => by
    obtain ⟨-, -, -, -, h⟩ := hfbE b
    exact (h a ha).2.2.1
  refine ⟨envKept_trans (envKept_mem (hm b) (hfr b).tp (hI.bf b).ci.ek) hk1, ?_,
    ⟨⟨hst, ?_, ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩, fun a ha => ?_, fun a ha => ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [hd1]; show (S3 b).dit = _; rw [(hfr b).dit, c.dit b, (hc.eb b).dit]
  · rw [hpc]; exact h30 b
  · rw [hsp]; exact (hspe b).symm
  · rw [hcs' i h1 h2]
    show (Rr (S3 b) (s b)).read i = _
    rw [rr_read]
    split
    · rfl
    · rename_i hn
      rw [(hfr b).regs i (by omega)]
      have n19 : i.toNat ≠ 19 := fun h => hn (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))
      have n20 : i.toNat ≠ 20 := fun h => hn (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h])))
      have n29 : i.toNat ≠ 29 :=
        fun h => hn (Or.inr (Or.inr (Or.inl (by apply BitVec.eq_of_toNat_eq; simp [h]))))
      by_cases h21 : i.toNat = 21
      · have : i = 21#5 := by apply BitVec.eq_of_toNat_eq; simp [h21]
        subst this; exact (hI.bf b).ci.r21 id
      · exact (hI.bf b).ci.rcs i (by omega) (by omega)
  · rw [hvv i h1 h2]
    show ((S3 b).vregs.read i).extractLsb' 0 64 = _
    rw [(hfr b).vregs]; exact (hI.bf b).ci.vl i h1 h2
  · obtain ⟨p1, v1, r1⟩ := (hI.bf b).ci.mf a ha
    have hnb : ¬ InRange ptr len a := fun h => ha (Or.inl (hblk a h))
    have hns : ¬ stackBelow p.stackLo (s b).sp a := fun h => ha (Or.inr (Or.inr (Or.inl h)))
    exact ⟨(hU1 a).1.trans p1, (hU1 a).2.trans v1, (hU2 a hnb hns).trans r1⟩
  · obtain ⟨p1, v1⟩ := (hI.bf b).ci.pk a ha
    exact ⟨(hU1 a).1.trans p1, (hU1 a).2.trans v1⟩
  · rw [hUo]; exact (hI.bf b).ci.os
  · rw [hx0U]; exact hBF.1
  · intro a ha
    rw [hx0U] at ha
    by_cases h : InRange ptr len a
    · exact rb_zero hzU (by show ptr.toNat + len ≤ 2 ^ 64; omega) a h
    · rw [hU2 a h (fun hs => (hblk' a ha) (hoth b a hs))]
      exact hzr b a ha h
  · rw [hx0U]; exact hBF.2

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: after `malloc` (`0x100b25c`–`0x100b2e8`, `0x100b270`)

`mov x20, x0; cbz x0; adrp x1; ldr w1, [x1, #4]` (`__malloc_replaced`, zero by `CtxRep`);
`cbz w1` to `bl __malloc_allzerop`; `azBlock`: the leaf returns `0`, or `1` and then the block is
already zero (`ZeroFresh` in one run, low equivalence in the other); `cbz w0`: return (`exitRet`)
or `cmp x19, #0xfff; b.ls`: the tail `memset` (`tailMs`) or the page loop (`PL`, proved later).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem c_ls64 (x y : BitVec 64) :
    ConditionHolds .LS (fsub64 x y) = decide (x.toNat ≤ y.toNat) := by
  have e : x = y ↔ x.toNat = y.toNat := ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩
  have h1 := fsub64_c x y
  have h2 := fsub64_z x y
  simp only [ConditionHolds]
  rw [h1, h2]
  by_cases a1 : y.toNat ≤ x.toNat <;> by_cases a2 : x.toNat = y.toNat <;> simp [a1, a2, e] <;> omega

/-- A byte the leaf or a load reads is public. -/
theorem nsec {env : HeapEnv} {p : HeapArgs} {s : Bool → State} (hc : C8 env p s)
    {a : BitVec 64} (ha : (¬ InLive p.L a ∧ ¬ env.others a) ∨ InImage a) :
    ¬ (Sx p (s false)).mem a := by
  have hlive : HeapLive env p.L (s false) := by
    obtain ⟨_, _, _, _, _, _, _, _, hl, _⟩ := (hc.eb false).pre.1
    exact hl
  rintro (h | h)
  · rcases (hc.eb false).pre.2.1 a h with h' | h'
    · rcases ha with ⟨h1, -⟩ | h2
      · exact h1 h'
      · obtain ⟨e, he, hr⟩ := h'
        exact ((hlive.2 e he).2 a hr).2.2 h2
    · rcases ha with ⟨-, h1⟩ | h2
      · exact h1 h'
      · exact env.others_offImage a h' h2
  · have h' := hc.oth false a h
    rcases ha with ⟨-, h1⟩ | h2
    · exact h1 h'
    · exact env.others_offImage a h' h2

/-- The block's bytes are public. -/
theorem blk_pub {env : HeapEnv} {p : HeapArgs} {s E : Bool → State} {ptr : BitVec 64} {sv : Prop}
    (hc : C8 env p s) (hI : I8 env p s E ptr sv) {a : BitVec 64}
    (ha : InRange ptr (p.req * p.req2) a) :
    (E false).mem.read8 a = (E true).mem.read8 a := by
  obtain ⟨-, -, -, -, h⟩ := (hI.bf false).fb
  obtain ⟨-, h2, h3, -⟩ := h a ha
  exact hI.lo.2.2.2.2.2.2.1 a (nsec hc (Or.inl ⟨h2, h3⟩))

theorem azBlock {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E U : Bool → State}
    {Q : (Bool → State) → Prop} {ptr : BitVec 64} {sv : Prop} (hc : C8 env p s)
    (hI : I8 env p s E ptr sv) (hEU : ∀ b, (E b).mem = (U b).mem)
    {R bb nn tt : Nat}
    (hmz : MInvZ_v4 env (p.L ++ [(ptr, p.req * p.req2)]) R bb nn tt ptr (p.req * p.req2) (U true))
    (hE : ∀ b, RV (E b) (E b) 0x100cbb4#64 (fun _ => ptr) [0#5] none)
    (h30 : ∀ b, (E b).regs.read 30 = 0x100b2e8#64)
    (H : ∀ (T : Bool → State) (r : BitVec 64),
      (∀ b, RV (E b) (T b) 0x100b2e8#64 (fun _ => r) [0#5] none) →
      (r = 0#64 ∨ (r = 1#64 ∧ ∀ b a, InRange ptr (p.req * p.req2) a → (E b).mem.read8 a = 0#8)) →
      TR k s T Q) :
    TR k s E Q := by
  obtain ⟨st, rs, hsi, -, -, hrep, hsep, habs, -, -, -, -, -, -, -, hzf⟩ := hmz
  obtain ⟨g, hg, idx, hidx, aid, req, off, hs, he⟩ :=
    mem_userBlocks ((List.Perm.mem_iff habs).1
      (List.mem_append_right _ (List.mem_singleton_self _)))
  simp only [Prod.mk.injEq] at he
  obtain ⟨hP, hn⟩ := he
  have A := azf_of hsi hrep hg hidx hs
  have N := azn_of hsi hrep hg hidx hs
  rw [← hP] at N
  have hAt := A.az
  rw [← hP, ← hEU true] at hAt
  have hAf := hAt.transfer (m' := (E false).mem) (fun a => hI.lo.2.2.2.2.1 a)
    (fun a => hI.lo.2.2.2.2.2.1 a) (fun a ha => by
      refine hI.lo.2.2.2.2.2.2.1 a (nsec hc ?_)
      rcases rs_pub hsi hsep habs hg hidx hs a (by rw [← hP]; exact ha) with ⟨h1, h2⟩ | h
      · refine Or.inl ⟨fun h => h1 ?_, h2⟩
        obtain ⟨e, he, hr⟩ := h
        exact ⟨e, List.mem_append_left _ he, hr⟩
      · exact Or.inr h)
  have hsc48 : (zF16 g).toNat / 64 % 64 ≤ 47 → g.sc < 48 := fun h => by rw [← N.sc]; omega
  refine az_run (hI.lc hc) hE (fun b => by cases b <;> assumption) N.hP N.hli N.hav N.hfm N.hF8
    N.hF16 N.hsc N.hA63
    (fun h => ⟨fun b => by
      rw [N.sc]; exact table_read (roData_of_loaded (hI.bf b).ci.ld) (hsc48 h), N.hB h⟩) h30
    (fun T hT => H T _ hT ?_)
  unfold azRes
  split
  · rename_i hres
    refine Or.inr ⟨rfl, ?_⟩
    have hr1 : azRes (zF16 g) (zF8 g) (zF g) (zU g) = 1#64 := by unfold azRes; rw [if_pos hres]
    have hfz := N.res hr1
    have hzt : ∀ a, InRange ptr (p.req * p.req2) a → (E true).mem.read8 a = 0#8 := fun a ha => by
      have hb48 := (hI.bf true).fb.2.2.2.1
      obtain ⟨a1, a2⟩ := ha
      have e : ptr + BitVec.ofNat 64 (a.toNat - ptr.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [Q772.toNat_add_of _ _ (by omega)]; omega
      rw [hEU true, ← e]
      exact hzf g hg idx hidx aid off (by rw [hs, hn]) hP.symm hfz _ (by omega)
    intro b a ha
    cases b
    · rw [blk_pub hc hI ha]; exact hzt a ha
    · exact hzt a ha
  · exact Or.inl rfl

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: from `malloc`'s return to the page loop

`afterMalloc`: from the return of `malloc` at `0x100b25c` (`PM`), `calloc` returns as
`HeapCallocOk` asks, given the page loop's contract `PL` (entered at `0x100b278` when
`req * req2 > 4095` and `__malloc_allzerop` returned `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- The page loop's contract, entered at `0x100b278`. -/
def PL (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State) (ptr : BitVec 64) :
    Prop :=
  ∀ (E S : Bool → State) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Bool → Option PState),
    I8 env p s E ptr False → (∀ b, RV (E b) (S b) 0x100b278#64 v dom (ps b)) → 0#5 ∈ dom →
    (∀ b, (E b).regs.read 19#5 = BitVec.ofNat 64 (p.req * p.req2)) →
    (∀ b, (E b).regs.read 20#5 = ptr) → 4095 < p.req * p.req2 → TR k s S (QC env p s)

theorem afterMalloc {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) {U : Bool → State} {ptr : BitVec 64}
    (hPM : ∀ b, PM env p (s b) (U b) ptr) (hlow : Arm64Ct.LowEq (Sx p (s false)) (U false) (U true))
    (hpl : PL k env p s ptr) : TR k s U (QC env p s) := by
  have hn48 := (hc.eb false).nlt
  have hI0 : I8 env p s U ptr False :=
    ⟨fun b => ⟨(hPM b).ci, (hPM b).fb, Q812X4.z_to_v4 (hPM b).mz⟩, hlow⟩
  have hR0 : ∀ b, RV (U b) (U b) 0x100b25c#64
      (fun j => if j = 19#5 then BitVec.ofNat 64 (p.req * p.req2) else ptr) [0#5, 19#5] none :=
    fun b => RV.self _ _ (hPM b).pc _ _ (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · simp; exact (hPM b).x0
      · simp; exact (hPM b).x19)
  -- mov x20, x0
  refine stR hc hI0 hR0 (by simp) 0xa25c 0x100b260#64
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) 20#5 ptr rfl
    (fun b => by
      rw [Q812W2.x_movx _ 20#5 0#5 rfl rfl, show (U b).regs.read 0#5 = ptr from (hPM b).x0, (hPM b).pc]
      rfl)
    (Or.inr (Or.inl rfl)) (fun E1 he1 hI1 hR1 => ?_)
  have c1 := hI1.lc hc
  -- cbz x0 (not taken)
  refine stB c1 hR1 0xa260 (.cbz .W64 false (.gpr 0#5) 0x8c#64) 0x100b264#64 rfl
    (fun b => by
      rw [x_cbzW _ 0#5 _ rfl (by rw [(hR1 b).rv 0#5 (by simp)]; simp [upd]; exact (hPM b).fb.1),
        (hR1 b).pc]; rfl)
    (fun S2 hS2 => ?_)
  -- adrp x1, 0x1011000
  refine stW c1 hS2 0xa264 0x100b268#64 (.adr true (.gpr 1#5) 0x6000#64) 1#5 0x1011000#64 rfl
    (fun b => by simp [(hS2 b).pc]) (fun S3 hS3 => ?_)
  -- ldr w1, [x1, #4]: `__malloc_replaced` is zero
  have hrep0 : ∀ b, (E1 b).mem.read32 0x1011004#64 = 0#32 ∧
      (E1 b).mem.canRead 0x1011004#64 4 = true := fun b => by
    obtain ⟨st, rs, _, _, _, hrep, _⟩ := (hI1.bf b).mi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hrep.1
    exact u32_read h
  refine stL c1 hS3 0xa268 0x100b26c#64 .W32 .W32 1#5 (.Offset (.gpr 1#5) 0x4#64) 0x1011004#64 0#64
    rfl (fun b => by simp [(hS3 b).rd]) (fun b => (hrep0 b).2) (fun b => by simp [(hrep0 b).1])
    (fun S4 hS4 => ?_) (fun _ => rfl)
  -- cbz w1 (taken)
  refine stB c1 hS4 0xa26c (.cbz .W32 false (.gpr 1#5) 0x78#64) 0x100b2e4#64 rfl
    (fun b => by simp [(hS4 b).rd, (hS4 b).pc]) (fun S5 hS5 => ?_)
  -- bl __malloc_allzerop
  refine stR hc hI1 hS5 (by simp) 0xa2e4 0x100cbb4#64 (.bl 0x18d0#64) 30#5 0x100b2e8#64 rfl
    (fun b => by rw [x_bl, (hS5 b).pc]; rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (fun E2 he2 hI2 hR2 => ?_)
  have hEU : ∀ b, (E2 b).mem = (U b).mem := fun b => by
    rw [he2 b]; show (S5 b).mem = _; rw [(hS5 b).mem, he1 b]
  have hx19 : ∀ b, (E2 b).regs.read 19#5 = BitVec.ofNat 64 (p.req * p.req2) := fun b => by
    rw [(hR2 b).rv 19#5 (by simp)]; simp [upd]
  have hx20 : ∀ b, (E2 b).regs.read 20#5 = ptr := fun b => by
    rw [(hR2 b).rv 20#5 (by simp)]; simp [upd]
  refine azBlock hc hI2 hEU (hPM true).mz
    (fun b => (hR2 b).restrict (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj; exact ⟨by simp, by simp [upd]⟩))
    (fun b => by rw [(hR2 b).rv 30 (by simp)]; simp [upd]) (fun T r hT hr => ?_)
  have c2 := hI2.lc hc
  rcases hr with rfl | ⟨rfl, hz⟩
  · -- cbz w0 (taken): back to 0x100b270
    refine stB c2 hT 0xa2e8 (.cbz .W32 false (.gpr 0#5) 0xffffffffffffff88#64) 0x100b270#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T1 hT1 => ?_)
    -- cmp x19, #0xfff
    refine stF c2 hT1 0xa270 0x100b274#64 (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0xfff#12 false)
      (fsub64 (BitVec.ofNat 64 (p.req * p.req2)) 0xfff#64) rfl
      (fun b => by simp [(hT1 b).fr.regs 19#5 (by decide), hx19 b, (hT1 b).pc, fsub64])
      (fun T2 hT2 => ?_)
    have e : (BitVec.ofNat 64 (p.req * p.req2)).toNat = p.req * p.req2 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hn : p.req * p.req2 ≤ 4095
    · refine stBt c2 hT2 0xa274 .LS 0x8c#64 0x100b300#64 rfl
        (by rw [c_ls64, e]; simp only [decide_eq_true_eq]; exact hn) (fun T3 hT3 => ?_)
      exact tailMs hk hc hI2 hT3 hx19 hx20 (Nat.le_refl _) (fun b a h1 h2 => absurd h1 h2)
    · refine stBn c2 hT2 0xa274 .LS 0x8c#64 0x100b278#64 rfl
        (by rw [c_ls64, e]; simp only [decide_eq_false_iff_not]; exact hn) (fun T3 hT3 => ?_)
      exact hpl E2 T3 _ _ _ hI2 hT3 (by simp) hx19 hx20 (by omega)
  · -- cbz w0 (not taken): return
    refine stB c2 hT 0xa2e8 (.cbz .W32 false (.gpr 0#5) 0xffffffffffffff88#64) 0x100b2ec#64 rfl
      (fun b => by simp [(hT b).rd, (hT b).pc]) (fun T1 hT1 => ?_)
    exact exitRet hc.eb hc.l0 hI2.bf hI2.lo hT1 hx20 hz

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: steps of the page loop

Exec lemmas for `ldp` from a general register, `str` to the frame; `st21` (`str x21, [sp, #0x20]`:
`x21` saved, the frame's fifth doubleword now holds it), `ld21` (`ldr x21, [sp, #0x20]`: restored),
`stLp` (a pair load inside the block).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C


theorem rd64_zero (m : Memory) (a : BitVec 64) (h : m.read64 a = 0#64) (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = 0#8 := by
  unfold Mem.read64 at h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun x : BitVec 64 => x.getLsbD (8 * i + k)) h
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_zero] at this
  simp only [BitVec.getLsbD_zero]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) only [if_pos, if_neg] at this <;>
  first
  | (rw [show (8 * 0 + k : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 1 + k - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 2 + k - 8 - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 3 + k - 8 - 8 - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 4 + k - 8 - 8 - 8 - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 5 + k - 8 - 8 - 8 - 8 - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 6 + k - 8 - 8 - 8 - 8 - 8 - 8 : Nat) = k by omega] at this; exact this)
  | (rw [show (8 * 7 + k - 8 - 8 - 8 - 8 - 8 - 8 - 8 : Nat) = k by omega] at this; exact this)

theorem x_ldpg (u : State) (d1 d2 r : BitVec 5) (off ea : BitVec 64) (hr : (r == 31#5) = false)
    (hea : u.regs.read r + off = ea)
    (hr1 : Q772.RwN u.mem ea 8) (hr2 : Q772.RwN u.mem (ea + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 ea)).write d2
          (u.mem.read64 (ea + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset (.gpr r) off) = (ea, none) := by
    simp only [evalAddrMode, CpuState.readReg64, hr]; simp [hea]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldpg (u u' : State) (d1 d2 r : BitVec 5) (off ea : BitVec 64) (hd : u.dit = true)
    (hr : (r == 31#5) = false) (hea : u.regs.read r + off = ea)
    (hr1 : Q772.RwN u.mem ea 8) (hr2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off))
      = [.memRead ea 8, .memRead (ea + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset (.gpr r) off)).1 = ea := by
    simp only [evalAddrMode, CpuState.readReg64, hr]; simp [hea]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_str (u : State) (r : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw : Q772.RwN u.mem (u.sp + off) 8) (hr : (r == 31#5) = false) :
    execInstPure (.str .X64 (.gpr r) (.Offset .sp off)) u
      = { u with mem := u.mem.write64 (u.sp + off) (u.regs.read r), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw, Bool.not_true,
    Bool.false_eq_true, if_false, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, hr]

theorem e_str (u u' : State) (r : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true) (hw : Q772.RwN u.mem (u.sp + off) 8) :
    instEffects u u' (.str .X64 (.gpr r) (.Offset .sp off)) = [.memWrite (u.sp + off) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, if_true]


theorem lowEq_wr2 {S : Secrets} {u₁ u₂ : State} (hl : Arm64Ct.LowEq S u₁ u₂) (d : BitVec 5)
    (x₁ x₂ X' : BitVec 64) (hx : ¬ S.regs d → x₁ = x₂) :
    Arm64Ct.LowEq S { u₁ with regs := u₁.regs.write d x₁, pc := X' }
      { u₂ with regs := u₂.regs.write d x₂, pc := X' } := by
  obtain ⟨hr0, rest⟩ := hl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := rest
  refine ⟨fun i hi => ?_, a1, a2, a3, a4, a5, a6, a7, rfl, a9⟩
  show (u₁.regs.write d x₁).read i = (u₂.regs.write d x₂).read i
  rw [rd_wr, rd_wr]
  split
  · rename_i h; subst h; exact hx hi
  · exact hr0 i hi

/-- `str x21, [sp, #0x20]` at `0x100b27c`. -/
theorem st21 {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State}
    {Q : (Bool → State) → Prop} {ptr : BitVec 64} (hc : C8 env p s) (hI : I8 env p s E ptr False)
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100b27c#64 v dom (ps b)) (h0 : 0#5 ∈ dom)
    (H : ∀ E' : Bool → State, (∀ b, E' b = ({ S b with mem := (S b).mem.write64 (Bc (s b) + 0x20#64) ((s b).regs.read 21#5), pc := 0x100b280#64 } : State)) →
      I8 env p s E' ptr True → (∀ b, RV (E' b) (E' b) 0x100b280#64 v dom none) → TR k s E' Q) :
    TR k s S Q := by
  have hI1 := hI.rv hS h0
  have c := hI.lc hc
  have hg := c.good hS
  have hS0 := hc.st
  have hoth := hc.oth
  have hsp : ∀ b, (S b).sp = Bc (s b) := fun b => (hI1.bf b).ci.sp
  have hBe : ∀ b, Bc (s b) = Bc (s false) := fun b => by unfold Bc; rw [hc.spe b]
  have hal : ∀ b, (S b).spAligned = true := fun b => Q812W2.spAl _ (by
    rw [hsp b]; have := bc_toNat (hS0 b); have := (hc.eb b).al; omega)
  have e20 := fun b => bco (hS0 b) 0x20 (by omega)
  have hrw : ∀ b, Q772.RwN (S b).mem ((S b).sp + 0x20#64) 8 := fun b => by
    rw [hsp b]; exact (hI1.bf b).ci.frw (hS0 b) (hoth b) _ 0x20 (e20 b) (by omega)
  have h21 : ∀ b, (S b).regs.read 21#5 = (s b).regs.read 21#5 := fun b => (hI1.bf b).ci.r21 id
  have W := fun b => (hI1.bf b).ci.w21 (hS0 b) (hoth b) 0x100b280#64
  refine cst 0x100b27c#64 0xa27c (.str .X64 (.gpr 21#5) (.Offset .sp 0x20#64))
    [.memWrite (Bc (s false) + 0x20#64) 8]
    (fun b => ({ S b with mem := (S b).mem.write64 (Bc (s b) + 0x20#64) ((s b).regs.read 21#5), pc := 0x100b280#64 } : State)) rfl hg (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => by
      dsimp only
      rw [x_str _ _ _ (hal b) (hrw b) rfl, (hS b).pc, h21 b,
        show (S b).sp + 0x20#64 = Bc (s b) + 0x20#64 by rw [hsp b]]; rfl)
    (fun b => by rw [e_str _ _ _ _ ((hg b).2.2) (hal b) (hrw b), hsp b, hBe b])
    (Q772.clean_write _ _) (H _ (fun _ => rfl) ⟨fun b => ⟨(W b).1, ?_, ?_⟩, ?_⟩
      (fun b => RV.self _ _ rfl v dom (fun j hj => (hS b).rv j hj)))
  · obtain ⟨f1, f2, f3, f4, f5⟩ := (hI1.bf b).fb
    exact ⟨f1, f2, f3, f4, fun a ha => ⟨(W b).2.isRw (f5 a ha).1, (f5 a ha).2⟩⟩
  · exact minv_frame_v4_dev _ _ _ _ _ _ (S b) _ (hI1.bf b).mi ⟨fun a => ⟨(W b).2.perm a, (W b).2.vm a⟩,
      fun a _ ho _ => (W b).2.rd a (fun hs => ho (hoth b a hs)), rfl, rfl, rfl, rfl⟩
  · obtain ⟨hr0, hv0, hh0, hf0, hp0, hm0, hb0, hsp0, -, htp0, hfp0, hd0, he0, hs0, ho0⟩ := hI1.lo
    refine ⟨hr0, hv0, hh0, hf0, fun a => ?_, fun a => ?_, fun a ha => ?_, hsp0, rfl, htp0, hfp0,
      hd0, he0, hs0, ho0⟩
    · exact ((W false).2.perm a).trans ((hp0 a).trans ((W true).2.perm a).symm)
    · exact ((W false).2.vm a).trans ((hm0 a).trans ((W true).2.vm a).symm)
    · have hns : ¬ stackBelow p.stackLo (s false).sp a := fun h => ha (Or.inr h)
      have hns' : ¬ stackBelow p.stackLo (s true).sp a := by rw [hc.spe true]; exact hns
      exact ((W false).2.rd a hns).trans ((hb0 a ha).trans ((W true).2.rd a hns').symm)

/-- `ldr x21, [sp, #0x20]` at `0x100b2fc`. -/
theorem ld21 {k : State → State} {env : HeapEnv} {p : HeapArgs} {s E S : Bool → State}
    {Q : (Bool → State) → Prop} {ptr : BitVec 64} (hc : C8 env p s) (hI : I8 env p s E ptr True)
    {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)} {ps : Bool → Option PState}
    (hS : ∀ b, RV (E b) (S b) 0x100b2fc#64 v dom (ps b)) (h0 : 0#5 ∈ dom)
    (hn21 : ∀ j ∈ dom, j ≠ 21#5)
    (H : ∀ E' : Bool → State, (∀ b, E' b = ({ S b with regs := (S b).regs.write 21#5 ((s b).regs.read 21#5), pc := 0x100b300#64 } : State)) →
      I8 env p s E' ptr False → (∀ b, RV (E' b) (E' b) 0x100b300#64 v dom none) → TR k s E' Q) :
    TR k s S Q := by
  have hI1 := hI.rv hS h0
  have c := hI.lc hc
  have hg := c.good hS
  have hS0 := hc.st
  have hoth := hc.oth
  have hsp : ∀ b, (S b).sp = Bc (s b) := fun b => (hI1.bf b).ci.sp
  have hBe : ∀ b, Bc (s b) = Bc (s false) := fun b => by unfold Bc; rw [hc.spe b]
  have hal : ∀ b, (S b).spAligned = true := fun b => Q812W2.spAl _ (by
    rw [hsp b]; have := bc_toNat (hS0 b); have := (hc.eb b).al; omega)
  have e20 := fun b => bco (hS0 b) 0x20 (by omega)
  have hrw : ∀ b, Q772.RwN (S b).mem (Bc (s b) + 0x20#64) 8 := fun b =>
    (hI1.bf b).ci.frw (hS0 b) (hoth b) _ 0x20 (e20 b) (by omega)
  have hal' : ∀ b, checkAddrSPAligned (S b) (.Offset .sp 0x20#64) = true := fun b => hal b
  have hea : ∀ b, evalAddrMode (S b) (.Offset .sp 0x20#64) = (Bc (s b) + 0x20#64, none) :=
    fun b => by simp only [evalAddrMode, CpuState.readReg64]; rw [hsp b]
  refine cst 0x100b2fc#64 0xa2fc (.ldr .W64 .X64 false (.gpr 21#5) (.Offset .sp 0x20#64))
    [.memRead (Bc (s false) + 0x20#64) 8]
    (fun b => { S b with regs := (S b).regs.write 21#5 ((s b).regs.read 21#5), pc := 0x100b300#64 })
    rfl hg (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => by
      rw [Q772.exec_ldr (S b) .W64 .X64 21#5 (.Offset .sp 0x20#64) (Bc (s b) + 0x20#64)
        ((s b).regs.read 21#5) rfl (hal' b) (hea b) (Q772.canRead_rw (hrw b)) (by
          simp only [Q772.ldVal, Mem.readSized]; exact (hI1.bf b).ci.m21 trivial), (hS b).pc]
      rfl)
    (fun b => by
      rw [Q772.eff_ldr _ _ .W64 .X64 _ _ (Bc (s b) + 0x20#64) ((hg b).2.2) (hal' b)
        (by rw [hea b]) (Q772.canRead_rw (hrw b)), hBe b])
    (Q772.clean_read _ _)
    (H _ (fun _ => rfl) ⟨fun b => (hI1.bf b).same ((hI1.bf b).ci.unsave 0x100b300#64) rfl rfl rfl,
      lowEq_wr2 hI1.lo 21#5 _ _ _ (fun h => hc.l0.1 21#5 (fun h' => h (Or.inl h')))⟩
      (fun b => RV.self _ _ rfl v dom (fun j hj => by
        show ((S b).regs.write 21#5 _).read j = _
        rw [rd_wr, if_neg (hn21 j hj)]; exact (hS b).rv j hj)))

/-- A pair load `ldp d1, d2, [r, #off]` into `d1, d2 ≤ 18`, the same values in both runs. -/
theorem stLp {k : State → State} {s E S : Bool → State} {Q : (Bool → State) → Prop}
    (c : LC s E) {X : BitVec 64} {v : BitVec 5 → BitVec 64} {dom : List (BitVec 5)}
    {ps : Bool → Option PState} (hS : ∀ b, RV (E b) (S b) X v dom (ps b))
    (o : Nat) (X' : BitVec 64) (d1 d2 r : BitVec 5) (off ea x1 x2 : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) off)))
    (hr : (r == 31#5) = false) (hea : ∀ b, (S b).regs.read r + off = ea)
    (hr1 : ∀ b, Q772.RwN (E b).mem ea 8) (hr2 : ∀ b, Q772.RwN (E b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (E b).mem.read64 ea = x1) (hv2 : ∀ b, (E b).mem.read64 (ea + 8#64) = x2)
    (h : ∀ T : Bool → State,
      (∀ b, RV (E b) (T b) X' (upd (upd v d1 x1) d2 x2) (d2 :: d1 :: dom) (ps b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (hd1 : d1.toNat ≤ 18 := by decide) (hd2 : d2.toNat ≤ 18 := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b238 ≤ X.toNat ∧ ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hd1' : (d1 == 31#5) = false := by
    have : d1 ≠ 31#5 := by rintro rfl; simp at hd1
    simpa using this
  have hd2' : (d2 == 31#5) = false := by
    have : d2 ≠ 31#5 := by rintro rfl; simp at hd2
    simpa using this
  have hrS1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hr1 b
  have hrS2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hr2 b
  refine cst X o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b => { S b with regs := ((S b).regs.write d1 x1).write d2 x2, pc := X' }) hdec (c.good hS)
    (fun b => (hS b).pc) c.ra (c.spS hS)
    (fun b => by
      rw [x_ldpg (S b) d1 d2 r off ea hr (hea b) (hrS1 b) (hrS2 b) hd1' hd2',
        show (S b).mem.read64 ea = x1 by rw [(hS b).mem]; exact hv1 b,
        show (S b).mem.read64 (ea + 8#64) = x2 by rw [(hS b).mem]; exact hv2 b, (hS b).pc, hX'])
    (fun b => e_ldpg _ _ d1 d2 r off ea ((c.good hS b).2.2) hr (hea b) (hrS1 b) (hrS2 b))
    (Q772.clean_read2 _ _ _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  have H := hS b
  refine ⟨rfl, ?_, H.mem, fun j hj => ?_, H.fl⟩
  · exact ⟨fun j hj => by
      show (((S b).regs.write d1 x1).write d2 x2).read j = _
      rw [rd_wr, if_neg (by rintro rfl; omega), rd_wr, if_neg (by rintro rfl; omega)]
      exact H.fr.regs j hj,
      H.fr.sp, H.fr.vregs, H.fr.status, H.fr.tp, H.fr.fpsr, H.fr.dit, H.fr.excl, H.fr.os⟩
  · show (((S b).regs.write d1 x1).write d2 x2).read j = upd (upd v d1 x1) d2 x2 j
    rw [rd_wr, rd_wr]; unfold upd
    split
    · rfl
    split
    · rfl
    rcases List.mem_cons.1 hj with h' | h'
    · contradiction
    rcases List.mem_cons.1 h' with h'' | h''
    · contradiction
    exact H.rv j h''

end Q812C4

end
end

section
section
/-!
# q812 `calloc`: the page loop (`0x100b278`–`0x100b2cc`, `0x100b2fc`)

`pageLoop` proves the contract `PL`: `x19 = ptr + n`, `x2 = x19 & 0xfff`; at the head (`LHP`),
`memset(x19 - x2, 0, x2)`; then the tail `memset` once fewer than a page is left, or a backwards
scan (`SCP`) of the page below for a nonzero 16-byte word.  Both runs read the same (public) block
bytes, so they take the same branches.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C4

open Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_subr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n - u.regs.read m), pc := u.pc + 4#64 } := by
  simp [hd, hn, hm, awc_sub]

theorem x_addr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n + u.regs.read m), pc := u.pc + 4#64 } := by
  simp [hd, hn, hm, Q812W2.addWC_add]

theorem x_orr (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read n ||| u.regs.read m), pc := u.pc + 4#64 } := by
  simp [hd, hn, hm]

theorem x_sub16 (u : State) :
    execInstPure (.addSubImm .W64 .SUB (.gpr 19#5) (.gpr 19#5) 0x010#12 false) u
      = { u with regs := u.regs.write 19#5 (u.regs.read 19#5 - 16#64), pc := u.pc + 4#64 } := by
  simp [awc_m16]

theorem x_sub4096 (u : State) :
    execInstPure (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 true) u
      = { u with regs := u.regs.write 0#5 (u.regs.read 0#5 - 0x1000#64), pc := u.pc + 4#64 } := by
  simp
  congr 1; unfold AddWithCarry64; simp; bv_omega

theorem x_cmpr (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := fsub64 (u.regs.read n) (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [hn, hm, fsub64]

theorem x_cmp4095 (u : State) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0xfff#12 false) u
      = { u with pstate := fsub64 (u.regs.read 19#5) 0xfff#64, pc := u.pc + 4#64 } := by
  simp [fsub64]

theorem x_and4095 (u : State) :
    execInstPure (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 19#5) 0xfff#64) u
      = { u with regs := u.regs.write 2#5 (u.regs.read 19#5 &&& 0xfff#64), pc := u.pc + 4#64 } := by
  simp

theorem x_cbnzT (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [hr, h]


theorem tsub (x y : BitVec 64) (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]; have := x.isLt; omega

theorem or0 {a b : BitVec 64} (h : a ||| b = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have := congrArg (fun x : BitVec 64 => x.getLsbD i) h <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this <;>
    simp [this.1, this.2]

/-- The page loop's head at `0x100b288`: `x19 = q`, `x2 = i`, bytes from `q` to the block's end
zero. -/
def LHP (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State)
    (ptr q i : BitVec 64) : Prop :=
  ∀ (E S : Bool → State) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Bool → Option PState),
    I8 env p s E ptr True → (∀ b, RV (E b) (S b) 0x100b288#64 v dom (ps b)) → 2#5 ∈ dom →
    v 2#5 = i → (∀ b, (E b).regs.read 19#5 = q) → (∀ b, (E b).regs.read 20#5 = ptr) →
    (∀ b, (E b).regs.read 21#5 = 0x1000#64) →
    (∀ b a, q.toNat ≤ a.toNat → a.toNat < ptr.toNat + p.req * p.req2 → (E b).mem.read8 a = 0#8) →
    TR k s S (QC env p s)

/-- The scan's state at `0x100b2ac`. -/
def SCP (k : State → State) (env : HeapEnv) (p : HeapArgs) (s : Bool → State)
    (ptr d j : BitVec 64) : Prop :=
  ∀ (E S : Bool → State) (v : BitVec 5 → BitVec 64) (dom : List (BitVec 5))
    (ps : Bool → Option PState),
    I8 env p s E ptr True → (∀ b, RV (E b) (S b) 0x100b2ac#64 v dom (ps b)) → 0#5 ∈ dom →
    4#5 ∈ dom → v 0#5 = d - 0x1000#64 → v 4#5 = 0x1000#64 - d →
    (∀ b, (E b).regs.read 19#5 = j) → (∀ b, (E b).regs.read 20#5 = ptr) →
    (∀ b, (E b).regs.read 21#5 = 0x1000#64) →
    (∀ b a, j.toNat ≤ a.toNat → a.toNat < ptr.toNat + p.req * p.req2 → (E b).mem.read8 a = 0#8) →
    TR k s S (QC env p s)

theorem scanStep {k : State → State} {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hc : C8 env p s) {ptr d j : BitVec 64}
    (hd1 : ptr.toNat + 4096 ≤ d.toNat) (hd2 : d.toNat ≤ ptr.toNat + p.req * p.req2)
    (hj1 : d.toNat - 4096 + 16 ≤ j.toNat) (hj2 : j.toNat ≤ d.toNat)
    (hL : ∀ q i : BitVec 64, q.toNat - i.toNat = d.toNat - 4096 → i.toNat ≤ q.toNat →
      q.toNat ≤ ptr.toNat + p.req * p.req2 → LHP k env p s ptr q i)
    (hnext : d.toNat - 4096 + 16 < j.toNat → SCP k env p s ptr d (j - 16#64)) :
    SCP k env p s ptr d j := by
  intro E S v dom ps hI hS h0 h4 hv0 hv4 h19 h20 h21 hz
  have c := hI.lc hc
  have hb48 : ptr.toNat + p.req * p.req2 ≤ 2 ^ 48 := (hI.bf false).fb.2.2.2.1
  have hea : (j - 16#64).toNat = j.toNat - 16 := tsub _ _ (by simp; omega)
  have hinb : ∀ i, i < 16 → InRange ptr (p.req * p.req2) (j - 16#64 + BitVec.ofNat 64 i) ∧
      (j - 16#64 + BitVec.ofNat 64 i).toNat = j.toNat - 16 + i := fun i hi => by
    have e : (j - 16#64 + BitVec.ofNat 64 i).toNat = j.toNat - 16 + i := by
      rw [Q772.toNat_add_of _ _ (by omega), hea]
    exact ⟨⟨by omega, by omega⟩, e⟩
  have hrw : ∀ b i, i < 16 → IsRw (E b).mem (j - 16#64 + BitVec.ofNat 64 i) := fun b i hi =>
    ((hI.bf b).fb.2.2.2.2 _ (hinb i hi).1).1
  have e8 : ∀ i, i < 8 → j - 16#64 + 8#64 + BitVec.ofNat 64 i = j - 16#64 + BitVec.ofNat 64 (8 + i) :=
    fun i hi => by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hr1 : ∀ b, Q772.RwN (E b).mem (j - 16#64) 8 := fun b i hi => hrw b i (by omega)
  have hr2 : ∀ b, Q772.RwN (E b).mem (j - 16#64 + 8#64) 8 := fun b i hi => by
    rw [e8 i hi]; exact hrw b (8 + i) (by omega)
  have hpub : ∀ b i, i < 16 → (E b).mem.read8 (j - 16#64 + BitVec.ofNat 64 i) =
      (E false).mem.read8 (j - 16#64 + BitVec.ofNat 64 i) := fun b i hi => by
    cases b
    · rfl
    · exact (blk_pub hc hI (hinb i hi).1).symm
  have hv1 : ∀ b, (E b).mem.read64 (j - 16#64) = (E false).mem.read64 (j - 16#64) := fun b =>
    rd64_congr (fun i hi => hpub b i (by omega))
  have hv2 : ∀ b, (E b).mem.read64 (j - 16#64 + 8#64) = (E false).mem.read64 (j - 16#64 + 8#64) :=
    fun b => rd64_congr (fun i hi => by rw [e8 i hi]; exact hpub b (8 + i) (by omega))
  -- ldp x5, x3, [x19, #-16]
  refine stLp c hS 0xa2ac 0x100b2b0#64 5#5 3#5 19#5 0xfffffffffffffff0#64 (j - 16#64)
    ((E false).mem.read64 (j - 16#64)) ((E false).mem.read64 (j - 16#64 + 8#64)) rfl rfl
    (fun b => by rw [(hS b).fr.regs 19#5 (by decide), h19 b]; bv_omega) hr1 hr2 hv1 hv2
    (fun T1 hT1 => ?_)
  -- add x2, x19, x4
  refine stW c hT1 0xa2b0 0x100b2b4#64 (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 19#5) (.gpr 4#5) .LSL 0)
    2#5 (j + (0x1000#64 - d)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hT1 b).fr.regs 19#5 (by decide), h19 b,
        (hT1 b).rd 4#5 (by simp [h4]), (hT1 b).pc]
      simp [upd, hv4])
    (fun T2 hT2 => ?_)
  -- orr x3, x3, x5
  refine stW c hT2 0xa2b4 0x100b2b8#64 (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0)
    3#5 ((E false).mem.read64 (j - 16#64 + 8#64) ||| (E false).mem.read64 (j - 16#64)) rfl
    (fun b => by
      rw [x_orr _ _ _ _ rfl rfl rfl, (hT2 b).rd 3#5 (by simp), (hT2 b).rd 5#5 (by simp), (hT2 b).pc]
      simp [upd])
    (fun T3 hT3 => ?_)
  have hx3 : ∀ b, (T3 b).regs.read 3#5 =
      ((E false).mem.read64 (j - 16#64 + 8#64) ||| (E false).mem.read64 (j - 16#64)) := fun b => by
    rw [(hT3 b).rd 3#5 (by simp)]; simp [upd]
  by_cases hnz : ((E false).mem.read64 (j - 16#64 + 8#64) ||| (E false).mem.read64 (j - 16#64)) = 0#64
  · -- cbnz x3 (not taken)
    refine stB c hT3 0xa2b8 (.cbz .W64 true (.gpr 3#5) 0xffffffffffffffd0#64) 0x100b2bc#64 rfl
      (fun b => by rw [x_cbnzW _ 3#5 _ rfl (by rw [hx3 b]; exact hnz), (hT3 b).pc]; rfl)
      (fun T4 hT4 => ?_)
    have hw := or0 hnz
    have hz16 : ∀ b i, i < 16 → (E b).mem.read8 (j - 16#64 + BitVec.ofNat 64 i) = 0#8 :=
      fun b i hi => by
        rw [hpub b i hi]
        by_cases h8 : i < 8
        · exact rd64_zero _ _ hw.2 i h8
        · have := rd64_zero _ _ hw.1 (i - 8) (by omega)
          rw [e8 (i - 8) (by omega), show 8 + (i - 8) = i by omega] at this
          exact this
    have hz' : ∀ b a, j.toNat - 16 ≤ a.toNat → a.toNat < ptr.toNat + p.req * p.req2 →
        (E b).mem.read8 a = 0#8 := fun b a h1 h2 => by
      by_cases ha : j.toNat ≤ a.toNat
      · exact hz b a ha h2
      · have e : j - 16#64 + BitVec.ofNat 64 (a.toNat - (j.toNat - 16)) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [(hinb _ (by omega)).2]; omega
        rw [← e]; exact hz16 b _ (by omega)
    -- sub x19, x19, #0x10
    refine stR hc hI hT4 (by simp [h0]) 0xa2bc 0x100b2c0#64
      (.addSubImm .W64 .SUB (.gpr 19#5) (.gpr 19#5) 0x010#12 false) 19#5 (j - 16#64) rfl
      (fun b => by rw [x_sub16, (hT4 b).fr.regs 19#5 (by decide), h19 b, (hT4 b).pc]; rfl)
      (Or.inl rfl) (fun E5 he5 hI5 hR5 => ?_)
    have c5 := hI5.lc hc
    have m5 : ∀ b, (E5 b).mem = (E b).mem := fun b => by rw [he5 b]; exact (hT4 b).mem
    have r5 : ∀ b (r : BitVec 5), 18 < r.toNat → r ≠ 19#5 → (E5 b).regs.read r = (E b).regs.read r :=
      fun b r h1 h2 => by
        rw [he5 b]; show ((T4 b).regs.write 19#5 _).read r = _
        rw [rd_wr, if_neg h2]; exact (hT4 b).fr.regs r h1
    have x19' : ∀ b, (E5 b).regs.read 19#5 = j - 16#64 := fun b => by
      rw [he5 b]; show ((T4 b).regs.write 19#5 _).read 19#5 = _; rw [rd_wr, if_pos rfl]
    have x20' : ∀ b, (E5 b).regs.read 20#5 = ptr := fun b => by
      rw [r5 b 20#5 (by decide) (by decide)]; exact h20 b
    have x21' : ∀ b, (E5 b).regs.read 21#5 = 0x1000#64 := fun b => by
      rw [r5 b 21#5 (by decide) (by decide)]; exact h21 b
    -- cmp x0, x19
    refine stF c5 hR5 0xa2c0 0x100b2c4#64 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 19#5) .LSL 0)
      (fsub64 (d - 0x1000#64) (j - 16#64)) rfl
      (fun b => by
        rw [x_cmpr _ _ _ rfl rfl, (hR5 b).rd 0#5 (by simp [h0]), (hR5 b).rd 19#5 (by simp),
          (hR5 b).pc]
        simp [upd, hv0])
      (fun T6 hT6 => ?_)
    have edd : (d - 0x1000#64).toNat = d.toNat - 4096 := tsub _ _ (by simp; omega)
    by_cases hlast : d.toNat - 4096 + 16 < j.toNat
    · refine stBt c5 hT6 0xa2c4 .NE 0xffffffffffffffe8#64 0x100b2ac#64 rfl
        (by
          rw [c_ne64]; simp only [decide_eq_true_eq, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [edd, hea] at this; omega)
        (fun T7 hT7 => ?_)
      exact hnext hlast E5 T7 _ _ _ hI5 hT7 (by simp [h0]) (by simp [h4]) (by simp [upd, hv0])
        (by simp [upd, hv4]) x19' x20' x21'
        (fun b a h1 h2 => by rw [m5 b]; exact hz' b a (by rw [hea] at h1; exact h1) h2)
    · have heq : d - 0x1000#64 = j - 16#64 := by
        apply BitVec.eq_of_toNat_eq; rw [edd, hea]; omega
      refine stBn c5 hT6 0xa2c4 .NE 0xffffffffffffffe8#64 0x100b2c8#64 rfl
        (by rw [c_ne64, heq]; simp) (fun T7 hT7 => ?_)
      -- mov x2, #0
      refine stW c5 hT7 0xa2c8 0x100b2cc#64 (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) 2#5 0#64 rfl
        (fun b => by rw [x_movz64 _ 2#5 _ rfl, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
      -- b 0x100b288
      refine stB c5 hT8 0xa2cc (.b 0xffffffffffffffbc#64) 0x100b288#64 rfl
        (fun b => by rw [Q812W2.x_b, (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
      exact hL (j - 16#64) 0#64 (by rw [hea]; simp; omega) (by simp) (by rw [hea]; omega)
        E5 T9 _ _ _ hI5 hT9 (by simp) (by simp [upd]) x19' x20' x21'
        (fun b a h1 h2 => by rw [m5 b]; exact hz' b a (by rw [hea] at h1; exact h1) h2)
  · -- cbnz x3 (taken): back to the head with `x19 = j`
    refine stB c hT3 0xa2b8 (.cbz .W64 true (.gpr 3#5) 0xffffffffffffffd0#64) 0x100b288#64 rfl
      (fun b => by rw [x_cbnzT _ 3#5 _ rfl (by rw [hx3 b]; exact hnz), (hT3 b).pc]; rfl)
      (fun T4 hT4 => ?_)
    have ei : (j + (0x1000#64 - d)).toNat = j.toNat + 4096 - d.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_sub]; have := d.isLt; have := j.isLt; simp; omega
    exact hL j (j + (0x1000#64 - d)) (by rw [ei]; omega) (by rw [ei]; omega) (by omega)
      E T4 _ _ _ hI hT4 (by simp) (by simp [upd]) h19 h20 h21 hz

theorem scan {k : State → State} {env : HeapEnv} {p : HeapArgs} {s : Bool → State}
    (hc : C8 env p s) {ptr d : BitVec 64}
    (hd1 : ptr.toNat + 4096 ≤ d.toNat) (hd2 : d.toNat ≤ ptr.toNat + p.req * p.req2)
    (hL : ∀ q i : BitVec 64, q.toNat - i.toNat = d.toNat - 4096 → i.toNat ≤ q.toNat →
      q.toNat ≤ ptr.toNat + p.req * p.req2 → LHP k env p s ptr q i) :
    ∀ n (j : BitVec 64), j.toNat = d.toNat - 4096 + 16 * (n + 1) → j.toNat ≤ d.toNat →
      SCP k env p s ptr d j := by
  intro n
  induction n with
  | zero =>
    intro j hj1 hj2
    exact scanStep hc hd1 hd2 (by omega) hj2 hL (fun h => absurd h (by omega))
  | succ n ih =>
    intro j hj1 hj2
    refine scanStep hc hd1 hd2 (by omega) hj2 hL (fun _ => ih _ ?_ ?_)
    · rw [tsub _ _ (by simp; omega)]; simp; omega
    · rw [tsub _ _ (by simp; omega)]; simp; omega


theorem body {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) {ptr q i : BitVec 64}
    (hiq : i.toNat ≤ q.toNat) (hpq : ptr.toNat ≤ q.toNat - i.toNat)
    (hq : q.toNat ≤ ptr.toNat + p.req * p.req2)
    (IH : ∀ q' i' : BitVec 64, q'.toNat - i'.toNat < q.toNat - i.toNat → i'.toNat ≤ q'.toNat →
      ptr.toNat ≤ q'.toNat - i'.toNat → q'.toNat ≤ ptr.toNat + p.req * p.req2 →
      LHP k env p s ptr q' i') :
    LHP k env p s ptr q i := by
  intro E S v dom ps hI hS h2 hv2 h19 h20 h21 hz
  have c := hI.lc hc
  have hb48 : ptr.toNat + p.req * p.req2 ≤ 2 ^ 48 := (hI.bf false).fb.2.2.2.1
  have hdn : (q - i).toNat = q.toNat - i.toNat := tsub _ _ hiq
  -- sub x0, x19, x2
  refine stW c hS 0xa288 0x100b28c#64 (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 19#5) (.gpr 2#5) .LSL 0)
    0#5 (q - i) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, (hS b).fr.regs 19#5 (by decide), h19 b, (hS b).rd 2#5 h2, hv2,
        (hS b).pc]; rfl)
    (fun S1 hS1 => ?_)
  -- mov w1, #0
  refine stW c hS1 0xa28c 0x100b290#64 (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0000#16 0)
    1#5 0#64 rfl (fun b => by rw [x_movz32 _ 1#5 _ rfl, (hS1 b).pc]; rfl)
    (fun S2 hS2 => ?_)
  -- bl memset
  refine callMs hk hc hI hS2 (by simp) (by simp) (by simp [h2]) (dst := q - i) (len := i.toNat)
    (by simp [upd]) (by simp [upd]) (by simp [upd, hv2])
    (fun a ha => ⟨by have := ha.1; omega, by have := ha.2; omega⟩) (by omega)
    (fun U hIU hpcU hx0U hrU hzU hkU => ?_)
  have hx0' : ∀ b, (U b).regs.read 0#5 = q - i := fun b => hx0U b
  have zU : ∀ b a, (q - i).toNat ≤ a.toNat → a.toNat < ptr.toNat + p.req * p.req2 →
      (U b).mem.read8 a = 0#8 := fun b a h1 h2 => by
    by_cases ha : a.toNat < q.toNat
    · exact hzU b a ⟨h1, by omega⟩
    · rw [hkU b a (fun h => by have := h.2; omega) ⟨by omega, h2⟩]; exact hz b a (by omega) h2
  -- sub x19, x0, x20
  refine stR hc hIU (fun b => RV.self (U b) 0x100b294#64 (hpcU b) (fun _ => q - i) [0#5]
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; exact hx0' b))
    (by simp) 0xa294 0x100b298#64 (.addSubShift .W64 .SUB (.gpr 19#5) (.gpr 0#5) (.gpr 20#5) .LSL 0)
    19#5 (q - i - ptr) rfl
    (fun b => by
      rw [x_subr _ _ _ _ rfl rfl rfl, hx0' b, hrU b 20#5 (by decide) (by decide), h20 b, hpcU b]; rfl)
    (Or.inl rfl) (fun E1 he1 hI1 hR1 => ?_)
  have c1 := hI1.lc hc
  have m1 : ∀ b, (E1 b).mem = (U b).mem := fun b => by rw [he1 b]
  have r1 : ∀ b (r : BitVec 5), r ≠ 19#5 → (E1 b).regs.read r = (U b).regs.read r :=
    fun b r h => by rw [he1 b]; show ((U b).regs.write 19#5 _).read r = _; rw [rd_wr, if_neg h]
  have edp : (q - i - ptr).toNat = q.toNat - i.toNat - ptr.toNat := by
    rw [tsub _ _ (by rw [hdn]; exact hpq), hdn]
  -- cmp x19, #0xfff
  refine stF c1 hR1 0xa298 0x100b29c#64 (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0xfff#12 false)
    (fsub64 (q - i - ptr) 0xfff#64) rfl
    (fun b => by rw [x_cmp4095, (hR1 b).rd 19#5 (by simp), (hR1 b).pc]; simp [upd])
    (fun T1 hT1 => ?_)
  by_cases hfin : q.toNat - i.toNat - ptr.toNat ≤ 4095
  · -- b.ls taken: `ldr x21, [sp, #0x20]` and the tail `memset`
    refine stBt c1 hT1 0xa29c .LS 0x60#64 0x100b2fc#64 rfl
      (by rw [c_ls64, edp]; simp only [decide_eq_true_eq]; simp; omega) (fun T2 hT2 => ?_)
    refine ld21 hc hI1 hT2 (by simp) (by decide) (fun E2 he2 hI2 hR2 => ?_)
    have m2 : ∀ b, (E2 b).mem = (U b).mem := fun b => by
      rw [he2 b]; show (T2 b).mem = _; rw [(hT2 b).mem, m1 b]
    refine tailMs hk hc hI2 hR2 (len := (q - i - ptr).toNat)
      (fun b => by
        rw [he2 b]; show ((T2 b).regs.write 21#5 _).read 19#5 = _
        rw [rd_wr, if_neg (by decide), (hT2 b).rd 19#5 (by simp)]; unfold upd; rw [if_pos rfl]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
      (fun b => by
        rw [he2 b]; show ((T2 b).regs.write 21#5 _).read 20#5 = _
        rw [rd_wr, if_neg (by decide), (hT2 b).fr.regs 20#5 (by decide), r1 b 20#5 (by decide),
          hrU b 20#5 (by decide) (by decide), h20 b])
      (by rw [edp]; omega)
      (fun b a h1 h2 => by
        rw [m2 b]; refine zU b a ?_ h1.2
        have : ¬ (ptr.toNat ≤ a.toNat ∧ a.toNat < ptr.toNat + (q - i - ptr).toNat) := h2
        rw [edp] at this; rw [hdn]; have := h1.1; omega)
  · refine stBn c1 hT1 0xa29c .LS 0x60#64 0x100b2a0#64 rfl
      (by rw [c_ls64, edp]; simp only [decide_eq_false_iff_not]; simp; omega) (fun T2 hT2 => ?_)
    -- mov x19, x0
    refine stR hc hI1 hT2 (by simp) 0xa2a0 0x100b2a4#64
      (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 19#5 (q - i) rfl
      (fun b => by
        rw [Q812W2.x_movx _ 19#5 0#5 rfl rfl, (hT2 b).rd 0#5 (by simp), (hT2 b).pc]; simp [upd])
      (Or.inl rfl) (fun E3 he3 hI3 hR3 => ?_)
    have c3 := hI3.lc hc
    have r3 : ∀ b (r : BitVec 5), r ≠ 19#5 → 18 < r.toNat → (E3 b).regs.read r = (U b).regs.read r :=
      fun b r h h' => by
        rw [he3 b]; show ((T2 b).regs.write 19#5 _).read r = _
        rw [rd_wr, if_neg h, (hT2 b).fr.regs r h', r1 b r h]
    have x19E : ∀ b, (E3 b).regs.read 19#5 = q - i := fun b => by
      rw [he3 b]; show ((T2 b).regs.write 19#5 _).read 19#5 = _; rw [rd_wr, if_pos rfl]
    have x20E : ∀ b, (E3 b).regs.read 20#5 = ptr := fun b => by
      rw [r3 b 20#5 (by decide) (by decide), hrU b 20#5 (by decide) (by decide), h20 b]
    have x21E : ∀ b, (E3 b).regs.read 21#5 = 0x1000#64 := fun b => by
      rw [r3 b 21#5 (by decide) (by decide), hrU b 21#5 (by decide) (by decide), h21 b]
    have m3 : ∀ b, (E3 b).mem = (U b).mem := fun b => by
      rw [he3 b]; show (T2 b).mem = _; rw [(hT2 b).mem, m1 b]
    -- sub x0, x0, #0x1000
    refine stW c3 hR3 0xa2a4 0x100b2a8#64 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 true)
      0#5 (q - i - 0x1000#64) rfl
      (fun b => by rw [x_sub4096, (hR3 b).rd 0#5 (by simp), (hR3 b).pc]; simp [upd])
      (fun T4 hT4 => ?_)
    -- sub x4, x21, x19
    refine stW c3 hT4 0xa2a8 0x100b2ac#64 (.addSubShift .W64 .SUB (.gpr 4#5) (.gpr 21#5) (.gpr 19#5) .LSL 0)
      4#5 (0x1000#64 - (q - i)) rfl
      (fun b => by
        rw [x_subr _ _ _ _ rfl rfl rfl, (hT4 b).fr.regs 21#5 (by decide), x21E b,
          (hT4 b).fr.regs 19#5 (by decide), x19E b, (hT4 b).pc]; rfl)
      (fun T5 hT5 => ?_)
    refine scan hc (d := q - i) (by rw [hdn]; omega) (by rw [hdn]; omega)
      (fun q' i' hm h1 h2 => IH q' i' (by rw [hdn] at hm; omega) h1 (by rw [hdn] at hm; omega) h2)
      255 (q - i) (by rw [hdn]; omega) (Nat.le_refl _)
      E3 T5 _ _ _ hI3 hT5 (by simp) (by simp) (by simp [upd]) (by simp [upd]) x19E x20E x21E
      (fun b a h1 h2 => by rw [m3 b]; exact zU b a h1 h2)

theorem loopAll {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) (ptr : BitVec 64) :
    ∀ m (q i : BitVec 64), q.toNat - i.toNat = m → i.toNat ≤ q.toNat →
      ptr.toNat ≤ q.toNat - i.toNat → q.toNat ≤ ptr.toNat + p.req * p.req2 →
      LHP k env p s ptr q i := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q i hm h1 h2 h3
    exact body hk hc h1 h2 h3 (fun q' i' hlt h1' h2' h3' => ih _ (by omega) q' i' rfl h1' h2' h3')

theorem pageLoop {k : State → State} (hk : KernelOk k) {env : HeapEnv} {p : HeapArgs}
    {s : Bool → State} (hc : C8 env p s) (ptr : BitVec 64) : PL k env p s ptr := by
  intro E S v dom ps hI hS h0 h19 h20 hN
  have hb48 : ptr.toNat + p.req * p.req2 ≤ 2 ^ 48 := (hI.bf false).fb.2.2.2.1
  have eq : (ptr + BitVec.ofNat 64 (p.req * p.req2)).toNat = ptr.toNat + p.req * p.req2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- add x19, x20, x19
  refine stR hc hI hS h0 0xa278 0x100b27c#64
    (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 20#5) (.gpr 19#5) .LSL 0) 19#5
    (ptr + BitVec.ofNat 64 (p.req * p.req2)) rfl
    (fun b => by
      rw [x_addr _ _ _ _ rfl rfl rfl, (hS b).fr.regs 20#5 (by decide),
        (hS b).fr.regs 19#5 (by decide), h20 b, h19 b, (hS b).pc]; rfl)
    (Or.inl rfl) (fun E1 he1 hI1 hR1 => ?_)
  -- str x21, [sp, #0x20]
  refine st21 hc hI1 hR1 (by simp [h0]) (fun E2 he2 hI2 hR2 => ?_)
  have c2 := hI2.lc hc
  -- and x2, x19, #0xfff
  refine stW c2 hR2 0xa280 0x100b284#64 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 19#5) 0xfff#64)
    2#5 ((ptr + BitVec.ofNat 64 (p.req * p.req2)) &&& 0xfff#64) rfl
    (fun b => by rw [x_and4095, (hR2 b).rd 19#5 (by simp), (hR2 b).pc]; simp [upd])
    (fun T3 hT3 => ?_)
  -- mov x21, #0x1000
  refine stR hc hI2 hT3 (by simp [h0]) 0xa284 0x100b288#64 (.moveWide .W64 .MOVZ (.gpr 21#5) 0x1000#16 0)
    21#5 0x1000#64 rfl (fun b => by rw [x_movz64 _ 21#5 _ rfl, (hT3 b).pc]; rfl)
    (Or.inr (Or.inr (Or.inl ⟨rfl, trivial⟩))) (fun E4 he4 hI4 hR4 => ?_)
  have ei : ((ptr + BitVec.ofNat 64 (p.req * p.req2)) &&& 0xfff#64).toNat =
      (ptr.toNat + p.req * p.req2) % 4096 := by
    rw [BitVec.toNat_and, eq, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  refine loopAll hk hc ptr _ (ptr + BitVec.ofNat 64 (p.req * p.req2))
    ((ptr + BitVec.ofNat 64 (p.req * p.req2)) &&& 0xfff#64) rfl (by rw [ei, eq]; exact Nat.mod_le _ _)
    (by rw [ei, eq]; have := Nat.mod_lt (ptr.toNat + p.req * p.req2) (show 0 < 4096 by decide); omega)
    (by rw [eq]; exact Nat.le_refl _)
    E4 E4 _ _ _ hI4 hR4 (by simp) (by simp [upd]) (fun b => by rw [(hR4 b).rd 19#5 (by simp)]; simp [upd])
    (fun b => by
      rw [he4 b]; show ((T3 b).regs.write 21#5 _).read 20#5 = _
      rw [rd_wr, if_neg (by decide), (hT3 b).fr.regs 20#5 (by decide), he2 b]
      show (E1 b).regs.read 20#5 = _
      rw [he1 b]; show ((S b).regs.write 19#5 _).read 20#5 = _
      rw [rd_wr, if_neg (by decide), (hS b).fr.regs 20#5 (by decide), h20 b])
    (fun b => by rw [(hR4 b).rd 21#5 (by simp)]; simp [upd])
    (fun b a h1 h2 => by rw [eq] at h1; omega)

end Q812C4

end
end

section
section
/-!
# q812: `calloc` keeps `MInv_v4`

`calloc`'s prologue (`prologue`), the call of `malloc` (`callMalloc`), the code after it
(`afterMalloc`) and the page loop (`pageLoop`), composed by `Arm64Ct.ctCallOut_of_treach`.
-/

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.minv_callocOk_v4_dev :
    ∀ k, KernelOk k → HeapCallocOk (kernelProgram k) MInv_v4 := by
  intro k hk env
  unfold ChachaPolyCt.CtCall Arm64Ct.CtCall
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hil _ hpre hlow => ?_)
  have E : ∀ b, Q812C4.EB env p (s b) := fun b => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hpre b
    exact ⟨hpc b, hrun b, hil b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hc : Q812C4.C8 env p s := ⟨E, hlow⟩
  exact Q812C.prologue (fun b => (E b).ph) (B := Q812C.Bc (s false))
    (fun b => by unfold Q812C.Bc; rw [hc.spe b])
    (Q812C4.callMalloc hk E hlow (fun b => by unfold Q812C.Bc; rw [hc.spe b])
      (fun U ptr hPM hl => Q812C4.afterMalloc hk hc hPM hl (Q812C4.pageLoop hk hc ptr)))

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapCallocOk (kernelProgram k) MInv_v4 := by
  apply ChachaPolyCt.minv_callocOk_v4_dev <;> assumption

end
