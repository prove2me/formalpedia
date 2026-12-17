-- Prove2me | solution 1 for Q812AS.nestPostX_of_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:14:13.257987+00:00
-- url     : https://prove2.me/submissions/29037cd2-a175-44ed-8cad-084b70a6fb9e

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_fe.hex_38.Thm_Q812AS_nestEnframe_q851l

section
-- module Solutions.Q851L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

end Q772
end

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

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

end Q772
end

section
-- module Solutions.Q851L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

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

section
-- module Solutions.Q851L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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


theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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

section
-- module Solutions.Q851L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.Wrap2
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

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q851L.Q812.Calloc1
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega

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

section
-- module Solutions.Q851L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega

end Q812C
end

section
-- module Solutions.Q851L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

/-! ## The flags word of a `meta` -/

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

section
-- module Solutions.Q851L.Q812.ReallocN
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

/-! ## The size class of the request (brute force over the requests that fit in place) -/

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem units_le : ∀ i, i < 48 → sizeClassUnits i ≤ 8191 := by decide


/-! ## `set_size` instruction semantics -/

/-! ## The representation facts across `set_size`'s stores -/



/-! ## The in-place path -/

end Q812Re
end

section
-- module Solutions.Q851L.Q812.Realloc3S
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

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


/-! ## Memory helpers -/


/-! ## More instruction forms -/

end Q812R3S
end

section
-- module Solutions.Q851L.Q812.L2Step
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

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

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

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

theorem x_movw (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (((u.regs.read m).setWidth 32).setWidth 64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift32]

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

end mem

/-! ## Casting a view -/

/-! ## Stack windows -/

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

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_1
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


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


end Q812CF4
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd fsub64 fsub32 flog)
open Q812L2
open Q812Re (strN )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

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

end

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.L2Mmap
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

theorem x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

/-! ## The kernel's non-fixed anonymous `mmap` -/

attribute [local irreducible] sxtwV zx

end Q812L2
end

section
-- module Solutions.Q851L.Q812.AllocMetaV3_G
/-!
# q812 `__malloc_alloc_meta` (Brief R): the prologue, `0x100bb2c`–`0x100bb44`

`stp x29, x30, [sp, #-0x50]!; mov x29, sp; stp x19, x20, [sp, #0x10]; adrp x20, ctx; add x0,
x20, #0x218; ldr w0, [x0, #8]; cbz w0` — the frame, then `init_done` read: on to `0x100bb48`
(initialized) or `0x100bb88` (the first call's initialization). Also a pair store through a
general register (`sStpG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR rd_wr upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag sLd )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## A pair store through a register -/

theorem x_stpG (u : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 rt1 rt2 addr) u =
      { u with
        mem := (u.mem.write64 ea (u.readReg64 rt1)).write64 (ea + 8#64) (u.readReg64 rt2)
        pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, Q772.canWrite_rw hw1,
    Q772.canWrite_rw hw2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.writeSized, CpuState.setMem, CpuState.advancePC]

theorem e_stpG (u u' : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.stp .W64 rt1 rt2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea, pairMemWidth,
    MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `stp rt1, rt2, [addr]` of `x1 b`, `x2 b` at `ea`. -/
theorem sStpG (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (rt1 rt2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x1 x2 : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 rt1 rt2 addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, Q772.RwN (m b) ea 8) (hw2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 rt1 = x1 b) (hv2 : ∀ b, (S b).readReg64 rt2 = x2 b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
        (v b) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have r1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hw2 b
  refine stM hS hlt o _ (X + 4#64) SP (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64 _ (Q772.code_write64 _ (hS b).code (hw1 b))
      (Q772.rwN_write64 _ _ (hw2 b))

end

/-! ## The frame -/

end Q812AM3
end

section
-- module Solutions.Q851L.Q812.CoreImplS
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

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplT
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

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).fst = x + y := by
  unfold AddWithCarry64; simp; bv_omega

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplE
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

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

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

theorem upd_ne' (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5)
    (h : d.toNat ≠ j.toNat) : upd v d x j = v j := by
  unfold upd; rw [if_neg]; intro e; subst e; exact h rfl

theorem exW {P : Bool → (BitVec 5 → BitVec 64) → Prop} (h : ∀ b, ∃ w, P b w) :
    ∃ w : Bool → BitVec 5 → BitVec 64, ∀ b, P b (w b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplL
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

end Q812CI
end

section
-- module Solutions.Q851L.Q851.AllocSlot_A
/-!
# q812 `alloc_slot` (Brief T): the call's context and its stop

* `SPre`, `SPost`: the contract's pre- and postcondition (`ml2_allocSlotOk_v2`);
* `SC`: what both runs have at the entry;
* `QS`: the stop condition `ctCallOut_of_treach` asks;
* `CS k env d`: the contract restricted to `slotDepth sc ≤ d` (the induction's statement);
* `finalS`: `QS` at a return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.stk (c : SC env p s) (b : Bool) : StackOk p.stackLo (allocSlotStack p.sc) (s b) :=
  (c.pre b).2.2.2.2.2.2.2.2.1
theorem SC.sc48 (c : SC env p s) : p.sc < 48 := (c.pre false).2.2.2.2.2.2.2.2.2.2.2.1

theorem SC.sp (c : SC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_B
/-!
# q812 `alloc_slot` (Brief T): the prologue and the first dispatch, `0x100be24`–`0x100be5c`

`stp x29, x30, [sp, #-0x60]!; mov x29, sp; stp x23, x24, [sp, #0x30]; sxtw x23, w0;
stp x21, x22, [sp, #0x20]; adrp x22, ctx; add x3, x22, #0x218; stp x25, x26, [sp, #0x40];
mov x25, x1; add x1, x23, #0xa; mov x21, x23; ldr x2, [x3, x1, lsl #3]; cbz x2; ldr w0, [x2, #0x18];
cbnz w0` and, for an empty ring, `stp x19, x20, [sp, #0x10]; stp x27, x28, [sp, #0x50]`.

* `aM`, `aM2`: the frame after the prologue (and after the lazy saves of `x19`, `x20`, `x27`, `x28`);
* `aR`: the registers after the prologue;
* `mxA`: the context words and the head group's masks at any memory that only wrote the frame;
* `proRun`: the run from the entry to the three continuations (`0x100c02c` fast claim,
  `0x100be60` empty avail mask, `0x100c0a4` `alloc_group` with an empty ring).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag sLd)
open Q812CI (fa MX hgOf avOf fmOf )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## The frame -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.sp96 (c : SC env p s) : 0x60 ≤ (s false).sp.toNat := by
  have := (c.stk false).1; unfold allocSlotStack at this; omega

theorem SC.aBn (c : SC env p s) : (aB (s false).sp).toNat = (s false).sp.toNat - 0x60 :=
  toNat_subc _ 0x60 c.sp96 (by decide) (by decide)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_F
/-!
# q812 `alloc_slot` (Brief T): the fast claim `FastK`

* `finS`: `QS` at the return of a syscall-free path that wrote the frame and the bytes `HW`
  (copy of `Q812AM3.finNS` for `SPost`);
* `mbody_avF`: `Q812CI.mbody_av` for any `meta` slots in flight;
* `fastK`: the head group's `avail_mask` is nonzero: `claimRun`, then `finS` with the entry's
  pure state and the slot `ctz32Pure avail`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (Ag)
open Q812CI (fa clM MX hgOf avOf fmOf clS AvB u32At_w32 ML)

theorem aB_add (SP : BitVec 64) : aB SP + 0x60#64 = SP := by
  unfold aB
  rw [BitVec.add_assoc, show (0xffffffffffffffa0#64 + 0x60#64 : BitVec 64) = 0#64 from by decide,
    BitVec.add_zero]

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem SC.ra_ne' (c : SC env p s) (b : Bool) {x : BitVec 64} (h1 : x ≠ 0x100ca5c#64)
    (h2 : x ≠ 0x100c510#64) : x ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h
  · exact h1 h
  · exact h2 h

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem x_sxtwN (u : State) (d n : BitVec 5) (c : Nat) (hc : c < 2 ^ 31)
    (h : u.regs.read n = BitVec.ofNat 64 c) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  have h31 : (BitVec.ofNat 64 c)[31] = false := by
    first
      | simp [Nat.testBit_lt_two_pow hc]
      | (simp; exact Nat.testBit_lt_two_pow hc)
      | (rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hc])
  simp (config := {decide := true}) [h, hd, hn, h31]
  congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM1
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 1 (`0x100c27c`–`0x100c2c4`)

After `mmap` returned `x0 = base`: `cmn x0, #1; b.eq` (not taken: `base < 2^48`), then the start of
the group's set-up: `x26 = len >> 12` (pages), `x3 = m->flags` word with the pages inserted
(`bfi x3, x26, #12, #52`) stored back, `x1 = (0xff0 / size) - 1` clamped to `[0, cnt - 1]` (the
`active_idx`), `x2 = cnt - 1`, `x28 = sxtw cnt`, `ctx.mmap_counter += 1`.

`segA`: generic in the memory and the registers.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Instructions -/

theorem xg_sub1 (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) 0x001#12 false) u =
      { u with regs := u.regs.write d (sub1V (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [hd, hn]; rfl

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM2
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 2 (`0x100c2c8`–`0x100c348`)

`usage_by_class[sc] += cnt`, `m->avail_mask = (2 << active_idx) - 1`, `m->mem = base`,
`m->freed_mask = (2 << (cnt - 1)) - 1 - avail`, `base->meta = m`, `base->active_idx`,
`m->avail_mask -= 1` (the claim of slot 0), the low half of the flags word (`last_idx`, `freeable`,
`sizeclass`), then `cbz m->next` (taken) to `queue` at `0x100c6f0`.

`segB`: generic in the memory and the registers; `mB` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Facts -/

theorem uAd_eq : ∀ sc, sc < 48 →
    mallocCtxAddr + (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst <<< 3 = uAd sc := by decide

theorem sw_sub1 (x : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (sub1V x)) = sub1V x := by
  unfold sub1V; apply BitVec.eq_of_toNat_eq; simp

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

/-- Distinct bytes of two disjoint ranges. -/
theorem neB {a e : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : e.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ e.toNat ∨ e.toNat + k ≤ a.toNat) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 i ≠ e + BitVec.ofNat 64 j := by
  intro i hi j hj hx
  have := congrArg BitVec.toNat hx
  rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

/-- Bytes of one range at distinct offsets. -/
theorem neO {a : BitVec 64} {x n y k : Nat} (ha : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64) (hy : y + k ≤ 64)
    (h : x + n ≤ y ∨ y + k ≤ x) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 y + BitVec.ofNat 64 j := by
  intro i hi j hj hx'
  have := congrArg BitVec.toNat hx'
  rw [add_ofNat_add, add_ofNat_add, toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

theorem nb {a ea : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : ea.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) (bs : List (BitVec 8)) (hbs : bs.length = n)
    (sz : MemWidth) (hsz : sz.bytes = k) :
    ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j :=
  fun i hi j hj => neB ha he h i (by omega) j (by omega)

theorem rwO {m : Memory} {a : BitVec 64} (h : ∀ i, i < 40 → IsRw m (a + BitVec.ofNat 64 i))
    {x n : Nat} (hn : x + n ≤ 40) : Q772.RwN m (a + BitVec.ofNat 64 x) n := fun i hi => by
  rw [add_ofNat_add]; exact h _ (by omega)

/-! ## Instructions -/

theorem xg_andI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (and32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, and32]

theorem xg_orrI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .ORR (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (orr32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, orr32]

theorem xg_lslv (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W32 .LSLV (.gpr d) (.gpr n) (.gpr m)) u =
      { u with regs := u.regs.write d (lslv32 (u.regs.read n) (u.regs.read m)), pc := u.pc + 4#64 } := by
  simp [execDataProc2, hd, hn, hm, lslv32]

theorem xg_orrL6 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) u =
      { u with regs := u.regs.write 2#5 (orrL6 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orrL6]

theorem xg_orr0 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) u =
      { u with regs := u.regs.write 2#5 (orr0 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orr0]

theorem xg_mvn (u : State) :
    execInstPure (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 4#5 (mvn32 (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, mvn32]

theorem xg_add32 (u : State) :
    execInstPure (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 3#5 (add32 (u.regs.read 3#5) (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, add32]

theorem xg_bfi5 (u : State) :
    execInstPure (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) u =
      { u with regs := u.regs.write 3#5 (bfi5 (u.regs.read 3#5) (u.regs.read 1#5)), pc := u.pc + 4#64 } := by
  simp [bfi5]

theorem xg_add64 (u : State) :
    execInstPure (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) u =
      { u with regs := u.regs.write 28#5 (u.regs.read 5#5 + u.regs.read 28#5), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, Q812W2.addWC_add]

theorem xg_add3a (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) u =
      { u with regs := u.regs.write 6#5 (AddWithCarry64 (u.regs.read 23#5) 58#64 false).fst, pc := u.pc + 4#64 } := by
  simp

theorem xg_cbzT (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

/-! ## The run -/

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c2c8`–`0x100c348` (then `queue` at `0x100c6f0`). -/
theorem segB {S : Bool → State} {ps : Bool → Option PState} {base mA a1 c2 x28 : BitVec 64} {sc : Nat}
    {u : Bool → BitVec 64} {hb : Bool → BitVec 8} {H : Bool → BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c2c8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (e0 : ∀ b, v b 0#5 = base) (e1 : ∀ b, v b 1#5 = a1) (e2 : ∀ b, v b 2#5 = c2)
    (e19 : ∀ b, v b 19#5 = mA) (e21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (e22 : ∀ b, v b 22#5 = 0x1011000#64) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (e28 : ∀ b, v b 28#5 = x28) (hsc : sc < 48)
    (hA : mA.toNat + 64 < 2 ^ 64) (hBs : base.toNat + 16 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ base.toNat ∨ base.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : base.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ base.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (m b) (base + BitVec.ofNat 64 i))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hhb : ∀ b, (m b).read8 (base + 8#64) = hb b)
    (hH : ∀ b, BytesAt (m b) (mA + 0x20#64) (leBytes16 (H b)))
    (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
      (∀ b, ∃ w, SV (E b) (T b) 0x100c6f0#64 SP (mB (m b) mA base sc (u b) x28 a1 c2 (hb b) (H b)) w (pp b) (O b) ∧
        w 0#5 = sub1V (avV a1) ∧ w 22#5 = mallocCtxAddr ∧
        ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 21#5 →
          j ≠ 22#5 → j ≠ 28#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  have tC : mallocCtxAddr.toNat = 16847384 := rfl
  have tU : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
    unfold uAd; rw [toNat_addc _ _ (by rw [tC]; omega), tC]; omega
  have t8 : (mA + 8#64).toNat = mA.toNat + 8 := toNat_addc mA 8 (by omega)
  have t10 : (mA + 0x10#64).toNat = mA.toNat + 16 := toNat_addc mA 16 (by omega)
  have t18 : (mA + 0x18#64).toNat = mA.toNat + 24 := toNat_addc mA 24 (by omega)
  have t1c : (mA + 0x1c#64).toNat = mA.toNat + 28 := toNat_addc mA 28 (by omega)
  have t20 : (mA + 0x20#64).toNat = mA.toNat + 32 := toNat_addc mA 32 (by omega)
  have tb8 : (base + 8#64).toNat = base.toNat + 8 := toNat_addc base 8 (by omega)
  rw [tC] at dMC dBC
  have hc : ∀ b, Q772.Code (m b) := fun b => (hS b).code
  -- add x22, x22, #0x218
  refine stR hS hlt 0xb2c8 (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x218#12 false) 0x100c2cc#64 22#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, e22 b]; rfl) (fun T1 h1 => ?_)
  -- add x6, x23, #0x3a
  refine stR h1 hlt 0xb2cc (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) 0x100c2d0#64 6#5
    (fun _ => (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst) rfl
    (fun b => by rw [xg_add3a, (h1 b).regs, (h1 b).pc]; simp [upd, e23 b]) (fun T2 h2 => ?_)
  -- movz w3, #2
  refine stR h2 hlt 0xb2d0 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0002#16 0) 0x100c2d4#64 3#5
    (fun _ => 2#64) rfl (fun b => by simp [(h2 b).pc, execMoveWide]) (fun T3 h3 => ?_)
  -- and w21, w21, #0x3f
  refine stR h3 hlt 0xb2d4 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0x0000003f0000003f#64) 0x100c2d8#64 21#5
    (fun _ => and32 (BitVec.ofNat 64 sc) 63#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h3 b).regs, (h3 b).pc]; simp [upd, e21 b]) (fun T4 h4 => ?_)
  -- lsl w4, w3, w1
  refine stR h4 hlt 0xb2d8 (.dataProc2 .W32 .LSLV (.gpr 4#5) (.gpr 3#5) (.gpr 1#5)) 0x100c2dc#64 4#5
    (fun _ => lslv32 2#64 a1) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h4 b).regs, (h4 b).regs, (h4 b).pc]; simp [upd, e1 b])
    (fun T5 h5 => ?_)
  -- sub w4, w4, #1
  refine stR h5 hlt 0xb2dc (.addSubImm .W32 .SUB (.gpr 4#5) (.gpr 4#5) 0x001#12 false) 0x100c2e0#64 4#5
    (fun _ => avV a1) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h5 b).regs, (h5 b).pc]; simp [upd]; rfl) (fun T6 h6 => ?_)
  -- ldr x5, [x22, x6, lsl #3]
  refine sLd h6 hlt 0xb2e0 .W64 .X64 5#5 (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b) rfl
    (fun b => by simp [(h6 b).regs, upd]; exact uAd_eq sc hsc)
    (fun b => (Q812C.u64_read (hu b)).2)
    (fun b => by simp [(Q812C.u64_read (hu b)).1]) (fun T7 h7 => ?_)
  -- lsl w3, w3, w2
  refine stR h7 hlt 0xb2e4 (.dataProc2 .W32 .LSLV (.gpr 3#5) (.gpr 3#5) (.gpr 2#5)) 0x100c2e8#64 3#5
    (fun _ => lslv32 2#64 c2) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h7 b).regs, (h7 b).regs, (h7 b).pc]; simp [upd, e2 b])
    (fun T8 h8 => ?_)
  -- and w2, w2, #0x1f
  refine stR h8 hlt 0xb2e8 (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x0000001f0000001f#64) 0x100c2ec#64 2#5
    (fun _ => and32 c2 31#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h8 b).regs, (h8 b).pc]; simp [upd, e2 b]) (fun T9 h9 => ?_)
  -- add x28, x5, x28
  refine stR h9 hlt 0xb2ec (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) 0x100c2f0#64 28#5
    (fun b => u b + x28) rfl
    (fun b => by rw [xg_add64, (h9 b).regs, (h9 b).regs, (h9 b).pc]; simp [upd, e28 b]) (fun T10 h10 => ?_)
  -- str x28, [x22, x6, lsl #3]
  have rU : ∀ b, Q772.RwN (m b) (uAd sc) 8 := fun b => Q812C.rwN_of (hu b) 8 (by simp [leBytes64])
  refine sSt h10 hlt 0xb2f0 .X64 (.gpr 0x1c#5) (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b + x28) rfl
    (fun b => by simp [(h10 b).regs, upd]; exact uAd_eq sc hsc) rU
    (fun b => by simp [(h10 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (hc b) (rU b)) (fun T11 h11 => ?_)
  -- str w4, [x19, #0x18]
  have r18 : ∀ b, Q772.RwN (m b) (mA + 0x18#64) 4 := fun b => rwO (hrA b) (x := 24) (n := 4) (by omega)
  have r10 : ∀ b, Q772.RwN (m b) (mA + 0x10#64) 8 := fun b => rwO (hrA b) (x := 16) (n := 8) (by omega)
  have r1c : ∀ b, Q772.RwN (m b) (mA + 0x1c#64) 4 := fun b => rwO (hrA b) (x := 28) (n := 4) (by omega)
  have r20 : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 2 := fun b => rwO (hrA b) (x := 32) (n := 2) (by omega)
  have rB0 : ∀ b, Q772.RwN (m b) base 8 := fun b i hi => hrB b i (by omega)
  have rB8 : ∀ b, Q772.RwN (m b) (base + 8#64) 1 := fun b i hi => by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]; exact hrB b _ (by omega)
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  refine sSt h11 hlt 0xb2f4 .W32 (.gpr 4#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h11 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r18 b))
    (fun b => by simp [(h11 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h11 b).code (kw _ _ _ (r18 b))) (fun T12 h12 => ?_)
  -- orr w2, w2, #0x20
  refine stR h12 hlt 0xb2f8 (.logicalImm .W32 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000002000000020#64) 0x100c2fc#64 2#5
    (fun _ => orr32 (and32 c2 31#64) 32#64) rfl
    (fun b => by rw [xg_orrI _ _ _ _ rfl rfl, (h12 b).regs, (h12 b).pc]; simp [upd]) (fun T13 h13 => ?_)
  -- str x0, [x19, #0x10]
  refine sSt h13 hlt 0xb2fc .X64 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h13 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (r10 b)))
    (fun b => by simp [(h13 b).regs, upd, e0 b])
    (fun b => Q812CI.code_wS _ _ _ (h13 b).code (kw _ _ _ (kw _ _ _ (r10 b)))) (fun T14 h14 => ?_)
  -- orr w2, w2, w21, lsl #6
  refine stR h14 hlt 0xb300 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) 0x100c304#64 2#5
    (fun _ => orrL6 (orr32 (and32 c2 31#64) 32#64) (and32 (BitVec.ofNat 64 sc) 63#64)) rfl
    (fun b => by rw [xg_orrL6, (h14 b).regs, (h14 b).regs, (h14 b).pc]; simp [upd]) (fun T15 h15 => ?_)
  -- ldr w4, [x19, #0x18]
  have av1 : ∀ b, U32At ((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.u32At_w32 _ (kw _ _ _ (r18 b)))
      (fun i hi j hj => neO (a := mA) (x := 24) (n := 4) (y := 16) (k := 8) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes32] using hi) j hj)
  refine sLd h15 hlt 0xb304 .W32 .W32 4#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h15 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (av1 b)).2)
    (fun b => by simp only [Q772.ldVal, Mem.readSized, (Q812C.u32_read (av1 b)).1]; simp [sw_sub1, avV])
    (fun T16 h16 => ?_)
  -- mvn w4, w4
  refine stR h16 hlt 0xb308 (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100c30c#64 4#5
    (fun _ => mvn32 (avV a1)) rfl
    (fun b => by rw [xg_mvn, (h16 b).regs, (h16 b).pc]; simp [upd]) (fun T17 h17 => ?_)
  -- add w3, w3, w4
  refine stR h17 hlt 0xb30c (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100c310#64 3#5
    (fun _ => frV a1 c2) rfl
    (fun b => by rw [xg_add32, (h17 b).regs, (h17 b).regs, (h17 b).pc]; simp [upd]; rfl) (fun T18 h18 => ?_)
  -- str w3, [x19, #0x1c]
  refine sSt h18 hlt 0xb310 .W32 (.gpr 3#5) (.Offset (.gpr 0x13#5) 0x1c#64) (mA + 0x1c#64)
    (fun _ => frV a1 c2) rfl
    (fun b => by simp [(h18 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))
    (fun b => by simp [(h18 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h18 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))) (fun T19 h19 => ?_)
  -- str x19, [x0]
  refine sSt h19 hlt 0xb314 .X64 (.gpr 0x13#5) (.Offset (.gpr 0#5) 0#64) base
    (fun _ => mA) rfl
    (fun b => by simp [(h19 b).regs, upd, e0 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b)))))
    (fun b => by simp [(h19 b).regs, upd, e19 b])
    (fun b => Q812CI.code_wS _ _ _ (h19 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b))))))
    (fun T20 h20 => ?_)
  -- ldr x0, [x19, #0x10]
  have dbs : ∀ i, i < 8 → ∀ j, j < 8 → mA + 0x10#64 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    neB (by omega) (by omega) (by omega)
  have bs1 : ∀ b, U64At ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (mA + 0x10#64) base := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (u64At_w64 (kw _ _ _ (kw _ _ _ (r10 b))))
      (fun i hi j hj => neO (a := mA) (x := 16) (n := 8) (y := 28) (k := 4) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes64] using hi) j hj))
      (fun i hi j hj => dbs i (by simpa [leBytes64] using hi) j hj)
  refine sLd h20 hlt 0xb318 .W64 .X64 0#5 (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h20 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (bs1 b)).2)
    (fun b => by simp [(Q812C.u64_read (bs1 b)).1]) (fun T21 h21 => ?_)
  -- ldrb w3, [x0, #8]
  have hb0 : ∀ b, BytesAt (m b) (base + 8#64) [hb b] := fun b i hi => by
    have : i = 0 := by simpa using hi
    subst this
    refine ⟨by simpa using (rB8 b) 0 (by omega), by simpa using hhb b⟩
  have W1 := fun b (P : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (h : BytesAt (m b) P bs) (hl : bs.length = n)
      (d1 : P.toNat + n < 2 ^ 64) (d2 : P.toNat + n ≤ (uAd sc).toNat ∨ (uAd sc).toNat + 8 ≤ P.toNat) =>
    Q812CI.bytesAt_wS .X64 (uAd sc) (u b + x28) h (nb d1 (by omega) d2 bs hl .X64 rfl)
  have hb5 : ∀ b, BytesAt ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (base + 8#64) [hb b] := fun b =>
    Q812CI.bytesAt_wS .X64 base mA (Q812CI.bytesAt_wS .W32 (mA + 0x1c#64) (frV a1 c2)
      (Q812CI.bytesAt_wS .X64 (mA + 0x10#64) base (Q812CI.bytesAt_wS .W32 (mA + 0x18#64) (avV a1)
        (W1 b _ 1 _ (hb0 b) rfl (by omega) (by omega))
        (nb (a := base + 8#64) (ea := mA + 0x18#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x10#64) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x1c#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := base) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl)
  refine sLd h21 hlt 0xb31c .W32 .B8 3#5 (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => BitVec.setWidth 64 (hb b)) rfl
    (fun b => by simp [(h21 b).regs, upd])
    (fun b => Q772.canRead_rw (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simpa using ((hb5 b) 0 (by simp)).1))
    (fun b => by have := ((hb5 b) 0 (by simp)).2; simp at this; simp [this]) (fun T22 h22 => ?_)
  -- bfi w3, w1, #0, #5
  refine stR h22 hlt 0xb320 (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) 0x100c324#64 3#5
    (fun b => hdV (hb b) a1) rfl
    (fun b => by rw [xg_bfi5, (h22 b).regs, (h22 b).regs, (h22 b).pc]; simp [upd, e1 b]; rfl) (fun T23 h23 => ?_)
  -- strb w3, [x0, #8]
  refine sSt h23 hlt 0xb324 .B8 (.gpr 3#5) (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => hdV (hb b) a1) rfl
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b))))))
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h23 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b)))))))
    (fun T24 h24 => ?_)
  -- the three words read back from `mB6`
  have kH : ∀ b, BytesAt (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x20#64) (leBytes16 (H b)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 2 _ (hH b) rfl (by omega) (by omega))
        (nb (a := mA + 0x20#64) (ea := mA + 0x18#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x10#64) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x1c#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := base) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := base + 8#64) (n := 2) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kA : ∀ b, U32At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (av1 b)
        (nb (a := mA + 0x18#64) (ea := mA + 0x1c#64) (n := 4) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x18#64) (ea := base) (n := 4) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x18#64) (ea := base + 8#64) (n := 4) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kN : ∀ b, U64At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 8#64) 0#64 :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 8 _ (hnx b) rfl (by omega) (by omega))
        (nb (a := mA + 8#64) (ea := mA + 0x18#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x10#64) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x1c#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := base) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := base + 8#64) (n := 8) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  -- ldrh w21, [x19, #0x20]
  refine sLd h24 hlt 0xb328 .W32 .H16 21#5 (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => BitVec.setWidth 64 (H b)) rfl
    (fun b => by simp [(h24 b).regs, upd, e19 b])
    (fun b => (Q812C.u16_read (kH b)).2)
    (fun b => by have e := (Q812C.u16_read (kH b)).1; unfold mB6 at e; simp [e]) (fun T25 h25 => ?_)
  -- ldr w0, [x19, #0x18]
  refine sLd h25 hlt 0xb32c .W32 .W32 0#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h25 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (kA b)).2)
    (fun b => by
      have e := (Q812C.u32_read (kA b)).1; unfold mB6 at e
      simp only [Q772.ldVal, Mem.readSized, e]; simp [sw_sub1, avV])
    (fun T26 h26 => ?_)
  -- ldr x1, [x19, #8]
  refine sLd h26 hlt 0xb330 .W64 .X64 1#5 (.Offset (.gpr 0x13#5) 8#64) (mA + 8#64)
    (fun _ => 0#64) rfl
    (fun b => by simp [(h26 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (kN b)).2)
    (fun b => by have e := (Q812C.u64_read (kN b)).1; unfold mB6 at e; simp [e]) (fun T27 h27 => ?_)
  -- and w21, w21, #0xfffff000
  refine stR h27 hlt 0xb334 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0xfffff000fffff000#64) 0x100c338#64 21#5
    (fun b => and32 (BitVec.setWidth 64 (H b)) 4294963200#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h27 b).regs, (h27 b).pc]; simp [upd]) (fun T28 h28 => ?_)
  -- orr w2, w2, w21
  refine stR h28 hlt 0xb338 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) 0x100c33c#64 2#5
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by rw [xg_orr0, (h28 b).regs, (h28 b).regs, (h28 b).pc]; simp [upd]; rfl) (fun T29 h29 => ?_)
  -- sub w0, w0, #1
  refine stR h29 hlt 0xb33c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100c340#64 0#5
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h29 b).regs, (h29 b).pc]; simp [upd]) (fun T30 h30 => ?_)
  -- str w0, [x19, #0x18]
  have r6 : ∀ b {a : BitVec 64} {n : Nat}, Q772.RwN (m b) a n →
      Q772.RwN (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) a n := fun b {a n} h => by
    unfold mB6; exact kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ h)))))
  refine sSt h30 hlt 0xb340 .W32 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by simp [(h30 b).regs, upd, e19 b]) (fun b => r6 b (r18 b))
    (fun b => by simp [(h30 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h30 b).code (r6 b (r18 b))) (fun T31 h31 => ?_)
  -- strh w2, [x19, #0x20]
  refine sSt h31 hlt 0xb344 .H16 (.gpr 2#5) (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by simp [(h31 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r6 b (r20 b)))
    (fun b => by simp [(h31 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h31 b).code (kw _ _ _ (r6 b (r20 b)))) (fun T32 h32 => ?_)
  -- cbz x1 (taken)
  refine stJ h32 hlt 0xb348 (.cbz .W64 false (.gpr 1#5) 0x3a8#64) 0x100c6f0#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h32 b).regs]; simp [upd]), (h32 b).pc]; rfl)
    (fun T33 h33 => ?_)
  refine h T33 _ (fun b => ⟨_, h33 b, by simp [upd], by simp [upd], fun j a0 a1 a2 a3 a4 a5 a6 a21 a22 a28 => by
    simp [upd, a0, a1, a2, a3, a4, a5, a6, a21, a22, a28]⟩)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM3
/-!
# q812 `alloc_slot` (Brief T): `queue` and the return (`0x100c6f0`–`0x100c074`)

`assert(!m->prev)` (`cbz`, taken), the ring `ctx.active[sc]` empty (`cbz`, taken to `0x100c734`):
`m->prev = m->next = m`, `ctx.active[sc] = m`, `x0 = 0`; the restores of `x19`, `x20`, `x27`, `x28`
(`0x100c740`), then `b 0x100c064`: the restores of `x21`–`x26`, `x29`, `x30` and `ret`.

`segC`: generic in the memory and the registers; `mC` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem aAd_eq : ∀ sc, sc < 48 →
    mallocCtxAddr + (BitVec.ofNat 64 sc <<< 3 + 80#64) = aAd sc := by decide

theorem xg_add10 (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 0x17#5) (.gpr 0x17#5) 0x00a#12 false) u =
      { u with regs := u.regs.write 23#5 (u.regs.read 23#5 + 10#64), pc := u.pc + 4#64 } := by
  simp [Q812W2.addWC_add]

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c6f0` to the return. -/
theorem segC {S : Bool → State} {ps : Bool → Option PState} {mA : BitVec 64} {sc : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c6f0#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    (e19 : ∀ b, v b 19#5 = mA) (e22 : ∀ b, v b 22#5 = mallocCtxAddr) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (hsc : sc < 48)
    (hpv : ∀ b, U64At (m b) mA 0#64) (hnx : ∀ b, Q772.RwN (m b) (mA + 8#64) 8)
    (hac : ∀ b, U64At (m b) (aAd sc) 0#64)
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((mC (m b) mA sc).read64 (B + 8#64)) (B + 0x60#64) (mC (m b) mA sc) r none (O b) ∧
      r 0#5 = 0#64 ∧
      r 19#5 = (mC (m b) mA sc).read64 (B + 0x10#64) ∧
      r 20#5 = (mC (m b) mA sc).read64 (B + 0x10#64 + 8#64) ∧
      r 21#5 = (mC (m b) mA sc).read64 (B + 0x20#64) ∧
      r 22#5 = (mC (m b) mA sc).read64 (B + 0x20#64 + 8#64) ∧
      r 23#5 = (mC (m b) mA sc).read64 (B + 0x30#64) ∧
      r 24#5 = (mC (m b) mA sc).read64 (B + 0x30#64 + 8#64) ∧
      r 25#5 = (mC (m b) mA sc).read64 (B + 0x40#64) ∧
      r 26#5 = (mC (m b) mA sc).read64 (B + 0x40#64 + 8#64) ∧
      r 27#5 = (mC (m b) mA sc).read64 (B + 0x50#64) ∧
      r 28#5 = (mC (m b) mA sc).read64 (B + 0x50#64 + 8#64) ∧
      r 29#5 = (mC (m b) mA sc).read64 B ∧
      r 30#5 = (mC (m b) mA sc).read64 (B + 8#64) ∧
      r 31#5 = v b 31#5) →
      TR k s T Q) :
    TR k s S Q := by
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  have kw64 : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.write64 ea x) a n := fun ea x h => kw .X64 ea x h
  have hfrC : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (((m b).write64 mA mA).write64 (mA + 8#64) mA |>.writeSized .X64 (aAd sc) mA) (B + BitVec.ofNat 64 o) 8 := fun b o ho => by
    exact kw _ _ _ (kw64 _ _ (kw64 _ _ (hfr b o ho)))
  -- ldr x0, [x19]
  refine sLd hS hlt 0xb6f0 .W64 .X64 0#5 (.Offset (.gpr 0x13#5) 0#64) mA
    (fun _ => 0#64) rfl
    (fun b => by simp [(hS b).regs, e19 b])
    (fun b => (Q812C.u64_read (hpv b)).2)
    (fun b => by simp [(Q812C.u64_read (hpv b)).1]) (fun T1 h1 => ?_)
  -- cbz x0 (taken)
  refine stJ h1 hlt 0xb6f4 (.cbz .W64 false (.gpr 0#5) 0xc#64) 0x100c700#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h1 b).regs]; simp [upd]), (h1 b).pc]; rfl)
    (fun T2 h2 => ?_)
  -- add x23, x23, #0xa
  refine stR h2 hlt 0xb700 (.addSubImm .W64 .ADD (.gpr 0x17#5) (.gpr 0x17#5) 0x00a#12 false) 0x100c704#64 23#5
    (fun _ => BitVec.ofNat 64 sc + 10#64) rfl
    (fun b => by rw [xg_add10, (h2 b).regs, (h2 b).pc]; simp [upd, e23 b]) (fun T3 h3 => ?_)
  -- ldr x1, [x22, x23, lsl #3]
  refine sLd h3 hlt 0xb704 .W64 .X64 1#5 (.RegOffset (.gpr 0x16#5) (.gpr 0x17#5) .UXTX 3) (aAd sc)
    (fun _ => 0#64) rfl
    (fun b => by simp [(h3 b).regs, upd, e22 b]; exact aAd_eq sc hsc)
    (fun b => (Q812C.u64_read (hac b)).2)
    (fun b => by simp [(Q812C.u64_read (hac b)).1]) (fun T4 h4 => ?_)
  -- cbz x1 (taken)
  refine stJ h4 hlt 0xb708 (.cbz .W64 false (.gpr 1#5) 0x2c#64) 0x100c734#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h4 b).regs]; simp [upd]), (h4 b).pc]; rfl)
    (fun T5 h5 => ?_)
  -- stp x19, x19, [x19]
  have r0 : ∀ b, Q772.RwN (m b) mA 8 := fun b => Q812C.rwN_of (hpv b) 8 (by simp [leBytes64])
  refine Q812AM3.sStpG h5 hlt 0xb734 (.gpr 0x13#5) (.gpr 0x13#5) (.Offset (.gpr 0x13#5) 0#64) mA
    (fun _ => mA) (fun _ => mA) rfl
    (fun b => by simp [(h5 b).regs, upd, e19 b]) r0 hnx
    (fun b => by simp [(h5 b).regs, upd, e19 b]) (fun b => by simp [(h5 b).regs, upd, e19 b])
    (fun T6 h6 => ?_)
  -- movz w0, #0
  refine stR h6 hlt 0xb738 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100c73c#64 0#5
    (fun _ => 0#64) rfl (fun b => by simp [(h6 b).pc, execMoveWide]) (fun T7 h7 => ?_)
  -- str x19, [x22, x23, lsl #3]
  have rA : ∀ b, Q772.RwN (((m b).write64 mA mA).write64 (mA + 8#64) mA) (aAd sc) 8 := fun b =>
    kw64 _ _ (kw64 _ _ (Q812C.rwN_of (hac b) 8 (by simp [leBytes64])))
  refine sSt h7 hlt 0xb73c .X64 (.gpr 0x13#5) (.RegOffset (.gpr 0x16#5) (.gpr 0x17#5) .UXTX 3) (aAd sc)
    (fun _ => mA) rfl
    (fun b => by simp [(h7 b).regs, upd, e22 b]; exact aAd_eq sc hsc) rA
    (fun b => by simp [(h7 b).regs, upd, e19 b])
    (fun b => Q812CI.code_wS _ _ _ (h7 b).code (rA b)) (fun T8 h8 => ?_)
  -- the restores
  have e28 : ∀ o : Nat, B + BitVec.ofNat 64 o + 8#64 = B + BitVec.ofNat 64 (o + 8) := fun o => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine stLdp h8 hlt hal 0xb740 19 20 0x10#64 0x100c744#64 rfl (fun b => hfrC b 0x10 (by omega))
    (fun b => by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, e28]; exact hfrC b 0x18 (by omega))
    (fun T9 h9 => ?_)
  refine stLdp h9 hlt hal 0xb744 27 28 0x50#64 0x100c748#64 rfl (fun b => hfrC b 0x50 (by omega))
    (fun b => by rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 0x50 from rfl, e28]; exact hfrC b 0x58 (by omega))
    (fun T10 h10 => ?_)
  refine stJ h10 hlt 0xb748 (.b 0xfffffffffffff91c#64) 0x100c064#64 rfl
    (fun b => by rw [x_b, (h10 b).pc]; rfl) (fun T11 h11 => ?_)
  refine stLdp h11 hlt hal 0xb064 21 22 0x20#64 0x100c068#64 rfl (fun b => hfrC b 0x20 (by omega))
    (fun b => by rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 0x20 from rfl, e28]; exact hfrC b 0x28 (by omega))
    (fun T12 h12 => ?_)
  refine stLdp h12 hlt hal 0xb068 23 24 0x30#64 0x100c06c#64 rfl (fun b => hfrC b 0x30 (by omega))
    (fun b => by rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, e28]; exact hfrC b 0x38 (by omega))
    (fun T13 h13 => ?_)
  refine stLdp h13 hlt hal 0xb06c 25 26 0x40#64 0x100c070#64 rfl (fun b => hfrC b 0x40 (by omega))
    (fun b => by rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 0x40 from rfl, e28]; exact hfrC b 0x48 (by omega))
    (fun T14 h14 => ?_)
  refine stLdpPost h14 hlt hal 0xb070 0x60#64 0x100c074#64 rfl
    (fun b => by simpa using hfrC b 0 (by omega)) (fun b => hfrC b 8 (by omega)) (fun T15 h15 => ?_)
  -- ret
  refine Q812CF4.gst0 h15 hle hra 0xb074 (.ret (.gpr 30#5)) []
    (fun b => { T15 b with pc := (T15 b).regs.read 30 }) rfl
    (fun b => by rw [x_ret])
    (fun b => Q812W2.e_nil _ _ _ (h15 b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := h15 b
  refine ⟨_, ⟨by show (T15 b).regs.read 30 = _; rw [h.regs]; simp [upd, mC], h.sp, h.mem, h.regs,
    fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr, h.excl, h.os, h.code⟩,
    by simp [upd], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC],
    by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC], by simp [upd, mC],
    by simp [upd, mC], by simp [upd]⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP19
/-!
# q812 `alloc_slot` (Brief T): after the recursive call, to `enframe` (`0x100c510`–`0x100c5b4`)

`mov w1, w0` (the inner slot index), `tbnz w0, #31` (not taken: the inner call returned a slot),
`sxtw x25, w25` (`j`), `ctx.mmap_counter` (`w2`), the parent group `m' = ctx.active[j]` (`x7`),
`n = 16 * size_classes[j] - 4` (`x3`, `w5`), then the inlined `get_stride(m')` in its two branches
(`last_idx = 0` and `maplen ≠ 0`: `maplen * 4096 - 16`; otherwise `16 * size_classes[sizeclass]`),
i.e. `Q812Re.strN F F8 U` as for `free`, into `x6`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd flog)
open Q812L2
open Q812CI (awc_add sLd sSt sBc exW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ofNat_bit31 (c : Nat) (hc : c < 2 ^ 31) : (BitVec.ofNat 64 c)[31] = false := by
  first
    | simp [Nat.testBit_lt_two_pow hc]
    | (simp; exact Nat.testBit_lt_two_pow hc)
    | (rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hc])

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

set_option maxHeartbeats 800000 in
/-- From the recursive call's return `0x100c510` to `enframe` at `0x100c5b4`. -/
theorem nestPre {MT F : BitVec 64} {F8 : BitVec 8} {F16 U : BitVec 16} {Cw : BitVec 32} {idx j : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c510#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = BitVec.ofNat 64 idx) (h22 : ∀ b, v b 22#5 = 0x1011000#64)
    (h25 : ∀ b, v b 25#5 = BitVec.ofNat 64 j) (h26 : ∀ b, v b 26#5 = 0x1000000#64)
    (hidx : idx < 32) (hj : j < 48)
    (hro : ∀ b, Q812C.RoData (m b))
    (hC : ∀ b, U32At (m b) (mallocCtxAddr + 0xc#64) Cw)
    (hA : ∀ b, U64At (m b) (aAd j) MT)
    (hr8 : ∀ b, (m b).read8 (MT + 0x20#64) = F8 ∧ (m b).canRead (MT + 0x20#64) 1 = true)
    (hr16 : ∀ b, (m b).read16 (MT + 0x20#64) = F16 ∧ (m b).canRead (MT + 0x20#64) 2 = true)
    (hF : ∀ b, U64At (m b) (MT + 0x20#64) F)
    (ht : ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) → ∀ b,
      (m b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
      (m b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c5b4#64 SP (m b) w none (O b) ∧
      w 1#5 = BitVec.ofNat 64 idx ∧ w 2#5 = BitVec.setWidth 64 Cw ∧
      w 3#5 = BitVec.ofNat 64 (16 * sizeClassUnits j - 4) ∧
      w 5#5 = BitVec.ofNat 64 (16 * sizeClassUnits j - 4) ∧
      w 6#5 = BitVec.ofNat 64 (Q812Re.strN F F8 U) ∧ w 7#5 = MT ∧ w 25#5 = BitVec.ofNat 64 j ∧
      ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≠ 25 → i.toNat ≠ 26 → w i = v b i) → TR k s T Q) :
    TR k s S Q := by
  have hu := Q812Re.units_le j hj
  have hu1 := (Q812C.units_le j hj).1
  -- mov w1, w0
  refine stR hS hlt 0xb510 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0) 0x100c514#64 1
    (fun _ => BitVec.ofNat 64 idx) rfl
    (fun b => by
      have e : ((BitVec.ofNat 64 idx).setWidth 32).setWidth 64 = BitVec.ofNat 64 idx := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [x_movw _ _ _ rfl rfl, (hS b).regs, h0 b, (hS b).pc, e]; rfl) (fun T hT => ?_)
  -- tbnz w0, #31 (not taken)
  refine stJ hT hlt 0xb514 (.tbz .W32 true (.gpr 0#5) 31 0x50#64) 0x100c518#64 rfl
    (fun b => by
      have := ofNat_bit31 idx (by omega)
      simp [(hT b).regs, (hT b).pc, h0 b, this]) (fun T hT => ?_)
  -- sxtw x25, w25
  refine stR hT hlt 0xb518 (.bitfield .W64 .SBFM (.gpr 25#5) (.gpr 25#5) 0 31) 0x100c51c#64 25
    (fun _ => BitVec.ofNat 64 j) rfl
    (fun b => by
      rw [x_sxtwN _ _ _ j (by omega) (by rw [(hT b).regs]; simp [h25 b]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  -- add x0, x22, #0x218
  refine stR hT hlt 0xb51c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x218#12 false) 0x100c520#64 0
    (fun _ => mallocCtxAddr) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h22 b, awc_add]; rfl) (fun T hT => ?_)
  -- add x4, x25, #10
  refine stR hT hlt 0xb520 (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 25#5) 0x00a#12 false) 0x100c524#64 4
    (fun _ => BitVec.ofNat 64 j + 10#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc_add]) (fun T hT => ?_)
  -- add x3, x26, #0x4d8
  refine stR hT hlt 0xb524 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 26#5) 0x4d8#12 false) 0x100c528#64 3
    (fun _ => 0x10004d8#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h26 b, awc_add]) (fun T hT => ?_)
  -- ldr w2, [x0, #0xc]
  refine sLd hT hlt 0xb528 .W32 .W32 2 (.Offset (.gpr 0#5) 0xc#64) (mallocCtxAddr + 0xc#64)
    (fun _ => BitVec.setWidth 64 Cw) rfl
    (fun b => by simp [(hT b).regs])
    (fun b => (Q812C.u32_read (hC b)).2)
    (fun b => by simp [(Q812C.u32_read (hC b)).1]) (fun T hT => ?_)
  -- ldr x7, [x0, x4, lsl #3]
  refine sLd hT hlt 0xb52c .W64 .X64 7 (.RegOffset (.gpr 0#5) (.gpr 4#5) .UXTX 3) (aAd j)
    (fun _ => MT) rfl
    (fun b => by simp [(hT b).regs]; exact aAd_eq j hj)
    (fun b => (Q812C.u64_read (hA b)).2)
    (fun b => by simp [(Q812C.u64_read (hA b)).1]) (fun T hT => ?_)
  -- ldrh w5, [x3, x25, lsl #1]
  refine sLd hT hlt 0xb530 .W32 .H16 5 (.RegOffset (.gpr 3#5) (.gpr 25#5) .UXTX 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * j)) (fun _ => BitVec.ofNat 64 (sizeClassUnits j)) rfl
    (fun b => by
      simp [(hT b).regs]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (Q812C.table_read (hro b) hj).2)
    (fun b => by
      simp [(Q812C.table_read (hro b) hj).1]
      apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
  -- ldrb w0, [x7, #0x20]
  refine sLd hT hlt 0xb534 .W32 .B8 0 (.Offset (.gpr 7#5) 0x20#64) (MT + 0x20#64)
    (fun _ => BitVec.setWidth 64 F8) rfl
    (fun b => by simp [(hT b).regs])
    (fun b => (hr8 b).2)
    (fun b => by simp [(hr8 b).1]) (fun T hT => ?_)
  -- lsl w5, w5, #4
  refine stR hT hlt 0xb538 (.bitfield .W32 .UBFM (.gpr 5#5) (.gpr 5#5) 28 27) 0x100c53c#64 5
    (fun _ => BitVec.ofNat 64 (16 * sizeClassUnits j)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega) (fun T hT => ?_)
  -- sub w5, w5, #4
  refine stR hT hlt 0xb53c (.addSubImm .W32 .SUB (.gpr 5#5) (.gpr 5#5) 0x004#12 false) 0x100c540#64 5
    (fun _ => BitVec.ofNat 64 (16 * sizeClassUnits j - 4)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc]; congr 1
      unfold AddWithCarry32; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_not]; omega) (fun T hT => ?_)
  -- tst x0, #0x1f
  refine stF hT hlt 0xb540 (.logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0x1f#64) 0x100c544#64
    (fun _ => flog (BitVec.setWidth 64 F8 &&& 0x1f#64)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, flog]) (fun T hT => ?_)
  -- sxtw x3, w5
  have hn31 : 16 * sizeClassUnits j - 4 < 2 ^ 31 := by omega
  refine stR hT hlt 0xb544 (.bitfield .W64 .SBFM (.gpr 3#5) (.gpr 5#5) 0 31) 0x100c548#64 3
    (fun _ => BitVec.ofNat 64 (16 * sizeClassUnits j - 4)) rfl
    (fun b => by
      rw [x_sxtwN _ _ _ _ hn31 (by rw [(hT b).regs]; simp) rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  have v8 := Q812C.v1 F8
  -- the table branch, from `0x100c5a0`
  have KT : ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c5a0#64 SP (m b) w none (O b) ∧
      w 1#5 = BitVec.ofNat 64 idx ∧ w 2#5 = BitVec.setWidth 64 Cw ∧
      w 3#5 = BitVec.ofNat 64 (16 * sizeClassUnits j - 4) ∧
      w 5#5 = BitVec.ofNat 64 (16 * sizeClassUnits j - 4) ∧ w 7#5 = MT ∧ w 25#5 = BitVec.ofNat 64 j ∧
      w 26#5 = 0x1000000#64 ∧
      ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≠ 25 → i.toNat ≠ 26 → w i = v b i) → TR k s T Q := by
    intro hne T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w1 := fun b => (hw b).2.1
    have w2 := fun b => (hw b).2.2.1
    have w3 := fun b => (hw b).2.2.2.1
    have w5 := fun b => (hw b).2.2.2.2.1
    have w7 := fun b => (hw b).2.2.2.2.2.1
    have w25 := fun b => (hw b).2.2.2.2.2.2.1
    have w26 := fun b => (hw b).2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2
    have htt := ht hne
    have hU : Q812Re.strN F F8 U = U.toNat * 16 := by unfold Q812Re.strN; rw [if_neg hne]
    refine sLd hT hlt 0xb5a0 .W32 .H16 0 (.Offset (.gpr 7#5) 0x20#64) (MT + 0x20#64)
      (fun _ => BitVec.setWidth 64 F16) rfl
      (fun b => by simp [(hT b).regs, w7 b])
      (fun b => (hr16 b).2)
      (fun b => by simp [(hr16 b).1]) (fun T hT => ?_)
    refine stR hT hlt 0xb5a4 (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 0x4d8#12 false) 0x100c5a8#64 26
      (fun _ => 0x10004d8#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w26 b, awc_add]) (fun T hT => ?_)
    refine stR hT hlt 0xb5a8 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 6 11) 0x100c5ac#64 0
      (fun _ => BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
      (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v_sc])
      (fun T hT => ?_)
    refine sLd hT hlt 0xb5ac .W32 .H16 0 (.RegOffset (.gpr 26#5) (.gpr 0#5) .UXTX 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) (fun _ => BitVec.setWidth 64 U) rfl
      (fun b => by
        simp [(hT b).regs]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (htt b).2)
      (fun b => by simp [(htt b).1]) (fun T hT => ?_)
    refine stR hT hlt 0xb5b0 (.bitfield .W64 .UBFM (.gpr 6#5) (.gpr 0#5) 60 15) 0x100c5b4#64 6
      (fun _ => BitVec.ofNat 64 (Q812Re.strN F F8 U)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc, hU]; congr 1
        have e : U.toNat &&& 65535 = U.toNat := by
          rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_eq_of_lt U.isLt
        have e0 : U.toNat % 18446744073709551616 = U.toNat := Nat.mod_eq_of_lt (by have := U.isLt; omega)
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq, e0, e])
      (fun T hT' => ?_)
    refine H T (fun b => ⟨_, (hT' b).weak, by simp [w1 b], by simp [w2 b], by simp [w3 b], by simp [w5 b],
      by simp, by simp [w7 b], by simp [w25 b], fun i h8 h25 h26 => ?_⟩)
    have e0 : i.toNat ≠ 0 := by omega
    have e6 : i.toNat ≠ 6 := by omega
    simp (disch := (simp; omega)) only [Q812CI.upd_ne']; exact wk b i h8 h25 h26
  by_cases h8z : F8.toNat % 32 = 0
  · refine sBc hT hlt 0xb548 .NE 0x58#64 0x100c54c#64 rfl
      (by rw [Q812C.c_ne_log, decide_eq_false (by rw [v8, h8z]; simp)]; rfl) (fun T hT => ?_)
    refine sLd hT hlt 0xb54c .W64 .X64 0 (.Offset (.gpr 7#5) 0x20#64) (MT + 0x20#64)
      (fun _ => F) rfl
      (fun b => by simp [(hT b).regs])
      (fun b => (Q812C.u64_read (hF b)).2)
      (fun b => by simp [(Q812C.u64_read (hF b)).1]) (fun T hT => ?_)
    refine stF hT hlt 0xb550 (.logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0xfffffffffffff000#64) 0x100c554#64
      (fun _ => flog (F &&& 0xfffffffffffff000#64)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, flog]) (fun T hT => ?_)
    have hpg := Q812C.toNat_page F
    by_cases hm0 : F.toNat / 4096 = 0
    · refine sBc hT hlt 0xb554 .EQ 0x4c#64 0x100c5a0#64 rfl
        (by rw [Q812C.c_eq_log, decide_eq_true (by apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm0])]; rfl)
        (fun T hT' => ?_)
      exact KT (fun h => h.1 hm0) T (fun b => ⟨_, (hT' b).weak, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [h26 b], fun i h8 h25 h26 => by
          simp (disch := (simp; omega)) only [Q812CI.upd_ne']⟩)
    · refine sBc hT hlt 0xb554 .EQ 0x4c#64 0x100c558#64 rfl
        (by
          rw [Q812C.c_eq_log, decide_eq_false (by intro h0; rw [h0] at hpg; simp at hpg; omega)]; rfl)
        (fun T hT => ?_)
      refine stR hT hlt 0xb558 (.logicalImm .W64 .AND (.gpr 0#5) (.gpr 0#5) 0xfffffffffffff000#64)
        0x100c55c#64 0 (fun _ => F &&& 0xfffffffffffff000#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
      refine stR hT hlt 0xb55c (.addSubImm .W64 .SUB (.gpr 6#5) (.gpr 0#5) 0x010#12 false) 0x100c560#64 6
        (fun _ => BitVec.ofNat 64 (Q812Re.strN F F8 U)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812C.awc_m16]; congr 1
          have hs : Q812Re.strN F F8 U = F.toNat / 4096 * 4096 - 16 := by
            unfold Q812Re.strN; rw [if_pos ⟨hm0, h8z⟩]
          rw [hs]; apply BitVec.eq_of_toNat_eq
          have hF4 : 16 ≤ F.toNat / 4096 * 4096 := by omega
          simp [BitVec.toNat_sub, BitVec.toNat_and, Q812C.and_page _ F.isLt]; omega)
        (fun T hT => ?_)
      refine stJ hT hlt 0xb560 (.b 0x54#64) 0x100c5b4#64 rfl
        (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
      refine H T (fun b => ⟨_, (hT' b).weak, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, fun i h8 h25 h26 => by simp (disch := (simp; omega)) only [Q812CI.upd_ne']⟩)
  · refine sBc hT hlt 0xb548 .NE 0x58#64 0x100c5a0#64 rfl
      (by rw [Q812C.c_ne_log, decide_eq_true (by
        rw [v8]; intro e; have := congrArg BitVec.toNat e; simp at this; omega)]; rfl) (fun T hT' => ?_)
    exact KT (fun h => h8z h.2) T (fun b => ⟨_, (hT' b).weak, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp [h26 b], fun i h8 h25 h26 => by
        simp (disch := (simp; omega)) only [Q812CI.upd_ne']⟩)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP20
/-!
# q812 `alloc_slot` (Brief T): the nested group's set-up (`0x100c6a0`–`0x100c2c8`)

After `enframe` (`x0 = p`, the new group's base inside the parent slot): `m->maplen = 0`
(`flags &= 0xfff`), the slot's header byte gets the nested-group tag (`p[-3] = (p[-3] & 31) | 0xc0`),
the end canaries `p[12 + i * stride] = 0` for `i = 0 .. cnt` (loop `0x100c6c4`–`0x100c6d4`), then
`w2 = w1 = cnt - 1` (`active_idx = cnt - 1`) and `b 0x100c2c8`, the common set-up (`Q812AS.segB`).

`mLp M a st i`: the memory after the first `i` canary stores.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (awc_add sLd sSt sBc exW)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem step_addr (a st : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 i * st + st = a + BitVec.ofNat 64 (i + 1) * st := by
  rw [BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]; simp

theorem rwN_mLp {M : Memory} {a st c : BitVec 64} {n : Nat} (h : Q772.RwN M c n) :
    ∀ i, Q772.RwN (mLp M a st i) c n
  | 0 => h
  | i + 1 => fun j hj => Q812CI.rw_wS _ _ _ (rwN_mLp h i j hj)

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

set_option maxHeartbeats 800000 in
/-- The canary loop, from `0x100c6c4` with `i ≤ cnt` stores done, to `0x100c6d8`. -/
theorem canLoop {a st : BitVec 64} {cnt : Nat} (hcnt : cnt + 1 < 2 ^ 31)
    (hr : ∀ b i, i ≤ cnt → Q772.RwN (m b) (a + BitVec.ofNat 64 i * st) 1)
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c6d8#64 SP (mLp (m b) a st (cnt + 1)) w none (O b) ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → w j = v b j) → TR k s T Q) :
    ∀ r i, i + r = cnt → ∀ S : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (S b) 0x100c6c4#64 SP (mLp (m b) a st i) w none (O b) ∧
      w 1#5 = a + BitVec.ofNat 64 i * st ∧ w 2#5 = BitVec.ofNat 64 i ∧
      w 3#5 = BitVec.ofNat 64 (cnt + 1) ∧ w 24#5 = st ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → w j = v b j) → TR k s S Q := by
  have hrm : ∀ b i j, i ≤ cnt → Q772.RwN (mLp (m b) a st j) (a + BitVec.ofNat 64 i * st) 1 :=
    fun b i j hi => rwN_mLp (hr b i hi) j
  intro r
  induction r with
  | zero =>
    intro i hi S hS0
    obtain ⟨w, hw⟩ := exW hS0
    have hS := fun b => (hw b).1
    have w1 := fun b => (hw b).2.1
    have w2 := fun b => (hw b).2.2.1
    have w3 := fun b => (hw b).2.2.2.1
    have w24 := fun b => (hw b).2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2
    have hi' : i = cnt := by omega
    subst hi'
    refine sSt hS hlt 0xb6c4 .B8 .xzr (.Offset (.gpr 1#5) 0#64) (a + BitVec.ofNat 64 i * st)
      (fun _ => 0#64) rfl (fun b => by simp [(hS b).regs, w1 b]) (fun b => hrm b i i (by omega))
      (fun b => by simp [(hS b).regs])
      (fun b => Q812CI.code_wS _ _ _ (hS b).code (hrm b i i (by omega))) (fun T hT => ?_)
    refine stR hT hlt 0xb6c8 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 0x001#12 false) 0x100c6cc#64 2
      (fun _ => BitVec.ofNat 64 (i + 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w2 b, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega) (fun T hT => ?_)
    refine stF hT hlt 0xb6cc (.addSubShift .W32 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0) 0x100c6d0#64
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + 1))) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w3 b, Q812C.fsub32]) (fun T hT => ?_)
    refine stR hT hlt 0xb6d0 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 24#5) .LSL 0) 0x100c6d4#64 1
      (fun _ => a + BitVec.ofNat 64 (i + 1) * st) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w1 b, w24 b, awc_add, step_addr]) (fun T hT => ?_)
    have hx : (BitVec.ofNat 64 (i + 1)).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hz : ConditionHolds .NE (Q812C.fsub32 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (i + 1))) = false := by
      simp only [ConditionHolds, Q812C.fsub32_z _ _ hx hx]; simp
    refine sBc hT hlt 0xb6d4 .NE 0xfffffffffffffff0#64 0x100c6d8#64 rfl
      (by rw [hz]; rfl) (fun T hT' => ?_)
    exact H T (fun b => ⟨_, (hT' b).weak, fun j j1 j2 => by simp [j1, j2]; exact wk b j j1 j2⟩)
  | succ r ih =>
    intro i hi S hS0
    obtain ⟨w, hw⟩ := exW hS0
    have hS := fun b => (hw b).1
    have w1 := fun b => (hw b).2.1
    have w2 := fun b => (hw b).2.2.1
    have w3 := fun b => (hw b).2.2.2.1
    have w24 := fun b => (hw b).2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2
    refine sSt hS hlt 0xb6c4 .B8 .xzr (.Offset (.gpr 1#5) 0#64) (a + BitVec.ofNat 64 i * st)
      (fun _ => 0#64) rfl (fun b => by simp [(hS b).regs, w1 b]) (fun b => hrm b i i (by omega))
      (fun b => by simp [(hS b).regs])
      (fun b => Q812CI.code_wS _ _ _ (hS b).code (hrm b i i (by omega))) (fun T hT => ?_)
    refine stR hT hlt 0xb6c8 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 0x001#12 false) 0x100c6cc#64 2
      (fun _ => BitVec.ofNat 64 (i + 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w2 b, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega) (fun T hT => ?_)
    refine stF hT hlt 0xb6cc (.addSubShift .W32 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0) 0x100c6d0#64
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (cnt + 1))) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w3 b, Q812C.fsub32]) (fun T hT => ?_)
    refine stR hT hlt 0xb6d0 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 24#5) .LSL 0) 0x100c6d4#64 1
      (fun _ => a + BitVec.ofNat 64 (i + 1) * st) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w1 b, w24 b, awc_add, step_addr]) (fun T hT => ?_)
    have hx : (BitVec.ofNat 64 (i + 1)).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hy : (BitVec.ofNat 64 (cnt + 1)).toNat < 2 ^ 31 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hz : ConditionHolds .NE (Q812C.fsub32 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 (cnt + 1))) = true := by
      simp only [ConditionHolds, Q812C.fsub32_z _ _ hx hy]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp; omega
    refine sBc hT hlt 0xb6d4 .NE 0xfffffffffffffff0#64 0x100c6c4#64 rfl
      (by rw [hz]; rfl) (fun T hT' => ?_)
    refine ih (i + 1) (by omega) T (fun b => ⟨_, (hT' b).weak, by simp, by simp, ?_, ?_, fun j j1 j2 => ?_⟩)
    · simp; exact w3 b
    · simp; exact w24 b
    · simp [j1, j2]; exact wk b j j1 j2

set_option maxHeartbeats 800000 in
/-- `0x100c6a0` to `0x100c2c8`. -/
theorem nestSet {P mA FM st : BitVec 64} {hb : BitVec 8} {cnt : Nat}
    (hS : ∀ b, SV (E b) (S b) 0x100c6a0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h0 : ∀ b, v b 0#5 = P) (h3 : ∀ b, v b 3#5 = BitVec.ofNat 64 (cnt + 1))
    (h19 : ∀ b, v b 19#5 = mA) (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 cnt) (h24 : ∀ b, v b 24#5 = st)
    (hc1 : 1 ≤ cnt) (hcnt : cnt + 1 < 2 ^ 31)
    (hF : ∀ b, U64At (m b) (mA + 0x20#64) FM)
    (hhb : ∀ b, (m b).read8 (P + 0xfffffffffffffffd#64) = hb)
    (hrb : ∀ b, Q772.RwN (m b) (P + 0xfffffffffffffffd#64) 1)
    (hdj : ∀ j, j < 8 → P + 0xfffffffffffffffd#64 ≠ mA + 0x20#64 + BitVec.ofNat 64 j)
    (hr : ∀ b i, i ≤ cnt → Q772.RwN (m b) (P + 0xc#64 + BitVec.ofNat 64 i * st) 1)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c2c8#64 SP (mLp (mN1 (m b) mA FM P hb) (P + 0xc#64) st (cnt + 1)) w none (O b) ∧
      w 1#5 = BitVec.ofNat 64 (cnt - 1) ∧ w 2#5 = BitVec.ofNat 64 (cnt - 1) ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 4#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  refine stR hS hlt 0xb6a0 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 0x00c#12 false) 0x100c6a4#64 1
    (fun _ => P + 0xc#64) rfl
    (fun b => by simp [(hS b).regs, (hS b).pc, h0 b, awc_add]) (fun T hT => ?_)
  refine stR hT hlt 0xb6a4 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0000#16 0) 0x100c6a8#64 2
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).pc, execMoveWide]) (fun T hT => ?_)
  refine sLd hT hlt 0xb6a8 .W64 .X64 4 (.Offset (.gpr 19#5) 0x20#64) (mA + 0x20#64)
    (fun _ => FM) rfl (fun b => by simp [(hT b).regs, h19 b])
    (fun b => (Q812C.u64_read (hF b)).2) (fun b => by simp [(Q812C.u64_read (hF b)).1]) (fun T hT => ?_)
  refine stR hT hlt 0xb6ac (.logicalImm .W64 .AND (.gpr 4#5) (.gpr 4#5) 0x0000000000000fff#64) 0x100c6b0#64 4
    (fun _ => FM &&& 4095#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  have rF : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 8 := fun b => Q812C.rwN_of (hF b) 8 (by simp [leBytes64])
  refine sSt hT hlt 0xb6b0 .X64 (.gpr 4#5) (.Offset (.gpr 19#5) 0x20#64) (mA + 0x20#64)
    (fun _ => FM &&& 4095#64) rfl (fun b => by simp [(hT b).regs, h19 b]) rF
    (fun b => by simp [(hT b).regs])
    (fun b => Q812CI.code_wS _ _ _ (hT b).code (rF b)) (fun T hT => ?_)
  refine sLd hT hlt 0xb6b4 .W32 .B8 4 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (P + 0xfffffffffffffffd#64) (fun _ => BitVec.setWidth 64 hb) rfl
    (fun b => by simp [(hT b).regs, h0 b])
    (fun b => Q772.canRead_rw (kw _ _ _ (hrb b)))
    (fun b => by
      simp only [Q772.ldVal, Mem.readSized, Bool.false_eq_true, if_false]
      rw [Q812CI.rd_wS_ne .X64 _ _ _ (fun j hj => hdj j (by simpa [MemWidth.bytes] using hj)), hhb b]
      apply BitVec.eq_of_toNat_eq; have := hb.isLt; simp)
    (fun T hT => ?_)
  refine stR hT hlt 0xb6b8 (.logicalImm .W32 .AND (.gpr 4#5) (.gpr 4#5) 0x0000001f0000001f#64) 0x100c6bc#64 4
    (fun _ => and32 (BitVec.setWidth 64 hb) 31#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp) (fun T hT => ?_)
  refine stR hT hlt 0xb6bc (.logicalImm .W32 .ORR (.gpr 4#5) (.gpr 4#5) 0xffffffc0ffffffc0#64) 0x100c6c0#64 4
    (fun _ => hd6 hb) rfl
    (fun b => by rw [xg_orrI _ _ _ _ rfl rfl, (hT b).regs, (hT b).pc]; simp; rfl) (fun T hT => ?_)
  refine sSt hT hlt 0xb6c0 .B8 (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (P + 0xfffffffffffffffd#64) (fun _ => hd6 hb) rfl (fun b => by simp [(hT b).regs, h0 b])
    (fun b => kw _ _ _ (hrb b)) (fun b => by simp [(hT b).regs])
    (fun b => Q812CI.code_wS _ _ _ (hT b).code (kw _ _ _ (hrb b))) (fun T hT => ?_)
  -- the loop
  have hrN : ∀ b i, i ≤ cnt → Q772.RwN (mN1 (m b) mA FM P hb) (P + 0xc#64 + BitVec.ofNat 64 i * st) 1 :=
    fun b i hi => kw _ _ _ (kw _ _ _ (hr b i hi))
  refine canLoop (m := fun b => mN1 (m b) mA FM P hb) (a := P + 0xc#64) (st := st) hcnt hrN hlt
    (v := fun b => upd (upd (upd (v b) 1 (P + 0xc#64)) 2 0#64) 4 (hd6 hb)) ?_ cnt 0 (by omega) T
    (fun b => ⟨_, (hT b).weak, by simp, by simp, by simp [h3 b], by simp [h24 b], fun j j1 j2 => by
      by_cases h4 : j = 4#5 <;> simp [j1, j2, h4]⟩)
  intro T hT0
  obtain ⟨w, hw⟩ := exW hT0
  have hT := fun b => (hw b).1
  have wk := fun b => (hw b).2
  refine stR hT hlt 0xb6d8 (.addSubImm .W32 .SUB (.gpr 2#5) (.gpr 20#5) 0x001#12 false) 0x100c6dc#64 2
    (fun _ => BitVec.ofNat 64 (cnt - 1)) rfl
    (fun b => by
      have e20 : w b 20#5 = BitVec.ofNat 64 cnt := by rw [wk b 20#5 (by decide) (by decide)]; simp [h20 b]
      simp [(hT b).regs, (hT b).pc, e20]; congr 1
      unfold AddWithCarry32; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_not]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xb6dc (.logicalShift .W32 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0) 0x100c6e0#64 1
    (fun _ => BitVec.ofNat 64 (cnt - 1)) rfl
    (fun b => by
      have e : ((BitVec.ofNat 64 (cnt - 1)).setWidth 32).setWidth 64 = BitVec.ofNat 64 (cnt - 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have r2 : (T b).regs.read 2#5 = BitVec.ofNat 64 (cnt - 1) := by rw [(hT b).regs]; simp
      rw [x_movw _ _ _ rfl rfl, r2, e, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stJ hT hlt 0xb6e0 (.b 0xfffffffffffffbe8#64) 0x100c2c8#64 rfl
    (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  refine H T (fun b => ⟨_, hT' b, by simp, by simp, fun j j1 j2 j4 => ?_⟩)
  simp [j1, j2]; rw [wk b j j1 j2]; simp [j1, j2, j4]

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP21
/-!
# q812 `alloc_slot` (Brief T): the nested path's instruction run, `0x100c510` to the return

`nestPre` (NP19) → `nestEnframe` (NP18) → `nestSet` (NP20) → `segB` (GM2, prover TA) → `segC` (GM3,
prover TA; the ring `ctx.active[sc]` empty). Every memory fact is stated on the memory where it is
used: `m` (entry), `enM … m` (after `enframe`), `mLp (mN1 …) …` (after the tag and the canaries),
`mB …` (after the common set-up); the final memory is `mC (mB …) mA sc`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (tA tO enM exW)

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

set_option maxHeartbeats 800000 in
/-- The nested path from the recursive call's return (`0x100c510`) to `alloc_slot`'s `ret`. -/
theorem nestRun {MT F G FM st x28 mA P : BitVec 64} {F8 B3 hb : BitVec 8} {F16 U' H16 : BitVec 16}
    {Cw : BitVec 32} {idx j cnt sc Z n off : Nat}
    {u : Bool → BitVec 64} {hb2 : Bool → BitVec 8} {H : Bool → BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c510#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0)
    (hle : ∀ b, (B + 0x60#64).toNat ≤ (s b).sp.toNat)
    (hra : ∀ b, (0x100c074#64 : BitVec 64) ≠ (s b).regs.read 30)
    -- registers at the return of the recursive call
    (h0 : ∀ b, v b 0#5 = BitVec.ofNat 64 idx) (h19 : ∀ b, v b 19#5 = mA)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 cnt) (h21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (h22 : ∀ b, v b 22#5 = 0x1011000#64) (h23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (h24 : ∀ b, v b 24#5 = st) (h25 : ∀ b, v b 25#5 = BitVec.ofNat 64 j)
    (h26 : ∀ b, v b 26#5 = 0x1000000#64) (h28 : ∀ b, v b 28#5 = x28)
    (hidx : idx < 32) (hj : j < 48) (hsc : sc < 48) (hc1 : 1 ≤ cnt) (hcnt : cnt + 1 < 2 ^ 31)
    -- the values
    (eZ : Z = Q812Re.strN F F8 U') (en : n = 16 * sizeClassUnits j - 4)
    (eoff : off = tO B3 H16 (BitVec.setWidth 64 Cw) Z n) (eP : P = tA G Z idx (4 + 16 * off))
    -- `nestPre`, at the entry memory
    (hro : ∀ b, Q812C.RoData (m b))
    (hC : ∀ b, U32At (m b) (mallocCtxAddr + 0xc#64) Cw)
    (hA : ∀ b, U64At (m b) (aAd j) MT)
    (hr8 : ∀ b, (m b).read8 (MT + 0x20#64) = F8 ∧ (m b).canRead (MT + 0x20#64) 1 = true)
    (hr16 : ∀ b, (m b).read16 (MT + 0x20#64) = F16 ∧ (m b).canRead (MT + 0x20#64) 2 = true)
    (hF : ∀ b, U64At (m b) (MT + 0x20#64) F)
    (ht : ¬ (F.toNat / 4096 ≠ 0 ∧ F8.toNat % 32 = 0) → ∀ b,
      (m b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U' ∧
      (m b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    -- `nestEnframe`, at the entry memory
    (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
    (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
    (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
    (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
    (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
    (hZ16 : Z % 16 = 0) (hreq : n + 4 ≤ Z) (hZ : Z < 2 ^ 60)
    (hrem : Z - 4 - n < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64)
    (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
    -- `nestSet`, after `enframe`
    (hFM : ∀ b, U64At (enM G Z idx n off (m b)) (mA + 0x20#64) FM)
    (hhb : ∀ b, (enM G Z idx n off (m b)).read8 (P + 0xfffffffffffffffd#64) = hb)
    (hrb : ∀ b, Q772.RwN (enM G Z idx n off (m b)) (P + 0xfffffffffffffffd#64) 1)
    (hdj : ∀ j, j < 8 → P + 0xfffffffffffffffd#64 ≠ mA + 0x20#64 + BitVec.ofNat 64 j)
    (hr : ∀ b i, i ≤ cnt → Q772.RwN (enM G Z idx n off (m b)) (P + 0xc#64 + BitVec.ofNat 64 i * st) 1)
    -- `segB`, after the canaries
    (hAm : mA.toNat + 64 < 2 ^ 64) (hBs : P.toNat + 16 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ P.toNat ∨ P.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : P.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ P.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (P + BitVec.ofNat 64 i))
    (hu : ∀ b, U64At (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) (uAd sc) (u b))
    (hnx : ∀ b, U64At (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + 8#64) 0#64)
    (hhb2 : ∀ b, (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)).read8
      (P + 8#64) = hb2 b)
    (hH : ∀ b, BytesAt (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1))
      (mA + 0x20#64) (leBytes16 (H b)))
    -- `segC`, after the common set-up
    (hpv : ∀ b, U64At (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA 0#64)
    (hnx' : ∀ b, Q772.RwN (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) (mA + 8#64) 8)
    (hac : ∀ b, U64At (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
      (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) (aAd sc) 0#64)
    (hfr : ∀ b o, o + 8 ≤ 0x60 → Q772.RwN (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st
      (cnt + 1)) mA P sc (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b))
      (B + BitVec.ofNat 64 o) 8)
    (K : ∀ T : Bool → State, (∀ b, ∃ r : BitVec 5 → BitVec 64,
      SV (E b) (T b) ((mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
        (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc).read64
          (B + 8#64)) (B + 0x60#64)
        (mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
          (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc) r none (O b) ∧
      r 0#5 = 0#64 ∧
      (let M' := mC (mB (mLp (mN1 (enM G Z idx n off (m b)) mA FM P hb) (P + 0xc#64) st (cnt + 1)) mA P sc
          (u b) x28 (BitVec.ofNat 64 (cnt - 1)) (BitVec.ofNat 64 (cnt - 1)) (hb2 b) (H b)) mA sc
       r 19#5 = M'.read64 (B + 0x10#64) ∧ r 20#5 = M'.read64 (B + 0x10#64 + 8#64) ∧
       r 21#5 = M'.read64 (B + 0x20#64) ∧ r 22#5 = M'.read64 (B + 0x20#64 + 8#64) ∧
       r 23#5 = M'.read64 (B + 0x30#64) ∧ r 24#5 = M'.read64 (B + 0x30#64 + 8#64) ∧
       r 25#5 = M'.read64 (B + 0x40#64) ∧ r 26#5 = M'.read64 (B + 0x40#64 + 8#64) ∧
       r 27#5 = M'.read64 (B + 0x50#64) ∧ r 28#5 = M'.read64 (B + 0x50#64 + 8#64) ∧
       r 29#5 = M'.read64 B ∧ r 30#5 = M'.read64 (B + 8#64)) ∧
      r 31#5 = v b 31#5) → TR k s T Q) :
    TR k s S Q := by
  subst eZ en eoff eP
  refine nestPre hS hlt h0 h22 h25 h26 hidx hj hro hC hA hr8 hr16 hF ht (fun T1 hT1 => ?_)
  obtain ⟨w1, hw1⟩ := exW hT1
  have f1 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≠ 25 → i.toNat ≠ 26 → w1 b i = v b i :=
    fun b => (hw1 b).2.2.2.2.2.2.2.2
  refine nestEnframe_q851l (cnt := cnt) (fun b => (hw1 b).1) hlt (fun b => (hw1 b).2.1) (fun b => (hw1 b).2.2.1)
    (fun b => (hw1 b).2.2.2.1) (fun b => (hw1 b).2.2.2.2.1) (fun b => (hw1 b).2.2.2.2.2.1)
    (fun b => (hw1 b).2.2.2.2.2.2.1) (fun b => (f1 b 20#5 (by decide) (by decide) (by decide)).trans (h20 b))
    hG hz hb3 hh hrw hZ16 hreq hidx hZ hrem hGb hcnt hMT (fun T2 hT2 => ?_)
  obtain ⟨w2, hw2⟩ := exW hT2
  have f2 : ∀ b (i : BitVec 5), 12 ≤ i.toNat → i.toNat ≠ 25 → i.toNat ≠ 26 → w2 b i = v b i :=
    fun b i h a c => ((hw2 b).2.2.2 i (Or.inl h)).trans (f1 b i (by omega) a c)
  refine nestSet (fun b => (hw2 b).1) hlt (fun b => (hw2 b).2.1) (fun b => (hw2 b).2.2.1)
    (fun b => (f2 b 19#5 (by decide) (by decide) (by decide)).trans (h19 b))
    (fun b => (f2 b 20#5 (by decide) (by decide) (by decide)).trans (h20 b))
    (fun b => (f2 b 24#5 (by decide) (by decide) (by decide)).trans (h24 b))
    hc1 hcnt hFM hhb hrb hdj hr (fun T3 hT3 => ?_)
  obtain ⟨w3, hw3⟩ := exW hT3
  have f3 : ∀ b (i : BitVec 5), 12 ≤ i.toNat → i.toNat ≠ 25 → i.toNat ≠ 26 → w3 b i = v b i :=
    fun b i h a c => ((hw3 b).2.2.2 i (by rintro rfl; simp at h) (by rintro rfl; simp at h)
      (by rintro rfl; simp at h)).trans (f2 b i h a c)
  refine segB (fun b => (hw3 b).1) hlt
    (fun b => ((hw3 b).2.2.2 0#5 (by decide) (by decide) (by decide)).trans (hw2 b).2.1)
    (fun b => (hw3 b).2.1) (fun b => (hw3 b).2.2.1)
    (fun b => (f3 b 19#5 (by decide) (by decide) (by decide)).trans (h19 b))
    (fun b => (f3 b 21#5 (by decide) (by decide) (by decide)).trans (h21 b))
    (fun b => (f3 b 22#5 (by decide) (by decide) (by decide)).trans (h22 b))
    (fun b => (f3 b 23#5 (by decide) (by decide) (by decide)).trans (h23 b))
    (fun b => (f3 b 28#5 (by decide) (by decide) (by decide)).trans (h28 b))
    hsc hAm hBs dMB dMC dBC hrA hrB hu hnx hhb2 hH (fun T4 pp hT4 => ?_)
  obtain ⟨w4, hw4⟩ := exW hT4
  have f4 : ∀ b (i : BitVec 5), 12 ≤ i.toNat → i.toNat ≠ 21 → i.toNat ≠ 22 → i.toNat ≠ 25 → i.toNat ≠ 26 →
      i.toNat ≠ 28 → w4 b i = v b i := fun b i h a1 a2 a c a3 =>
    ((hw4 b).2.2.2 i (by rintro rfl; simp at h) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
      (by rintro rfl; simp at h) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
      (by rintro rfl; simp at h) (by rintro rfl; simp at a1) (by rintro rfl; simp at a2)
      (by rintro rfl; simp at a3)).trans (f3 b i h a c)
  refine segC (fun b => (hw4 b).1) hlt hal hle hra
    (fun b => (f4 b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h19 b))
    (fun b => (hw4 b).2.2.1)
    (fun b => ((hw4 b).2.2.2 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans
      ((f3 b 23#5 (by decide) (by decide) (by decide)).trans (h23 b)))
    hsc hpv hnx' hac hfr (fun T hT => K T (fun b => ?_))
  obtain ⟨r, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩ := hT b
  refine ⟨r, q1, q2, ⟨q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩, q15.trans ?_⟩
  exact f4 b 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP26
/-!
# q812 `alloc_slot` (Brief T): from the recursive call's return to the nested path's data

`NestPostX`'s hypotheses unpacked:
- `nestEntry`: the state at `0x100c510` as an `SV` (pc = the outer `bl`'s return, sp = the outer
  frame base `aB (s false).sp`), `x0 = idx` (the inner result), and the callee-saved registers
  carried from the outer state before the call (`KR4`: `x19` = alloc_meta's `meta`, `x20 = x28 =`
  the slot count, `x25` = the inner class, `x21..x29` otherwise those of alloc_meta's return).
- `claim_facts`: the inner call's `ClaimOk` as the parent-group data of `NL`.
- `inner_flight`: the inner call's `MBody` (on the claimed state) gives `FlightOk w.st fl`;
  `cm_facts`: the in-flight `meta` (alloc_meta's result, last of `p'.fl`) meets `NL`'s `cm` fields.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

/-- The state at the recursive call's return `0x100c510`. -/
theorem nestEntry {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}
    (N : NestCall env p s p' T) (hni : V4.NIw env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (h2 : ∀ b, ImageLoaded (U b)) :
    ∃ (Ua : Bool → State) (c : Nat), ∀ b,
      SV (U b) (U b) 0x100c510#64 (aB (s false).sp) (U b).mem (fun j => (U b).regs.read j) none (U b).os ∧
      (U b).regs.read 0#5 = BitVec.ofNat 64 w.idx ∧
      (U b).regs.read 19#5 = (Ua b).regs.read 0#5 ∧ (U b).regs.read 20#5 = BitVec.ofNat 64 c ∧
      (U b).regs.read 28#5 = BitVec.ofNat 64 c ∧ (U b).regs.read 25#5 = BitVec.ofNat 64 p'.sc ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 25#5 → j ≠ 28#5 →
        (U b).regs.read j = (Ua b).regs.read j := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7⟩ := hni
  refine ⟨Ua, c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat, fun b => ?_⟩
  obtain ⟨v, hv, hk, h30⟩ := hV b
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 b).2.2.1.1
  have hreg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = v j :=
    fun j h h' => (a4 j h h').trans (hv.regs j)
  obtain ⟨k19, k20, k28, k1, k0, k25, kr⟩ := hk
  refine ⟨⟨?_, ?_, rfl, fun _ => rfl, (fun _ h => by cases h), rfl, a1, ?_, rfl, rfl, rfl, rfl,
    Q772.code_of_loaded (h2 b)⟩, (h4 b).2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2]; exact (hv.regs _).trans h30
  · rw [a3, hv.sp]
  · rw [(h4 b).2.1, hv.dit]
  · rw [hreg 19#5 (by decide) (by decide), k19]; rfl
  · rw [hreg 20#5 (by decide) (by decide), k20]
  · rw [hreg 28#5 (by decide) (by decide), k28]
  · rw [hreg 25#5 (by decide) (by decide), k25, e1]
  · intro j h h' n1 n2
    rw [hreg j (by omega) h', kr j h h' n1 n2]

/-- The registers `nestRun` reads, at the recursive call's return: alloc_slot's own set-up
(`GRM`) carried through alloc_meta's and the inner call's returns. -/
theorem nestRegs {env : HeapEnv} {p p' : MArgs} {s T U : Bool → State} {w : MOut}
    (N : NestCall env p s p' T) (hni : V4.NIw env p s p' T)
    (h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b))
    (hsc : p.sc < 48) :
    ∃ (Ua : Bool → State) (c : Nat), c ≤ 127 ∧ p'.fl = p.fl ++ [(Ua false).regs.read 0#5] ∧ ∀ b,
      (U b).regs.read 19#5 = (Ua b).regs.read 0#5 ∧ (U b).regs.read 20#5 = BitVec.ofNat 64 c ∧
      (U b).regs.read 21#5 = BitVec.ofNat 64 p.sc ∧ (U b).regs.read 22#5 = 0x1011000#64 ∧
      (U b).regs.read 23#5 = BitVec.ofNat 64 p.sc ∧
      (U b).regs.read 24#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ∧
      (U b).regs.read 25#5 = BitVec.ofNat 64 p'.sc ∧ (U b).regs.read 26#5 = 0x1000000#64 ∧
      (U b).regs.read 27#5 = BitVec.ofNat 64 (sizeClassUnits p.sc * 16) ∧
      (U b).regs.read 28#5 = BitVec.ofNat 64 c ∧ (U b).regs.read 29#5 = aB (s false).sp := by
  obtain ⟨X, HW, M, T0, w0, Ua, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7⟩ := hni
  have hu := (Q812C.units_le p.sc hsc).1
  have hc127 : c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat ≤ 127 := by
    have : sizeClassUnits p.sc * c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat ≤ 127 := by omega
    have := Nat.le_mul_of_pos_left (c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat) hu
    omega
  refine ⟨Ua, c2 p.sc (X.usageByClass.getD p.sc 0#64).toNat, hc127, e7, fun b => ?_⟩
  obtain ⟨v, hv, hk, h30⟩ := hV b
  obtain ⟨a1, a2, a3, a4, a5⟩ := (h4 b).2.2.1.1
  have hreg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = v j :=
    fun j h h' => (a4 j h h').trans (hv.regs j)
  obtain ⟨k19, k20, k28, k1, k0, k25, kr⟩ := hk
  obtain ⟨u, hu, g0, g21, g22, g23, g24, g25, g26, g27, g29, g30, gr⟩ := hT0 b
  obtain ⟨b1, b2, b3, b4, b5⟩ := (P.post b).2.2.1.1
  have hA : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat ≤ 29 → j ≠ 25#5 → j ≠ 28#5 → (U b).regs.read j = u j :=
    fun j h h' n1 n2 => ((hreg j (by omega) h').trans (kr j h h' n1 n2)).trans
      ((b4 j (by omega) h').trans (hu.regs j))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg 19#5 (by decide) (by decide), k19]; rfl
  · rw [hreg 20#5 (by decide) (by decide), k20]
  · rw [hA 21#5 (by decide) (by decide) (by decide) (by decide), g21]
  · rw [hA 22#5 (by decide) (by decide) (by decide) (by decide), g22]
  · rw [hA 23#5 (by decide) (by decide) (by decide) (by decide), g23]
  · rw [hA 24#5 (by decide) (by decide) (by decide) (by decide), g24]
  · rw [hreg 25#5 (by decide) (by decide), k25, e1]
  · rw [hA 26#5 (by decide) (by decide) (by decide) (by decide), g26]
  · rw [hA 27#5 (by decide) (by decide) (by decide) (by decide), g27]
  · rw [hreg 28#5 (by decide) (by decide), k28]
  · rw [hA 29#5 (by decide) (by decide) (by decide) (by decide), g29]

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP37
/-!
# q812 `alloc_slot` (Brief T): the nested path's ring and `meta_area` facts across the inner call

From the outer data `V4.K.NIvK` (with `GSK`), the inner call `NestCall` and its `Ext`:
- `ring_sc_empty`: ring `p.sc` of the inner output is empty (`GS.emp`, alloc_meta keeps the rings,
  the inner call keeps the rings below its class `p'.sc > p.sc`): `NL.hring`;
- `rings_below`: the rings below `p.sc` at the inner entry are `p.st`'s (`GSK.keep`, alloc_meta);
- `groups_grow`: `p.st.groups.length ≤ p'.st.groups.length`;
- `meta_kept`: no `meta_area` page carved in the chain when `slotDepth p.sc` metas were ready
  (alloc_meta takes a ready one, so `slotDepth p'.sc` remain for the inner call): the `hma` of
  `ext_ni`.
Together with `ext_ni` (NP25) these give the outer call's `Ext`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

section
variable {env : HeapEnv} {p p' : MArgs} {s T : Bool → State} {w : MOut}

theorem nivk_niv (h : V4.K.NIvK env p s p' T) : V4.NIw env p s p' T := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h
  exact ⟨X, HW, M, T0, w0, U, G.toGS, hT0, P, hside,
    fun b => (hV b).elim fun v h => ⟨v, h.1, h.2.1, h.2.2.1⟩, e1, e2, e3, e4, e5, e6, e7⟩

end

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP38
/-!
# q812 `alloc_slot` (Brief T): `NestPostX` from `nestRun` and one code-free residual `NestBridge`

`NestMem`: `nestRun`'s (NP21) memory and value hypotheses at `0x100c510`, as a structure;
`NestK`: its continuation (the state at `alloc_slot`'s `ret`). The registers, the frame and the
`SV` at `0x100c510` come from `nestEntry`/`nestRegs` (NP26).

**`NestBridge k env`** (the residual, no instruction left): at the recursive call's return, for the
slot count `cnt ≤ 127` in `x20`, the parameters with `x19 = mA` in both runs, `NestMem` on the return
memory, and the continuation `NestK` into `QSX env p s` (the state after `ret`).

**`nestPostX_of : NestBridge k env → NestPostX k env V4.K.NIvK`**, and the published statement's
type from the four residuals: **`allocSlot_dev hF hA hP hB`** (`FastKX`, `AvKX`, the mapped
group's `VK.GrpMap … (QSX env)`, `NestBridge`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (tA tO enM exW)

set_option maxRecDepth 100000 in
theorem key27 : ∀ q, q < 128 → sizeToClassFromQ q < 27 := by decide

/-- q851: the nested inner call's class is below 27, so its `SIT` is `StateInv`. -/
theorem sc_lt27_inner {env : HeapEnv} {p : MArgs} {s : Bool → State} {p' : MArgs} {T : Bool → State}
    (hni : V4.K.NIvK env p s p' T) : p'.sc < 27 := by
  obtain ⟨X, HW, M, T0, w0, U, G, hT0, P, hside, hV, e1, -⟩ := hni
  rw [e1]; exact key27 _ (by omega)

theorem spost_of_T {env : HeapEnv} {p : MArgs} {w : MOut} {s₀ s : State} (hp : p.sc < 27)
    (h : SPostT env p w s₀ s) : SPost env p w s₀ s := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨a1, a2, ?_, a4⟩
  rcases a3 with h | ⟨h, -⟩
  · exact h
  · omega

/-- The obligation after the recursive call, from `nestRun` and `NestBridge`. -/
theorem nestPostX_of_q851l_oai {k : State → State} {env : HeapEnv} (hB : NestBridge k env) :
    NestPostX k env V4.K.NIvK := by
  intro p s c p' T N hni w U h1 h2 h3 h4 hx hr
  replace h4 : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ SPost env p' w (T b) (U b) :=
    fun b => ⟨(h4 b).1, (h4 b).2.1, spost_of_T (sc_lt27_inner hni) (h4 b).2.2⟩
  obtain ⟨Ua, c0, hc0, -, hR⟩ := nestRegs N (nivk_niv hni) h4 c.sc48
  obtain ⟨Ue, c1, hE⟩ := nestEntry N (nivk_niv hni) h4 h2
  obtain ⟨MT, F, G, FM, mA, P, F8, B3, hb, F16, U', H16, Cw, Z, n, off, u, hb2, H, h19, M, K⟩ :=
    hB p s c p' T N hni w U h1 h2 h3 h4 hx hr c0 hc0 (fun b => (hR b).2.1)
  have hBsp : ∀ b, aB (s false).sp + 0x60#64 = (s b).sp := fun b => by rw [c.sp b]; exact aB_add _
  exact nestRun (k := k) (s := s) (S := U) (Q := QSX env p s) (E := U) (B := aB (s false).sp)
    (m := fun b => (U b).mem) (v := fun b j => (U b).regs.read j) (ps := fun _ => none)
    (O := fun b => (U b).os)
    (fun b => (hE b).1)
    (fun b => by rw [c.sp b, c.aBn]; have := c.sp96; omega)
    (by rw [c.aBn]; have := c.al false; have := c.sp96; omega)
    (fun b => Nat.le_of_eq (congrArg BitVec.toNat (hBsp b)))
    (fun b => c.ra_ne' b (by decide) (by decide))
    (fun b => (hE b).2.1) h19 (fun b => (hR b).2.1) (fun b => (hR b).2.2.1) (fun b => (hR b).2.2.2.1)
    (fun b => (hR b).2.2.2.2.1) (fun b => (hR b).2.2.2.2.2.1) (fun b => (hR b).2.2.2.2.2.2.1)
    (fun b => (hR b).2.2.2.2.2.2.2.1) (fun b => (hR b).2.2.2.2.2.2.2.2.2.1)
    M.hidx M.hj M.hsc M.hc1 M.hcnt M.eZ M.en M.eoff M.eP M.hro M.hC M.hA M.hr8 M.hr16 M.hF M.ht M.hG
    M.hz M.hb3 M.hh M.hrw M.hZ16 M.hreq M.hZ M.hrem M.hGb M.hMT M.hFM M.hhb M.hrb M.hdj M.hr M.hAm M.hBs
    M.dMB M.dMC M.dBC M.hrA M.hrB M.hu M.hnx M.hhb2 M.hH M.hpv M.hnx' M.hac M.hfr K

end Q812AS
end

theorem solution : type_of% @Q812AS.nestPostX_of_q851l_oai := @Q812AS.nestPostX_of_q851l_oai
