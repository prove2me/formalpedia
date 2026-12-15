-- Prove2me | solution 1 for Q812AM3.nimg_page_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:59.446264+00:00
-- url     : https://prove2.me/submissions/b5ab41fe-f1fa-488c-bb39-b57c75ec792a

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

section
-- module Solutions.Q837L.Q772.Common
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
-- module Solutions.Q837L.Q812.Calloc3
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

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZC
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch

`nimg_page`: a page-aligned unmapped range misses the image (every image page has a mapped byte).
`mz_*`: the memory of a `PROT_NONE` anonymous mapping over unmapped bytes. `wrap_eq`: the wrapped
`svc` memory when frozen cells are kept. `mpTail`: `0x100bdc8` (`cbnz w0`) through
`mprotect(P, 4096, PROT_READ|PROT_WRITE)` to `0x100bdcc`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- A page-aligned range of unmapped bytes misses the image: each of the image's 18 pages has a
mapped byte (`ImageLoaded`'s two frozen segments, `EnvOk`'s writable bytes). -/
theorem nimg_page_q837l_oai {u : State} (ld : ImageLoaded u) (eok : EnvOk u) {x : BitVec 64} {n : Nat}
    (hv : ∀ a, InRange x n a → u.mem.perm a = none) (hal : x.toNat % 4096 = 0)
    (hn : n % 4096 = 0) {a : BitVec 64} (ha : InRange x n a) : ¬ InImage a := by
  intro hi
  unfold InImage InRange at hi
  have e0 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e0] at hi
  have hxa := ha; unfold InRange at hxa
  have key : ∀ w : BitVec 64, a.toNat / 4096 * 4096 ≤ w.toNat →
      w.toNat < a.toNat / 4096 * 4096 + 4096 → (u.mem.perm w).isSome → False := by
    intro w h1 h2 h3
    have := hv w (by unfold InRange; omega)
    rw [this] at h3; cases h3
  have wr : ∀ w : BitVec 64, InWritableImage w → (u.mem.perm w).isSome := fun w h => by
    rw [(eok.2.1 w h).1]; rfl
  by_cases p0 : a.toNat < 0x1001000
  · obtain ⟨q, hq, -⟩ := (Q812C.roData_of_loaded ld 0 (by omega)).1
    refine key (0x1000000#64 + BitVec.ofNat 64 0) (by simp; omega) (by simp; omega) ?_
    rw [hq]; rfl
  by_cases p1 : a.toNat < 0x100f000
  · have := (Q772.code_of_loaded ld (a.toNat / 4096 * 4096 - 0x1001000) (by omega)).1
    have et : (0x1001000#64 + BitVec.ofNat 64 (a.toNat / 4096 * 4096 - 0x1001000)).toNat =
        a.toNat / 4096 * 4096 := by
      rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
    exact key _ (by rw [et]; omega) (by rw [et]; omega) (by rw [this]; rfl)
  by_cases p2 : a.toNat < 0x1010000
  · exact key 0x100fe10#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inl (by unfold InRange; simp)))
  by_cases p3 : a.toNat < 0x1011000
  · exact key 0x1010e78#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))
  · exact key 0x1011000#64 (by simp; omega) (by simp; omega)
      (wr _ (Or.inr (by unfold InRange; simp)))

end Q812AM3
end

theorem solution : type_of% @Q812AM3.nimg_page_q837l_oai := @Q812AM3.nimg_page_q837l_oai
