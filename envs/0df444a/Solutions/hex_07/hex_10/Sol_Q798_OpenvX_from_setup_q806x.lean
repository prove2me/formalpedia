-- Prove2me | solution 1 for Q798.OpenvX.from_setup_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:10.171768+00:00
-- url     : https://prove2.me/submissions/4bf266a9-68d0-4659-8cef-cbddb1440538

import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_99.hex_f3.Thm_Q789_SealErr_Wrote_refl_q806x
import Theorems.hex_62.hex_2e.Thm_Q789_SealErr_Wrote_then64_q806x
import Theorems.hex_00.hex_87.Thm_Q789_SealErr_aligned_of_q806x
import Theorems.hex_e7.hex_8e.Thm_Q789_SealErr_code_wrote_q806x
import Theorems.hex_34.hex_68.Thm_Q789_SealErr_exec_addfromsp_q806x
import Theorems.hex_c0.hex_fb.Thm_Q789_SealErr_exec_bl_q806x
import Theorems.hex_e1.hex_9f.Thm_Q789_SealErr_exec_movz32_q806x
import Theorems.hex_c2.hex_34.Thm_Q789_SealErr_rd_write_q806x
import Theorems.hex_8e.hex_fb.Thm_Q789_SealErr_toNat_add_of_q806x
import Theorems.hex_40.hex_46.Thm_Q789_code_of_loaded_q806x
import Theorems.hex_72.hex_a5.Thm_Q789_stepA_q806x
import Theorems.hex_f1.hex_26.Thm_Q789_stepStpPre_q806x
import Theorems.hex_53.hex_f3.Thm_Q789_stepStp_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x

section
-- module Solutions.Q806X.Q789.Compose
/-!
# M13, M14 (and M16's method calls): `ApiPost` from the callees' posts, session-13 bundles (q789)

Port of q780's `Solutions/Q780/Compose.lean` to the shared environment. The glue's run, entered at
`s₀` with `ApiPre`, is its own instructions and leaf calls (bytes change only in its write set `GW`:
the stack below the entry `sp`, the outputs and the cells; no mapping, no OS state, no thread
pointer: `Quiet`), with at most one `ERR_put_error` (`ErrCallPost` and the `EnvKept` of its
`CtCallOut`). q780 needed three repair hypotheses (C: the put keeps its own blocks' mappings,
D: `errno` in `others`, E: `others` off `libc`). Here none: the session-13 bundles give them.
Results: `apiPost_quiet`, `apiPost_put` (with `ObjKept`), `errCallPre_of`, and `envKept` of both
paths.
-/

open Arm64 ChachaPolyCt

namespace Q789

/-! ## Layout facts -/

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem inLive_append {L N : Live} {a : BitVec 64} : InLive (L ++ N) a ↔ InLive L a ∨ InLive N a := by
  unfold InLive; simp [List.mem_append, or_and_right, exists_or]

theorem metaReadable_of_vmMeta {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  split <;> split <;> simp_all

theorem isRw_of_kept {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp ▸ h.1, (metaReadable_of_vmMeta hv) ▸ h.2⟩

theorem pairwise_ne {α : Type} {R : α → α → Prop} : ∀ {L : List α}, L.Pairwise R →
    ∀ {e f : α}, e ∈ L → f ∈ L → e ≠ f → R e f ∨ R f e
  | [], _, _, _, he, _, _ => absurd he List.not_mem_nil
  | x :: xs, h, e, f, he, hf, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 he with rfl | he' <;> rcases List.mem_cons.1 hf with rfl | hf'
    · exact absurd rfl hne
    · exact Or.inl (h.1 f hf')
    · exact Or.inr (h.1 e he')
    · exact pairwise_ne h.2 he' hf' hne

/-! ## Quiet segments -/

/-- A leaf call (`PlainPost`) whose outputs and stack lie in `W` is `Quiet`. -/
theorem quiet_of_plainPost {W : BitVec 64 → Prop} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (h : PlainPost lo sh s₀ s) (hW : ∀ a, PlainOut sh a ∨ stackBelow lo s₀.sp a → W a) :
    Quiet W s₀ s :=
  ⟨fun a ha => h.2.1 a (fun h' => ha (hW a h')), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- What the write set avoids under `ApiPre`: it lies in caller memory (`others` or a live block),
off the queue's blocks and off the image. -/
theorem gw_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {a : BitVec 64} (ha : GW p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  obtain ⟨hHI, _, hOL, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  have notO_of_others : env.others a → ¬ InLive p.O a := by
    rintro ho ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho
  rcases ha with hs | ⟨x, hx, hin⟩
  · have ho := hstk a hs
    exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    obtain ⟨hcm, _⟩ := hbuf x hxall a hin
    rcases hcm with ⟨⟨e, he, hine⟩, hnO⟩ | ho
    · exact ⟨Or.inr ⟨e, he, hine⟩, hnO, ((hlive e he).2 a hine).2.2⟩
    · exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨by rw [h₂.1, h₁.1], fun a ha => ⟨by rw [(h₂.2.1 a ha).1, (h₁.2.1 a ha).1],
    by rw [(h₂.2.1 a ha).2, (h₁.2.1 a ha).2]⟩, fun a ha => by rw [h₂.2.2 a ha, h₁.2.2 a ha]⟩

/-- The context object is not in the write set. -/
theorem not_gw_ctx (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ GW p sh s₀ a := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  obtain ⟨_, e, he, _, hine⟩ := hobj
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  rintro (hs | ⟨x, hx, hin⟩)
  · exact ((hlive e he).2 a (hine a ha)).2.1 (hstk a hs)
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    exact (hbuf x hxall a hin).2.2.2 ha

end
end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `HeapOk`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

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

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q789

/-! ## The environment (`EnvOk`) along a frame -/

/-- `EnvOk` transfers to a state with the same thread pointer, that keeps the image's writable
bytes read-write and the bytes of `vmlock`. -/
theorem envOk_of {s s' : State} (h : EnvOk s) (tp : s'.tpidrEl0 = s.tpidrEl0)
    (rw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (vm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨tp.trans h.1, fun a ha => rw a ha (h.2.1 a ha), fun a ha => (vm a ha).trans (h.2.2 a ha)⟩
end

section
-- module Solutions.Q806X.Q789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨fun _ => [], S, fun b => .here (Or.inl (hs b)), hs, ⟨[], rfl, rfl⟩, h⟩

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) := by
  obtain ⟨t, ht, -⟩ := ctTraceEquiv_of_clean hc
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht ha, app _ _ _ _ ht hb⟩

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  intro hsb
  obtain ⟨tr, S', hr, hcs, hcl, hq⟩ := h (fun b => hspf b (hsb b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, hcs,
    ctTraceEquiv_prefix hcl' hcl, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    refine .step ?_ hstep (hr b)
    rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h1 | h1)
    · rw [hpc b] at h1; exact hra b h1
    · rw [(hg b).2.1] at h1; cases h1
    · rw [(hg b).2.1] at h1; cases h1
    · exact absurd (hsb b) (by omega)
    · rw [hpc b] at h1; exact hm h1

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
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

theorem stepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (canRead_rw (hr b)) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (canRead_rw (hr b))

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem stepLdpPost (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hup : ∀ b, (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
    (fun b _ => hup b)
  · have e : evalAddrMode (S b) (.PostIndex .sp off) = (sp, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · have e : (evalAddrMode (S b) (.PostIndex .sp off)).1 = sp := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Nest
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-- An inner call's run that stays nested (from `StaysNested`), then the caller's run from its
return: one run of the caller to `NStop`, the caller having a non-empty frame. -/
theorem nstop_compose {prog : Program} {s₀ t u v : State} {a b : List Effect}
    (h1 : RunTo prog (NStop t) t u a) (hframe : t.sp.toNat < s₀.sp.toNat)
    (h2 : RunTo prog (NStop s₀) u v b) : RunTo prog (NStop s₀) t v (a ++ b) := by
  refine runTo_compose h1 (fun w hw hr hs => ?_) h2
  unfold NStop at hs hw
  apply hw
  rcases hs with (⟨-, -, hsp⟩ | ⟨c, h⟩ | ⟨c, h⟩) | hlt | hm
  · exact Or.inr (Or.inl (by rw [hsp]; exact hframe))
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hm)

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Call
/-!
# q784: a whole inner call inside the lockstep runs

`Q771.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

/-- q789: `Q784.reach_call` for the session-13 `CtCallOut` (`EnvOk` at entry, `EnvKept` at the
stop). -/
theorem reach_call {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (S b).pc = entry) (hrun : ∀ b, (S b).status = .Running)
    (hil : ∀ b, ImageLoaded (S b)) (hnot : ∀ b, ¬ CallStop (S b) (S b))
    (hpre : ∀ b, EnvOk (S b) ∧ (S b).dit = true ∧ (S b).sp.toNat % 16 = 0 ∧
      (S b).regs.read 30 ∈ returnSites entry ∧ Pre p (S b))
    (hlow : LowEq (secIn p) (S false) (S true))
    (hframe : ∀ b, (S b).sp.toNat < (s₀ b).sp.toNat)
    (hpostRun : ∀ b w s', Post p w (S b) s' → s'.status = .Running)
    (h : ∀ (T : Bool → State) (w : W), (∀ b, CallStop (S b) (T b)) → (∀ b, ImageLoaded (T b)) →
      LowEq (secOut p w (S false) (T false)) (T false) (T true) →
      (∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b)) →
      Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  intro _
  have run : ∀ b, ∃ t a, RunTo (kernelProgram k) (CallStop (S b)) (S b) t a := by
    intro b
    have := (hc.1 p (S b) (S b) (hpc b) (hrun b) (hil b) (hil b) (hnot b) (hnot b) (hpre b)
      (hpre b) (lowEq_refl _ _)).1
    exact runTo_of_reaches this
  obtain ⟨t1, a1, r1⟩ := run false
  obtain ⟨t2, a2, r2⟩ := run true
  obtain ⟨heq, il1, il2, w, hlw, hp1, hp2⟩ :=
    (hc.1 p (S false) (S true) (hpc false) (hrun false) (hil false) (hil true) (hnot false)
      (hnot true) (hpre false) (hpre true) hlow).2 t1 t2 a1 a2 r1 r2
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => bif b then t2 else t1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → List Effect, A = fun b => bif b then a2 else a1 := ⟨_, rfl⟩
  have rT : ∀ b, RunTo (kernelProgram k) (CallStop (S b)) (S b) (T b) (A b) := by
    intro b; cases b
    · rw [hT, hA]; exact r1
    · rw [hT, hA]; exact r2
  have pT : ∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b) := by
    intro b; cases b
    · rw [hT]; exact hp1
    · rw [hT]; exact hp2
  have cT : ∀ b, CallStop (S b) (T b) := fun b => runTo_stop (rT b)
  have spT : ∀ b, (T b).sp = (S b).sp := by
    intro b
    rcases cT b with ⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
  have ilT : ∀ b, ImageLoaded (T b) := by
    intro b; cases b
    · rw [hT]; exact il1
    · rw [hT]; exact il2
  have lT : LowEq (secOut p w (S false) (T false)) (T false) (T true) := by
    rw [hT]; exact hlw
  obtain ⟨tr, S', hr, hcs, he, hq⟩ := h T w cT ilT lT pT
    (fun b => by rw [spT b]; exact Nat.le_of_lt (hframe b))
  have nest : ∀ b, RunTo (kernelProgram k) (NStop (S b)) (S b) (T b) (A b) := by
    intro b
    exact (hc.2 p (S b) (hpc b) (hrun b) (hil b) (hnot b) (hpre b)) _ _ (rT b)
  refine ⟨fun b => A b ++ tr b, S', fun b => nstop_compose (nest b) (hframe b) (hr b), hcs, ?_, hq⟩
  have e1 : A false = a1 := by rw [hA]; rfl
  have e2 : A true = a2 := by rw [hA]; rfl
  show ctTraceEquiv (A false ++ tr false) (A true ++ tr true)
  rw [e1, e2]
  exact ctTraceEquiv_append heq he

end Q789
end

section
-- module Solutions.Q806X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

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

theorem isReadable_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsReadable m a) :
    IsReadable m' a := by
  refine ⟨by rw [h.1]; exact hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨-, h2⟩ := hm
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hv h2 <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hv <;> simp at hv ⊢
  simp only [] at h2
  rw [hv]; exact h2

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

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl_q806x A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _

/-- Every frozen segment of the image lies inside the static image. -/
theorem frozen_inImage : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
    InImage (r.start + BitVec.ofNat 64 i) := by
  intro r hr hfr i hi
  unfold scriptImg at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have go : ∀ (s : BitVec 64) (n : Nat), 0x1000000 ≤ s.toNat → s.toNat + n ≤ 0x1012000 → i < n →
      InImage (s + BitVec.ofNat 64 i) := by
    intro s n h1 h2 h3
    unfold InImage InRange
    rw [toNat_add_of_q806x s i (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [len_fileBytes] at hi
    exact go 0x1000000#64 _ (by decide) (by decide) hi
  · simp only [len_fileBytes] at hi
    exact go 0x1001000#64 _ (by decide) (by decide) hi
  · simp [Perm.frozen] at hfr
  · simp [Perm.frozen] at hfr

theorem metaReadable_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (x : BitVec 64)
    (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  have hp := w.perm x
  have hv := w.vm x
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded under writes off the image. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, metaReadable_wrote w _ b,
      (w.rd _ (fun ha => hA _ ha (frozen_inImage r hr hfr i hi))).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, metaReadable_wrote w _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InImage InRange
    rw [toNat_add_of_q806x gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
    omega

/-! ## Readable loads -/

theorem allPerm_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    obtain ⟨⟨p, hp, hr⟩, _⟩ := h0
    rw [hp, ih]
    · simpa using hr
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_r {m : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_r m n a h, allMeta_r m n a h]
  rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem addWC_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addWC_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  show (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide]
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_decide]
  omega

theorem addWC_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  have e := addWC_sub x y
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y at e
  rw [e]
  by_cases h : x = y
  · subst h; rw [BitVec.sub_self]; simp only [beq_self_eq_true, decide_true]
  · have : x - y ≠ 0#64 := fun h' => h (by
      have hh := congrArg BitVec.toNat h'
      have := x.isLt
      have := y.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hh
      apply BitVec.eq_of_toNat_eq
      omega)
    simp [this, h]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `cmp xn, xm`. -/
theorem exec_cmp (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  show (if _ then _ else _) = _
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) :
    execInstPure (.b off) s = { s with pc := s.pc + off } := rfl

/-- `mov wd, wzr`. -/
theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

theorem apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem r64w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write64_apart _ _ _ _ (apart_nat base o 8 o' 8 h (by omega) (by omega))

theorem nf8 (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q789.SealErr
end

section
-- module Solutions.Q806X.Q789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem nfk (base : BitVec 64) (o j : Nat) :
    base + BitVec.ofNat 64 o + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q789.SealErr
end

section
-- module Solutions.Q806X.Q789.SealErr2Loop
/-!
# q789 seal method: the loop summing the iovec lengths (0x1003bd0-0x1003bdc)

```
0x1003bd0  ldr  x11, [x10], #24
0x1003bd4  subs x9, x9, #0x18
0x1003bd8  add  x8, x11, x8
0x1003bdc  b.ne 0x1003bd0
```

`sum_loop`: from the loop head with `x8 = 0`, `x9 = 24 n`, `x10 = at + 16`, the two runs reach
0x1003be0 with `x8` the (wrapping) sum of the `n` length words, everything else unchanged except
`x9`, `x10`, `x11` and the flags.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_ldrpost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with
          regs := (s.regs.write n (s.regs.read n + off)).write d (s.mem.read64 (s.regs.read n)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

theorem exec_subsi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) s
      = { s with
          regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64),
          pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn,
    addWC_sub]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem rd_ne (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i ≠ d) :
    (r.write d v).read i = r.read i := by
  rw [rd_write_q806x, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write_q806x, if_pos rfl]

theorem ofNat_sum_take (lens : List Nat) (d : Nat) (h : d < lens.length) :
    BitVec.ofNat 64 (lens[d]'h) + BitVec.ofNat 64 (lens.take d).sum
      = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
  rw [← List.take_concat_get h, List.concat_eq_append, List.sum_append, List.sum_singleton, BitVec.ofNat_add,
    BitVec.add_comm]

theorem ne_flag (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := by
  have key : BitVec.ofNat 64 (24 * (m + 1)) = BitVec.ofNat 64 24 ↔ m = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide)] at this
      omega
    · rintro rfl; rfl
  simp only [ConditionHolds, addWC_z]
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, decide_eq_decide.mpr key]
  by_cases hm : m = 0
  · rw [decide_eq_true hm, decide_eq_false (fun h => h hm)]; rfl
  · rw [decide_eq_false hm, decide_eq_true hm]; rfl

end Q789.SealErr2
end

section
-- module Solutions.Q806X.Q789.SealErr2Path
/-!
# q789 seal method: from the checks to `ERR_put_error` along the "too large" path

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD span; `cbz x2` falls through (at least one iovec); the iovec lengths are summed
(`sum_loop`); the sum is at least `2^38 - 64` (`b.cc` not taken), so the runs reach
`bl ERR_put_error` with `(30, 0, 117, file, 140)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_cbz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem exec_addlsl1 (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 1) s
      = { s with
          regs := s.regs.write d (s.regs.read n + s.regs.read m <<< 1),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem exec_movx0 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem exec_movimm (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem times24 (n : Nat) (h : 24 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n + n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (n + n * 2 ^ 1) * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * n < 2 ^ 64 by omega)]
  omega

end Q789.SealErr2
end

section
-- module Solutions.Q806X.Q791.CtxInv
/-!
# M16: the context representation `CInv`

`CInv env q c s`: the 576-byte `EVP_AEAD_CTX` at `q` represents `c` in `s`.

* Always: `q ≠ 0` and the object ends below `2^48` (`q.toNat + 576 ≤ 2^48`), so that every byte
  `q + i` (`i < 576`) is a byte of `CtxObj q` and the representation depends only on the object
  (`frame`). Every caller can supply the bound: `ObjOk` puts the object in a live block and
  `HeapOk.live` keeps live blocks below `2^48`; `new` gets it from `FreshBlock`.
* A cleared context (`c.zeroed = true`, after `EVP_AEAD_CTX_zero`'s `memset(ctx, 0, 576)`): the
  `aead` pointer (the first 8 bytes) is `NULL`. Nothing else is recorded: `zero` must map *every*
  represented `c` (any key, AEAD, tag length) to `{c with zeroed := true}` on the same all-zero
  object, so the cleared form cannot mention the key, the AEAD or the tag length. `NULL` is what
  `cleanup` (`ctx->aead == NULL`: return), `free` (`ctx->aead == NULL`: just `OPENSSL_free`) and
  `aead` (returns `NULL` in both runs) need.
* A live context (`c.zeroed = false`): the `aead` pointer is the static `EVP_AEAD` of `c.aead`
  (`aeadAddr`), the 32 key bytes at `q + 8` are `c.key`, the tag-length byte at `q + 568` is
  `c.tagLen`, and `c.tagLen ≤ 16`. These are exactly the bytes the code reads:
  - the API functions load `ctx->aead` and call through its method table (`init` at +8,
    `cleanup` at +24, `sealv` at +40, `openv_detached` at +48, `get_iv` at +56, `tag_len` at +64,
    all from `.rodata`, `ImageLoaded`); since `aeadAddr c.aead` is determined by the public
    `p.ae`, the loaded pointer and every branch on it agree in the two runs although the object's
    bytes may be secret;
  - `EVP_AEAD_CTX_tag_len` loads the tag-length byte and stores `tag_len + extra_in_len` to the
    public result cell: equal in both runs because the byte is the public `p.tagLen`;
  - the methods (M13/M14 `GluePre`) need the byte to be the public `tagLen ≤ 16`, and the open
    verdict reads `ctxOfBytes p.ae m q = ⟨p.ae, key, tagLen, false⟩ = c`.
  `new`/`init`/`init_with_direction` establish it: `aead_chacha20_poly1305_init` (0x1003a94)
  stores the tag-length byte (`effTagLen`) at +568 and the key at +8..+40 (two `q` stores), the
  API stores `ctx->aead` at +0; nothing else of the object is read later.
  `cleanup` writes `NULL` to `ctx->aead` (the ChaCha20 `cleanup` method is a bare `ret`) and
  its contract asks nothing afterwards.
-/

open Arm64 ChachaPolyCt

namespace Q791.Ctx

theorem toNat_add_ofNat (q : BitVec 64) (i : Nat) (h : q.toNat + i < 2 ^ 64) :
    (q + BitVec.ofNat 64 i).toNat = q.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- Every byte `q + i`, `i < 576`, of an object below `2^48` is a byte of `CtxObj q`. -/
theorem ctxObj_add {q : BitVec 64} (h0 : q ≠ 0#64) (hb : q.toNat + ctxSize ≤ 2 ^ 48) {i : Nat}
    (hi : i < ctxSize) : CtxObj q (q + BitVec.ofNat 64 i) := by
  unfold ctxSize at hb hi
  refine ⟨h0, ?_, ?_⟩ <;> rw [toNat_add_ofNat q i (by omega)] <;> (try unfold ctxSize) <;> omega

theorem readBytes_congr {m m' : Memory} {P : BitVec 64 → Prop}
    (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64) (n : Nat)
    (hx : ∀ j, j < n → P (x + BitVec.ofNat 64 j)) : readBytes m' x n = readBytes m x n := by
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  exact h _ (hx j (List.mem_range.1 hj))

theorem add_add_ofNat (q : BitVec 64) (a j : Nat) :
    q + BitVec.ofNat 64 a + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (a + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- What a live context gives the methods: `ctxOfBytes` reads back `c`. -/
theorem ctxOfBytes_of_cinv {env : HeapEnv} {q : BitVec 64} {c : Ctx} {s : State}
    (h : CInv env q c s) (hz : c.zeroed = false) :
    ctxOfBytes c.aead s.mem q = c := by
  obtain ⟨-, -, -, hl⟩ := h
  obtain ⟨-, e2, e3, -, -⟩ := hl hz
  cases c
  simp only at hz e2 e3 ⊢
  subst hz
  unfold ctxOfBytes
  rw [e2, e3]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxLeaf
/-!
# M16: helpers for the leaf-shaped API functions

`LeafFin s S' v`: the final states `S'` of a run from `s` that only wrote `x0 := v b` (and maybe
scratch registers it does not care about are untouched), and returned to `x30` with the entry
`sp`. From it: `LowEq` with any `Secrets.afterCall sec (x0 public) M`, `LeafPost`, `EnvKept`,
`ImageLoaded`. Also a load from readable (not writable) memory, `stepLdrR`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

theorem imageLoaded_of_mem {s s' : State} (h : ImageLoaded s) (e : s'.mem = s.mem) :
    ImageLoaded s' := by
  unfold ImageLoaded at h ⊢; rw [e]; exact h

/-- `ldr` (no write-back) from readable memory. -/
theorem stepLdrR {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- The `.rodata` byte at `a` (inside the first, read-only segment) as loaded. -/
theorem rodata_byte {s : State} (h : ImageLoaded s) (i : Nat) (hi : i < 0x1000) :
    IsReadable s.mem (0x1000000#64 + BitVec.ofNat 64 i) ∧
      s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨⟨⟨_, h1, rfl⟩, h2⟩, h3⟩

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxApi
/-!
# M16: facts at the entry of an API function on a context object

From `ApiPre`, `ObjOk` and `CtxHolds CInv`: the argument registers, the object's bytes
read-write, the `ctx->aead` pointer (the same in both runs: it is fixed by the public `ae`,
`zeroed`), and the success-path postcondition of a leaf-shaped run (`LeafFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s : State}

/-- The fields of `ApiPre` this file uses. -/
theorem apiPre_parts (hA : ApiPre HInv EInv env p sh s) :
    HInv env p.L p.R p.b p.n p.t s ∧ ArgsAtExcept s sh.args sh.free ∧
      (∀ i : BitVec 5, i.toNat < min 8 sh.args.length → i.toNat ∉ sh.free → ¬ p.sec.regs i) ∧
      ¬ p.sec.regs 30 := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, _, hreg, h30, _,
    _⟩ := hA
  exact ⟨hHI, hargs, hreg, h30⟩

/-- The object's bytes are read-write. -/
theorem obj_rw (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p sh s) (hobj : ObjOk p)
    (h0 : p.q ≠ 0#64) (hb : p.q.toNat + ctxSize ≤ 2 ^ 48) : RwN s.mem p.q ctxSize := by
  intro i hi
  obtain ⟨_, e, he, _, hine⟩ := hobj
  exact ((hH.live _ _ _ _ _ _ _ (apiPre_parts hA).1).2 e he).2 _
    (hine _ (ctxObj_add h0 hb hi)) |>.1

theorem read64_ctx {c : Ctx} (h : CtxHolds CInv env p c s) : s.mem.read64 p.q = aeadWord p := by
  obtain ⟨⟨_, _, hz, hl⟩, hae, _, hze⟩ := h
  unfold aeadWord
  cases hp : p.zeroed
  · rw [hp] at hze; rw [(hl hze).1, hae]; rfl
  · rw [hp] at hze; rw [hz hze]; rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxFin
/-!
# M16: the end of an API function that wrote its stack frame and its object

`RegFin s S' W`: the final states `S'` of runs from `s` that wrote only bytes of `W` (stack below
the entry `sp`, the context object), restored `sp`, `x0` and the callee-saved registers, and
returned to `x30`. From it: `LowEq` with `Secrets.afterCall sec (x0 public) M` for `W ⊆ M`,
`AbiReturn`, `Quiet`, `ImageLoaded`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- Two 8-byte ranges apart as numbers (below `2^48`) are `Apart`. -/
theorem apart_of_lt {x a : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 48) (ha : a.toNat + 8 ≤ 2 ^ 48)
    (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) : Apart x 8 a 8 := by
  intro i hi
  unfold Off
  have e1 : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_of_q806x _ _ (by omega)
  rw [BitVec.toNat_sub, e1]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxCleanup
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

theorem exec_blr' (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.blr (.gpr n)) s
      = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.regs.read n } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC, hn]

theorem exec_cbz_nz' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q806x _ h

theorem rodata_canRead {s : State} (h : ImageLoaded s) (i n : Nat) (hi : i + n ≤ 0x1000) :
    s.mem.canRead (0x1000000#64 + BitVec.ofNat 64 i) n = true := by
  apply canRead_r
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (rodata_byte h (i + j) (by omega)).1

theorem rodata_read64 {s : State} (h : ImageLoaded s) (i : Nat) (hi : i + 8 ≤ 0x1000) :
    s.mem.read64 (0x1000000#64 + BitVec.ofNat 64 i) =
      scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i := by
  have k : ∀ j, j < 8 → s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
      scriptElfAt (i + j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rodata_byte h (i + j) (by omega)).2
  unfold Mem.read64
  have k0 := k 0 (by omega)
  rw [BitVec.add_zero, Nat.add_zero] at k0
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, BitVec.add_zero, k0,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, k 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, k 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, k 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, k 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, k 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, k 7 (by omega)]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxGetIv
/-!
# M16 `CtxOk.getIv`: `EVP_AEAD_CTX_get_iv`

```
1005f90 ldr x8, [x0]             ; ctx->aead = aeadAddr p.ae
1005f94 ldr x3, [x8, #0x38]      ; aead->get_iv = NULL for both AEADs (.rodata)
1005f98 cbz x3, 1005fa0          ; taken
1005fa0 stp x29, x30, [sp, #-16]!
1005fa4 adrp x3, 0x1000000
1005fa8 add x3, x3, #0x280
1005fac mov w0, #30
1005fb0 mov w1, wzr
1005fb4 mov w2, #66
1005fb8 mov w4, #591
1005fbc mov x29, sp
1005fc0 bl ERR_put_error         ; ErrOk.put, lib 30, reason 66
1005fc4 mov w0, wzr
1005fc8 ldp x29, x30, [sp], #16
1005fcc ret
```
The put is called with the secrets `secG`: `x5`–`x29`, the caller's `x30`/`x31` if secret (the
argument registers `x0`–`x4` hold public constants), the caller's vector registers, the flags, the
caller's secret memory and the stack below the entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- `CInv` reads only bytes of the object. -/
theorem cinv_of_read8 {env : HeapEnv} {q : BitVec 64} {c : Ctx} {s s' : State}
    (hc : CInv env q c s) (hr : ∀ a, CtxObj q a → s'.mem.read8 a = s.mem.read8 a) :
    CInv env q c s' := by
  obtain ⟨h0, hb, hz, hl⟩ := hc
  have h64 : s'.mem.read64 q = s.mem.read64 q :=
    Q789.read64_congr hr q (fun i hi => ctxObj_add h0 hb (by unfold ctxSize; omega))
  refine ⟨h0, hb, fun h => h64.trans (hz h), fun h => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hl h
  refine ⟨h64.trans e1, ?_, ?_, e4⟩
  · rw [← e2]
    apply readBytes_congr hr
    intro j hj
    have e : q + ctxKeyOff + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (8 + j) :=
      add_add_ofNat q 8 j
    rw [e]; exact ctxObj_add h0 hb (by unfold ctxSize; omega)
  · rw [← e3, show q + ctxTagLenOff = q + BitVec.ofNat 64 568 from rfl]
    rw [hr _ (ctxObj_add h0 hb (by unfold ctxSize; omega))]

theorem reach_named {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, U = S → Reach k s₀ U Q) : Reach k s₀ S Q := h S rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q798.SealvAcc
/-!
# q798 `EVP_AEAD_CTX_sealv` (M16 `CtxOk.sealv`): the plan, and `ApiPost` from inner calls

## Plan

`EVP_AEAD_CTX_sealv` (0x10054d8-0x1005687), frame `B = sp - 80` (`[B+16]` x29, `[B+24]` x30,
`[B+32]` x24, `[B+40]` x23, `[B+48]` x22, `[B+56]` x21, `[B+64]` x20, `[B+72]` x19; `x29 = B+16`;
the stack arguments `advAt`, `num_aadvec` at `B+80`), callee-saved copies `x19 = out_tag_len`,
`x20 = max_out_tag_len`, `x21 = out_tag`, `x22 = num_iovec`, `x23 = iovec`, `x24 = 24 num_iovec`.

Paths (all branches are on public data: the argument arrays, lengths, the method's status):
1. prologue (0x10054d8-0x1005508), then `SealvLoop`:
   - loop 1 (0x100551c-0x100552c): `IsValid(iovecs)`, overflow of the length sum exits to
     0x10055b8 (`TOO_LARGE`);
   - loop 2 (0x1005544-0x1005554): the same for the AD chunks;
   - loop 3 (0x1005574-0x1005598): `check_iovec_internal_alias`; under `ApiPre` (each iovec's
     output is disjoint from its input or starts at it) the error exit 0x100559c is never taken.
2. `SealvCall`: 0x1005638 loads `ctx->aead` (`aeadAddr p.ae`, public by `CInv`) and
   `aead->sealv = glueSealAddr p.ae` (`.rodata`, non-null: 0x100566c never taken), stores the AD
   span as the method's stack arguments, `blr x10`: M13's contract `hS env p.ae` with
   `p' = {p with sec := callSec}` (`GluePre` from `CInv` and loops 1-2); its `ApiPost` composes
   (`acc_meth`). `cbz w0`: status 1 goes to the epilogue (`*out_tag_len = tagLen ≤ tag.2`),
   status 0 to the cleanup tail 0x10055d4.
3. `SealvErr`: 0x10055b8 sets up `ERR_put_error(30, 0, 117, file, 336)` (`ErrOk.put`,
   `acc_put`), then the cleanup tail.
4. `SealvTail`: 0x10055d4: `memset(iov[j].out, 0, iov[j].len)` for each nonzero length (loop
   0x10055e0-0x1005600, `MemOk.memset`), `memset(out_tag, 0, max_out_tag_len)` if nonzero,
   `*out_tag_len = 0`, `w0 = 0`; all quiet (`acc_quiet`).
5. `SealvEpi`: 0x1005620 restores x19-x24, x29, x30, `sp`, `ret`: `acc_final` gives `ApiPost`,
   `ObjKept`, `EnvKept`; `CtxKept` from `ObjKept` (`cinv_of_read8`); `LowEq` from the running
   secret bound `CS` and the restored registers.

Order of composition: `Acc` lemmas (this file) → epilogue → tail → error path → method call →
loops → the theorem `ctx_sealv` (`Sealv.lean`).

## This file

`Acc`: `ApiPost` without the return, with `ObjKept` and `EnvKept`, from the entry `s₀` to a
state inside the function after inner calls. `acc_quiet` (own steps and leaf calls),
`acc_put` (one `ERR_put_error`), `acc_meth` (a call of an `ApiPre`/`ApiPost` method on the same
public parameter but its own secrets, with the same outputs and cells), `acc_final`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)}

theorem acc_final {s : State} (h : Acc HInv EInv env p sh w s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] w s₀ s ∧ ObjKept p.q s₀ s ∧ EnvKept s₀ s :=
  ⟨⟨⟨hret, h.1⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem objKept_trans {q : BitVec 64} {s₁ s₂ s₃ : State} (h₁ : ObjKept q s₁ s₂)
    (h₂ : ObjKept q s₂ s₃) : ObjKept q s₁ s₃ :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvBase
/-!
# q798 `EVP_AEAD_CTX_sealv`: entry facts, the secret bounds, the invariants

`Hyp p s B`: the entry facts (`ApiPre`, `ObjOk`, a live context, the argument arrays, the frame
base `B = sp - 80`). `G p s B X`: the states before any call (only the frame `[B, B+80)` written).
`Hc p s B w T`: the states after an inner call (`Acc`, the running secret bound `CS`, the saved
registers in the frame). `FinQ`: what the runs must reach.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

/-! ## Addresses -/

/-! ## Secret bounds -/

/-! ## Entry facts -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [readLe_read64, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h, ← readLe_read64]; exact (m.read64 a).isLt

end

/-! ## The invariant before any call -/

/-! ## The invariant after an inner call -/

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvEpi
/-!
# q798 `EVP_AEAD_CTX_sealv`: the epilogue (0x1005620-0x1005634)

```
1005620 ldp x20, x19, [sp, #0x40]
1005624 ldp x22, x21, [sp, #0x30]
1005628 ldp x24, x23, [sp, #0x20]
100562c ldp x29, x30, [sp, #0x10]
1005630 add sp, sp, #0x50
1005634 ret
```
`epi`: from `Hc` states at 0x1005620 with the status `v` in `x0`, the runs reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem chk_sp {X : State} {B : BitVec 64} (h : X.sp = B) (al : B.toNat % 16 = 0)
    (off : BitVec 64) : checkAddrSPAligned X (.Offset .sp off) = true := by
  simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  exact spAligned_of' (by rw [h]; exact al)

theorem ea_sp {X : State} {B : BitVec 64} (h : X.sp = B) (off : BitVec 64) :
    evalAddrMode X (.Offset .sp off) = (B + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, h]

theorem ea_reg {X : State} {n : BitVec 5} (hn : (n == 31#5) = false) (off : BitVec 64) :
    evalAddrMode X (.Offset (.gpr n) off) = (X.regs.read n + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, hn]; rfl

theorem chk_reg {X : State} {n : BitVec 5} (off : BitVec 64) :
    checkAddrSPAligned X (.Offset (.gpr n) off) = true := rfl

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}

theorem lowEq_mono {S T : Secrets} (h : Secrets.Sub S T) {s₁ s₂ : State} (hl : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hvl, hvh, hf, hm⟩ := h
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, rest⟩ := hl
  exact ⟨fun i hi => lreg i (fun h' => hi (hr i h')), fun i hi => lvlo i (fun h' => hi (hvl i h')),
    fun i hi => lvhi i (fun h' => hi (hvh i h')), fun hi => lfl (fun h' => hi (hf h')), lperm, lvm,
    fun a ha => lmem a (fun h' => ha (hm a h')), rest⟩

end

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvMem
/-!
# q798 `EVP_AEAD_CTX_sealv`: memory facts

What `ApiPre` gives about the buffers of `sealvShape`, and what survives inner calls (`Acc`):
the argument arrays are unchanged, caller memory keeps its permissions. Stores of the same value
in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem read8_write64_cong (m m' : Memory) (a v x : BitVec 64)
    (h : (∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) → m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  by_cases h0 : x = a + 0#64; · simp [h0]
  by_cases h1 : x = a + 1#64; · simp [h1]
  by_cases h2 : x = a + 2#64; · simp [h2]
  by_cases h3 : x = a + 3#64; · simp [h3]
  by_cases h4 : x = a + 4#64; · simp [h4]
  by_cases h5 : x = a + 5#64; · simp [h5]
  by_cases h6 : x = a + 6#64; · simp [h6]
  by_cases h7 : x = a + 7#64; · simp [h7]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, if_false]
  apply h
  intro i hi e
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · exact h4 e
  · exact h5 e
  · exact h6 e
  · exact h7 e

/-! ## After inner calls -/

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvSet
/-!
# q798 `EVP_AEAD_CTX_sealv`: own steps and `memset` calls after an inner call

`Hc.step`: `Hc` across own steps writing scratch registers and flags. `reach_set`: a `memset` of
an output buffer (`MemOk.memset`) from `Hc` states, back in `Hc` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q791.Ctx

theorem inImage_of_writable {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  simp only [InWritableImage, InRange, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

theorem envOk_kept {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' :=
  envOk_of h hk.1
    (fun a ha hrw => isRw_of_kept (hk.2.1 a (inImage_of_writable ha)).1
      (hk.2.1 a (inImage_of_writable ha)).2 hrw)
    (fun a ha => hk.2.2 a (Or.inr (Or.inr (Or.inl ha))))

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvTail
/-!
# q798 `EVP_AEAD_CTX_sealv`: the end of the failure path (0x1005604-0x100561c)

```
1005604 cbz x20, 1005618          ; max_out_tag_len == 0
1005608 mov x0, x21
100560c mov w1, wzr
1005610 mov x2, x20
1005614 bl memset                 ; memset(out_tag, 0, max_out_tag_len)
1005618 mov w0, wzr
100561c str xzr, [x19]            ; *out_tag_len = 0
```
then the epilogue (`epi`) with `x0 = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem lo_ne {i : BitVec 5} (h : 19 ≤ i.toNat) {d : BitVec 5} (hd : d.toNat < 19) : i ≠ d := by
  rintro rfl; omega

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvTailLoop
/-!
# q798 `EVP_AEAD_CTX_sealv`: the failure path's output loop (0x10055d4-0x1005600)

```
10055d4 cbz x22, 1005604          ; num_iovec == 0
10055d8 add x22, x23, #0x10       ; &iovec[0].len
10055dc b 10055ec
10055e0 subs x24, x24, #0x18      ; latch
10055e4 add x22, x22, #0x18
10055e8 b.eq 1005604
10055ec ldr x2, [x22]             ; iovec[j].len
10055f0 cbz x2, 10055e0
10055f4 ldur x0, [x22, #-0x10]    ; iovec[j].out
10055f8 mov w1, wzr
10055fc bl memset
1005600 b 10055e0
```
`tail`: from `Hc` states at 0x10055d4 to `FinQ`, by induction on the iovecs left.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem eq_flag (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m = 0) := by
  have h := ne_flag m h1
  unfold ConditionHolds at h ⊢
  revert h
  cases (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1))) (~~~((0x018#12).zeroExtend 64)) true).snd.z
    <;> by_cases hm : m = 0 <;> simp [hm]

theorem exec_bcond_t' (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = true) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + off } := by
  rw [exec_bcond, h]; rfl

theorem exec_bcond_f' (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = false) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_bcond, h]; rfl

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvPre
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method's precondition

At the `blr` to `aead->sealv` (`sp = B`, only the frame written, the AD span stored at `[B, B+16)`),
`ApiPre` of `glueSealShape` and `GluePre` hold for the public parameter `callP p B` (the caller's
with the secrets `callSec p B`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvMeth
/-!
# q798 `EVP_AEAD_CTX_sealv`: the method call (0x1005638-0x100565c), from `G` states

`meth_call`: load `aead->sealv`, pass the arguments (the AD span on the stack), call the method
through `GlueSealOk` with `callP p B`, and continue with `after`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem inRange16 {B a : BitVec 64} (hB : B.toNat + 16 < 2 ^ 64) (h : InRange B 16 a) :
    (∃ i, i < 8 ∧ a = B + BitVec.ofNat 64 i) ∨ (∃ i, i < 8 ∧ a = B + 8#64 + BitVec.ofNat 64 i) := by
  unfold InRange at h
  rcases Nat.lt_or_ge a.toNat (B.toNat + 8) with h8 | h8
  · left
    refine ⟨a.toNat - B.toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · right
    refine ⟨a.toNat - B.toNat - 8, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_q806x _ _ (by omega)]; omega

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealvAlias
/-!
# q798 `EVP_AEAD_CTX_sealv`: the in-place check over the iovecs (0x1005558-0x1005598)

```
1005558 cbz x22, 1005638          ; num_iovec == 0
100555c add x10, x23, #0x10       ; &iovec[0].len
1005560 mov x11, x22
1005564 b 1005574
1005568 subs x11, x11, #1         ; latch
100556c add x10, x10, #0x18
1005570 b.eq 1005638              ; the method call
1005574 ldp x13, x12, [x10, #-0x10]   ; out, in
1005578 cmp x12, x13
100557c b.eq 1005568              ; in place
1005580 ldr x14, [x10]            ; len
1005584 add x15, x14, x12
1005588 cmp x15, x13
100558c b.ls 1005568              ; in + len <= out
1005590 add x13, x14, x13
1005594 cmp x13, x12
1005598 b.ls 1005568              ; out + len <= in
100559c ...                       ; never: ApiPre's aliasing clause
```
`al_entry`: from `G` states at 0x1005558 (with `x8`, `x9` the AD span) to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_cbz_z' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.OpenvdBase
/-!
# q798 `EVP_AEAD_CTX_openv_detached` (M16 `CtxOk.openvDetached`): plan, entry facts, invariants

## Plan

`EVP_AEAD_CTX_openv_detached` (0x10058dc-0x1005a83), frame `B = sp - 64` (`[B+16]` x29,
`[B+24]` x30, `[B+32]` x21, `[B+48]` x20, `[B+56]` x19; `x29 = B+16`; the stack argument
`num_aadvec` at `B+64`; `[B, B+16)` the method's stack arguments), callee-saved copies
`x19 = num_iovec`, `x20 = iovec`, `x21 = 24 num_iovec`. The structure mirrors `Q798.Sealv`:
1. prologue (`OpenvdPro`), then loop 1 (0x1005910, iovec length sum; overflow to 0x1005970,
   `TOO_LARGE`), loop 2 (0x1005938, AD length sum; overflow to 0x1005970), the tag length check
   (`in_tag_len ≥ 321` to 0x1005954, `BAD_DECRYPT`), the in-place loop (0x10059f0; under `ApiPre`
   the error 0x1005a18 is never taken); all error exits have `p.ok = false` (`openvdOk`).
2. the method call 0x1005a34-0x1005a4c through `GlueOpenOk` (`aead->openv_detached` at +0x30 of
   the static `EVP_AEAD`, `.rodata`, never null) with `callP p B`; its verdict is `p.ok`
   (`glueOpenOk` from `openvdOk` and `ctxOfBytes_of_cinv`); `cset w0, ne`; on failure the cleanup.
3. errors: 0x1005988 `ERR_put_error`, then the cleanup 0x100598c: `memset` of each nonempty output
   (`MemOk.memset`), `w0 = 0`, the epilogue 0x10059c0.

This file: addresses, the secret bounds, `Hyp`, `G` (before any call), `Hc` (after one),
`FinQ`, and the verdict facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid acc_final objKept_trans readLe_read64
  read64_of_readLe)

/-! ## Addresses -/

/-- `aead->openv_detached` of both static `EVP_AEAD`s. -/
theorem openv_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 0x30#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      glueOpenAddr ae := by
  cases ae
  · exact ⟨0x350, by omega, by decide, by decide⟩
  · exact ⟨0x398, by omega, by decide, by decide⟩

theorem glueOpenAddr_ne (ae : Aead) : glueOpenAddr ae ≠ 0#64 := by cases ae <;> decide

/-! ## Secret bounds -/

/-! ## Entry facts -/

/-! ## The verdict -/

theorem bufBytes_length (m : Memory) (x : Buf) : (bufBytes m x).length = x.2 := by
  simp [bufBytes, readBytes]

theorem ios_lengths (m : Memory) (l : List Iovec) :
    (l.map fun v => bufBytes m v.inBuf).map List.length = l.map fun v => v.2.2 := by
  simp [List.map_map, Function.comp_def, bufBytes_length, Iovec.inBuf]

theorem ads_lengths (m : Memory) (l : List Buf) :
    (l.map (bufBytes m)).map List.length = l.map Prod.snd := by
  simp [List.map_map, Function.comp_def, bufBytes_length]

/-! ## The invariant before any call -/

/-! ## The invariant after an inner call -/

end Q798.Openvd
end

section
-- module Solutions.Q806X.Q798.OpenvdPre
/-!
# q798 `EVP_AEAD_CTX_openv_detached`: the method's precondition

At the `blr` to `aead->openv_detached` (`sp = B`, only the frame written, the AD span stored at
`[B, B+16)`), `ApiPre` of `glueOpenShape`, `GluePre` and the verdict `glueOpenOk = p.ok` hold for
the public parameter `callP p B` (the caller's with the secrets `callSec p B`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Openvd

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx
open Q798.Sealv (Acc HeapMid acc_final objKept_trans readLe_read64
  read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono read8_write64_cong inImage_of_writable envOk_kept lo_ne isReadable_of_rw )

theorem inBuf_add' {x : Buf} (hl : x.1.toNat + x.2 ≤ 2 ^ 48) {j : Nat} (hj : j < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 j) := by
  unfold InBuf InRange
  rw [toNat_add_of_q806x _ _ (by omega)]; omega

/-! ## Instructions after the call -/

end Q798.Openvd
end

section
-- module Solutions.Q806X.Q798.OpenvXBase
/-!
# q798 `EVP_AEAD_CTX_openv` (M16 `CtxOk.openv`): plan, addresses, entry facts

## Plan

`EVP_AEAD_CTX_openv` (0x1005a84-0x1005d53): `stp x29, x30, [sp, #-0x60]!`, x19-x28 saved above,
then `sub sp, sp, #0x210`; with `B` the `sp` after the prologue (`B = entry sp - 0x270`), the
frame record is at `F = B + 0x210` (`[F]` x29, `[F+8]` x30, `[F+0x10..0x58]` x28..x19), `x29 = F`.
Locals: `[B, B+16)` the method's stack arguments, `[B+0x18, B+0x29)` the optional result of
`GetAndRemoveSuffix`, `[B+0x30, B+0x40)` the tag buffer, `[B+0x70, B+0x201)` the
`MaybeInplaceArray<iovec, 16>` (heap pointer, size, 16 inline iovecs at `B+0x80`, inline count
byte at `B+0x200`).

1. loops: the iovec length sum (0x1005ac8), the AD sum (0x1005aec), overflow to 0x1005b60
   (`TOO_LARGE`, `p.ok = false`); the alias loop 0x1005b1c (error never taken under `ApiPre`);
2. `aead->openv` (+0x20 of the static `EVP_AEAD`) is NULL for both AEADs; `ctx->tag_len`, which is
   `p.tagLen`: `0` goes to `CTRL_NOT_IMPLEMENTED` (this is where the field needs
   `1 ≤ c.tagLen`, which `CInv` does not record), `≥ 65` aborts (never: `tagLen ≤ 16`);
3. `CopyFrom` copies the iovecs into the stack array (`n ≤ 16`) or an `OPENSSL_malloc`ed array
   (`n > 16`); `GetAndRemoveSuffix` cuts the tag (in place or assembled by `memmove` into the tag
   buffer), the shortened lengths are `clampLens` (`OpenvXModel`); short input goes to
   `BAD_DECRYPT`;
4. the method `aead->openv_detached` (`GlueOpenOk`), the output total into `*out_total_bytes`,
   `OPENSSL_free` of the array, on failure the `memset` cleanup and `*out_total_bytes = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-! ## Addresses -/

theorem returnSites_openv : returnSites ctxOpenvAddr = [0x10033d4#64, 0x1005858#64] := by
  decide +kernel

/-! ## Entry facts -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.spn (H : Hyp HInv EInv env p s B) (b : Bool) :
    (s b).sp.toNat = B.toNat + 0x270 := by
  rw [H.sp b]; exact toNat_add_of_q806x _ 0x270 (by have := H.h48; omega)

theorem Hyp.hra (H : Hyp HInv EInv env p s B) (b : Bool) (x : BitVec 64)
    (h1 : 0x1005a84 ≤ x.toNat) (h2 : x.toNat < 0x1006200) : x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_openv, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp at h1 h2

theorem Hyp.x30 (H : Hyp HInv EInv env p s B) : ¬ p.sec.regs 30 :=
  (apiPre_parts (H.A false)).2.2.2

theorem Hyp.cinv (H : Hyp HInv EInv env p s B) (b : Bool) :
    ∃ c, Q791.Ctx.CInv env p.q c (s b) ∧ c.aead = p.ae ∧ c.tagLen = p.tagLen ∧
      c.zeroed = false := by
  obtain ⟨c, ⟨h1, h2, h3, h4⟩, -⟩ := H.ctx b
  exact ⟨c, h1, h2, h3, h4.trans H.z⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXAcc
/-!
# q798 `EVP_AEAD_CTX_openv`: `ApiPost` accumulated across inner calls, with an extra live block

`AccX … w Lx s₀ s`: `Sealv.Acc` with the extra blocks `Lx` (none, or the `OPENSSL_malloc`ed
iovec array) live and their credits spent. Composition: `accX_init`, `accX_quiet` (own steps and
leaf calls, which may also write the blocks `Lx`), `accX_put` (one `ERR_put_error` with
`L ++ Lx`), `accX_meth` (the method, on `L ++ Lx`), `accX_heap` (an allocator call that keeps the
representation's indices: `OPENSSL_free(NULL)`), `accX_malloc`, `accX_free`, `accX_acc` (back to
`Sealv.Acc` when `Lx = []`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid objKept_trans)

theorem errStatic_not_heapStatic' {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a := by
  simp only [ErrStatic, HeapStatic, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, BitVec.toNat_ofNat] at *
  omega

theorem errStatic_not_errno' {a : BitVec 64} (h : ErrStatic a) : ¬ InErrno a := by
  simp only [ErrStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, errnoAddr, BitVec.toNat_ofNat] at *
  omega

theorem gwx_of_gw {p : ApiArgs} {sh : Shape} {s₀ : State} {Lx : Live} {s s' : State}
    (h : Quiet (GW p sh s₀) s s') : Quiet (GWX p sh s₀ Lx) s s' := by
  obtain ⟨m, pk, o, t⟩ := h
  exact ⟨fun a ha => m a (fun h => ha (Or.inl h)), pk, o, t⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)} {Lx : Live}

theorem accX_acc {s : State} (h : AccX HInv EInv env p sh w [] s₀ s) :
    Acc HInv EInv env p sh w s₀ s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun e he => h3 e (by simpa using he), ?_, h5, h6, h7⟩
  simpa [xPhys, xCount, xBytes] using h4

/-- Facts of the extra and first-use blocks. -/
theorem accX_blk (hH : HeapOk prog HInv) {s : State} (h : AccX HInv EInv env p sh w Lx s₀ s)
    {a : BitVec 64} (ha : InLive (Lx ++ w.1) a) :
    ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := by
  obtain ⟨e, he, hin⟩ := ha
  obtain ⟨_, _, _, _, hall⟩ := h.2.2.1 e he
  exact ⟨(hall a hin).2.1, (hall a hin).2.2.1, (hall a hin).2.2.2⟩

/-- `Lx` and the first-use blocks are disjoint. -/
theorem accX_disj (hH : HeapOk prog HInv) {s : State} (h : AccX HInv EInv env p sh w Lx s₀ s)
    {a : BitVec 64} (h1 : InLive Lx a) (h2 : InLive w.1 a) : False := by
  have hl := (hH.live _ _ _ _ _ _ _ h.2.2.2.1).1
  rw [List.append_assoc, List.pairwise_append] at hl
  obtain ⟨-, hl2, -⟩ := hl
  rw [List.pairwise_append] at hl2
  obtain ⟨e, he, hin⟩ := h1
  obtain ⟨f, hf, hinf⟩ := h2
  exact hl2.2.2 e he f hf a hin hinf

/-- Own steps and leaf calls, writing `GW` and the extra blocks. -/
theorem accX_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s₁ s₂ : State}
    (h : AccX HInv EInv env p sh w Lx s₀ s₁) (hq : Quiet (GWX p sh s₀ Lx) s₁ s₂) :
    AccX HInv EInv env p sh w Lx s₀ s₂ := by
  have hblk := fun a ha => accX_blk hH h (a := a) ha
  have hdisj := fun a h1 h2 => accX_disj hH h (a := a) h1 h2
  obtain ⟨⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩, hON, hfresh, hHI, hEI, hok, hek⟩ := h
  obtain ⟨qmf, qpk, qos, qtp⟩ := hq
  have hOL : ∀ a, InLive p.O a → InLive p.L a := by
    rintro a ⟨e, he, hin⟩; exact ⟨e, hpre.2.2.1 e he, hin⟩
  have hLx : ∀ a, InLive Lx a → InLive (Lx ++ w.1) a := fun a h =>
    inLive_append.2 (Or.inl h)
  have hW1 : ∀ a, InLive w.1 a → InLive (Lx ++ w.1) a := fun a h =>
    inLive_append.2 (Or.inr h)
  have hng : ∀ a, ¬ HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a → ¬ GWX p sh s₀ Lx a := by
    rintro a ha (hg | hl)
    · exact ha (heapCallFp_of_gw hg)
    · exact ha (Or.inl (hblk a (hLx a hl)))
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by rw [qos]; exact o1, by rw [qos]; exact o2,
    by rw [qos]; exact o3, by rw [qos]; exact o4, by rw [qos]; exact o5, by rw [qos]; exact o6,
    by rw [qos]; exact o7⟩, hON, fun e he => ?_, ?_, ?_, fun a ha => ?_, ?_⟩
  · have hg := hng a ha
    exact ⟨by rw [(qmf a hg).1, (hmf a ha).1], by rw [(qmf a hg).2.1, (hmf a ha).2.1],
      by rw [(qmf a hg).2.2, (hmf a ha).2.2]⟩
  · exact ⟨by rw [(qpk a trivial).1, (hpk a ha).1], by rw [(qpk a trivial).2, (hpk a ha).2]⟩
  · obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (qpk a trivial).1 (qpk a trivial).2 hrw, hnl, hno, hni⟩
  · refine hH.frame _ _ _ _ _ _ _ _ hHI ⟨fun a => qpk a trivial, fun a hL ho _ => ?_,
      by rw [qos], by rw [qos], by show s₂.os.physMemAvail = s₁.os.physMemAvail; rw [qos], qtp⟩
    refine (qmf a ?_).2.2
    rintro (hg | hl)
    · rcases (gw_facts hH hpre hg).1 with h | h
      · exact ho h
      · exact hL (inLive_append.2 (Or.inl (inLive_append.2 (Or.inl h))))
    · exact hL (inLive_append.2 (Or.inl (inLive_append.2 (Or.inr hl))))
  · refine hErr.frame _ _ _ _ _ hEI ⟨fun a ha => ?_, qtp⟩
    have hg : ¬ GWX p sh s₀ Lx a := by
      rintro (hg | hl)
      · obtain ⟨hoL, hnO, hni⟩ := gw_facts hH hpre hg
        rcases ha with hs | hl
        · exact hni (errStatic_image hs)
        · rcases inLive_append.1 hl with h | h
          · exact hnO h
          · obtain ⟨hnL, hno, -⟩ := hblk a (hW1 a h)
            exact hoL.elim hno hnL
      · obtain ⟨hnL, -, hni⟩ := hblk a (hLx a hl)
        rcases ha with hs | hl'
        · exact hni (errStatic_image hs)
        · rcases inLive_append.1 hl' with h | h
          · exact hnL (hOL a h)
          · exact hdisj a hl h
    exact ⟨(qpk a trivial).1, (qpk a trivial).2, (qmf a hg).2.2⟩
  · have hg : ¬ GWX p sh s₀ Lx a := by
      rintro (hg | hl)
      · exact not_gw_ctx hH hpre hobj ha hg
      · obtain ⟨_, e, he, _, hine⟩ := hobj
        exact (hblk a (hLx a hl)).1 ⟨e, he, hine a ha⟩
    rw [(qmf a hg).2.2]; exact hok a ha
  · refine envKept_trans hek ⟨qtp, fun a _ => qpk a trivial, fun a ha => (qmf a ?_).2.2⟩
    rintro (hg | hl)
    · exact (gw_facts hH hpre hg).2.2 (frozen_image ha)
    · exact (hblk a (hLx a hl)).2.2 (frozen_image ha)

/-- The footprint of a call on `L ++ K` (`K` blocks outside `L`, others and the image) lies in
`AccX`'s. -/
theorem fp_sub {L K : Live} {lo : BitVec 64} {s₁ : State} {ex : BitVec 64 → Prop}
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, ex a → HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a)
    (hL : L = p.L) (hlo : lo = p.stackLo) {a : BitVec 64}
    (h : HeapCallFp env (L ++ K) lo s₁ ex a) :
    HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a := by
  subst hL hlo
  rcases h with ⟨h1, h2, h3⟩ | h | h | h | h
  · exact Or.inl ⟨fun h => h1 (inLive_append.2 (Or.inl h)), h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact hex a h

/-- Composing a `HeapCallPost`-like segment into `HeapMid`. -/
theorem heapMid_step {s₁ s₂ : State} {K : Live} {ex fr : BitVec 64 → Prop}
    (h : HeapMid env p.L p.stackLo (accFp p sh) (fun _ => False) s₀ s₁)
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, ex a → HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a)
    (hfr : ∀ a, InLive p.L a → ¬ fr a)
    (hmfP : MemFrame (HeapCallFp env (p.L ++ K) p.stackLo s₁ ex) s₁ s₂)
    (hpkP : PermKept (fun a => env.others a ∨ (InLive (p.L ++ K) a ∧ ¬ fr a)) s₁ s₂)
    (hos : s₂.os.brkStart = s₁.os.brkStart ∧ s₂.os.fs = s₁.os.fs ∧ s₂.os.trace = s₁.os.trace ∧
      s₂.os.sigActions = s₁.os.sigActions ∧ s₂.os.sigAltStack = s₁.os.sigAltStack ∧
      s₂.os.sigMask = s₁.os.sigMask ∧ s₂.os.sigPending = s₁.os.sigPending) :
    HeapMid env p.L p.stackLo (accFp p sh) (fun _ => False) s₀ s₂ := by
  obtain ⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hos
  refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [b1, o1], by rw [b2, o2], by rw [b3, o3],
    by rw [b4, o4], by rw [b5, o5], by rw [b6, o6], by rw [b7, o7]⟩
  · have h2 := hmfP a (fun h => ha (fp_sub hsp hex rfl rfl h))
    exact ⟨by rw [h2.1, (hmf a ha).1], by rw [h2.2.1, (hmf a ha).2.1],
      by rw [h2.2.2, (hmf a ha).2.2]⟩
  · have h2 := hpkP a (by
      rcases ha with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨inLive_append.2 (Or.inl h), hfr a h⟩)
    exact ⟨by rw [h2.1, (hpk a ha).1], by rw [h2.2, (hpk a ha).2]⟩

/-- `ObjKept` across a call whose footprint is `HeapCallFp env (p.L ++ K) …` with the extra
bytes `ex` off the object. -/
theorem objKept_call (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s₁ s₂ : State} {K : Live} {ex : BitVec 64 → Prop}
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hex : ∀ a, CtxObj p.q a → ¬ ex a)
    (hmfP : MemFrame (HeapCallFp env (p.L ++ K) p.stackLo s₁ ex) s₁ s₂) :
    ObjKept p.q s₁ s₂ := by
  intro a ha
  have hng := not_gw_ctx hH hpre hobj ha
  obtain ⟨_, e, he, _, hine⟩ := hobj
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hae := (hlive.2 e he).2 a (hine a ha)
  refine (hmfP a ?_).2.2
  rintro (⟨h, -⟩ | h | h | h | h)
  · exact h (inLive_append.2 (Or.inl ⟨e, he, hine a ha⟩))
  · exact hae.2.2 (heapStatic_image h)
  · exact hng (Or.inl ⟨h.1, by have := h.2; omega⟩)
  · exact hae.2.2 (errno_image h)
  · exact hex a ha h

/-- `FreshBlock` kept by a segment keeping the permissions of `L ++ K` blocks. -/
theorem fresh_kept {L K : Live} {s₁ s₂ : State} {fr : BitVec 64 → Prop} {e : BitVec 64 × Nat}
    (he : FreshBlock env.others p.L s₁.mem e.1 e.2)
    (hin : ∀ a, InRange e.1 e.2 a → InLive (L ++ K) a ∧ ¬ fr a)
    (hpkP : PermKept (fun a => env.others a ∨ (InLive (L ++ K) a ∧ ¬ fr a)) s₁ s₂) :
    FreshBlock env.others p.L s₂.mem e.1 e.2 := by
  obtain ⟨h0, hn, hal, hb, hall⟩ := he
  refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
  obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
  have hk := hpkP a (Or.inr (hin a ha))
  exact ⟨isRw_of_kept hk.1 hk.2 hrw, hnl, hno, hni⟩

theorem apiNFirst_mul (N : Live) (c : Nat) :
    (if N = [] then 0 else 1) * c = apiNFirst N * c + 0 := by
  unfold apiNFirst; split <;> simp

/-- One `ERR_put_error` with the extra blocks live, before any first use of the queue. -/
theorem accX_put (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (h : AccX HInv EInv env p sh ([], p.Q) Lx s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putX p Lx sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂) :
    AccX HInv EInv env p sh (N, Q') Lx s₀ s₂ := by
  obtain ⟨hmid, -, hfresh, -, -, hok, hek⟩ := h
  obtain ⟨hhp, hON, hfreshN, hHI2, hEI2⟩ := hput
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  have hex : ∀ a, (ErrStatic a ∨ InLive p.O a) →
      HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a := by
    rintro a (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨heapMid_step (K := Lx) hmid hsp hex (fun _ _ h => h) hmfP hpkP
      ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, ?_, hEI2, ?_,
    envKept_trans hek henv⟩
  · rcases List.mem_append.1 he with he | he
    · refine fresh_kept (L := p.L) (K := Lx) (hfresh e (by simp [he])) (fun a ha => ?_) hpkP
      exact ⟨inLive_append.2 (Or.inr ⟨e, he, ha⟩), id⟩
    · obtain ⟨h0, hn, hal, hb, hall⟩ := hfreshN e he
      refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
      obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
      exact ⟨hrw, fun h => hnl (inLive_append.2 (Or.inl h)), hno, hni⟩
  · show HInv env (p.L ++ Lx ++ N) p.R _ _ _ s₂
    have e1 := apiNFirst_mul N errFirstPhys
    have e2 := apiNFirst_mul N errFirstCount
    have e3 := apiNFirst_mul N errFirstBytes
    simp only [putX] at hHI2
    rw [e1, e2, e3] at hHI2
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, Nat.sub_sub] using hHI2
  · exact objKept_trans hok (objKept_call hH hpre hobj (K := Lx) hsp
      (fun a ha h => by
        rcases h with h | h
        · exact (hH.live _ _ _ _ _ _ _ hpre.1 |>.2 _ hobj.2.choose_spec.1).2 a
            (hobj.2.choose_spec.2.2 a ha) |>.2.2 (errStatic_image h)
        · obtain ⟨_, e, he, heO, hine⟩ := hobj
          obtain ⟨f, hf, hinf⟩ := h
          have hlive := hH.live _ _ _ _ _ _ _ hpre.1
          have hne : e ≠ f := fun h => heO (h ▸ hf)
          rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
          · exact h a (hine a ha) hinf
          · exact h a hinf (hine a ha)) hmfP)

/-- A call of a method meeting `ApiPost` for `p'` on `p.L ++ Lx`, with the credits of `Lx`
spent, before any first use of the queue; its outputs and cells lie in `sh`'s. -/
theorem accX_meth (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {p' : ApiArgs} {sh' : Shape} (hL : p'.L = p.L ++ Lx) (hR : p'.R = p.R)
    (hb : p'.b = p.b - xPhys Lx) (hn : p'.n = p.n - xCount Lx) (ht : p'.t = p.t - xBytes Lx)
    (hO : p'.O = p.O) (hq : p'.q = p.q) (hlo : p'.stackLo = p.stackLo)
    (hsh : ∀ a, (∃ x ∈ sh'.outs ++ sh'.cells.map cellBuf, InBuf x a) →
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a)
    {s₁ s₂ : State} (h : AccX HInv EInv env p sh ([], p.Q) Lx s₀ s₁)
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : ApiPost HInv EInv env p' sh' [] w s₁ s₂) (henv : EnvKept s₁ s₂)
    (hok : ObjKept p'.q s₁ s₂) :
    AccX HInv EInv env p sh w Lx s₀ s₂ := by
  obtain ⟨hmid, -, hfresh, -, -, hok0, hek⟩ := h
  obtain ⟨hhp, hON, hfreshN, hHI2, hEI2⟩ := hpost
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  rw [hL, hlo, hO, hq] at hmfP
  rw [hL] at hpkP hfreshN
  rw [hO] at hON hEI2
  rw [hL, hR, hb, hn, ht] at hHI2
  have hex : ∀ a, (ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh'.outs ++ sh'.cells.map cellBuf, InBuf x a) →
      HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a := by
    rintro a (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsh a h)))))))
  refine ⟨heapMid_step (K := Lx) hmid hsp hex (fun _ _ h => h) hmfP hpkP
      ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, ?_, hEI2, ?_,
    envKept_trans hek henv⟩
  · rcases List.mem_append.1 he with he | he
    · refine fresh_kept (L := p.L) (K := Lx) (hfresh e (by simp [he])) (fun a ha => ?_) hpkP
      exact ⟨inLive_append.2 (Or.inr ⟨e, he, ha⟩), id⟩
    · obtain ⟨h0, hn, hal, hb, hall⟩ := hfreshN e (by simp [he])
      refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
      obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
      exact ⟨hrw, fun h => hnl (inLive_append.2 (Or.inl h)), hno, hni⟩
  · simpa [Nat.sub_sub] using hHI2
  · rw [hq] at hok; exact objKept_trans hok0 hok

/-- An allocator call keeping the representation's indices (`OPENSSL_free(NULL)`). -/
theorem accX_heap (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} (h : AccX HInv EInv env p sh w Lx s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : HeapCallPost env (p.L ++ Lx ++ w.1) p.stackLo (fun _ => False) (fun _ => False) s₁ s₂)
    (hHI : HInv env (p.L ++ Lx ++ w.1) p.R (p.b - xPhys Lx - apiKeptPhys w.1 [])
      (p.n - xCount Lx - apiKeptCount w.1 []) (p.t - xBytes Lx - apiKeptBytes w.1 []) s₂)
    (henv : EnvKept s₁ s₂) :
    AccX HInv EInv env p sh w Lx s₀ s₂ := by
  have hblk := fun a ha => accX_blk hH h (a := a) ha
  obtain ⟨hmid, hON, hfresh, -, hEI, hok, hek⟩ := h
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hpost
  rw [List.append_assoc] at hmfP hpkP
  refine ⟨heapMid_step (K := Lx ++ w.1) hmid hsp (fun _ h => h.elim) (fun _ _ h => h) hmfP
      hpkP ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, hHI, ?_, ?_,
    envKept_trans hek henv⟩
  · refine fresh_kept (L := p.L) (K := Lx ++ w.1) (hfresh e he) (fun a ha => ?_) hpkP
    exact ⟨inLive_append.2 (Or.inr ⟨e, he, ha⟩), id⟩
  · refine hErr.frame _ _ _ _ _ hEI ⟨fun a ha => ?_, henv.1⟩
    have hlive := hH.live _ _ _ _ _ _ _ hpre.1
    have hstk : ∀ a, stackBelow p.stackLo s₀.sp a → env.others a := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hpre
      exact h
    have hnf : ¬ HeapCallFp env (p.L ++ (Lx ++ w.1)) p.stackLo s₁ (fun _ => False) a := by
      have hsb : ∀ a, stackBelow p.stackLo s₁.sp a → env.others a := fun a h =>
        hstk a ⟨h.1, by have := h.2; omega⟩
      rcases ha with hs | hl
      · have hi := errStatic_image hs
        rintro (⟨-, -, h⟩ | h | h | h | h)
        · exact h hi
        · exact errStatic_not_heapStatic' hs h
        · exact env.others_offImage a (hsb a h) hi
        · exact errStatic_not_errno' hs h
        · exact h
      · have hf : InLive (p.L ++ (Lx ++ w.1)) a ∧ ¬ env.others a ∧ ¬ InImage a := by
          rcases inLive_append.1 hl with ⟨e, he, hin⟩ | h
          · have hf := (hlive.2 e (hpre.2.2.1 e he)).2 a hin
            exact ⟨inLive_append.2 (Or.inl ⟨e, hpre.2.2.1 e he, hin⟩), hf.2.1, hf.2.2⟩
          · have hb := hblk a (inLive_append.2 (Or.inr h))
            exact ⟨inLive_append.2 (Or.inr (inLive_append.2 (Or.inr h))), hb.2.1, hb.2.2⟩
        rintro (⟨h, -, -⟩ | h | h | h | h)
        · exact h hf.1
        · exact hf.2.2 (heapStatic_image h)
        · exact hf.2.1 (hsb a h)
        · exact hf.2.2 (errno_image h)
        · exact h
    exact hmfP a hnf
  · exact objKept_trans hok (objKept_call hH hpre hobj (K := Lx ++ w.1) hsp
      (fun _ _ h => h) hmfP)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXAcc2
/-!
# q798 `EVP_AEAD_CTX_openv`: `AccX` across `OPENSSL_malloc` and `OPENSSL_free` of the array

`accX_malloc`: from no extra block to the fresh block `(v, req + 8)`; `accX_free`: releasing it
(index `|L|` of `L ++ [blk] ++ N`), its credits refunded.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx
open Q798.Sealv (Acc HeapMid objKept_trans)

theorem eraseIdx_mid' {α : Type} (L N : List α) (x : α) :
    (L ++ [x] ++ N).eraseIdx L.length = L ++ N := by
  induction L with
  | nil => simp
  | cons a L ih => simpa using ih

theorem blockAt_mid' (L N : Live) (x : BitVec 64 × Nat) :
    blockAt (L ++ [x] ++ N) L.length = some x := by
  unfold blockAt; simp

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The queue's bytes are outside a heap call's footprint on `L ++ K`. -/
theorem errFrame_call (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {s₁ s₂ : State} {K N : Live} {ex : BitVec 64 → Prop}
    (hN : ∀ a, InLive N a → InLive K a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hex : ∀ a, (ErrStatic a ∨ InLive (p.O ++ N) a) → ¬ ex a)
    (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hmfP : MemFrame (HeapCallFp env (p.L ++ K) p.stackLo s₁ ex) s₁ s₂)
    (htp : s₂.tpidrEl0 = s₁.tpidrEl0) : ErrFrame (p.O ++ N) s₁ s₂ := by
  refine ⟨fun a ha => hmfP a ?_, htp⟩
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hstk : ∀ a, stackBelow p.stackLo s₀.sp a → env.others a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hpre
    exact h
  have hsb : ∀ a, stackBelow p.stackLo s₁.sp a → env.others a := fun a h =>
    hstk a ⟨h.1, by have := h.2; omega⟩
  have hx := hex a ha
  rcases ha with hs | hl
  · have hi := errStatic_image hs
    rintro (⟨-, -, h⟩ | h | h | h | h)
    · exact h hi
    · exact errStatic_not_heapStatic' hs h
    · exact env.others_offImage a (hsb a h) hi
    · exact errStatic_not_errno' hs h
    · exact hx h
  · have hf : InLive (p.L ++ K) a ∧ ¬ env.others a ∧ ¬ InImage a := by
      rcases inLive_append.1 hl with ⟨e, he, hin⟩ | h
      · have hf := (hlive.2 e (hpre.2.2.1 e he)).2 a hin
        exact ⟨inLive_append.2 (Or.inl ⟨e, hpre.2.2.1 e he, hin⟩), hf.2.1, hf.2.2⟩
      · have hb := hN a h
        exact ⟨inLive_append.2 (Or.inr hb.1), hb.2.1, hb.2.2⟩
    rintro (⟨h, -, -⟩ | h | h | h | h)
    · exact h hf.1
    · exact hf.2.2 (heapStatic_image h)
    · exact hf.2.1 (hsb a h)
    · exact hf.2.2 (errno_image h)
    · exact hx h

/-- `OPENSSL_malloc` of the array: the fresh block becomes the extra block. -/
theorem accX_malloc (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {v : BitVec 64} {req : Nat}
    (h : AccX HInv EInv env p sh ([], p.Q) [] s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₁ s₂)
    (hfr : FreshBlock env.others p.L s₂.mem v req)
    (hHI : HInv env (p.L ++ [(v, req)]) p.R (p.b - mallocPhysCost req)
      (p.n - mapCountCost req) (p.t - mapByteCost req) s₂)
    (henv : EnvKept s₁ s₂) :
    AccX HInv EInv env p sh ([], p.Q) [(v, req)] s₀ s₂ := by
  obtain ⟨hmid, hON, -, -, hEI, hok, hek⟩ := h
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hpost
  have hmfP' : MemFrame (HeapCallFp env (p.L ++ []) p.stackLo s₁ (fun _ => False)) s₁ s₂ := by
    simpa using hmfP
  have hpkP' : PermKept (fun a => env.others a ∨ (InLive (p.L ++ []) a ∧ ¬ False)) s₁ s₂ := by
    simpa using hpkP
  refine ⟨heapMid_step (K := []) hmid hsp (fun _ h => h.elim) (fun _ _ h => h) hmfP' hpkP'
      ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, ?_, ?_, ?_,
    envKept_trans hek henv⟩
  · simp only [List.append_nil, List.mem_singleton] at he; subst he; exact hfr
  · simpa [xPhys, xCount, xBytes, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using hHI
  · have := hErr.frame _ _ _ _ _ hEI (errFrame_call (K := []) (N := []) hH hpre
      (fun a h => by obtain ⟨e, he, _⟩ := h; simp at he) (fun _ _ h => h) hsp hmfP' henv.1)
    simpa using this
  · exact objKept_trans hok (objKept_call hH hpre hobj (K := []) hsp (fun _ _ h => h) hmfP')

/-- `OPENSSL_free` of the extra block (index `|L|`), its credits refunded. -/
theorem accX_free (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {blk : BitVec 64 × Nat}
    (h : AccX HInv EInv env p sh w [blk] s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hpost : ∃ e, blockAt (p.L ++ [blk] ++ w.1) p.L.length = some e ∧
      HeapCallPost env (p.L ++ [blk] ++ w.1) p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₁ s₂ ∧
      HInv env ((p.L ++ [blk] ++ w.1).eraseIdx p.L.length) p.R
        (p.b - xPhys [blk] - apiKeptPhys w.1 [] + freePhysRefund e.2)
        (p.n - xCount [blk] - apiKeptCount w.1 [] + mapCountCost e.2)
        (p.t - xBytes [blk] - apiKeptBytes w.1 [] + mapByteCost e.2) s₂)
    (henv : EnvKept s₁ s₂) :
    AccX HInv EInv env p sh w [] s₀ s₂ := by
  have hblk := fun a ha => accX_blk hH h (a := a) ha
  have hdisj := fun a h1 h2 => accX_disj hH h (a := a) h1 h2
  obtain ⟨hmid, hON, hfresh, -, hEI, hok, hek⟩ := h
  obtain ⟨e, he, hpost, hHI⟩ := hpost
  rw [blockAt_mid'] at he
  cases he
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hpost
  rw [List.append_assoc] at hmfP hpkP
  have hB : ∀ a, InRange blk.1 blk.2 a → InLive ([blk] ++ w.1) a := fun a h =>
    ⟨blk, by simp, h⟩
  have hBf := fun a (ha : InRange blk.1 blk.2 a) => hblk a (hB a ha)
  have hex : ∀ a, InRange blk.1 blk.2 a → HeapCallFp env p.L p.stackLo s₀ (accFp p sh) a :=
    fun a ha => Or.inl (hBf a ha)
  have hLb : ∀ a, InLive p.L a → ¬ InRange blk.1 blk.2 a := fun a hL hb => (hBf a hb).1 hL
  refine ⟨heapMid_step (K := [blk] ++ w.1) hmid hsp hex hLb hmfP hpkP
      ⟨hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩, hON, fun e he => ?_, ?_, ?_, ?_,
    envKept_trans hek henv⟩
  · simp only [List.nil_append] at he
    refine fresh_kept (L := p.L) (K := [blk] ++ w.1) (hfresh e (by simp [he])) (fun a ha => ?_) hpkP
    refine ⟨inLive_append.2 (Or.inr (inLive_append.2 (Or.inr ⟨e, he, ha⟩))), fun hb => ?_⟩
    exact hdisj a ⟨blk, by simp, hb⟩ ⟨e, he, ha⟩
  · rw [eraseIdx_mid'] at hHI
    refine hH.mono _ _ _ _ _ _ _ _ _ _ (by simpa using hHI) ?_ ?_ ?_ <;>
      simp only [xPhys, xCount, xBytes, freePhysRefund, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_zero] <;> omega
  · have hfr := errFrame_call (K := [blk] ++ w.1) (N := w.1) hH hpre
      (fun a h => ⟨inLive_append.2 (Or.inr h), (hblk a (inLive_append.2 (Or.inr h))).2.1,
        (hblk a (inLive_append.2 (Or.inr h))).2.2⟩)
      (fun a ha hb => by
        rcases ha with hs | hl
        · exact (hBf a hb).2.2 (errStatic_image hs)
        · rcases inLive_append.1 hl with ⟨f, hf, hin⟩ | h
          · exact hLb a ⟨f, hpre.2.2.1 f hf, hin⟩ hb
          · exact hdisj a ⟨blk, by simp, hb⟩ h) hsp hmfP henv.1
    exact hErr.frame _ _ _ _ _ hEI hfr
  · refine objKept_trans hok (objKept_call hH hpre hobj (K := [blk] ++ w.1) hsp
      (fun a ha hb => ?_) hmfP)
    obtain ⟨_, f, hf, _, hine⟩ := hobj
    exact hLb a ⟨f, hf, hine a ha⟩ hb

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXLib
/-!
# q798 `EVP_AEAD_CTX_openv`: instruction lemmas (copies of `SealW.stepLdrR`,
`Init.exec_cbz32`, `Ctx.ldrb_val`, to keep the imports narrow)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

section
variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldr` from readable (not necessarily writable) memory. -/
theorem stepLdrR' (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)


end

theorem exec_cbz32X (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.cbz .W32 false (.gpr n) off) s
      = { s with pc := if (s.regs.read n).setWidth 32 = 0#32 then s.pc + off else s.pc + 4#64 } := by
  have e : ((s.readReg .W32 (.gpr n)) == 0#64) = decide ((s.regs.read n).setWidth 32 = 0#32) := by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate_eq_setWidth]
    generalize (s.regs.read n).setWidth 32 = x
    by_cases hx : x = 0#32
    · subst hx; decide
    · rw [decide_eq_false hx]
      apply beq_false_of_ne
      intro h'
      apply hx
      have := congrArg (BitVec.setWidth 32) h'
      simpa using this
  by_cases h : (s.regs.read n).setWidth 32 = 0#32
  · rw [if_pos h]
    simp only [execInstPure, e, h, decide_true, Bool.false_eq_true, ↓reduceIte, CpuState.setPC]
  · rw [if_neg h]
    simp only [execInstPure, e, h, decide_false, Bool.false_eq_true, ↓reduceIte, CpuState.advancePC]

theorem ldrb_valX (m : Memory) (a : BitVec 64) (n : Nat) (h : (m.read8 a).toNat = n) :
    ldVal .W32 (m.readSized .B8 false a) = BitVec.ofNat 64 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have := (m.read8 a).isLt
  simp [ldVal, Mem.readSized, BitVec.toNat_setWidth]

theorem wroteMono {A A' : BitVec 64 → Prop} {m m' : Memory} (w : Q789.SealErr.Wrote A m m')
    (h : ∀ a, A a → A' a) : Q789.SealErr.Wrote A' m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXJ
/-!
# q798 `EVP_AEAD_CTX_openv`: the frame, the secret bound, the invariant `J`

`Slots`: the 12 saved registers at `F = B + 0x210`. `CS`: the running secret bound (as in
`Openvd`). `J … w Lx T`: states inside the body at `sp = B` with `AccX` from the entry (extra
blocks `Lx`, queue output `w`), the slots, `LowEq (CS …)`, the callee-saved `d8-d15` kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono)

theorem slots_congr {s : State} {B : BitVec 64} {m m' : Memory}
    (h : Slots s B m) (hb : B.toNat + 0x270 ≤ 2 ^ 64)
    (hm : ∀ a, InRange (B + 0x210#64) 0x60 a → m'.read8 a = m.read8 a) : Slots s B m' := by
  have r : ∀ o : Nat, 0x210 ≤ o → o + 8 ≤ 0x270 →
      m'.read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) := by
    intro o h1 ho
    refine read64_congr (P := InRange (B + 0x210#64) 0x60) hm _ (fun i hi => ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange
    rw [toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by simp; omega)]
    simp; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(r 0x210 (by omega) (by omega)).trans h0, (r 0x218 (by omega) (by omega)).trans h1,
    (r 0x220 (by omega) (by omega)).trans h2, (r 0x228 (by omega) (by omega)).trans h3,
    (r 0x230 (by omega) (by omega)).trans h4, (r 0x238 (by omega) (by omega)).trans h5,
    (r 0x240 (by omega) (by omega)).trans h6, (r 0x248 (by omega) (by omega)).trans h7,
    (r 0x250 (by omega) (by omega)).trans h8, (r 0x258 (by omega) (by omega)).trans h9,
    (r 0x260 (by omega) (by omega)).trans h10, (r 0x268 (by omega) (by omega)).trans h11⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.stkOk (H : Hyp HInv EInv env p s B) (b : Bool) :
    StackOk p.stackLo openvNeedL (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem Hyp.stkO (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 0x270#64) a) : env.others a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
  exact h a (by rw [H.sp b]; exact ha)

theorem Hyp.stkRw (H : Hyp HInv EInv env p s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + 0x270#64) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

/-- A byte of the frame. -/
theorem Hyp.frame (H : Hyp HInv EInv env p s B) {a : BitVec 64} (ha : InRange B 0x270 a) :
    stackBelow p.stackLo (B + 0x270#64) a := by
  have := H.lo; have := H.h48
  unfold InRange at ha; unfold stackBelow
  rw [toNat_add_of_q806x _ 0x270 (by omega)]; omega

theorem Hyp.frameB (H : Hyp HInv EInv env p s B) (o : Nat) (ho : o < 0x270) :
    InRange B 0x270 (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega

/-- Off the image: the frame. -/
theorem Hyp.frameImg (H : Hyp HInv EInv env p s B) (a : BitVec 64) (ha : InRange B 0x270 a) :
    ¬ InImage a := (H.stkRw false a (H.frame ha)).2

/-- The frame stays read-write while `AccX` holds. -/
theorem J.rwF (H : Hyp HInv EInv env p s B) {w : Live × List (BitVec 32)} {Lx : Live}
    {T : Bool → State} (hT : J HInv EInv env p s B w Lx T) (b : Bool) (o n : Nat)
    (h : o + n ≤ 0x270) : RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf := H.frame (H.frameB (o + i) (by omega))
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXEpi
/-!
# q798 `EVP_AEAD_CTX_openv`: the epilogue (0x1005bb4-0x1005bd4)

```
1005bb4 mov w0, w22
1005bb8 add sp, sp, #0x210
1005bbc ldp x20, x19, [sp, #0x50]
1005bc0 ldp x22, x21, [sp, #0x40]
1005bc4 ldp x24, x23, [sp, #0x30]
1005bc8 ldp x26, x25, [sp, #0x20]
1005bcc ldp x28, x27, [sp, #0x10]
1005bd0 ldp x29, x30, [sp], #0x60
1005bd4 ret
```
`epi`: from `J` states (no extra block) at 0x1005bb4 with the status in `w22`, the runs reach
`FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid acc_final objKept_trans chk_sp ea_sp lowEq_mono)

theorem exec_movw32 (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with
          regs := s.regs.write d (((s.regs.read m).truncate 32).zeroExtend 64),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

theorem add_off (B : BitVec 64) (a b : Nat) :
    B + BitVec.ofNat 64 a + BitVec.ofNat 64 b = B + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxHeartbeats 8000000 in
/-- The epilogue. -/
theorem epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005bb4#64)
    (h22 : ∀ b, ((T b).regs.read 22#5).setWidth 32 = boolInt p.ok) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hal := H.al
  have h48 := H.h48
  have rw8 := fun b o (h : o + 8 ≤ 0x270) => J.rwF H hT b o 8 h
  have hF : ∀ (o : Nat), (B + 0x210#64) + BitVec.ofNat 64 o = B + BitVec.ofNat 64 (0x210 + o) :=
    fun o => add_off B 0x210 o
  have alF : (B + 0x210#64).toNat % 16 = 0 := by
    rw [toNat_add_of_q806x _ _ (by have : (0x210#64 : BitVec 64).toNat = 0x210 := rfl; omega)]
    have : (0x210#64 : BitVec 64).toNat = 0x210 := rfl
    omega
  -- mov w0, w22
  refine stepA_q806x 0x1005bb4#64 0x4bb4 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (((t.regs.read 22#5).truncate 32).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movw32 _ _ _ rfl rfl) ?_
  -- add sp, sp, #0x210
  refine stepA_q806x 0x1005bb8#64 0x4bb8 (.addSubImm .W64 .ADD .sp .sp 0x210#12 false)
    (fun _ t => { t with sp := t.sp + (0x210#12 : BitVec 12).zeroExtend 64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addsp _ _) ?_ (hspf := fun b _ => by
      show ((T b).sp + (0x210#12 : BitVec 12).zeroExtend 64).toNat ≤ _
      rw [hT.sp b, H.spn b, show (0x210#12 : BitVec 12).zeroExtend 64 = 0x210#64 from rfl,
        toNat_add_of_q806x _ _ (by simp; omega)]; simp)
  have sp1 : ∀ b, (T b).sp + (0x210#12 : BitVec 12).zeroExtend 64 = B + 0x210#64 := fun b => by
    rw [hT.sp b]; rfl
  -- ldp x20, x19, [sp, #0x50]
  refine stepLdp 0x1005bbc#64 0x4bbc 20#5 19#5 (.Offset .sp 0x50#64) (B + 0x260#64)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x50#64) (fun b => by rw [ea_sp (sp1 b) 0x50#64, hF])
    (fun b => rw8 b 0x260 (by omega)) (fun b => by rw [add_off B 0x260 8]; exact rw8 b 0x268 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x260 8]; exact (hT.slot b).2.2.2.2.2.2.2.2.2.2.2) ?_
  -- ldp x22, x21, [sp, #0x40]
  refine stepLdp 0x1005bc0#64 0x4bc0 22#5 21#5 (.Offset .sp 0x40#64) (B + 0x250#64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x40#64) (fun b => by rw [ea_sp (sp1 b) 0x40#64, hF])
    (fun b => rw8 b 0x250 (by omega)) (fun b => by rw [add_off B 0x250 8]; exact rw8 b 0x258 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x250 8]; exact (hT.slot b).2.2.2.2.2.2.2.2.2.1) ?_
  -- ldp x24, x23, [sp, #0x30]
  refine stepLdp 0x1005bc4#64 0x4bc4 24#5 23#5 (.Offset .sp 0x30#64) (B + 0x240#64)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x30#64) (fun b => by rw [ea_sp (sp1 b) 0x30#64, hF])
    (fun b => rw8 b 0x240 (by omega)) (fun b => by rw [add_off B 0x240 8]; exact rw8 b 0x248 (by omega))
    (fun b => (hT.slot b).2.2.2.2.2.2.1)
    (fun b => by rw [add_off B 0x240 8]; exact (hT.slot b).2.2.2.2.2.2.2.1) ?_
  -- ldp x26, x25, [sp, #0x20]
  refine stepLdp 0x1005bc8#64 0x4bc8 26#5 25#5 (.Offset .sp 0x20#64) (B + 0x230#64)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x20#64) (fun b => by rw [ea_sp (sp1 b) 0x20#64, hF])
    (fun b => rw8 b 0x230 (by omega)) (fun b => by rw [add_off B 0x230 8]; exact rw8 b 0x238 (by omega))
    (fun b => (hT.slot b).2.2.2.2.1)
    (fun b => by rw [add_off B 0x230 8]; exact (hT.slot b).2.2.2.2.2.1) ?_
  -- ldp x28, x27, [sp, #0x10]
  refine stepLdp 0x1005bcc#64 0x4bcc 28#5 27#5 (.Offset .sp 0x10#64) (B + 0x220#64)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (sp1 b) alF 0x10#64) (fun b => by rw [ea_sp (sp1 b) 0x10#64, hF])
    (fun b => rw8 b 0x220 (by omega)) (fun b => by rw [add_off B 0x220 8]; exact rw8 b 0x228 (by omega))
    (fun b => (hT.slot b).2.2.1)
    (fun b => by rw [add_off B 0x220 8]; exact (hT.slot b).2.2.2.1) ?_
  -- ldp x29, x30, [sp], #0x60
  refine stepLdpPost 0x1005bd0#64 0x4bd0 29#5 30#5 0x60#64 (B + 0x210#64)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => sp1 b)
    (fun b => by rw [sp1 b]; exact spAligned_of' alF)
    (fun b => rw8 b 0x210 (by omega)) (fun b => by rw [add_off B 0x210 8]; exact rw8 b 0x218 (by omega))
    (fun b => (hT.slot b).1)
    (fun b => by rw [add_off B 0x210 8]; exact (hT.slot b).2.1) ?_
    (fun b => by rw [add_off B 0x210 0x60, H.spn b, toNat_add_of_q806x _ _ (by simp; omega)]; simp)
  -- ret
  refine stepA_q806x 0x1005bd4#64 0x4bd4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (T b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (s b).sp := fun b => by
    subst hS'; show B + 0x210#64 + 0x60#64 = _; rw [H.sp b, add_off B 0x210 0x60]
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails ∧
      (S' b).pstate = (T b).pstate := fun b => by
    subst hS'; exact ⟨(hT.good b).2.1, (hT.good b).2.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sP : ∀ b, (S' b).pc = (s b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i := by
    intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by
      have : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
          i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
          i.toNat = 29 ∨ i.toNat = 30 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [← h]
    subst hS'
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have s0 : ∀ b, (S' b).regs.read 0#5 = (((T b).regs.read 22#5).truncate 32).zeroExtend 64 :=
    fun b => by subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have hret : ∀ b, AbiReturn (s b) (S' b) := by
    intro b
    refine ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sR b i h1 (by omega), fun i h1 h2 => ?_⟩
    rw [(sF b).2.2.2.2.1]; exact hT.vlo b i h1 h2
  have hacc := fun b => acc_final (Q798.OpenvX.accX_acc (accX_quiet hH hErr (H.A b) H.obj
    (hT.acc b) ⟨fun a _ => by rw [sM b]; exact ⟨rfl, rfl, rfl⟩,
      fun a _ => by rw [sM b]; exact ⟨rfl, rfl⟩, (sF b).2.2.1, (sF b).2.2.2.1⟩)) (hret b)
  have hlT := hT.low
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  have hw : ∀ b, (((T b).regs.read 22#5).truncate 32).zeroExtend 64 =
      ((boolInt p.ok).zeroExtend 64 : BitVec 64) := fun b => by
    rw [← h22 b]
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩) ⟨fun b => imageLoaded_of_mem
    (hT.il b) (sM b), w, ?_, fun b => ⟨?_, by rw [(sF b).2.1, H.dit b], (hacc b).1,
      fun c h => cinv_of_read8 h (hacc b).2.1, (hacc b).2.1, ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [sS, sS]; exact lsp,
      by rw [sP, sP]; exact lreg 30 H.x30, by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1],
      by rw [(sF false).2.2.2.2.2.2.1, (sF true).2.2.2.2.2.2.1]; exact texcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0' : i = 0#5
      · subst h0'; rw [s0, s0, hw, hw]
      by_cases hc : 19 ≤ i.toNat ∧ i.toNat ≤ 30
      · rw [sR false i hc.1 hc.2, sR true i hc.1 hc.2]; exact lreg i hs
      rcases (by omega : i.toNat ≤ 18 ∨ i.toNat = 31) with h | h
      · exact absurd (Or.inr ⟨h, h0'⟩) hi
      · have e : i = 31#5 := by bv_omega
        subst e
        rw [show (S' false).regs.read 31#5 = (T false).regs.read 31#5 by
              subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte],
            show (S' true).regs.read 31#5 = (T true).regs.read 31#5 by
              subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]]
        exact treg 31#5 (by rintro (h' | h'); exact hs h'; simp at h')
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [sM, sM]; exact tperm a
    · rw [sM, sM]; exact tvm a
    · rw [sM, sM]
      refine tmem a ?_
      intro h
      apply ha
      show p.sec.mem a ∨ ((∃ x ∈ (openvShape p).outs, InBuf x a) ∨
        stackBelow p.stackLo (s false).sp a ∨ CtxObj p.q a ∨ False)
      rw [H.sp false]; exact h
  · exact (hacc b).2.2
  · unfold retInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, s0 b, ← h22 b]
    apply BitVec.eq_of_toNat_eq; simp

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMem
/-!
# q798 `EVP_AEAD_CTX_openv`: buffer facts, `J` across own steps, `memset` calls

What `ApiPre` gives about the buffers of `openvShape`, what survives inner calls (`AccX`);
`J.step` (own steps writing bytes `A` in the write set, equal in both runs or secret-bounded);
`reach_set`: a `memset` of an output buffer (`MemOk.memset`) from `J` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-! ## `ApiPre` of `openvShape` -/

theorem Hyp.lt48 (H : Hyp HInv EInv env p s B) {x : Buf} (hx : x ∈ (openvShape p).all) :
    x.1.toNat + x.2 ≤ 2 ^ 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx

theorem Hyp.bufs (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (s b).sp a ∧
      ¬ StackArgBytes (s b) ((openvShape p).args.length - 8) a ∧ ¬ CtxObj p.q a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rdIn (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).ins ++ (openvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    IsReadable (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.rwOut (H : Hyp HInv EInv env p s B) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).outs ++ (openvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem Hyp.dis (H : Hyp HInv EInv env p s B) {o x : Buf}
    (ho : o ∈ (openvShape p).outs ++ (openvShape p).ins)
    (hx : x ∈ (openvShape p).cells.map cellBuf ++ (openvShape p).arrays) : BufDisjoint o x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h o ho x hx

theorem Hyp.disCA (H : Hyp HInv EInv env p s B) {c : BitVec 64}
    (hc : c ∈ (openvShape p).cells) {x : Buf} (hx : x ∈ (openvShape p).arrays) :
    BufDisjoint (cellBuf c) x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h c hc x hx

theorem Hyp.secCA (H : Hyp HInv EInv env p s B) {x : Buf}
    (hx : x ∈ (openvShape p).cells.map cellBuf ++ (openvShape p).arrays) {a : BitVec 64}
    (ha : InBuf x a) : ¬ p.sec.mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx a ha

theorem mem_all_of_outs {x : Buf} (hx : x ∈ (openvShape p).outs) : x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_all_of_ins {x : Buf} (hx : x ∈ (openvShape p).ins) : x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))

theorem mem_all_of_arrays {x : Buf} (hx : x ∈ (openvShape p).arrays) :
    x ∈ (openvShape p).all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inr hx

theorem mem_all_cell : cellBuf p.cell ∈ (openvShape p).all := by
  unfold Shape.all; simp [openvShape]

theorem mem_outs_iov {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).outBuf ∈ (openvShape p).outs := by
  simp only [openvShape, List.mem_map]
  exact ⟨_, List.getElem_mem hj, rfl⟩

theorem mem_ins_iov {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).inBuf ∈ (openvShape p).ins := by
  simp only [openvShape, List.mem_append, List.mem_map]
  exact Or.inr ⟨_, List.getElem_mem hj, rfl⟩

theorem mem_ins_nonce : p.nonce ∈ (openvShape p).ins := by simp [openvShape]

theorem mem_ins_adv {x : Buf} (hx : x ∈ p.adv) : x ∈ (openvShape p).ins := by
  simp only [openvShape, List.mem_append]
  exact Or.inl (Or.inr hx)

theorem mem_arr_iov : (p.iovAt, 24 * p.iov.length) ∈ (openvShape p).arrays := by
  simp [openvShape, vecArrays]

theorem mem_arr_adv : (p.advAt, 16 * p.adv.length) ∈ (openvShape p).arrays := by
  simp [openvShape, vecArrays]

/-- Caller memory: off the image, off the queue's blocks. -/
theorem callerMem_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h : CallerMem env p.L p.O a) :
    ¬ InImage a ∧ ¬ InLive p.O a ∧ (env.others a ∨ InLive p.L a) := by
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rcases h with ⟨⟨e, he, hin⟩, hnO⟩ | ho
  · exact ⟨((hlive e he).2 a hin).2.2, hnO, Or.inr ⟨e, he, hin⟩⟩
  · refine ⟨env.others_offImage a ho, ?_, Or.inl ho⟩
    rintro ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho

/-- The argument arrays are outside every inner call's footprint. -/
theorem Hyp.notFpArr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) (b : Bool)
    {x : Buf} (hx : x ∈ (openvShape p).arrays) {a : BitVec 64} (ha : InBuf x a) :
    ¬ HeapCallFp env p.L p.stackLo (s b) (accFp p (openvShapeL p)) a := by
  obtain ⟨hcm, hns, -, hnc⟩ := H.bufs b (mem_all_of_arrays hx) ha
  obtain ⟨hni, hnO, hoL⟩ := callerMem_facts hH H hcm
  rintro (⟨h1, h2, -⟩ | h | h | h | h | h | h | ⟨y, hy, hiny⟩)
  · rcases hoL with h | h
    · exact h2 h
    · exact h1 h
  · exact hni (heapStatic_image h)
  · exact hns h
  · exact hni (errno_image h)
  · exact hni (errStatic_image h)
  · exact hnO h
  · exact hnc h
  · rcases List.mem_append.1 hy with hy | hy
    · exact H.dis (List.mem_append_left _ hy) (List.mem_append_right _ hx) a hiny ha
    · have hc : y = cellBuf p.cell := by simpa [openvShapeL, openvShape] using hy
      subst hc
      exact H.disCA (c := p.cell) (by simp [openvShape]) hx a hiny ha

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMem2
/-!
# q798 `EVP_AEAD_CTX_openv`: `J` across own steps and `memset` calls
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem J.permC (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {a : BitVec 64} (h : CallerMem env p.L p.O a) :
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  (hT.acc b).1.2.1 a (by
    rcases (callerMem_facts hH H h).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)

theorem J.rwOut (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {x : Buf}
    (hx : x ∈ (openvShape p).outs ++ (openvShape p).cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (T b).mem a := by
  have hall : x ∈ (openvShape p).all := by
    rcases List.mem_append.1 hx with h | h
    · exact mem_all_of_outs h
    · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hk := hT.permC hH H b (H.bufs b hall ha).1
  exact isRw_of_kept hk.1 hk.2 (H.rwOut b hx ha)

theorem J.arr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {x : Buf} (hx : x ∈ (openvShape p).arrays)
    {a : BitVec 64} (ha : InBuf x a) :
    (T b).mem.read8 a = (s b).mem.read8 a ∧ IsReadable (T b).mem a := by
  have hk := (hT.acc b).1.1 a (H.notFpArr hH b hx ha)
  exact ⟨hk.2.2, isReadable_congr ⟨hk.1, hk.2.1⟩
    (H.rdIn b (List.mem_append_right _ hx) ha)⟩

theorem J.envOk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

theorem J.x30 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) : (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem cs_pub {top : BitVec 64} {i : BitVec 5} (h : ¬ (CS p top).regs i) :
    i = 30#5 ∨ i = 31#5 := by
  have : ¬ i.toNat ≤ 29 := fun h' => h (Or.inr h')
  have := i.isLt
  rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
  · left; bv_omega
  · right; bv_omega

/-- `J` across own steps writing the bytes `A` (in the write set, off the slots and the image;
equal in both runs unless secret-bounded). -/
theorem J.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : J HInv EInv env p s B w Lx T)
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ b a, A a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, A a → ¬ InRange (B + 0x210#64) 0x60 a) (hAi : ∀ a, A a → ¬ InImage a)
    (hAl : ∀ a, A a → ¬ (CS p (B + 0x270#64)).mem a →
      (T' false).mem.read8 a = (T' true).mem.read8 a)
    (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : J HInv EInv env p s B w Lx T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_wrote (h.il b) (hw b) hAi, fun b => (hsp b).trans (h.sp b),
    fun b => accX_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a (fun h' => ha (hA b a h'))⟩,
        fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩, hos b, htp b⟩,
    fun b => slots_congr (h.slot b) (by have := H.h48; omega)
      (fun a ha => (hw b).rd a (fun h' => hAf a h' ha)),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(hw false).perm, (hw true).perm]; exact lperm a,
      fun a => by rw [(hw false).vm, (hw true).vm]; exact lvm a, fun a ha => ?_,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2⟩
  · rcases cs_pub hi with rfl | rfl
    · exact h30
    · rw [h31, h31]; exact lreg _ hi
  · by_cases hA' : A a
    · exact hAl a hA' ha
    · rw [(hw false).rd a hA', (hw true).rd a hA']; exact lmem a ha

/-- `J` across own steps writing registers only. -/
theorem J.regs (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : J HInv EInv env p s B w Lx T)
    (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : J HInv EInv env p s B w Lx T' :=
  h.step hH hErr H (A := fun _ => False) hg
    (fun b => ⟨fun x => by rw [hm b], fun x => by rw [hm b], fun x _ => by rw [hm b]⟩)
    (fun _ _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    hsp hos htp hv hf he h30 h31 hpc

end

set_option maxHeartbeats 2000000 in
/-- A `memset(dst, 0, n)` of an output buffer from `J` states. -/
theorem reach_set {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B w Lx U) (hpc : ∀ b, (U b).pc = memsetAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memsetAddr)
    (hne : memsetAddr ≠ ret) {dst : BitVec 64} {n : Nat} (hdst : (dst, n) ∈ (openvShape p).outs)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = 0#64)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, J HInv EInv env p s B w Lx T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hall := mem_all_of_outs hdst
  have hlt : dst.toNat + n ≤ 2 ^ 48 := H.lt48 hall
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + 0x270#64) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hframeNS : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ stackBelow p.stackLo B a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h
    rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
  refine reach_call hM.memset (setArgs p B dst n) hpc (fun b => (hU.good b).2.1) hU.il
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_) (fun b w s' h => h.1.1.1)
    (fun T w' hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, hx30 b] at h; exact hne h
    · rw [(hU.good b).2.1] at h; cases h
    · rw [(hU.good b).2.1] at h; cases h
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, ?_, ?_⟩
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [setShape])⟩, by simp [setShape],
        by simp [setShape], by simp [setShape], fun i hi h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · have : i = 0 := by simp [setShape, setArgs] at hi; omega
        subst this
        exact hx0 b
      · have : i.toNat < 3 := by simpa [setShape] using hi
        exact absurd h.1 (by omega)
      · rcases h.2 with h | h
        · exact absurd h (by decide)
        · exact H.x30 h
      · intro x hx
        simp [setShape, setArgs] at hx
        subst hx
        exact ⟨by show n < 2 ^ 64; have := hlt; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
      · intro x hx; simp [setShape] at hx
      · intro x hx a ha
        simp [setShape, setArgs] at hx; subst hx
        exact hU.rwOut hH H b (List.mem_append_left _ hdst) ha
      · intro x hx a ha hs
        simp [setShape, setArgs] at hx
        subst hx
        rw [hU.sp b] at hs
        exact (H.bufs b hall ha).2.1 (hsbs b a hs)
      · intro x hx a ha hf
        simp [setShape, setArgs] at hx; subst hx
        exact (callerMem_facts hH H (H.bufs b hall ha).1).1 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [hU.sp b]; omega,
          by rw [hU.sp b]; omega, fun a ha => ?_⟩
        rw [hU.sp b] at ha
        have hf := hsb a ha
        have hk := (hU.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
        exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩
    · refine ⟨?_, hx2 b⟩
      show ((U b).regs.read 1#5).setWidth 8 = 0#8
      rw [hx1 b]; rfl
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl,
      lst, los⟩
    by_cases h3 : 3 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h3, h.symm⟩)
    · have := i.isLt
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2) with e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [hx0, hx0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [hx1, hx1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [hx2, hx2]
  · rw [hU.sp b, H.spn b]; omega
  · have pp := fun b => (hpT b).2.2.1
    have hfr : ∀ b a, InRange (B + 0x210#64) 0x60 a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨x, hx, hin⟩ | hs)
      · simp [setShape, setArgs] at hx; subst hx
        refine (H.bufs b hall hin).2.1 (by
          rw [H.sp b]; unfold InRange at ha; unfold stackBelow
          rw [toNat_add_of_q806x _ _ (by omega)] at ha
          rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      · rw [hU.sp b] at hs; exact hframeNS a ha hs
    have hc : J HInv EInv env p s B w Lx T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b => slots_congr (hU.slot b) (by omega) (hfr b), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩
      · refine accX_quiet hH hErr (H.A b) H.obj (hU.acc b) (gwx_of_gw (quiet_of_plainPost (pp b) ?_))
        rintro a (⟨x, hx, hin⟩ | hs)
        · simp [setShape, setArgs] at hx; subst hx
          exact Or.inr ⟨_, List.mem_append_left _ hdst, hin⟩
        · rw [hU.sp b] at hs
          exact Or.inl (hsbs b a hs)
      · refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact h2.symm
          · exact Or.inr (by omega)
        · rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
        · rcases h with ⟨h, -⟩ | h
          · exact h
          · rw [hU.sp false] at h
            exact Or.inr (Or.inr (Or.inl (hsb a h)))
    exact hcont T hc (fun b => (pp b).1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.2.2.2.1 i h1 h2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXOssl
/-!
# q798 `EVP_AEAD_CTX_openv`: `OsslCallPre` for the array's `OPENSSL_malloc`/`OPENSSL_free`

`hargs`: an allocator call's parameter from `AccX`'s representation indices; `osslPre`: its
precondition at a state below the frame with `AccX` from the entry.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

theorem hook_imageX {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *; omega

theorem hook_not_heapStaticX {a : BitVec 64} (h : OsslHookBytes a) : ¬ HeapStatic a := by
  simp only [OsslHookBytes, HeapStatic, InRange, osslHooksAddr, mallocCtxAddr, mallocLockAddr,
    mallocReplacedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hook_not_errnoX {a : BitVec 64} (h : OsslHookBytes a) : ¬ InErrno a := by
  simp only [OsslHookBytes, InErrno, InRange, osslHooksAddr, errnoAddr, BitVec.toNat_ofNat] at *
  omega

theorem hook_not_errStaticX {a : BitVec 64} (h : OsslHookBytes a) : ¬ ErrStatic a := by
  simp only [OsslHookBytes, ErrStatic, InRange, osslHooksAddr, bsslThreadLocalAddr, muslTsdAddr,
    tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- `CS`'s memory: caller memory or the stack, off the image, in `L` or `others`. -/
theorem cs_mem (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h : (CS p (B + 0x270#64)).mem a) : ¬ InImage a ∧ (InLive p.L a ∨ env.others a) := by
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
    exact h
  rcases h with h | ⟨x, hx, hin⟩ | h | h | h
  · have hf := callerMem_facts hH H (hsecm a h)
    exact ⟨hf.1, hf.2.2.symm⟩
  · have hf := callerMem_facts hH H (H.bufs false (mem_all_of_outs hx) hin).1
    exact ⟨hf.1, hf.2.2.symm⟩
  · exact ⟨(H.stkRw false a h).2, Or.inr (H.stkO false a h)⟩
  · obtain ⟨_, e, he, _, hine⟩ := H.obj
    have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
    exact ⟨((hlive e he).2 a (hine a h)).2.2, Or.inl ⟨e, he, hine a h⟩⟩
  · exact h.elim

/-- The weak hooks stay absent while `AccX` holds. -/
theorem accX_hooks (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) w Lx (s b) U) : OsslHooksOff U := by
  have hhook : OsslHooksOff (s b) := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := H.A b
    exact h
  have hlive := hH.live _ _ _ _ _ _ _ (H.A b).1
  have hOL := (H.A b).2.2.1
  have hstk : ∀ a, stackBelow p.stackLo (s b).sp a → env.others a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
    exact h
  intro a ha
  have hi := hook_imageX ha
  have hnf : ¬ HeapCallFp env p.L p.stackLo (s b) (accFp p (openvShapeL p)) a := by
    rintro (⟨-, -, h⟩ | h | h | h | h | ⟨e, he, hin⟩ | h | ⟨x, hx, hin⟩)
    · exact h hi
    · exact hook_not_heapStaticX ha h
    · exact env.others_offImage a (hstk a h) hi
    · exact hook_not_errnoX ha h
    · exact hook_not_errStaticX ha h
    · exact ((hlive.2 e (hOL e he)).2 a hin).2.2 hi
    · obtain ⟨_, e, he, _, hine⟩ := H.obj
      exact ((hlive.2 e he).2 a (hine a h)).2.2 hi
    · have hall : x ∈ (openvShape p).all := by
        rcases List.mem_append.1 hx with h | h
        · exact mem_all_of_outs h
        · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
      exact (callerMem_facts hH H (H.bufs b hall hin).1).1 hi
  have h1 := hacc.1.1 a hnf
  obtain ⟨r1, r2⟩ := hhook a ha
  exact ⟨isReadable_congr ⟨h1.1, h1.2.1⟩ r1, by rw [h1.2.2]; exact r2⟩

/-- The stack below a state under the frame stays read-write. -/
theorem accX_stk (H : Hyp HInv EInv env p s B) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) w Lx (s b) U) (hsp : U.sp.toNat ≤ B.toNat)
    {need : Nat} (hneed : p.stackLo.toNat + need ≤ U.sp.toNat) : StackOk p.stackLo need U := by
  have h48 := H.h48
  refine ⟨hneed, by omega, fun a ha => ?_⟩
  have hf : stackBelow p.stackLo (B + 0x270#64) a := by
    unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hk := hacc.1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩

/-- `OsslCallPre` at a state below the frame. -/
theorem osslPre (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) w Lx (s b) U) (hsp : U.sp.toNat ≤ B.toNat)
    (hneed : p.stackLo.toNat + osslStackNeed ≤ U.sp.toNat) (req idx : Nat) :
    OsslCallPre HInv env (hargs p Lx w.1 (B + 0x270#64) req idx) U := by
  have h48 := H.h48
  refine ⟨⟨hacc.2.2.2.1, fun a ha => ?_, fun h => absurd h.1 (by decide),
    fun h => ?_, accX_stk H b hacc hsp (by unfold osslStackNeed at hneed; omega), fun a ha => ?_⟩,
    accX_hooks hH H b hacc, fun a ha hs => (cs_mem hH H hs).1 (hook_imageX ha),
    accX_stk H b hacc hsp hneed⟩
  · rcases (cs_mem hH H ha).2 with h | h
    · obtain ⟨e, he, hin⟩ := h
      exact Or.inl ⟨e, List.mem_append_left _ (List.mem_append_left _ he), hin⟩
    · exact Or.inr h
  · rcases h.2 with h | h
    · exact absurd h (by decide)
    · exact H.x30 h
  · change stackBelow p.stackLo U.sp a at ha
    exact H.stkO b a (by
      unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXTail
/-!
# q798 `EVP_AEAD_CTX_openv`: the failure cleanup (0x1005b80-0x1005bb0)

```
1005b80 cbz x20, 1005bb0          ; num_iovec == 0
1005b84 add x20, x21, #0x10       ; &iovec[0].len
1005b88 b 1005b98
1005b8c subs x24, x24, #0x18      ; latch
1005b90 add x20, x20, #0x18
1005b94 b.eq 1005bb0
1005b98 ldr x2, [x20]             ; iovec[j].len
1005b9c cbz x2, 1005b8c
1005ba0 ldur x0, [x20, #-0x10]    ; iovec[j].out
1005ba4 mov w1, wzr
1005ba8 bl memset
1005bac b 1005b8c
1005bb0 str xzr, [x19]            ; *out_total_bytes = 0
```
then the epilogue with `w22 = 0`. `tail`: from `J` states (no extra block) at 0x1005b80.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono read8_write64_cong lo_ne eq_flag exec_bcond_t'
  exec_bcond_f')

theorem exec_cbz_z'' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbz_nz'' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The iovec array after inner calls: readable, as at entry. -/
theorem J.iov (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {j o : Nat} (hj : j < p.iov.length)
    (ho : o + 8 ≤ 24) :
    (T b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + o)) 8 = true ∧
    (T b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) =
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hin : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hT.arr hH H b mem_arr_iov (hin i hi)).2),
    read64_congr (P := InBuf (p.iovAt, 24 * p.iov.length))
      (fun a ha => (hT.arr hH H b mem_arr_iov ha).1) _ hin⟩

theorem Hyp.iovLen (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) =
      BitVec.ofNat 64 (p.iov[j]'hj).2.2 :=
  read64_of_readLe (H.iov b j hj).2.2

theorem Hyp.iovOut (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) = (p.iov[j]'hj).1 := by
  rw [Nat.add_zero, read64_of_readLe (H.iov b j hj).1]; simp

theorem Hyp.iovIn (H : Hyp HInv EInv env p s B) (b : Bool) {j : Nat} (hj : j < p.iov.length) :
    (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) = (p.iov[j]'hj).2.1 := by
  rw [read64_of_readLe (H.iov b j hj).2.1]; simp

end

set_option maxHeartbeats 4000000 in
/-- 0x1005bb0: `*out_total_bytes = 0`, then the epilogue. -/
theorem fin0 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005bb0#64) (hok : p.ok = false)
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hcl := H.lt48 (mem_all_cell (p := p))
  have hcin : ∀ a, InRange p.cell 8 a → InBuf (cellBuf p.cell) a := fun a h => h
  have hcrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi =>
    hT.rwOut hH H b (x := cellBuf p.cell) (by simp [openvShape]) (by
      unfold InBuf InRange cellBuf; dsimp only
      rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega)
  refine stepStr_q806x 0x1005bb0#64 0x4bb0 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.cell
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), h19 b, BitVec.add_zero]) hcrw (fun b => rfl) ?_
  have hA : ∀ b a, InRange p.cell 8 a → ¬ stackBelow p.stackLo (s b).sp a ∧ ¬ InImage a ∧
      (∃ x ∈ (openvShapeL p).outs ++ (openvShapeL p).cells.map cellBuf, InBuf x a) := by
    intro b a ha
    have hb := H.bufs b (mem_all_cell (p := p)) (hcin a ha)
    exact ⟨hb.2.1, (callerMem_facts hH H hb.1).1, ⟨cellBuf p.cell, by simp [openvShapeL, openvShape], ha⟩⟩
  refine epi hH hErr H (hT.step hH hErr H (A := InRange p.cell 8)
    (fun b => ⟨code_wrote_q806x (hT.good b).1 ((Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega) (hcrw b))
        (fun a h => (hA b a h).2.1), (hT.good b).2.1, (hT.good b).2.2⟩)
    (fun b => (Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega) (hcrw b))
    (fun b a h => Or.inl (Or.inr (hA b a h).2.2))
    (fun a h hf => (hA false a h).1 (by
      rw [H.sp false]; unfold InRange at hf; unfold stackBelow
      have := H.lo; have := H.h48
      rw [toNat_add_of_q806x _ _ (by omega)] at hf ⊢; omega))
    (fun a h => (hA false a h).2.1)
    (fun a h _ => by
      simp only [Mem.writeSized]
      exact read8_write64_cong _ _ _ _ _ (fun hn => absurd h (by
        unfold InRange; intro ⟨h1, h2⟩
        have hx := hn (a.toNat - p.cell.toNat) (by omega)
        apply hx
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_of_q806x _ _ (by simp [cellBuf] at hcl; omega)]; omega)))
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (hT.x30 H) (fun b => rfl) rfl) (fun b => rfl) (fun b => by
      show ((T b).regs.read 22#5).setWidth 32 = _; rw [h22 b, hok]; rfl)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXTail2
/-!
# q798 `EVP_AEAD_CTX_openv`: the failure cleanup loop (0x1005b80-0x1005bac)

`tail`: from `J` states (no extra block) at 0x1005b80 with `x19 = out_total_bytes`,
`x20 = num_iovec`, `x21 = iovec`, `x22 = 0`, `x24 = 24 num_iovec`, the runs reach `FinQ`
(`p.ok = false`), by induction on the iovecs left.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono read8_write64_cong lo_ne eq_flag exec_bcond_t'
  exec_bcond_f')

theorem site_set_tail : (0x1005bac#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The latch at 0x1005b8c. -/
theorem latch {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hok : p.ok = false) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005b8c#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64)
    (hnext : ∀ T' : Bool → State, J HInv EInv env p s B w [] T' →
      (∀ b, (T' b).pc = 0x1005b98#64) →
      (∀ b, (T' b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T' b).regs.read 19#5 = p.cell) → (∀ b, (T' b).regs.read 22#5 = 0#64) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- subs x24, x24, #0x18
  refine stepA_q806x 0x1005b8c#64 0x4b8c (.addSubImm .W64 .SUBS (.gpr 24#5) (.gpr 24#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 24#5 (t.regs.read 24#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x20, x20, #0x18
  refine stepA_q806x 0x1005b90#64 0x4b90 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 20#5 (t.regs.read 20#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  have hz : ∀ b, ConditionHolds .EQ (AddWithCarry64 ((T b).regs.read 24#5)
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m = 0) := fun b => by
    rw [h24 b]; exact eq_flag m (by omega)
  have v24 : ∀ b, (T b).regs.read 24#5 - (0x018#12).zeroExtend 64 = BitVec.ofNat 64 (24 * m) :=
    fun b => by
      rw [h24 b, show 24 * (m + 1) = 24 * m + 24 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  have v20 : ∀ b, (T b).regs.read 20#5 + (0x018#12).zeroExtend 64 =
      p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16) := fun b => by
    rw [h20 b, BitVec.add_assoc, show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  have hS : ∀ (T' : Bool → State), (∀ b, T' b = { T b with
      regs := ((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write 20#5
        (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 ((T b).regs.read 24#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := (T' b).pc }) → (T' false).pc = (T' true).pc → J HInv EInv env p s B w [] T' := by
    intro T' e hpc'
    refine hT.regs hH hErr H (fun b => by rw [e b]; exact hT.good b) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b]) (fun b => by rw [e b])
      (fun b => by rw [e b]) (fun b => by rw [e b])
      (by rw [e false, e true]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
          exact hT.x30 H)
      (fun b => by rw [e b]; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      hpc'
  have k19 : ∀ b, (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write
      20#5 (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64)).read 19#5 = p.cell := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h19 b
  have k22 : ∀ b, (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).write
      20#5 (((T b).regs.write 24#5 ((T b).regs.read 24#5 - (0x018#12).zeroExtend 64)).read 20#5 +
          (0x018#12).zeroExtend 64)).read 22#5 = 0#64 := fun b => by
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact h22 b
  by_cases hm : m = 0
  · refine stepA_q806x 0x1005b94#64 0x4b94 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 0x1c#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x1c#64 = 0x1005bb0#64 := fun b => by rw [hpc b]; rfl
    exact fin0 hH hErr H (hS _ (fun b => rfl) (by simp only [ep])) (fun b => ep b) hok k19 k22
  · refine stepA_q806x 0x1005b94#64 0x4b94 (.bCond .EQ 0x1c#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hz b]; simp [hm])) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 = 0x1005b98#64 := fun b => by rw [hpc b]; rfl
    exact hnext _ (hS _ (fun b => rfl) (by simp only [ep])) (fun b => ep b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v20 b)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact v24 b)
      k19 k22 (by omega)

set_option maxHeartbeats 4000000 in
/-- The body at 0x1005b98 for the iovec `j`. -/
theorem body {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false) {m j : Nat}
    (hjm : j + (m + 1) = p.iov.length) {T : Bool → State} (hT : J HInv EInv env p s B w [] T)
    (hpc : ∀ b, (T b).pc = 0x1005b98#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16))
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * (m + 1)))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64)
    (hnext : ∀ T' : Bool → State, J HInv EInv env p s B w [] T' →
      (∀ b, (T' b).pc = 0x1005b98#64) →
      (∀ b, (T' b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) →
      (∀ b, (T' b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T' b).regs.read 19#5 = p.cell) → (∀ b, (T' b).regs.read 22#5 = 0#64) → 0 < m →
      Reach k s T' (FinQ HInv EInv env p s)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hj : j < p.iov.length := by omega
  have hob := H.lt48 (mem_all_of_outs (mem_outs_iov hj))
  change (p.iov[j]'hj).1.toNat + (p.iov[j]'hj).2.2 ≤ 2 ^ 48 at hob
  -- ldr x2, [x20]
  refine stepLdrR 0x1005b98#64 0x4b98 .W64 .X64 2#5 (.Offset (.gpr 20#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl hT.good hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl), h20 b, BitVec.add_zero])
    (fun b => (hT.iov hH H b hj (o := 16) (by omega)).1) (fun b => ?_) ?_
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 16) (by omega)).2, H.iovLen b hj]
  have r20 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 20#5 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 16) := fun b => by rw [rd_ne _ _ _ _ (by decide), h20 b]
  have r24 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 24#5 =
      BitVec.ofNat 64 (24 * (m + 1)) := fun b => by rw [rd_ne _ _ _ _ (by decide), h24 b]
  have r19 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 19#5 =
      p.cell := fun b => by rw [rd_ne _ _ _ _ (by decide), h19 b]
  have r22 : ∀ b, ((T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).read 22#5 =
      0#64 := fun b => by rw [rd_ne _ _ _ _ (by decide), h22 b]
  have J1 : J HInv EInv env p s B w [] (fun b => { T b with
      regs := (T b).regs.write 2#5 (BitVec.ofNat 64 (p.iov[j]'hj).2.2),
      pc := 0x1005b98#64 + 4#64 }) :=
    hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) rfl
  by_cases hz : (p.iov[j]'hj).2.2 = 0
  · refine stepA_q806x 0x1005b9c#64 0x4b9c (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => exec_cbz_z'' _ _ _ rfl (by rw [rd_same, hz])) ?_
    refine latch hH hErr H hok hjm (J1.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (J1.x30 H) (fun b => rfl) rfl)
      (fun b => by show (0x1005b98#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64) = 0x1005b8c#64; decide)
      r20 r24 r19 r22 hnext
  have hnz : BitVec.ofNat 64 (p.iov[j]'hj).2.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005b9c#64 0x4b9c (.cbz .W64 false (.gpr 2#5) 0xfffffffffffffff0#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz'' _ _ _ rfl (by rw [rd_same]; exact hnz)) ?_
  -- ldur x0, [x20, #-0x10]
  have e16 : p.iovAt + BitVec.ofNat 64 (24 * j + 16) + 0xfffffffffffffff0#64 =
      p.iovAt + BitVec.ofNat 64 (24 * j + 0) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = BitVec.ofNat 64 0 by decide]
    simp
  refine stepLdrR 0x1005ba0#64 0x4ba0 .W64 .X64 0#5
    (.UnscaledOffset (.gpr 20#5) 0xfffffffffffffff0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 0)) (fun _ => (p.iov[j]'hj).1)
    (by rfl) rfl (by omega) (by omega) rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => rfl) (fun b => ?_)
    (fun b => (hT.iov hH H b hj (o := 0) (by omega)).1) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((T b).regs.write 2#5 _).read 20#5 + _, none) = _
    rw [r20 b, e16]
  · simp only [ldVal, Mem.readSized]
    rw [(hT.iov hH H b hj (o := 0) (by omega)).2, H.iovOut b hj]
  -- mov w1, wzr
  refine stepA_q806x 0x1005ba4#64 0x4ba4 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- bl memset
  refine stepA_q806x 0x1005ba8#64 0x4ba8 (.bl 0x7c58#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x7c58#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_set hH hErr hM H (J1.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    rfl)
    (fun b => rfl) (ret := 0x1005bac#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    site_set_tail (by decide) (dst := (p.iov[j]'hj).1) (n := (p.iov[j]'hj).2.2) (mem_outs_iov hj)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl)
    (fun T' hT' hpc' hk => ?_)
  -- b 0x1005b8c
  refine stepA_q806x 0x1005bac#64 0x4bac (.b 0xffffffffffffffe0#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffe0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT'.good hpc'
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T' b).pc + 0xffffffffffffffe0#64 = 0x1005b8c#64 := fun b => by rw [hpc' b]; rfl
  have kk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 30#5 →
      (T' b).regs.read i = (T b).regs.read i := by
    intro b i h1 h2 h30
    rw [hk b i h1 h2]
    simp only [rd_write_q806x, h30, if_false, lo_ne h1 (d := 0#5) (by decide),
      lo_ne h1 (d := 1#5) (by decide), lo_ne h1 (d := 2#5) (by decide)]
  refine latch hH hErr H hok hjm (hT'.regs hH hErr H (fun b => hT'.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (hT'.x30 H) (fun b => rfl) (by simp only [ep])) ep
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) hnext
  · show (T' b).regs.read 20#5 = _
    rw [kk b 20#5 (by decide) (by decide) (by decide)]; exact h20 b
  · show (T' b).regs.read 24#5 = _
    rw [kk b 24#5 (by decide) (by decide) (by decide)]; exact h24 b
  · show (T' b).regs.read 19#5 = _
    rw [kk b 19#5 (by decide) (by decide) (by decide)]; exact h19 b
  · show (T' b).regs.read 22#5 = _
    rw [kk b 22#5 (by decide) (by decide) (by decide)]; exact h22 b

/-- The loop, by induction on the number `m` of iovecs left. -/
theorem tail_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false) :
    ∀ (m j : Nat) (T : Bool → State), j + m = p.iov.length → 0 < m →
      J HInv EInv env p s B w [] T → (∀ b, (T b).pc = 0x1005b98#64) →
      (∀ b, (T b).regs.read 20#5 = p.iovAt + BitVec.ofNat 64 (24 * j + 16)) →
      (∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * m)) →
      (∀ b, (T b).regs.read 19#5 = p.cell) → (∀ b, (T b).regs.read 22#5 = 0#64) →
      Reach k s T (FinQ HInv EInv env p s) := by
  intro m
  induction m with
  | zero => intro j T _ h; omega
  | succ m ih =>
    intro j T hjm _ hT hpc h20 h24 h19 h22
    exact body hH hErr hM H hok hjm hT hpc h20 h24 h19 h22
      (fun T' hT' hpc' h20' h24' h19' h22' hm =>
        ih (j + 1) T' (by omega) hm hT' hpc' h20' h24' h19' h22')

set_option maxHeartbeats 4000000 in
/-- 0x1005b80: the failure cleanup, from `J` states. -/
theorem tail {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) (hok : p.ok = false)
    {T : Bool → State} (hT : J HInv EInv env p s B w [] T) (hpc : ∀ b, (T b).pc = 0x1005b80#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = len64 p.iov.length)
    (h21 : ∀ b, (T b).regs.read 21#5 = p.iovAt)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) (h22 : ∀ b, (T b).regs.read 22#5 = 0#64) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  by_cases hz : p.iov.length = 0
  · refine stepA_q806x 0x1005b80#64 0x4b80 (.cbz .W64 false (.gpr 20#5) 0x30#64)
      (fun _ t => { t with pc := t.pc + 0x30#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_z'' _ _ _ rfl (by
        rw [h20 b, hz]; rfl)) ?_
    have ep : ∀ b, (T b).pc + 0x30#64 = 0x1005bb0#64 := fun b => by rw [hpc b]; rfl
    exact fin0 hH hErr H (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (hT.x30 H) (fun b => rfl) (by simp only [ep])) ep hok h19 h22
  have hnz : len64 p.iov.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x1005b80#64 0x4b80 (.cbz .W64 false (.gpr 20#5) 0x30#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cbz_nz'' _ _ _ rfl (by
      rw [h20 b]; exact hnz)) ?_
  -- add x20, x21, #0x10
  refine stepA_q806x 0x1005b84#64 0x4b84 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 21#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 20#5 (t.regs.read 21#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- b 0x1005b98
  refine stepA_q806x 0x1005b88#64 0x4b88 (.b 0x10#64)
    (fun _ t => { t with pc := t.pc + 0x10#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have ep : ∀ b, (T b).pc + 4#64 + 4#64 + 0x10#64 = 0x1005b98#64 := fun b => by rw [hpc b]; rfl
  refine tail_loop hH hErr hM H hok p.iov.length 0 _ (by omega) (by omega)
    (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hT.x30 H)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (by simp only [ep])) ep (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [h21 b]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h24 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h19 b
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    exact h22 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXFree
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_free` of the array and the two endings (0x1005d3c-0x1005d4c)

```
1005d3c ldr x0, [sp, #0x70]       ; the heap array (0 when inline)
1005d40 strb wzr, [sp, #0x200]
1005d44 bl OPENSSL_free
1005d48 tbz w23, #0, 1005b80       ; failure: the cleanup
1005d4c b 1005bb4                  ; success: the epilogue
```
`J.afterHeap`: `J` after an allocator call from `J` states. `free_end`: from `J` at 0x1005d3c with
the array state (`ArrSt`) and the status `v` in `w22`, `w23`, the runs reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

theorem site_free_end : (0x1005d48#64 : BitVec 64) ∈ returnSites osslFreeAddr := by decide +kernel

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- `J` after an allocator call (footprint on `L'`, extra bytes `ex` off the frame) from `J`
states at `sp = B`. -/
theorem J.afterHeap (H : Hyp HInv EInv env p s B) {U T : Bool → State}
    (hU : J HInv EInv env p s B w Lx U) {w' : Live × List (BitVec 32)} {Lx' L' : Live}
    {ex : BitVec 64 → Prop} {S' : Secrets}
    (habi : ∀ b, AbiReturn (U b) (T b)) (hil : ∀ b, ImageLoaded (T b))
    (hdit : ∀ b, (T b).dit = (U b).dit)
    (hmf : ∀ b, MemFrame (HeapCallFp env L' p.stackLo (U b) ex) (U b) (T b))
    (hex : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ ex a)
    (hacc : ∀ b, AccX HInv EInv env p (openvShapeL p) w' Lx' (s b) (T b))
    (hlow : LowEq S' (T false) (T true)) (hS : Secrets.Sub S' (CS p (B + 0x270#64))) :
    J HInv EInv env p s B w' Lx' T := by
  have h48 := H.h48
  have hlo := H.lo
  have hfr : ∀ b a, InRange (B + 0x210#64) 0x60 a → (T b).mem.read8 a = (U b).mem.read8 a := by
    intro b a ha
    have hin : InRange B 0x270 a := by
      unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
    have hst := H.frame hin
    have ho := H.stkO b a hst
    have hni := env.others_offImage a ho
    refine ((hmf b a) ?_).2.2
    rintro (⟨-, h, -⟩ | h | h | h | h)
    · exact h ho
    · exact hni (heapStatic_image h)
    · rw [hU.sp b] at h; unfold stackBelow at h; unfold InRange at hin; omega
    · exact hni (errno_image h)
    · exact hex a ha h
  refine ⟨fun b => ⟨code_of_loaded_q806x (hil b), (habi b).1, (hdit b).trans (hU.good b).2.2⟩, hil,
    fun b => (habi b).2.2.1.trans (hU.sp b), hacc,
    fun b => slots_congr (hU.slot b) (by omega) (hfr b), lowEq_mono hS hlow,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩

theorem heapSec_sub {top : BitVec 64} {M : BitVec 64 → Prop}
    (hM : ∀ a, M a → (CS p top).mem a) :
    Secrets.Sub (Secrets.afterCall (heapSec p top) (fun i => i = 0#5) M) (CS p top) := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨h1, h | h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact hM a h

/-- Stack below `B` is in `CS`. -/
theorem cs_stk (H : Hyp HInv EInv env p s B) {a : BitVec 64} {SP : BitVec 64}
    (hSP : SP.toNat ≤ B.toNat) (h : stackBelow p.stackLo SP a) : (CS p (B + 0x270#64)).mem a := by
  have := H.h48
  refine Or.inr (Or.inr (Or.inl ?_))
  unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega

end

theorem exec_tbz_0 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.tbz .W32 false (.gpr n) 0 off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC, CpuState.advancePC, hn, h]

theorem exec_tbz_1 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 1#64) :
    execInstPure (.tbz .W32 false (.gpr n) 0 off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC, CpuState.advancePC, hn, h]

set_option maxHeartbeats 4000000 in
/-- 0x1005d48, after `OPENSSL_free`: the status `v` in `w22`, `w23` picks the ending. -/
theorem after_free {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w [] T) (hpc : ∀ b, (T b).pc = 0x1005d48#64)
    (h20 : ∀ b, (T b).regs.read 20#5 = len64 p.iov.length)
    (h21 : ∀ b, (T b).regs.read 21#5 = p.iovAt)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) {v : BitVec 64}
    (h22 : ∀ b, (T b).regs.read 22#5 = v) (h23 : ∀ b, (T b).regs.read 23#5 = v)
    (hv : (v = 0#64 ∧ p.ok = false) ∨ (v = 1#64 ∧ p.ok = true)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  rcases hv with ⟨rfl, hok⟩ | ⟨rfl, hok⟩
  · refine stepA_q806x 0x1005d48#64 0x4d48 (.tbz .W32 false (.gpr 23#5) 0 0xfffffffffffffe38#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffe38#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_tbz_0 _ _ _ rfl (h23 b)) ?_
    have ep : ∀ b, (T b).pc + 0xfffffffffffffe38#64 = 0x1005b80#64 := fun b => by rw [hpc b]; rfl
    exact tail hH hErr hM H hok (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (hT.x30 H) (fun b => rfl) (by simp only [ep])) ep h20 h21 h24 h19 h22
  · refine stepA_q806x 0x1005d48#64 0x4d48 (.tbz .W32 false (.gpr 23#5) 0 0xfffffffffffffe38#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_tbz_1 _ _ _ rfl (h23 b)) ?_
    refine stepA_q806x 0x1005d4c#64 0x4d4c (.b 0xfffffffffffffe68#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffe68#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
      (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
      (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
    have ep : ∀ b, (T b).pc + 4#64 + 0xfffffffffffffe68#64 = 0x1005bb4#64 := fun b => by
      rw [hpc b]; rfl
    exact epi hH hErr H (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (hT.x30 H) (fun b => rfl) (by simp only [ep])) ep (fun b => by
        show ((T b).regs.read 22#5).setWidth 32 = _; rw [h22 b, hok]; rfl)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXFree2
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_free` from `J` states

`heapLow`: the allocator call's `LowEq` from `J`'s, with `x0` equal. `reach_freeN`:
`OPENSSL_free(NULL)` (no extra block); `reach_freeB`: `OPENSSL_free(u)` of the heap array's block
(`blkU p u`, prefix `24 n`). Both continue from `J` states at the return address with `x19`-`x29`
kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

theorem sub_minus {S T : Secrets} (h : Secrets.Sub S T) (M : BitVec 64 → Prop) :
    Secrets.Sub (S.minusMem M) T :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => h.2.2.2.2 a ha.1⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem heapLow {U : Bool → State} (hU : J HInv EInv env p s B w Lx U)
    (h0 : (U false).regs.read 0#5 = (U true).regs.read 0#5) :
    LowEq (heapSec p (B + 0x270#64)) (U false) (U true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hU.low
  refine ⟨fun i hi => ?_, lvlo, fun i h => absurd trivial h, fun h => absurd trivial h, lperm,
    lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
  by_cases h1 : 1 ≤ i.toNat
  · exact lreg i (fun h => hi ⟨h1, h.symm⟩)
  · have : i = 0#5 := by bv_omega
    subst this; exact h0

theorem nostop {U : Bool → State} {e ret : BitVec 64} (b : Bool) (hpc : (U b).pc = e)
    (hx30 : (U b).regs.read 30 = ret) (hne : e ≠ ret) (hrun : (U b).status = .Running) :
    ¬ CallStop (U b) (U b) := by
  rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
  · rw [hpc, hx30] at h; exact hne h
  · rw [hrun] at h; cases h
  · rw [hrun] at h; cases h

end

set_option maxHeartbeats 4000000 in
/-- `OPENSSL_free(NULL)` from `J` states with no extra block. -/
theorem reach_freeN {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B w [] U) (hpc : ∀ b, (U b).pc = osslFreeAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites osslFreeAddr)
    (hne : osslFreeAddr ≠ ret) (hx0 : ∀ b, (U b).regs.read 0#5 = 0#64)
    (hcont : ∀ T : Bool → State, J HInv EInv env p s B w [] T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact Nat.le_refl _
  refine reach_call (hOs.free_null env) (hargs p [] w.1 (B + 0x270#64) 0 0) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_)
    (heapLow hU (by rw [hx0, hx0])) (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => h.1.1.1) (fun T w' hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, osslPre hH H b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; unfold osslStackNeed heapStackNeed; omega) 0 0, hx0 b⟩
  · have pp := fun b => (hpT b).2.2
    have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [H.spn b]; have := hspB b; omega
    refine hcont T (J.afterHeap H hU (fun b => (pp b).1.1) hilT (fun b => (hpT b).2.1)
      (fun b => (pp b).1.2.1) (fun a _ h => h)
      (fun b => accX_heap hH hErr (H.A b) H.obj (hU.acc b) (hsp b)
        (by simpa [hargs] using (pp b).1) (by simpa [hargs] using (pp b).2) (hpT b).1)
      hlT (heapSec_sub (fun a h => cs_stk H (hspB false) h))) (fun b => (pp b).1.1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.1.2.2.2.1 i h1 h2)

set_option maxHeartbeats 4000000 in
/-- `OPENSSL_free(u)` of the heap array's block from `J` states. -/
theorem reach_freeB {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {u : BitVec 64}
    {U : Bool → State}
    (hU : J HInv EInv env p s B w [blkU p u] U) (hpc : ∀ b, (U b).pc = osslFreeAddr)
    {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites osslFreeAddr)
    (hne : osslFreeAddr ≠ ret) (hx0 : ∀ b, (U b).regs.read 0#5 = u)
    (hpfx : ∀ b, readLe (U b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hcont : ∀ T : Bool → State, J HInv EInv env p s B w [] T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact Nat.le_refl _
  have hblk : ∀ b a, InRange (u - 8#64) (24 * p.iov.length + 8) a →
      ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := fun b a ha =>
    accX_blk hH (hU.acc b) ⟨blkU p u, by simp [blkU], ha⟩
  refine reach_call (hOs.free env) (hargs p [blkU p u] w.1 (B + 0x270#64) (24 * p.iov.length)
      p.L.length) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_)
    (heapLow hU (by rw [hx0, hx0])) (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => by obtain ⟨_, _, h, _⟩ := h; exact h.1.1) (fun T w' hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, osslPre hH H b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; unfold osslStackNeed heapStackNeed; omega) _ _, ?_, fun a ha hs => ?_⟩
    · show blockAt (p.L ++ [blkU p u] ++ w.1) p.L.length = some _ ∧ _
      rw [show (U b).regs.read 0 = u from hx0 b, blockAt_mid']
      exact ⟨rfl, hpfx b⟩
    · rw [show (U b).regs.read 0 = u from hx0 b] at ha
      have hin : InRange (u - 8#64) (24 * p.iov.length + 8) a := by
        unfold OsslPrefix InRange at ha; unfold InRange; omega
      have hc := (cs_mem hH H hs).2
      rcases hc with h | h
      · exact (hblk b a hin).1 h
      · exact (hblk b a hin).2.1 h
  · have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by rw [H.spn b]; have := hspB b; omega
    have pp : ∀ b, HeapCallPost env (p.L ++ [blkU p u] ++ w.1) p.stackLo
        (InRange (u - 8#64) (24 * p.iov.length + 8)) (InRange (u - 8#64) (24 * p.iov.length + 8))
        (U b) (T b) := by
      intro b
      obtain ⟨e, he, h, -⟩ := (hpT b).2.2
      change blockAt (p.L ++ [blkU p u] ++ w.1) p.L.length = some e at he
      rw [blockAt_mid'] at he; cases he; exact h
    refine hcont T (J.afterHeap H hU (fun b => (pp b).1) hilT (fun b => (hpT b).2.1)
      (fun b => (pp b).2.1) (fun a ha h => (hblk false a h).2.1 (H.stkO false a
        (H.frame (by unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega))))
      (fun b => accX_free hH hErr (H.A b) H.obj (hU.acc b) (hsp b) (hpT b).2.2 (hpT b).1)
      hlT (sub_minus (heapSec_sub (fun a h => cs_stk H (hspB false) h)) _))
      (fun b => (pp b).1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.2.2.2.1 i h1 h2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXFree3
/-!
# q798 `EVP_AEAD_CTX_openv`: frame stores, and the end (0x1005d3c-0x1005d4c)

`J.frameW`: `J` across own steps writing frame bytes below the saved registers (any values: the
frame is secret-bounded). `free_end`: from `J` at 0x1005d3c with the array's heap pointer at
`[B+0x70]` (0 when inline; the block's prefix `24 n`), `OPENSSL_free` and the two endings.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

theorem readLe_congr' {m m' : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) →
    readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [readLe]
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h0, readLe_congr' (m := m) (m' := m') n (a + 1#64) (fun i hi => by
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e]; exact h (i + 1) (by omega))]

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- `J` across own steps writing frame bytes `A` below the saved registers. -/
theorem J.frameW (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : J HInv EInv env p s B w Lx T)
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ a, A a → InRange B 0x210 a)
    (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : J HInv EInv env p s B w Lx T' := by
  have h48 := H.h48
  have hF : ∀ a, A a → stackBelow p.stackLo (B + 0x270#64) a := fun a ha =>
    H.frame (by have := hA a ha; unfold InRange at this ⊢; omega)
  refine h.step hH hErr H hg hw (fun b a ha => Or.inl (Or.inl (by rw [H.sp b]; exact hF a ha)))
    (fun a ha hs => ?_) (fun a ha => H.frameImg a (by have := hA a ha; unfold InRange at this ⊢; omega))
    (fun a ha hn => absurd (Or.inr (Or.inr (Or.inl (hF a ha)))) hn) hsp hos htp hv hf he h30 h31 hpc
  have := hA a ha
  unfold InRange at this hs; rw [toNat_add_of_q806x _ _ (by omega)] at hs; omega

end

set_option maxHeartbeats 4000000 in
/-- 0x1005d3c-0x1005d44: `x0 = [sp+0x70]`, the count byte cleared, `bl OPENSSL_free`. -/
theorem free_pre {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : J HInv EInv env p s B w Lx T)
    (hpc : ∀ b, (T b).pc = 0x1005d3c#64) {a0 : BitVec 64}
    (h70 : ∀ b, (T b).mem.read64 (B + 0x70#64) = a0)
    (hcont : ∀ U : Bool → State, J HInv EInv env p s B w Lx U → (∀ b, (U b).pc = osslFreeAddr) →
      (∀ b, (U b).regs.read 30 = 0x1005d48#64) → (∀ b, (U b).regs.read 0#5 = a0) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b a, ¬ InRange B 0x210 a → (U b).mem.read8 a = (T b).mem.read8 a) →
      Reach k s U Q) : Reach k s T Q := by
  have hal := H.al
  have h48 := H.h48
  -- ldr x0, [sp, #0x70]
  refine stepLdr 0x1005d3c#64 0x4d3c .W64 .X64 0#5 (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun _ => a0) (by rfl) rfl (by omega) (by omega) rfl hT.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hT.sp b) hal _)
    (fun b => ea_sp (hT.sp b) _) (fun b => hT.rwF H b 0x70 8 (by omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [h70 b]) ?_
  refine reach_named fun T1 hT1 => ?_
  have hJ1 : J HInv EInv env p s B w Lx T1 := by
    subst hT1
    exact hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hT.x30 H)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]) rfl
  have p1 : ∀ b, (T1 b).pc = 0x1005d40#64 := fun b => by subst hT1; rfl
  have r1 : ∀ b (i : BitVec 5), i ≠ 0#5 → (T1 b).regs.read i = (T b).regs.read i := by
    intro b i hi; subst hT1; simp only [rd_write_q806x, hi, if_false]
  have r10 : ∀ b, (T1 b).regs.read 0#5 = a0 := fun b => by
    subst hT1; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have m1 : ∀ b, (T1 b).mem = (T b).mem := fun b => by subst hT1; rfl
  have s1 : ∀ b, (T1 b).sp = B := fun b => hJ1.sp b
  -- strb wzr, [sp, #0x200]
  refine stepStr_q806x 0x1005d40#64 0x4d40 .B8 .xzr (.Offset .sp 0x200#64) (B + 0x200#64)
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) hJ1.good p1
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (s1 b) hal _)
    (fun b => ea_sp (s1 b) _) (fun b => hJ1.rwF H b 0x200 1 (by omega)) (fun b => rfl) ?_
  refine reach_named fun T2 hT2 => ?_
  have hA2 : ∀ a, InRange (B + 0x200#64) 1 a → InRange B 0x210 a := by
    intro a ha; unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
  have w2 : ∀ b, Wrote (InRange (B + 0x200#64) 1) (T1 b).mem (T2 b).mem := fun b => by
    subst hT2
    exact Wrote.w8 _ (by unfold InRange; omega) (by
      have := hJ1.rwF H b 0x200 1 (by omega) 0 (by omega); rwa [BitVec.add_zero] at this)
  have hJ2 : J HInv EInv env p s B w Lx T2 := by
    refine hJ1.frameW hH hErr H (fun b => ?_) w2 hA2 (fun b => by subst hT2; rfl)
      (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl)
      (fun b => by subst hT2; rfl) (fun b => by subst hT2; rfl) (by subst hT2; exact hJ1.x30 H)
      (fun b => by subst hT2; rfl) (by subst hT2; rfl)
    have hgb := hJ1.good b
    refine ⟨code_wrote_q806x hgb.1 (w2 b) (fun a ha => H.frameImg a ?_), by subst hT2; exact hgb.2.1,
      by subst hT2; exact hgb.2.2⟩
    have := hA2 a ha; unfold InRange at this ⊢; omega
  have p2 : ∀ b, (T2 b).pc = 0x1005d44#64 := fun b => by subst hT2; rfl
  -- bl OPENSSL_free
  refine stepA_q806x 0x1005d44#64 0x4d44 (.bl 0x454#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x454#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hJ2.good p2
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (T2 b).pc + 4#64 = 0x1005d48#64 := fun b => by rw [p2 b]; rfl
  refine hcont _ (hJ2.regs hH hErr H (fun b => hJ2.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (by simp only [p2]))
    (fun b => by show (T2 b).pc + 0x454#64 = _; rw [p2 b]; rfl)
    (fun b => by
      show (((T2 b).regs.write 30#5 ((T2 b).pc + 4#64))).read 30#5 = _
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      subst hT2; exact r10 b)
    (fun b i h1 h2 => by
      have h30 : i ≠ 30#5 := by intro e; subst e; simp at h2
      have h0 : i ≠ 0#5 := by intro e; subst e; simp at h1
      simp only [rd_write_q806x, h30, if_false]
      subst hT2; exact r1 b i h0)
    (fun b a ha => by
      show (T2 b).mem.read8 a = _
      rw [(w2 b).rd a (fun h => ha (hA2 a h)), m1 b])

set_option maxHeartbeats 4000000 in
/-- 0x1005d3c: `OPENSSL_free` of the array (`NULL` when inline), then the ending by `w23`. -/
theorem free_end {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hpc : ∀ b, (T b).pc = 0x1005d3c#64)
    (h70 : ∀ b, (T b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (h20 : ∀ b, (T b).regs.read 20#5 = len64 p.iov.length)
    (h21 : ∀ b, (T b).regs.read 21#5 = p.iovAt)
    (h24 : ∀ b, (T b).regs.read 24#5 = BitVec.ofNat 64 (24 * p.iov.length))
    (h19 : ∀ b, (T b).regs.read 19#5 = p.cell) {v : BitVec 64}
    (h22 : ∀ b, (T b).regs.read 22#5 = v) (h23 : ∀ b, (T b).regs.read 23#5 = v)
    (hv : (v = 0#64 ∧ p.ok = false) ∨ (v = 1#64 ∧ p.ok = true)) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have h48 := H.h48
  refine free_pre hH hErr H hT hpc h70 fun U hU pU x30 x0 rU mU => ?_
  have fin : ∀ V : Bool → State, J HInv EInv env p s B w [] V → (∀ b, (V b).pc = 0x1005d48#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (U b).regs.read i) →
      Reach k s V (FinQ HInv EInv env p s) := fun V hV pV rV =>
    after_free hH hErr hM H hV pV
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h20 b)))
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h21 b)))
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h24 b)))
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h19 b)))
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h22 b)))
      (fun b => (rV b _ (by decide) (by decide)).trans ((rU b _ (by decide) (by decide)).trans (h23 b)))
      hv
  by_cases hn : 16 < p.iov.length
  · have hU' : J HInv EInv env p s B w [blkU p u] U := by
      have e : arrLx p u = [blkU p u] := by unfold arrLx; rw [if_pos hn]
      rw [e] at hU; exact hU
    have hT' : J HInv EInv env p s B w [blkU p u] T := by
      have e : arrLx p u = [blkU p u] := by unfold arrLx; rw [if_pos hn]
      rw [e] at hT; exact hT
    refine reach_freeB hH hErr hOs H hU' pU x30 site_free_end (by decide)
      (fun b => by rw [x0 b, if_pos hn]) (fun b => ?_) fin
    rw [readLe_congr' 8 _ (fun i hi => mU b _ ?_)]
    · exact hpfx hn b
    · intro hin
      have hb := accX_blk hH (hT'.acc b) (a := u - 8#64 + BitVec.ofNat 64 i)
        ⟨blkU p u, by simp [blkU], by
          have hl := (H.A b)
          unfold InRange blkU
          simp only
          have := (hT'.acc b).2.2.1 (blkU p u) (by simp)
          obtain ⟨-, -, -, hb48, -⟩ := this
          simp only [blkU] at hb48
          rw [toNat_add_of_q806x _ _ (by omega)]; omega⟩
      exact hb.2.1 (H.stkO b _ (H.frame (by unfold InRange at hin ⊢; omega)))
  · have hU' : J HInv EInv env p s B w [] U := by
      have e : arrLx p u = [] := by unfold arrLx; rw [if_neg hn]
      rw [e] at hU; exact hU
    exact reach_freeN hH hErr hOs H hU' pU x30 site_free_end (by decide)
      (fun b => by rw [x0 b, if_neg hn]) fin

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXPut
/-!
# q798 `EVP_AEAD_CTX_openv`: `ERR_put_error` from `J` states

`putSec`: the secrets at the call (`CS` without `x0`-`x4`, `x30`). `errPreX`: `ErrCallPre` for
`putX` (the extra blocks `Lx` live, their credits spent). `reach_putJ`: the call, continuing from
`J` states at the return address with `x19`-`x29` and the extra blocks' bytes kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

theorem putSec_sub {top : BitVec 64} {M : BitVec 64 → Prop}
    (hM : ∀ a, M a → (CS p top).mem a) :
    Secrets.Sub (Secrets.afterCall (putSec p top) (fun i => i = 0#5) M) (CS p top) := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨h1, h | h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h
    · exact hM a h

/-- `CS`'s memory is caller memory. -/
theorem cs_caller (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h : (CS p (B + 0x270#64)).mem a) : CallerMem env p.L p.O a := by
  have hsecm : ∀ a, p.sec.mem a → CallerMem env p.L p.O a := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
    exact h
  rcases h with h | ⟨x, hx, hin⟩ | h | h | h
  · exact hsecm a h
  · exact (H.bufs false (mem_all_of_outs hx) hin).1
  · exact Or.inr (H.stkO false a h)
  · obtain ⟨_, e, he, heO, hine⟩ := H.obj
    have hpre := H.A false
    have hlive := hH.live _ _ _ _ _ _ _ hpre.1
    refine Or.inl ⟨⟨e, he, hine a h⟩, ?_⟩
    rintro ⟨f, hf, hinf⟩
    have hne : e ≠ f := fun h => heO (h ▸ hf)
    rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h' | h'
    · exact h' a (hine a h) hinf
    · exact h' a hinf (hine a h)
  · exact h.elim

/-- `ERR_put_error`'s precondition for `putX` at a state below the frame. -/
theorem errPreX (H : Hyp HInv EInv env p s B) (hH : HeapOk prog HInv) (b : Bool) {U : State}
    (hacc : AccX HInv EInv env p (openvShapeL p) ([], p.Q) Lx (s b) U)
    (hsp : U.sp.toNat ≤ B.toNat) (hneed : p.stackLo.toNat + errStackNeed ≤ U.sp.toNat)
    (hcred : p.O = [] → errFirstPhys + xPhys Lx ≤ p.b ∧ errFirstCount + xCount Lx ≤ p.n ∧
      errFirstBytes + xBytes Lx ≤ p.t) (lib reason : Nat) :
    ErrCallPre HInv EInv env (putX p Lx (putSec p (B + 0x270#64)) lib reason) U := by
  have h48 := H.h48
  have hpre := H.A b
  refine ⟨?_, ?_, fun e he => List.mem_append_left _ (hpre.2.2.1 e he), fun hO => ?_,
    hpre.2.2.2.2.2.2.1, fun a ha => ?_, ?_, accX_stk H b hacc hsp hneed, fun a ha => ?_⟩
  · have := hacc.2.2.2.1
    simpa [putX, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have := hacc.2.2.2.2.1
    simpa [putX] using this
  · obtain ⟨h1, h2, h3⟩ := hcred hO
    exact ⟨by show errFirstPhys ≤ p.b - xPhys Lx; omega,
      by show errFirstCount ≤ p.n - xCount Lx; omega,
      by show errFirstBytes ≤ p.t - xBytes Lx; omega⟩
  · rcases cs_caller hH H ha with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨inLive_append.2 (Or.inl h1), h2⟩
    · exact Or.inr h
  · rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact H.x30 h
  · change stackBelow p.stackLo U.sp a at ha
    exact H.stkO b a (by
      unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

end

set_option maxHeartbeats 4000000 in
/-- `ERR_put_error(30, 0, r, ...)` from `J` states. -/
theorem reach_putJ {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Lx : Live} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B ([], p.Q) Lx U) (hpc : ∀ b, (U b).pc = errPutAddr)
    {ret : BitVec 64} (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites errPutAddr)
    (hne : errPutAddr ≠ ret)
    (hpub : ∀ i : BitVec 5, i.toNat < 5 → (U false).regs.read i = (U true).regs.read i)
    {r : Nat} (hr : r < 2 ^ 32)
    (h0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 30)
    (h2 : ∀ b, ((U b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 r)
    (hcred : p.O = [] → errFirstPhys + xPhys Lx ≤ p.b ∧ errFirstCount + xCount Lx ≤ p.n ∧
      errFirstBytes + xBytes Lx ≤ p.t)
    (hcont : ∀ (T : Bool → State) (N : Live),
      J HInv EInv env p s B (N, errPush p.Q (errPack 30 r)) Lx T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b a, InRange B 0x270 a ∨ InLive Lx a → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact Nat.le_refl _
  refine reach_call (hErr.put env) (putX p Lx (putSec p (B + 0x270#64)) 30 r) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_) ?_
    (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, errPreX H hH b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; unfold errStackNeed; omega) hcred 30 r, h0 b, h2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), hr,
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide),
      fun i hi h => by have := h.1; omega⟩
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, fun i h => absurd trivial h, fun h => absurd trivial h, lperm,
      lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
    by_cases h5 : 5 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h5, h.symm⟩)
    · exact hpub i (by omega)
  · have pp := fun b => (hpT b).2.2
    have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
      rw [H.spn b]; have := hspB b; omega
    have hnf : ∀ b a, (InRange B 0x270 a ∨ InLive Lx a) →
        ¬ HeapCallFp env (p.L ++ Lx) p.stackLo (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
      intro b a ha
      have hfacts : ¬ InLive p.L a ∧ ¬ InImage a ∧ (env.others a → InRange B 0x270 a)
          ∧ ¬ stackBelow p.stackLo (U b).sp a := by
        rcases ha with hin | ha
        · have ho := H.stkO b a (H.frame hin)
          have hlive := (hH.live _ _ _ _ _ _ _ (H.A b).1).2
          refine ⟨fun ⟨e, he, hine⟩ => ((hlive e he).2 a hine).2.1 ho, H.frameImg a hin,
            fun _ => hin, ?_⟩
          rw [hU.sp b]; unfold stackBelow; unfold InRange at hin; omega
        · have hb := accX_blk hH (hU.acc b) (a := a) (by
            obtain ⟨e, he, hin⟩ := ha; exact ⟨e, by simp [he], hin⟩)
          exact ⟨hb.1, hb.2.2, fun h => absurd h hb.2.1, fun h => hb.2.1 (H.stkO b a (by
            rw [hU.sp b] at h; unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega))⟩
      obtain ⟨hnl, hni, hno, hns⟩ := hfacts
      rintro (⟨hl, ho, -⟩ | h | h | h | h | h)
      · rcases ha with hin | ha
        · exact ho (H.stkO b a (H.frame hin))
        · exact hl (inLive_append.2 (Or.inr ha))
      · exact hni (heapStatic_image h)
      · exact hns h
      · exact hni (errno_image h)
      · exact hni (errStatic_image h)
      · obtain ⟨f, hf, hinf⟩ := h
        exact hnl ⟨f, (H.A b).2.2.1 f hf, hinf⟩
    refine hcont T N (J.afterHeap H hU (fun b => (pp b).1.1) hilT (fun b => (hpT b).2.1)
      (fun b => (pp b).1.2.1) (fun a ha h => hnf false a (Or.inl (by
        unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega))
        (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun b => accX_put hH (H.A b) H.obj (hU.acc b) (hsp b) (pp b) (hpT b).1)
      hlT (putSec_sub (fun a h => cs_stk H (hspB false) h)))
      (fun b => (pp b).1.1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.1.2.2.2.1 i h1 h2)
      (fun b a ha => ((pp b).1.2.1 a (hnf b a ha)).2.2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSum1
/-!
# q798 `EVP_AEAD_CTX_openv`: the iovec length sum (0x1005ab8-0x1005ad8)

```
1005ab8 cbz x2, 1005adc           ; num_iovec == 0
1005abc add x8, x21, #0x10        ; &iovec[0].len
1005ac0 mov x9, #-1               ; SIZE_MAX
1005ac4 mov x10, x24              ; 24 num_iovec
1005ac8 ldr x11, [x8], #0x18
1005acc subs x9, x9, x11
1005ad0 b.lo 1005b60              ; the lengths overflow: TOO_LARGE
1005ad4 subs x10, x10, #0x18
1005ad8 b.ne 1005ac8
```
(ported from `OpenvdSum1`). `GX`: `J` before any call with `RA`. `s1_entry`: from `GX` at
0x1005ab8 either to 0x1005b60 or to 0x1005adc with `sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe exec_bcond_t' exec_bcond_f' )

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem Hyp.iovLenLt (H : Hyp HInv EInv env p s B) {j : Nat} (hj : j < p.iov.length) :
    (p.iov[j]'hj).2.2 < 2 ^ 64 := by
  rw [← (H.iov false j hj).2.2, ← readLe_read64]; exact BitVec.isLt _

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXErr
/-!
# q798 `EVP_AEAD_CTX_openv`: the overflow error (0x1005b60-0x1005b7c)

```
1005b60 adr x3; add x3, x3, #0x280; mov w0, #0x1e; mov w1, wzr; mov w2, #0x75; mov w4, #0x1df
1005b78 bl ERR_put_error          ; ErrOk.put, lib 30, reason 117
1005b7c mov w22, wzr
```
then the cleanup (`tail`). `Hyp.cred`: the queue's first-use credits next to the array's block.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Openvd (ios_lengths ads_lengths)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem xPhys_arr (u : BitVec 64) :
    xPhys (arrLx p u) = ((openvShapeL p).allocs.map mallocPhysCost).sum ∧
    xCount (arrLx p u) = ((openvShapeL p).allocs.map mapCountCost).sum ∧
    xBytes (arrLx p u) = ((openvShapeL p).allocs.map mapByteCost).sum := by
  unfold arrLx openvShapeL openvShape
  split_ifs <;> simp [xPhys, xCount, xBytes, blkU]

/-- The queue's first-use credits next to the array's block. -/
theorem Hyp.cred (H : Hyp HInv EInv env p s B) (u : BitVec 64) :
    p.O = [] → errFirstPhys + xPhys (arrLx p u) ≤ p.b ∧
      errFirstCount + xCount (arrLx p u) ≤ p.n ∧ errFirstBytes + xBytes (arrLx p u) ≤ p.t := by
  intro hO
  obtain ⟨_, _, _, hphys, hcount, hbytes, _⟩ := H.A false
  obtain ⟨e1, e2, e3⟩ := xPhys_arr (p := p) u
  simp only [apiPhys, apiCount, apiBytes, apiFirst, hO, if_true, Nat.one_mul] at hphys hcount hbytes
  rw [e1, e2, e3]
  exact ⟨hphys, hcount, hbytes⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXN
/-!
# q798 `EVP_AEAD_CTX_openv`: `JN`, states in inner functions (`sp = SP ≤ B`)

`JN.step`, `JN.regs`, `JN.stkW` (stack writes in `[SP, B + 0x210)`), `JN.afterHeap` (with the
bytes from `SP` to the entry `sp` kept), `reach_freeNN`: `OPENSSL_free(NULL)` from `JN` states.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}

theorem JN.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : JN HInv EInv env p s B w Lx SP T)
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ b a, A a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, A a → ¬ InRange (B + 0x210#64) 0x60 a) (hAi : ∀ a, A a → ¬ InImage a)
    (hAl : ∀ a, A a → ¬ (CS p (B + 0x270#64)).mem a →
      (T' false).mem.read8 a = (T' true).mem.read8 a)
    (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : JN HInv EInv env p s B w Lx SP T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_wrote (h.il b) (hw b) hAi, fun b => (hsp b).trans (h.sp b),
    fun b => accX_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a (fun h' => ha (hA b a h'))⟩,
        fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩, hos b, htp b⟩,
    fun b => slots_congr (h.slot b) (by have := H.h48; omega)
      (fun a ha => (hw b).rd a (fun h' => hAf a h' ha)),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(hw false).perm, (hw true).perm]; exact lperm a,
      fun a => by rw [(hw false).vm, (hw true).vm]; exact lvm a, fun a ha => ?_,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2⟩
  · rcases cs_pub hi with rfl | rfl
    · exact h30
    · rw [h31, h31]; exact lreg _ hi
  · by_cases hA' : A a
    · exact hAl a hA' ha
    · rw [(hw false).rd a hA', (hw true).rd a hA']; exact lmem a ha

theorem JN.x30 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) :
    (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem JN.envOk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

/-- A stack byte from `SP` to the entry `sp`. -/
theorem Hyp.aboveStk (H : Hyp HInv EInv env p s B) (hlo : p.stackLo.toNat ≤ SP.toNat)
    {a : BitVec 64} (ha : Above B SP a) : stackBelow p.stackLo (B + 0x270#64) a := by
  have := H.h48
  unfold Above at ha; unfold stackBelow
  rw [toNat_add_of_q806x _ 0x270 (by omega)]; omega

/-- `JN` across own steps writing stack bytes in `[SP, B + 0x210)` (any values). -/
theorem JN.stkW (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) (hlo : p.stackLo.toNat ≤ SP.toNat) {T T' : Bool → State}
    (h : JN HInv EInv env p s B w Lx SP T)
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ a, A a → SP.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x210)
    (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : JN HInv EInv env p s B w Lx SP T' := by
  have h48 := H.h48
  have hF : ∀ a, A a → stackBelow p.stackLo (B + 0x270#64) a := fun a ha =>
    H.aboveStk hlo (by have := hA a ha; unfold Above; omega)
  refine h.step hH hErr H hg hw (fun b a ha => Or.inl (Or.inl (by rw [H.sp b]; exact hF a ha)))
    (fun a ha hs => ?_) (fun a ha => (H.stkRw false a (hF a ha)).2)
    (fun a ha hn => absurd (Or.inr (Or.inr (Or.inl (hF a ha)))) hn) hsp hos htp hv hf he h30 h31 hpc
  have := hA a ha
  unfold InRange at hs; rw [toNat_add_of_q806x _ _ (by omega)] at hs; omega

/-- Bytes from `SP` to the entry `sp` are outside an allocator-style call's footprint. -/
theorem notFp_above (H : Hyp HInv EInv env p s B) (hlo : p.stackLo.toNat ≤ SP.toNat)
    {U : State} (hU : U.sp = SP) {L' : Live} {ex : BitVec 64 → Prop} {a : BitVec 64}
    (ha : Above B SP a) (hex : ¬ ex a) : ¬ HeapCallFp env L' p.stackLo U ex a := by
  have hst := H.aboveStk hlo ha
  have ho := H.stkO false a hst
  have hni := (H.stkRw false a hst).2
  rintro (⟨-, h, -⟩ | h | h | h | h)
  · exact h ho
  · exact hni (heapStatic_image h)
  · rw [hU] at h; unfold stackBelow at h; unfold Above at ha; omega
  · exact hni (errno_image h)
  · exact hex h

/-- Input bytes are outside an allocator-style call's footprint. -/
theorem notFp_ins (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {U : State}
    (hsp : U.sp.toNat ≤ B.toNat + 0x270) {L' : Live} (hL : ∀ a, InLive p.L a → InLive L' a)
    {ex : BitVec 64 → Prop} {a : BitVec 64} (ha : ∃ x ∈ (openvShape p).ins, InBuf x a)
    (hex : ¬ ex a) : ¬ HeapCallFp env L' p.stackLo U ex a := by
  obtain ⟨x, hx, hin⟩ := ha
  obtain ⟨hcm, hns, -, -⟩ := H.bufs false (mem_all_of_ins hx) hin
  obtain ⟨hni, -, hoL⟩ := callerMem_facts hH H hcm
  rintro (⟨h1, h2, -⟩ | h | h | h | h)
  · rcases hoL with h | h
    · exact h2 h
    · exact h1 (hL a h)
  · exact hni (heapStatic_image h)
  · apply hns; rw [H.sp false]; unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by have := H.h48; omega)]; omega
  · exact hni (errno_image h)
  · exact hex h

/-- `JN` after an allocator call, the bytes from `SP` to the entry `sp` kept. -/
theorem JN.afterHeap (H : Hyp HInv EInv env p s B) (hSP : SP.toNat ≤ B.toNat)
    (hlo : p.stackLo.toNat ≤ SP.toNat) {U T : Bool → State}
    (hU : JN HInv EInv env p s B w Lx SP U) {w' : Live × List (BitVec 32)} {Lx' L' : Live}
    {ex : BitVec 64 → Prop} {S' : Secrets}
    (habi : ∀ b, AbiReturn (U b) (T b)) (hil : ∀ b, ImageLoaded (T b))
    (hdit : ∀ b, (T b).dit = (U b).dit)
    (hmf : ∀ b, MemFrame (HeapCallFp env L' p.stackLo (U b) ex) (U b) (T b))
    (hex : ∀ a, Above B SP a → ¬ ex a)
    (hacc : ∀ b, AccX HInv EInv env p (openvShapeL p) w' Lx' (s b) (T b))
    (hlow : LowEq S' (T false) (T true)) (hS : Secrets.Sub S' (CS p (B + 0x270#64))) :
    JN HInv EInv env p s B w' Lx' SP T ∧
      ∀ b a, Above B SP a → (T b).mem.read8 a = (U b).mem.read8 a := by
  have h48 := H.h48
  have hk : ∀ b a, Above B SP a → (T b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    ((hmf b a) (notFp_above H hlo (hU.sp b) ha (hex a ha))).2.2
  refine ⟨⟨fun b => ⟨code_of_loaded_q806x (hil b), (habi b).1, (hdit b).trans (hU.good b).2.2⟩, hil,
    fun b => (habi b).2.2.1.trans (hU.sp b), hacc,
    fun b => slots_congr (hU.slot b) (by omega) (fun a ha => hk b a (by
      unfold InRange at ha; rw [toNat_add_of_q806x _ _ (by omega)] at ha; unfold Above; omega)),
    lowEq_mono hS hlow,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩, hk⟩

theorem heapLowN {U : Bool → State} (hU : JN HInv EInv env p s B w Lx SP U)
    (h0 : (U false).regs.read 0#5 = (U true).regs.read 0#5) :
    LowEq (heapSec p (B + 0x270#64)) (U false) (U true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hU.low
  refine ⟨fun i hi => ?_, lvlo, fun i h => absurd trivial h, fun h => absurd trivial h, lperm,
    lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
  by_cases h1 : 1 ≤ i.toNat
  · exact lreg i (fun h => hi ⟨h1, h.symm⟩)
  · have : i = 0#5 := by bv_omega
    subst this; exact h0

end

set_option maxHeartbeats 4000000 in
/-- `OPENSSL_free(NULL)` from `JN` states with no extra block. -/
theorem reach_freeNN {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B)
    (hSP : SP.toNat ≤ B.toNat) (hneed : p.stackLo.toNat + osslStackNeed ≤ SP.toNat)
    (hal : SP.toNat % 16 = 0) {U : Bool → State}
    (hU : JN HInv EInv env p s B w [] SP U) (hpc : ∀ b, (U b).pc = osslFreeAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites osslFreeAddr)
    (hne : osslFreeAddr ≠ ret) (hx0 : ∀ b, (U b).regs.read 0#5 = 0#64)
    (hcont : ∀ T : Bool → State, JN HInv EInv env p s B w [] SP T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b a, Above B SP a → (T b).mem.read8 a = (U b).mem.read8 a) →
      (∀ b a, (∃ x ∈ (openvShape p).ins, InBuf x a) → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s T Q) : Reach k s U Q := by
  have hlo := H.lo
  have h48 := H.h48
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact hSP
  refine reach_call (hOs.free_null env) (hargs p [] w.1 (B + 0x270#64) 0 0) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_)
    (heapLowN hU (by rw [hx0, hx0])) (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => h.1.1.1) (fun T w' hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, osslPre hH H b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; exact hneed) 0 0, hx0 b⟩
  · have pp := fun b => (hpT b).2.2
    have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
      rw [H.spn b]; have := hspB b; omega
    obtain ⟨hJ, hk⟩ := JN.afterHeap H hSP (by unfold osslStackNeed at hneed; omega) hU
      (fun b => (pp b).1.1) hilT (fun b => (hpT b).2.1)
      (fun b => (pp b).1.2.1) (fun a _ h => h)
      (fun b => accX_heap hH hErr (H.A b) H.obj (hU.acc b) (hsp b)
        (by simpa [hargs] using (pp b).1) (by simpa [hargs] using (pp b).2) (hpT b).1)
      hlT (heapSec_sub (fun a h => cs_stk H (hspB false) h))
    exact hcont T hJ (fun b => (pp b).1.1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.1.2.2.2.1 i h1 h2) hk
      (fun b a ha => ((pp b).1.2.1 a (notFp_ins hH H (by have := hspB b; omega)
        (fun a h => by simpa [hargs, inLive_append] using Or.inl h) ha (fun h => h))).2.2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMalloc
/-!
# q798 `EVP_AEAD_CTX_openv`: `OPENSSL_malloc(24 n)` of the heap array from `JN` states

`reach_mallocN`: from `JN` states with no extra block and no queue output, `x0 = 24 n`
(`16 < n`), continuing with the fresh block `blkU p u` (prefix `24 n`) as the extra block, `u`
the same in both runs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (Acc HeapMid objKept_trans readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg
  chk_reg lowEq_mono envOk_kept)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

/-- The array's request against the reserve and the credits. -/
theorem Hyp.mcred (H : Hyp HInv EInv env p s B) (hn : 16 < p.iov.length) :
    24 * p.iov.length + 8 ≤ p.R ∧ mallocPhysCost (24 * p.iov.length + 8) ≤ p.b ∧
      mapCountCost (24 * p.iov.length + 8) ≤ p.n ∧ mapByteCost (24 * p.iov.length + 8) ≤ p.t := by
  obtain ⟨_, _, _, hphys, hcount, hbytes, _, hR, _⟩ := H.A false
  have ha : (openvShapeL p).allocs = [24 * p.iov.length + 8] := by
    simp [openvShapeL, openvShape, hn]
  rw [ha] at hR
  simp only [apiPhys, apiCount, apiBytes, ha, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at hphys hcount hbytes
  exact ⟨hR _ (List.mem_singleton_self _), by omega, by omega, by omega⟩

end

set_option maxHeartbeats 4000000 in
/-- `OPENSSL_malloc(24 n)` from `JN` states. -/
theorem reach_mallocN {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {SP : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B)
    (hSP : SP.toNat ≤ B.toNat) (hneed : p.stackLo.toNat + osslStackNeed ≤ SP.toNat)
    (hal : SP.toNat % 16 = 0) (hn : 16 < p.iov.length) {U : Bool → State}
    (hU : JN HInv EInv env p s B ([], p.Q) [] SP U) (hpc : ∀ b, (U b).pc = osslMallocAddr)
    {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites osslMallocAddr)
    (hne : osslMallocAddr ≠ ret)
    (hx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 (24 * p.iov.length))
    (hcont : ∀ (T : Bool → State) (u : BitVec 64),
      JN HInv EInv env p s B ([], p.Q) [blkU p u] SP T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b a, Above B SP a → (T b).mem.read8 a = (U b).mem.read8 a) →
      (∀ b, (T b).regs.read 0#5 = u) →
      (∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      FreshBlock env.others p.L (T false).mem (u - 8#64) (24 * p.iov.length + 8) →
      (∀ b a, (∃ x ∈ (openvShape p).ins, InBuf x a) → (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s T Q) : Reach k s U Q := by
  have hlo := H.lo
  have h48 := H.h48
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hspB : ∀ b, (U b).sp.toNat ≤ B.toNat := fun b => by rw [hU.sp b]; exact hSP
  obtain ⟨hR, hb, hc, ht⟩ := H.mcred hn
  refine reach_call (hOs.malloc env) (hargs p [] [] (B + 0x270#64) (24 * p.iov.length) 0) hpc
    (fun b => (hU.good b).2.1) hU.il
    (fun b => nostop b (hpc b) (hx30 b) hne (hU.good b).2.1) (fun b => ?_)
    (heapLowN hU (by rw [hx0, hx0])) (fun b => by rw [hU.sp b, H.spn b]; omega)
    (fun b w s' h => h.1.1.1) (fun T w' hcs hilT hlT hpT => ?_)
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, osslPre hH H b (hU.acc b) (hspB b)
        (by rw [hU.sp b]; exact hneed) _ 0, hx0 b, ?_⟩
    simp only [hargs, xPhys, xCount, xBytes, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst,
      List.map_nil, List.sum_nil, if_true, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact ⟨by omega, hR, hb, hc, ht⟩
  · have pp := fun b => (hpT b).2.2
    have hsp : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
      rw [H.spn b]; have := hspB b; omega
    have hu : (T false).regs.read 0#5 = (T true).regs.read 0#5 :=
      hlT.1 0#5 (by
        rintro (⟨h1, -⟩ | ⟨-, h⟩)
        · exact absurd h1 (by decide)
        · exact h rfl)
    have hpost : ∀ b, HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) (U b) (T b) :=
      fun b => by simpa [hargs] using (pp b).1
    have hfr : ∀ b, FreshBlock env.others p.L (T b).mem ((T b).regs.read 0 - 8#64)
        (24 * p.iov.length + 8) := fun b => by simpa [hargs] using (pp b).2.1
    have hpf : ∀ b, readLe (T b).mem ((T b).regs.read 0 - 8#64) 8 = 24 * p.iov.length :=
      fun b => by simpa [hargs] using (pp b).2.2.1
    have hHI : ∀ b, HInv env (p.L ++ [((T b).regs.read 0 - 8#64, 24 * p.iov.length + 8)]) p.R
        (p.b - mallocPhysCost (24 * p.iov.length + 8)) (p.n - mapCountCost (24 * p.iov.length + 8))
        (p.t - mapByteCost (24 * p.iov.length + 8)) (T b) := fun b => by
      simpa [hargs, xPhys, xCount, xBytes, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst]
        using (pp b).2.2.2
    have e0 : ∀ b, (T b).regs.read 0 = (T false).regs.read 0#5 := fun b => by
      cases b
      · rfl
      · exact hu.symm
    obtain ⟨hJ, hk⟩ := JN.afterHeap (w' := ([], p.Q)) (Lx' := [blkU p ((T false).regs.read 0#5)])
      H hSP (by unfold osslStackNeed at hneed; omega) hU
      (fun b => (hpost b).1) hilT (fun b => (hpT b).2.1)
      (fun b => (hpost b).2.1) (fun a _ h => h)
      (fun b => by
        have := accX_malloc hH hErr (H.A b) H.obj (hU.acc b) (hsp b) (hpost b) (hfr b) (hHI b)
          (hpT b).1
        rw [e0 b] at this; exact this)
      hlT (heapSec_sub (fun a h => cs_stk H (hspB false) h))
    exact hcont T _ hJ (fun b => (hpost b).1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (hpost b).1.2.2.2.1 i h1 h2) hk (fun b => (e0 b))
      (fun b => by rw [← e0 b]; exact hpf b) (hfr false)
      (fun b a ha => ((hpost b).2.1 a (notFp_ins hH H (by have := hspB b; omega)
        (fun a h => h) ha (fun h => h))).2.2)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSet
/-!
# q798 `EVP_AEAD_CTX_openv`: the setup (0x1005bd8-0x1005c38)

```
1005bd8 ldr x9, [x0]              ; ctx->aead
1005bdc ldr x8, [x9, #0x20]       ; aead->openv: NULL for both AEADs
1005be0 cbz x8, 1005c00
1005c00 ldrb w8, [x0, #0x238]     ; ctx->tag_len (1 ≤ tagLen)
1005c04 cbz w8, 1005cfc
1005c08 ldr x8, [x9, #0x30]       ; aead->openv_detached
1005c0c cbz x8, 1005cfc
1005c10 mov x28, x0; add x0, sp, #0x70; mov x1, x21; mov x2, x20; mov x23, x4; mov x26, x7
1005c28 mov x22, x5; mov x25, x6
1005c30 stp xzr, xzr, [sp, #0x70]; strb wzr, [sp, #0x200]
1005c38 bl MaybeInplaceArray::CopyFrom
```
`RB`: the callee-saved registers from here on. `setup`: from `GX` at 0x1005bd8 to the entry of
`CopyFrom` with the empty array.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg chk_reg)
open Q798.Openvd (openv_slot glueOpenAddr_ne)

/-- `aead->openv` of both static `EVP_AEAD`s: NULL. -/
theorem openvNull_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 0x20#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i = 0#64 := by
  cases ae
  · exact ⟨0x340, by omega, by decide, by decide⟩
  · exact ⟨0x388, by omega, by decide, by decide⟩

theorem RB.congr {p : ApiArgs} {X X' : Bool → State} (h : RB p X)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (X' b).regs.read i = (X b).regs.read i) :
    RB p X' :=
  ⟨fun b => (hr b _ (by decide) (by decide)).trans (h.r19 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r20 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r21 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r22 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r23 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r24 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r25 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r26 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r28 b)⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}

/-- Bytes of the context object stay read-write. -/
theorem JN.ctxRw (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) {o n : Nat} (h : o + n ≤ ctxSize) :
    RwN (T b).mem (p.q + BitVec.ofNat 64 o) n := by
  obtain ⟨c, hc, -, -, -⟩ := H.cinv false
  have h0 := hc.1
  have hb := hc.2.1
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha : CtxObj p.q (p.q + BitVec.ofNat 64 (o + i)) := ctxObj_add h0 hb (by omega)
  have hcm : CallerMem env p.L p.O (p.q + BitVec.ofNat 64 (o + i)) :=
    cs_caller hH H (Or.inr (Or.inr (Or.inr (Or.inl ha))))
  have hk := (hT.acc b).1.2.1 _ (by
    rcases (callerMem_facts hH H hcm).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)
  exact isRw_of_kept hk.1 hk.2 (obj_rw hH (H.A b) H.obj h0 hb (o + i) (by omega))

/-- Bytes of the context object keep their entry values. -/
theorem JN.ctxRd (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) {o : Nat} (h : o < ctxSize) :
    (T b).mem.read8 (p.q + BitVec.ofNat 64 o) = (s b).mem.read8 (p.q + BitVec.ofNat 64 o) := by
  obtain ⟨c, hc, -, -, -⟩ := H.cinv false
  exact (hT.acc b).2.2.2.2.2.1 _ (ctxObj_add hc.1 hc.2.1 h)

theorem JN.ctx64 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) :
    (T b).mem.read64 p.q = aeadAddr p.ae := by
  obtain ⟨c, hc, -, -, -⟩ := H.cinv false
  rw [read64_congr (P := CtxObj p.q) (fun a ha => (hT.acc b).2.2.2.2.2.1 a ha) p.q
    (fun i hi => by
      have := ctxObj_add hc.1 hc.2.1 (i := i) (by unfold ctxSize; omega)
      exact this)]
  obtain ⟨c', hc'⟩ := H.ctx b
  rw [read64_ctx hc'.1]
  unfold aeadWord; rw [H.z]; rfl

theorem JN.tagByte (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) :
    ((T b).mem.read8 (p.q + 0x238#64)).toNat = p.tagLen := by
  have e := hT.ctxRd H b (o := 568) (by unfold ctxSize; omega)
  rw [show p.q + 0x238#64 = p.q + BitVec.ofNat 64 568 from rfl, e]
  obtain ⟨c, hc, -, htl, hz⟩ := H.cinv b
  obtain ⟨-, -, -, hl⟩ := hc
  obtain ⟨-, -, e3, -⟩ := hl hz
  rw [← htl]; exact e3

theorem Hyp.tl16 (H : Hyp HInv EInv env p s B) : p.tagLen ≤ 16 := by
  obtain ⟨c, hc, -, htl, hz⟩ := H.cinv false
  obtain ⟨-, -, -, hl⟩ := hc
  obtain ⟨-, -, -, e4⟩ := hl hz
  rw [← htl]; exact e4.1

end

set_option maxHeartbeats 16000000 in
/-- 0x1005bd8: the setup, to the entry of `CopyFrom` (0x1005de4) with the empty array. -/
theorem setup {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005bd8#64) (h7 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length)
    (hcont : ∀ U : Bool → State, J HInv EInv env p s B ([], p.Q) [] U → RB p U →
      (∀ b, (U b).pc = 0x1005de4#64) → (∀ b, (U b).regs.read 30#5 = 0x1005c3c#64) →
      (∀ b, (U b).regs.read 0#5 = B + 0x70#64) → (∀ b, (U b).regs.read 1#5 = p.iovAt) →
      (∀ b, (U b).regs.read 2#5 = len64 p.iov.length) →
      (∀ b, (U b).mem.read64 (B + 0x70#64) = 0#64) →
      (∀ b, (U b).mem.read64 (B + 0x78#64) = 0#64) →
      (∀ b, (U b).mem.read8 (B + 0x200#64) = 0#8) →
      (∀ b, Wrote (InRange B 0x270) (s b).mem (U b).mem) → Reach k s U Q) :
    Reach k s X Q := by
  have hal := H.al
  have h48 := H.h48
  have htl := H.tl1
  have ht16 := H.tl16
  have ilX : ∀ b, ImageLoaded (X b) := hG.j.il
  -- ldr x9, [x0]
  refine stepLdr 0x1005bd8#64 0x4bd8 .W64 .X64 9#5 (.Offset (.gpr 0#5) 0#64) p.q
    (fun _ => aeadAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl hG.j.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), hG.ra.r0 b, BitVec.add_zero]) (fun b => ?_)
    (fun b => by simp only [ldVal, Mem.readSized]; exact hG.j.ctx64 H b) ?_
  · have := hG.j.ctxRw hH H b (o := 0) (n := 8) (by unfold ctxSize; omega)
    rwa [BitVec.add_zero] at this
  -- ldr x8, [x9, #0x20]
  obtain ⟨ni, hni, hna, hnv⟩ := openvNull_slot p.ae
  refine stepLdrR' 0x1005bdc#64 0x4bdc .W64 .X64 8#5 (.Offset (.gpr 9#5) 0x20#64)
    (aeadAddr p.ae + 0x20#64) (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hG.j.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl), rd_same]) (fun b => ?_) (fun b => ?_) ?_
  · rw [hna]; exact rodata_canRead (ilX b) ni 8 hni
  · simp only [ldVal, Mem.readSized]
    rw [hna, rodata_read64 (ilX b) ni hni, hnv]
  -- cbz x8 (taken)
  refine stepA_q806x 0x1005be0#64 0x4be0 (.cbz .W64 false (.gpr 8#5) 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => Q798.Sealv.exec_cbz_z' _ _ _ rfl (by rw [rd_same])) ?_
  -- ldrb w8, [x0, #0x238]
  refine stepLdr 0x1005c00#64 0x4c00 .W32 .B8 8#5 (.Offset (.gpr 0#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 p.tagLen) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hG.j.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · rw [ea_reg (by rfl)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hG.ra.r0 b]
  · exact hG.j.ctxRw hH H b (o := 568) (n := 1) (by unfold ctxSize; omega)
  · exact ldrb_valX _ _ _ (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
      exact hG.j.tagByte H b)
  -- cbz w8 (not taken)
  refine stepA_q806x 0x1005c04#64 0x4c04 (.cbz .W32 false (.gpr 8#5) 0xf8#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cbz32X _ _ _ rfl, rd_same, if_neg]
    intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_setWidth] at this
    omega
  -- ldr x8, [x9, #0x30]
  obtain ⟨si, hsi, hsa, hsv⟩ := openv_slot p.ae
  refine stepLdrR' 0x1005c08#64 0x4c08 .W64 .X64 8#5 (.Offset (.gpr 9#5) 0x30#64)
    (aeadAddr p.ae + 0x30#64) (fun _ => glueOpenAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hG.j.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · rw [ea_reg (by rfl)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · rw [hsa]; exact rodata_canRead (ilX b) si 8 hsi
  · simp only [ldVal, Mem.readSized]
    rw [hsa, rodata_read64 (ilX b) si hsi, hsv]
  -- cbz x8 (not taken)
  refine stepA_q806x 0x1005c0c#64 0x4c0c (.cbz .W64 false (.gpr 8#5) 0xf0#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cbz_nz' _ _ _ rfl (by rw [rd_same]; exact glueOpenAddr_ne p.ae)) ?_
  -- the moves
  refine stepA_q806x 0x1005c10#64 0x4c10 (.logicalShift .W64 .ORR (.gpr 28#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 28#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c14#64 0x4c14 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x070#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.sp + (0x070#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005c18#64 0x4c18 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c1c#64 0x4c1c (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c20#64 0x4c20 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c24#64 0x4c24 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 7#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 26#5 (t.regs.read 7#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c28#64 0x4c28 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005c2c#64 0x4c2c (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 25#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.j.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine reach_named fun X1 hX1 => ?_
  have hJ1 : J HInv EInv env p s B ([], p.Q) [] X1 := by
    subst hX1
    exact hG.j.regs hH hErr H (fun b => hG.j.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hG.j.x30 H)
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]) rfl
  have p1 : ∀ b, (X1 b).pc = 0x1005c30#64 := fun b => by subst hX1; rfl
  have s1 : ∀ b, (X1 b).sp = B := hJ1.sp
  have m1 : ∀ b, (X1 b).mem = (X b).mem := fun b => by subst hX1; rfl
  have rb1 : RB p X1 := by
    subst hX1
    refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_⟩ <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    · exact hG.ra.r19 b
    · exact hG.ra.r20 b
    · exact hG.ra.r21 b
    · exact hG.ra.r5 b
    · exact hG.ra.r4 b
    · exact hG.ra.r24 b
    · exact hG.ra.r6 b
    · exact h7 b
    · exact hG.ra.r0 b
  have r0 : ∀ b, (X1 b).regs.read 0#5 = B + 0x70#64 := fun b => by
    subst hX1; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [hG.j.sp b]; rfl
  have r1 : ∀ b, (X1 b).regs.read 1#5 = p.iovAt := fun b => by
    subst hX1; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hG.ra.r21 b
  have r2 : ∀ b, (X1 b).regs.read 2#5 = len64 p.iov.length := fun b => by
    subst hX1; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact hG.ra.r20 b
  -- stp xzr, xzr, [sp, #0x70]
  have hx70 : (B + 0x70#64).toNat = B.toNat + 0x70 := toNat_add_of_q806x _ _ (by omega)
  have e78 : B + 0x70#64 + 8#64 = B + BitVec.ofNat 64 0x78 := by rw [BitVec.add_assoc]; rfl
  have rw70 : ∀ b, RwN (X1 b).mem (B + 0x70#64) 8 := fun b => hJ1.rwF H b 0x70 8 (by omega)
  have rw78 : ∀ b, RwN (X1 b).mem (B + 0x70#64 + 8#64) 8 := fun b => by
    rw [e78]; exact hJ1.rwF H b 0x78 8 (by omega)
  refine stepStp_q806x 0x1005c30#64 0x4c30 .xzr .xzr (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun _ => 0#64) (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) hJ1.good p1
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (s1 b) hal _)
    (fun b => ea_sp (s1 b) _) rw70 rw78 (fun b => rfl) (fun b => rfl) ?_
  refine reach_named fun X2 hX2 => ?_
  have inF2 : ∀ o n, o + n ≤ 0x210 → InSet (InRange B 0x210) (B + BitVec.ofNat 64 o) n := by
    intro o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hA2 : ∀ a, InRange B 0x210 a → InRange B 0x210 a := fun a h => h
  have w2 : ∀ b, Wrote (InRange B 0x210) (X1 b).mem (X2 b).mem := fun b => by
    subst hX2
    refine ((Wrote.refl_q806x _ _).then64_q806x _ (inF2 0x70 8 (by omega)) (rw70 b)).then64_q806x _
      (by rw [e78]; exact inF2 0x78 8 (by omega)) (rw78 b)
  have hJ2 : J HInv EInv env p s B ([], p.Q) [] X2 := by
    refine hJ1.frameW hH hErr H (fun b => ?_) w2 hA2 (fun b => by subst hX2; rfl)
      (fun b => by subst hX2; rfl) (fun b => by subst hX2; rfl) (fun b => by subst hX2; rfl)
      (fun b => by subst hX2; rfl) (fun b => by subst hX2; rfl) (by subst hX2; exact hJ1.x30 H)
      (fun b => by subst hX2; rfl) (by subst hX2; rfl)
    have hgb := hJ1.good b
    refine ⟨code_wrote_q806x hgb.1 (w2 b) (fun a ha => H.frameImg a ?_), by subst hX2; exact hgb.2.1,
      by subst hX2; exact hgb.2.2⟩
    unfold InRange at ha ⊢; omega
  have p2 : ∀ b, (X2 b).pc = 0x1005c34#64 := fun b => by subst hX2; rfl
  have r2a : ∀ b (i : BitVec 5), (X2 b).regs.read i = (X1 b).regs.read i := fun b i => by
    subst hX2; rfl
  have a08 : Apart (B + 0x70#64) 8 (B + 0x70#64 + 8#64) 8 :=
    apart_of_lt (by omega) (by rw [toNat_add_of_q806x _ 8 (by omega)]; omega)
      (Or.inl (by rw [toNat_add_of_q806x _ 8 (by omega)]; omega))
  have m70 : ∀ b, (X2 b).mem.read64 (B + 0x70#64) = 0#64 := fun b => by
    subst hX2; dsimp only; rw [read64_write64_apart _ _ _ _ a08, read64_write64_same]
  have m78 : ∀ b, (X2 b).mem.read64 (B + 0x78#64) = 0#64 := fun b => by
    subst hX2; dsimp only
    rw [show B + 0x78#64 = B + 0x70#64 + 8#64 by rw [BitVec.add_assoc]; rfl, read64_write64_same]
  -- strb wzr, [sp, #0x200]
  refine stepStr_q806x 0x1005c34#64 0x4c34 .B8 .xzr (.Offset .sp 0x200#64) (B + 0x200#64)
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) hJ2.good p2
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hJ2.sp b) hal _)
    (fun b => ea_sp (hJ2.sp b) _) (fun b => hJ2.rwF H b 0x200 1 (by omega)) (fun b => rfl) ?_
  refine reach_named fun X3 hX3 => ?_
  have hA3 : ∀ a, InRange (B + 0x200#64) 1 a → InRange B 0x210 a := by
    intro a ha; unfold InRange at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
  have w3 : ∀ b, Wrote (InRange (B + 0x200#64) 1) (X2 b).mem (X3 b).mem := fun b => by
    subst hX3
    exact Wrote.w8 _ (by unfold InRange; omega) (by
      have := hJ2.rwF H b 0x200 1 (by omega) 0 (by omega); rwa [BitVec.add_zero] at this)
  have hJ3 : J HInv EInv env p s B ([], p.Q) [] X3 := by
    refine hJ2.frameW hH hErr H (fun b => ?_) w3 hA3 (fun b => by subst hX3; rfl)
      (fun b => by subst hX3; rfl) (fun b => by subst hX3; rfl) (fun b => by subst hX3; rfl)
      (fun b => by subst hX3; rfl) (fun b => by subst hX3; rfl) (by subst hX3; exact hJ2.x30 H)
      (fun b => by subst hX3; rfl) (by subst hX3; rfl)
    have hgb := hJ2.good b
    refine ⟨code_wrote_q806x hgb.1 (w3 b) (fun a ha => H.frameImg a ?_), by subst hX3; exact hgb.2.1,
      by subst hX3; exact hgb.2.2⟩
    have := hA3 a ha; unfold InRange at this ⊢; omega
  have p3 : ∀ b, (X3 b).pc = 0x1005c38#64 := fun b => by subst hX3; rfl
  have r3a : ∀ b (i : BitVec 5), (X3 b).regs.read i = (X1 b).regs.read i := fun b i => by
    subst hX3; exact r2a b i
  have n70 : ∀ b a, ¬ InRange (B + 0x200#64) 1 a → (X3 b).mem.read8 a = (X2 b).mem.read8 a :=
    fun b a ha => (w3 b).rd a ha
  have m3 : ∀ b, (X3 b).mem.read8 (B + 0x200#64) = 0#8 := fun b => by
    subst hX3; dsimp only; simp only [Mem.writeSized]; rw [read8_write8, if_pos rfl]; rfl
  have k3 : ∀ b (o : Nat), o + 8 ≤ 0x200 →
      (X3 b).mem.read64 (B + BitVec.ofNat 64 o) = (X2 b).mem.read64 (B + BitVec.ofNat 64 o) :=
    fun b o ho => read64_congr (P := fun a => ¬ InRange (B + 0x200#64) 1 a) (n70 b) _
      (fun i hi => by
        unfold InRange; rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of_q806x _ _ (by omega),
          toNat_add_of_q806x _ _ (by simp; omega)]; simp; omega)
  -- bl CopyFrom
  refine stepA_q806x 0x1005c38#64 0x4c38 (.bl 0x1ac#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1ac#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hJ3.good p3
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (X3 b).pc + 4#64 = 0x1005c3c#64 := fun b => by rw [p3 b]; rfl
  have rr : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X3 b).regs.write 30#5 ((X3 b).pc + 4#64)).read i = (X1 b).regs.read i := fun b i hi => by
    rw [rd_ne _ _ _ _ hi]; exact r3a b i
  refine hcont _ (hJ3.regs hH hErr H (fun b => hJ3.good b) (fun b => rfl) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
      (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
      (by simp only [p3]))
    (rb1.congr (fun b i h1 h2 => rr b i (by rintro rfl; simp at h2)))
    (fun b => by show (X3 b).pc + 0x1ac#64 = _; rw [p3 b]; rfl)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => (rr b _ (by decide)).trans (r0 b)) (fun b => (rr b _ (by decide)).trans (r1 b))
    (fun b => (rr b _ (by decide)).trans (r2 b))
    (fun b => by
      show (X3 b).mem.read64 (B + BitVec.ofNat 64 0x70) = _
      rw [k3 b 0x70 (by omega)]; exact m70 b)
    (fun b => by
      show (X3 b).mem.read64 (B + BitVec.ofNat 64 0x78) = _
      rw [k3 b 0x78 (by omega)]; exact m78 b)
    (fun b => m3 b)
    (fun b => by
      have i3 : ∀ a, InRange (B + 0x200#64) 1 a → InRange B 0x270 a := fun a ha => by
        have := hA3 a ha; unfold InRange at this ⊢; omega
      have i2 : ∀ a, InRange B 0x210 a → InRange B 0x270 a := fun a ha => by
        unfold InRange at ha ⊢; omega
      have f1 : Wrote (InRange B 0x270) (s b).mem (X1 b).mem := by rw [m1 b]; exact hG.fw b
      exact (f1.trans (wroteMono (w2 b) i2)).trans (wroteMono (w3 b) i3))

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXK
/-!
# q798 `EVP_AEAD_CTX_openv`: a stepping kit for `JN` states

`JN.gen`: `JN` across own steps that may move `sp` (to a new `SP'`) and write the vector
registers outside `v8`-`v15`. The `j*` lemmas: one instruction from `JN` states, continuing from
a named state with its registers, memory and `pc` described.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}

/-- `JN` across own steps: writes `A`, a new `sp`, vector registers outside `v8`-`v15`. -/
theorem JN.gen (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : JN HInv EInv env p s B w Lx SP T)
    {SP' : BitVec 64}
    {A : BitVec 64 → Prop} (hg : Good T') (hw : ∀ b, Wrote A (T b).mem (T' b).mem)
    (hA : ∀ b a, A a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, A a → ¬ InRange (B + 0x210#64) 0x60 a) (hAi : ∀ a, A a → ¬ InImage a)
    (hAl : ∀ a, A a → ¬ (CS p (B + 0x270#64)).mem a →
      (T' false).mem.read8 a = (T' true).mem.read8 a)
    (hsp : ∀ b, (T' b).sp = SP')
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 → (T' b).vregs.read i = (T b).vregs.read i)
    (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : JN HInv EInv env p s B w Lx SP' T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_wrote (h.il b) (hw b) hAi, hsp,
    fun b => accX_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(hw b).perm a, (hw b).vm a, (hw b).rd a (fun h' => ha (hA b a h'))⟩,
        fun a _ => ⟨(hw b).perm a, (hw b).vm a⟩, hos b, htp b⟩,
    fun b => slots_congr (h.slot b) (by have := H.h48; omega)
      (fun a ha => (hw b).rd a (fun h' => hAf a h' ha)),
    ⟨fun i hi => ?_, fun i hi => ?_,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(hw false).perm, (hw true).perm]; exact lperm a,
      fun a => by rw [(hw false).vm, (hw true).vm]; exact lvm a, fun a ha => ?_,
      by rw [hsp, hsp], hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b i h1 h2]; exact h.vlo b i h1 h2⟩
  · rcases cs_pub hi with rfl | rfl
    · exact h30
    · rw [h31, h31]; exact lreg _ hi
  · have h815 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := by
      by_contra hc; exact hi (Or.inr hc)
    rw [hv false i h815.1 h815.2, hv true i h815.1 h815.2]; exact lvlo i hi
  · by_cases hA' : A a
    · exact hAl a hA' ha
    · rw [(hw false).rd a hA', (hw true).rd a hA']; exact lmem a ha

/-- `JN.gen` without memory writes. -/
theorem JN.genR (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State} (h : JN HInv EInv env p s B w Lx SP T)
    {SP' : BitVec 64} (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem)
    (hsp : ∀ b, (T' b).sp = SP')
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 → (T' b).vregs.read i = (T b).vregs.read i)
    (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : JN HInv EInv env p s B w Lx SP' T' :=
  h.gen hH hErr H (A := fun _ => False) hg
    (fun b => ⟨fun x => by rw [hm b], fun x => by rw [hm b], fun x _ => by rw [hm b]⟩)
    (fun _ _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    hsp hos htp hv hf he h30 h31 hpc

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXK2
/-!
# q798 `EVP_AEAD_CTX_openv`: one-instruction steps from `JN` states

Each `j*` lemma steps one instruction from `JN` states at `sp = SP` and continues from a named
state `U` (again `JN`) with its `pc`, registers and memory described.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}
  {Q : (Bool → State) → Prop}

/-- Stack bytes from `SP` to the entry `sp` are read-write. -/
theorem JN.rwStk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (hlo : p.stackLo.toNat ≤ SP.toNat) (b : Bool)
    {ea : BitVec 64} {n : Nat} (h1 : SP.toNat ≤ ea.toNat) (h2 : ea.toNat + n ≤ B.toNat + 0x270) :
    RwN (T b).mem ea n := by
  have h48 := H.h48
  intro i hi
  have hst := H.aboveStk hlo (a := ea + BitVec.ofNat 64 i) (by
    unfold Above; rw [toNat_add_of_q806x _ _ (by omega)]; omega)
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hst))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hst).1

/-- A register/flags/`pc` instruction. -/
theorem jGen (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (R : Bool → RegFile) (P : Bool → PState) (npc : BitVec 64)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := R b, pstate := P b, pc := npc })
    (h30 : (R false).read 30#5 = (R true).read 30#5)
    (h31 : ∀ b, (R b).read 31#5 = (T b).regs.read 31#5)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pc = npc) →
      (∀ b, (U b).regs = R b) → (∀ b, (U b).pstate = P b) → (∀ b, (U b).mem = (T b).mem) →
      Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  refine stepA_q806x pcv o i (fun b t => { t with regs := R b, pstate := P b, pc := npc }) hdec ha ho h4
    hi hcov hbase hT.good hpc hra hx ?_ hm
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl) h30 h31 rfl

/-- `ldr` (any width) from read-write memory, the same address in both runs. -/
theorem jLdr (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (wd : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr wd sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false) (hd30 : d ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, ldVal wd ((T b).mem.readSized sz false ea) = v b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write d (v b)) → (∀ b, (U b).mem = (T b).mem) →
      Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31 : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  refine stepLdr pcv o wd sz d addr ea v hdec ha ho h4 hd hT.good hpc hra hal hea hr hv ?_ hm
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hd30)]; exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => rd_ne _ _ _ _ h31) rfl

/-- `ldr` (any width) from readable memory. -/
theorem jLdrR (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (wd : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr wd sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false) (hd30 : d ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal wd ((T b).mem.readSized sz false ea) = v b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write d (v b)) → (∀ b, (U b).mem = (T b).mem) →
      Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31 : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  refine stepLdrR' pcv o wd sz d addr ea v hdec ha ho h4 hd hT.good hpc hra hal hea hr hv ?_ hm
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hd30)]; exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => rd_ne _ _ _ _ h31) rfl

/-- `ldp` of two doublewords from read-write memory. -/
theorem jLdp (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd1 : (d1 == 31#5) = false)
    (hd2 : (d2 == 31#5) = false) (hd1' : d1 ≠ 30#5) (hd2' : d2 ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr1 : ∀ b, RwN (T b).mem ea 8) (hr2 : ∀ b, RwN (T b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (T b).mem.read64 ea = v1 b) (hv2 : ∀ b, (T b).mem.read64 (ea + 8#64) = v2 b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = ((T b).regs.write d1 (v1 b)).write d2 (v2 b)) →
      (∀ b, (U b).mem = (T b).mem) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31 : (31#5 : BitVec 5) ≠ d1 := fun e => by subst e; simp at hd1
  have h31' : (31#5 : BitVec 5) ≠ d2 := fun e => by subst e; simp at hd2
  refine stepLdp pcv o d1 d2 addr ea v1 v2 hdec ha ho h4 hd1 hd2 hT.good hpc hra hal hea hr1 hr2
    hv1 hv2 ?_ hm
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hd1'), rd_ne _ _ _ _ (Ne.symm hd2')]
        exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => (rd_ne _ _ _ _ h31').trans (rd_ne _ _ _ _ h31)) rfl

/-- `str` of a doubleword or a byte into the stack from `SP` up to the saved registers. -/
theorem jStrS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (hlo : p.stackLo.toNat ≤ SP.toNat)
    (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (hsz : sz = .X64 ∨ sz = .B8) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (he1 : SP.toNat ≤ ea.toNat) (he2 : ea.toNat + sz.bytes ≤ B.toNat + 0x210)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs) →
      (∀ b, (U b).mem = (T b).mem.writeSized sz ea (v b)) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h48 := H.h48
  have hrw : ∀ b, RwN (T b).mem ea sz.bytes := fun b => hT.rwStk H hlo b he1 (by omega)
  refine stepStr_q806x pcv o sz rt addr ea v hdec ha ho h4 hT.good hpc hra hal hea hrw hv ?_ hm
  refine reach_named fun U hU => ?_
  have hA : ∀ a, InRange ea sz.bytes a → SP.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x210 := by
    intro a h; unfold InRange at h; omega
  have hw : ∀ b, Wrote (InRange ea sz.bytes) (T b).mem (U b).mem := fun b => by
    subst hU
    rcases hsz with rfl | rfl
    · exact Wrote.w64 _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; simp [MemWidth.bytes] at he2 ⊢; omega)
        (hrw b)
    · simp only [Mem.writeSized]
      exact Wrote.w8 _ (by unfold InRange; simp [MemWidth.bytes]) (by
        have := hrw b 0 (by simp [MemWidth.bytes]); rwa [BitVec.add_zero] at this)
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  refine hT.stkW hH hErr H hlo (fun b => ⟨code_wrote_q806x (hT.good b).1 (hw b) (fun a ha => ?_),
      by subst hU; exact (hT.good b).2.1, by subst hU; exact (hT.good b).2.2⟩) hw hA
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (by subst hU; exact hT.x30 H) (fun b => by subst hU; rfl) (by subst hU; rfl)
  exact (H.stkRw false a (H.aboveStk hlo (by have := hA a ha; unfold Above; omega))).2

/-- `stp` of two doublewords into the stack from `SP` up to the saved registers. -/
theorem jStpS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (hlo : p.stackLo.toNat ≤ SP.toNat)
    (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (he1 : SP.toNat ≤ ea.toNat) (he2 : ea.toNat + 16 ≤ B.toNat + 0x210)
    (hv1 : ∀ b, (T b).readReg64 r1 = v1 b) (hv2 : ∀ b, (T b).readReg64 r2 = v2 b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs) →
      (∀ b, (U b).mem = ((T b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b)) →
      Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h48 := H.h48
  have e8 : (ea + 8#64).toNat = ea.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have hrw1 : ∀ b, RwN (T b).mem ea 8 := fun b => hT.rwStk H hlo b he1 (by omega)
  have hrw2 : ∀ b, RwN (T b).mem (ea + 8#64) 8 := fun b => hT.rwStk H hlo b (by omega) (by omega)
  refine stepStp_q806x pcv o r1 r2 addr ea v1 v2 hdec ha ho h4 hT.good hpc hra hal hea hrw1 hrw2 hv1 hv2
    ?_ hm
  refine reach_named fun U hU => ?_
  have hA : ∀ a, InRange ea 16 a → SP.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x210 := by
    intro a h; unfold InRange at h; omega
  have hw : ∀ b, Wrote (InRange ea 16) (T b).mem (U b).mem := fun b => by
    subst hU
    exact ((Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega) (hrw1 b)).then64_q806x _
      (fun i hi => by unfold InRange; rw [toNat_add_of_q806x _ _ (by omega), e8]; omega) (hrw2 b)
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  refine hT.stkW hH hErr H hlo (fun b => ⟨code_wrote_q806x (hT.good b).1 (hw b) (fun a ha => ?_),
      by subst hU; exact (hT.good b).2.1, by subst hU; exact (hT.good b).2.2⟩) hw hA
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (by subst hU; exact hT.x30 H) (fun b => by subst hU; rfl) (by subst hU; rfl)
  exact (H.stkRw false a (H.aboveStk hlo (by have := hA a ha; unfold Above; omega))).2

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXK3
/-!
# q798 `EVP_AEAD_CTX_openv`: frame pushes/pops of inner functions, post-index loads

`jStpPre` (`stp x29, x30, [sp, #-d]!`), `jLdpPost` (`ldp x29, x30, [sp], #d`), `jLdrPost`
(`ldr x_d, [x_n], #off`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}

/-- Stack bytes from `stackLo` to the entry `sp` are read-write. -/
theorem JN.rwStk' (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool)
    {ea : BitVec 64} {n : Nat} (h1 : p.stackLo.toNat ≤ ea.toNat) (h2 : ea.toNat + n ≤ B.toNat + 0x270) :
    RwN (T b).mem ea n := by
  have h48 := H.h48
  intro i hi
  have hst : stackBelow p.stackLo (B + 0x270#64) (ea + BitVec.ofNat 64 i) := by
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ 0x270 (by omega)]; omega
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hst))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hst).1

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}
  {Q : (Bool → State) → Prop}

/-- `stp r1, r2, [sp, #off]!`: the frame of an inner function, `sp` from `SP` to `SP'`. -/
theorem jStpPre (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off SP' : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hSP' : SP + off = SP') (hal : SP.toNat % 16 = 0)
    (hlo : p.stackLo.toNat ≤ SP'.toNat) (hle : SP'.toNat + 16 ≤ SP.toNat)
    (hSP : SP.toNat ≤ B.toNat)
    (hv1 : ∀ b, (T b).readReg64 r1 = v1 b) (hv2 : ∀ b, (T b).readReg64 r2 = v2 b)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP' U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs) →
      (∀ b, (U b).mem = ((T b).mem.write64 SP' (v1 b)).write64 (SP' + 8#64) (v2 b)) →
      Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h48 := H.h48
  have e8 : (SP' + 8#64).toNat = SP'.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have hrw1 : ∀ b, RwN (T b).mem SP' 8 := fun b => hT.rwStk' H b (by omega) (by omega)
  have hrw2 : ∀ b, RwN (T b).mem (SP' + 8#64) 8 := fun b => hT.rwStk' H b (by omega) (by omega)
  subst hSP'
  refine stepStpPre_q806x pcv o r1 r2 off SP v1 v2 hdec ha ho h4 hT.good hpc hra hT.sp
    (fun b => spAligned_of' (by rw [hT.sp b]; exact hal)) hrw1 hrw2 hv1 hv2 ?_ (by omega) hm
  refine reach_named fun U hU => ?_
  have hA : ∀ a, InRange (SP + off) 16 a → (SP + off).toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x210 := by
    intro a h; unfold InRange at h; omega
  have hw : ∀ b, Wrote (InRange (SP + off) 16) (T b).mem (U b).mem := fun b => by
    subst hU
    exact ((Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega) (hrw1 b)).then64_q806x _
      (fun i hi => by unfold InRange; rw [toNat_add_of_q806x _ _ (by omega), e8]; omega) (hrw2 b)
  have hF : ∀ a, InRange (SP + off) 16 a → stackBelow p.stackLo (B + 0x270#64) a := fun a ha =>
    H.aboveStk (SP := SP + off) hlo (by have := hA a ha; unfold Above; omega)
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  refine hT.gen hH hErr H (fun b => ⟨code_wrote_q806x (hT.good b).1 (hw b)
      (fun a ha => (H.stkRw false a (hF a ha)).2),
      by subst hU; exact (hT.good b).2.1, by subst hU; exact (hT.good b).2.2⟩) hw
    (fun b a ha => Or.inl (Or.inl (by rw [H.sp b]; exact hF a ha)))
    (fun a ha hs => ?_) (fun a ha => (H.stkRw false a (hF a ha)).2)
    (fun a ha hn => absurd (Or.inr (Or.inr (Or.inl (hF a ha)))) hn)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b i _ _ => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (by subst hU; exact hT.x30 H) (fun b => by subst hU; rfl) (by subst hU; rfl)
  have := hA a ha
  unfold InRange at hs; rw [toNat_add_of_q806x _ _ (by omega)] at hs; omega

/-- `ldp x29, x30, [sp], #off`: pop an inner frame, `sp` from `SP` to `SP + off`; the saved
return address is the same in both runs. -/
theorem jLdpPost (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (off : BitVec 64) (v1 : Bool → BitVec 64) (ret : BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ SP.toNat)
    (hup : (SP + off).toNat ≤ B.toNat) (hle : SP.toNat + 16 ≤ (SP + off).toNat)
    (hv1 : ∀ b, (T b).mem.read64 SP = v1 b) (hv2 : ∀ b, (T b).mem.read64 (SP + 8#64) = ret)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx (SP + off) U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) →
      (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = ((T b).regs.write 29#5 (v1 b)).write 30#5 ret) →
      (∀ b, (U b).mem = (T b).mem) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h48 := H.h48
  have e8 : (SP + 8#64).toNat = SP.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have hrw1 : ∀ b, RwN (T b).mem SP 8 := fun b => hT.rwStk H hlo b (by omega) (by omega)
  have hrw2 : ∀ b, RwN (T b).mem (SP + 8#64) 8 := fun b =>
    hT.rwStk H hlo b (by omega) (by omega)
  refine stepLdpPost pcv o 29#5 30#5 off SP v1 (fun _ => ret) hdec ha ho h4 rfl rfl hT.good hpc hra
    hT.sp (fun b => spAligned_of' (by rw [hT.sp b]; exact hal)) hrw1 hrw2 hv1 hv2 ?_
    (fun b => by rw [H.spn b]; omega) hm
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_same]) (fun b => by
      simp only [rd_ne _ _ _ _ (show (31#5 : BitVec 5) ≠ 30#5 by decide),
        rd_ne _ _ _ _ (show (31#5 : BitVec 5) ≠ 29#5 by decide)]) rfl

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXK4
/-!
# q798 `EVP_AEAD_CTX_openv`: quadword copies and general stores

`jLdrQPost` (`ldr q_t, [x_n], #off`), `jStrQPost` (`str q_t, [x_n], #off`), `jStr64`
(`str x_t, [...]`) into any write-set bytes off the saved registers and the image.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe chk_sp ea_sp ea_reg chk_reg lowEq_mono)

theorem vread_write_eqX (vf : VRegFile) (j : BitVec 5) (v : BitVec 128) :
    (vf.write j v).read j = v := by
  simp only [VRegFile.read, VRegFile.write, if_true]

theorem vread_write_neX (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

theorem exec_ldrQpost (s : State) (vt n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (hr : s.mem.canRead (s.regs.read n) 16 = true) :
    execInstPure (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) s
      = { s with
          regs := s.regs.write n (s.regs.read n + off),
          vregs := s.vregs.write vt (s.mem.read128 (s.regs.read n)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, SimdMemSize.bytes, hr, Mem.readSimdSized,
    CpuState.writeReg64, CpuState.writeVReg128, CpuState.advancePC, hn]

theorem exec_strQpost (s : State) (vt n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (hw : s.mem.canWrite (s.regs.read n) 16 = true) :
    execInstPure (.strSimd .Q128 vt (.PostIndex (.gpr n) off)) s
      = { s with
          regs := s.regs.write n (s.regs.read n + off),
          mem := s.mem.write128 (s.regs.read n) (s.vregs.read vt),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, SimdMemSize.bytes, hw, Mem.writeSimdSized,
    CpuState.readVReg128, CpuState.setMem, CpuState.writeReg64, CpuState.advancePC, hn]

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}
  {Q : (Bool → State) → Prop}

/-- `ldr q_t, [x_n], #off` (`t` outside `v8`-`v15`) from readable memory. -/
theorem jLdrQPost (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (vt n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hn : (n == 31#5) = false) (hn30 : n ≠ 30#5) (hvt : vt.toNat < 8)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ea : BitVec 64) (hea : ∀ b, (T b).regs.read n = ea) (hr : ∀ b, (T b).mem.canRead ea 16 = true)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write n (ea + off)) →
      (∀ b, (U b).vregs = (T b).vregs.write vt ((T b).mem.read128 ea)) →
      (∀ b, (U b).mem = (T b).mem) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31n : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  refine step pcv o _ [.memRead ea 16]
    (fun b t => { t with
      regs := t.regs.write n (ea + off),
      vregs := t.vregs.write vt (t.mem.read128 ea),
      pc := t.pc + 4#64 })
    hdec ha ho h4 (by simp) hT.good hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_ hm
  · rw [exec_ldrQpost _ _ _ _ hn (by rw [hea b]; exact hr b), hea b]
  · simp only [instEffects, (hT.good b).2.2, isDitCovered, Bool.and_true, if_true,
      instEffectsBase, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      CpuState.readReg64, hn, hea b, SimdMemSize.bytes, hr b, Bool.false_eq_true, if_false]
    simp
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; dsimp only; rw [hpc b]) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.genR hH hErr H (fun b => hT.good b) (fun b => rfl) (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i h1 _ => vread_write_neX _ _ _ _ (by rintro rfl; omega))
    (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hn30)]
        exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => rd_ne _ _ _ _ h31n) (by simp only [hpc])

/-- `str q_t, [x_n], #off` into write-set bytes off the saved registers and the image. -/
theorem jStrQPost (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (vt n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.strSimd .Q128 vt (.PostIndex (.gpr n) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hn : (n == 31#5) = false) (hn30 : n ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ea : BitVec 64) (hea : ∀ b, (T b).regs.read n = ea) (hw : ∀ b, RwN (T b).mem ea 16)
    (hb : ea.toNat + 16 ≤ 2 ^ 64)
    (hA : ∀ b a, InRange ea 16 a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, InRange ea 16 a → ¬ InRange (B + 0x210#64) 0x60 a)
    (hAi : ∀ a, InRange ea 16 a → ¬ InImage a)
    (hAl : ∀ a, InRange ea 16 a → ¬ (CS p (B + 0x270#64)).mem a →
      ((T false).mem.write128 ea ((T false).vregs.read vt)).read8 a =
        ((T true).mem.write128 ea ((T true).vregs.read vt)).read8 a)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write n (ea + off)) →
      (∀ b, (U b).mem = (T b).mem.write128 ea ((T b).vregs.read vt)) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31n : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  have e8 : (ea + 8#64).toNat = ea.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have hrw1 : ∀ b, RwN (T b).mem ea 8 := fun b i hi => hw b i (by omega)
  have hrw2 : ∀ b, RwN (T b).mem (ea + 8#64) 8 := fun b i hi => by
    have := hw b (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hwr : ∀ b, Wrote (InRange ea 16) (T b).mem ((T b).mem.write128 ea ((T b).vregs.read vt)) :=
    fun b => by
      unfold Mem.write128
      exact ((Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
          unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega) (hrw1 b)).then64_q806x _
        (fun i hi => by unfold InRange; rw [toNat_add_of_q806x _ _ (by omega), e8]; omega) (hrw2 b)
  refine step pcv o _ [.memWrite ea 16]
    (fun b t => { t with
      regs := t.regs.write n (ea + off),
      mem := t.mem.write128 ea (t.vregs.read vt),
      pc := t.pc + 4#64 })
    hdec ha ho h4 (by simp) hT.good hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) ?_ hm
  · rw [exec_strQpost _ _ _ _ hn (by rw [hea b]; exact canWrite_rw (hw b)), hea b]
  · simp only [instEffects, (hT.good b).2.2, isDitCovered, Bool.and_true, if_true,
      instEffectsBase, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      CpuState.readReg64, hn, hea b, SimdMemSize.bytes, canWrite_rw (hw b), Bool.false_eq_true,
      if_false]
    simp
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; dsimp only; rw [hpc b]) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl)
  subst hU
  exact hT.gen hH hErr H (fun b => ⟨code_wrote_q806x (hT.good b).1 (hwr b) hAi, (hT.good b).2.1,
      (hT.good b).2.2⟩) hwr hA hAf hAi hAl (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hn30)]
        exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => rd_ne _ _ _ _ h31n) (by simp only [hpc])

/-- `str x_t, [...]` (a doubleword) into write-set bytes off the saved registers and the image. -/
theorem jStr64 (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea 8) (hb : ea.toNat + 8 ≤ 2 ^ 64)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (hA : ∀ b a, InRange ea 8 a → GWX p (openvShapeL p) (s b) Lx a)
    (hAf : ∀ a, InRange ea 8 a → ¬ InRange (B + 0x210#64) 0x60 a)
    (hAi : ∀ a, InRange ea 8 a → ¬ InImage a)
    (hAl : ∀ a, InRange ea 8 a → ¬ (CS p (B + 0x270#64)).mem a →
      ((T false).mem.write64 ea (v false)).read8 a = ((T true).mem.write64 ea (v true)).read8 a)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs) →
      (∀ b, (U b).mem = (T b).mem.write64 ea (v b)) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  refine stepStr_q806x pcv o .X64 rt addr ea v hdec ha ho h4 hT.good hpc hra hal hea hw hv ?_ hm
  have hwr : ∀ b, Wrote (InRange ea 8) (T b).mem ((T b).mem.write64 ea (v b)) := fun b =>
    Wrote.w64 _ (fun i hi => by unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega) (hw b)
  refine reach_named fun U hU => ?_
  refine h U ?_ (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
  subst hU
  exact hT.gen hH hErr H (fun b => ⟨code_wrote_q806x (hT.good b).1 (hwr b) hAi, (hT.good b).2.1,
      (hT.good b).2.2⟩) hwr hA hAf hAi hAl (fun b => hT.sp b) (fun b => rfl)
    (fun b => rfl) (fun b i _ _ => rfl) (fun b => rfl) (fun b => rfl)
    (hT.x30 H) (fun b => rfl) rfl

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXDefs
/-!
# q798 `EVP_AEAD_CTX_openv`: the state after `CopyFrom` and after `GetAndRemoveSuffix`

`arrAt`: where the copied iovecs live (the inline array at `B+0x80`, or the heap block `u` when
there are more than 16). `ArrSt … ls m`: the `MaybeInplaceArray` header and the copied iovecs
(outputs, inputs, lengths `ls`) in `m`. `IK`: the inputs' bytes as at entry. `TagLoc`: where
`GetAndRemoveSuffix` leaves the tag (the tag buffer `B+0x30`, or the tail of one input).
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

theorem arrLx_pos {p : ApiArgs} {u : BitVec 64} (hn : 16 < p.iov.length) :
    arrLx p u = [blkU p u] := by unfold arrLx; rw [if_pos hn]

theorem arrLx_neg {p : ApiArgs} {u : BitVec 64} (hn : ¬ 16 < p.iov.length) :
    arrLx p u = [] := by unfold arrLx; rw [if_neg hn]

theorem inLive_blk {p : ApiArgs} {u : BitVec 64} (hn : 16 < p.iov.length) {a : BitVec 64}
    (h : InRange (u - 8#64) (24 * p.iov.length + 8) a) : InLive (arrLx p u) a :=
  ⟨blkU p u, by rw [arrLx_pos hn]; simp, h⟩

theorem JN.fresh {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP u : BitVec 64}
    {T : Bool → State} (hT : JN HInv EInv env p s B w (arrLx p u) SP T)
    (hn : 16 < p.iov.length) (b : Bool) :
    FreshBlock env.others p.L (T b).mem (u - 8#64) (24 * p.iov.length + 8) :=
  (hT.acc b).2.2.1 (blkU p u) (by rw [arrLx_pos hn]; simp [blkU])

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXBad
/-!
# q798 `EVP_AEAD_CTX_openv`: too little input for the tag (0x1005c74, 0x1005d18-0x1005d38)

```
1005c74 ldrb w8, [sp, #0x28]; tbz w8, #0, 1005d18
1005d18 ... bl ERR_put_error       ; CIPHER_R_BAD_DECRYPT
1005d34 mov w23, wzr; mov w22, wzr
```
then `free_end` with status 0.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Openvd (ios_lengths)
open Q798.Sealv (chk_sp ea_sp)

theorem site_bad : (0x1005d34#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel

theorem dataOf_length (p : ApiArgs) (m : Memory) : (dataOf p m).length = (lensOf p).sum := by
  unfold dataOf lensOf
  rw [List.length_flatten, ios_lengths]

theorem Hyp.okShort {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (H : Hyp HInv EInv env p s B)
    (hlt : (lensOf p).sum < p.tagLen) : p.ok = false := by
  obtain ⟨c, ⟨-, -, htl, -⟩, h⟩ := H.ctx false
  rw [← h]
  have : ¬ c.tagLen ≤ ((p.iov.map fun v => bufBytes (s false).mem v.inBuf).flatten).length := by
    have := dataOf_length p (s false).mem
    unfold dataOf at this; rw [this, htl]; omega
  simp only [openvOk, decide_eq_false this, Bool.and_false, Bool.false_and]

theorem after_bad {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hlt : (lensOf p).sum < p.tagLen) {V : Bool → State}
    (hV : J HInv EInv env p s B ([], p.Q) (arrLx p u) V) (hR : RB p V)
    (hpc : ∀ b, (V b).pc = 0x1005c74#64)
    (h28 : ∀ b, (V b).mem.read8 (B + 0x28#64) = 0#8)
    (h70 : ∀ b, (V b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) :
    Reach k s V (FinQ HInv EInv env p s) := by
  have hal := H.al
  have h48 := H.h48
  have hok := H.okShort hlt
  -- ldrb w8, [sp, #0x28]
  refine stepLdr 0x1005c74#64 0x4c74 .W32 .B8 8#5 (.Offset .sp 0x28#64) (B + 0x28#64)
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) rfl hV.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV.sp b) hal _)
    (fun b => ea_sp (hV.sp b) _) (fun b => hV.rwF H b 0x28 1 (by omega))
    (fun b => by rw [ldrb_valX _ _ 0 (by rw [h28 b]; rfl)]) ?_
  -- tbz w8, #0, 1005d18
  refine stepA_q806x 0x1005c78#64 0x4c78 (.tbz .W32 false (.gpr 8#5) 0 0xa0#64)
    (fun _ t => { t with pc := t.pc + 0xa0#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_tbz_0 _ _ _ rfl (by rw [rd_same])) ?_
  refine stepA_q806x 0x1005d18#64 0x4d18 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_adrp _ _ _ 0x1005d18#64 _ rfl rfl (by decide)) ?_
  refine stepA_q806x 0x1005d1c#64 0x4d1c (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005d20#64 0x4d20 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005d24#64 0x4d24 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x1005d28#64 0x4d28 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0065#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0065#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005d2c#64 0x4d2c (.moveWide .W32 .MOVZ (.gpr 4#5) 0x01f9#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x01f9#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005d30#64 0x4d30 (.bl 0xfffffffffffff208#64)
    (fun _ t => { t with
      regs := t.regs.write 30#5 (t.pc + 4#64),
      pc := t.pc + 0xfffffffffffff208#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uP : ∀ b, (U b).pc = errPutAddr := fun b => by subst hU; dsimp only; decide
  have u30 : ∀ b, (U b).regs.read 30#5 = 0x1005d34#64 := fun b => by
    subst hU; dsimp only; rw [rd_same]; rfl
  have uK : ∀ b (i : BitVec 5), 9 ≤ i.toNat → i ≠ 30#5 →
      (U b).regs.read i = (V b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    have n8 : i ≠ 8#5 := by rintro rfl; simp at h5
    subst hU; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, n8, h30, ↓reduceIte]
  have hJ : J HInv EInv env p s B ([], p.Q) (arrLx p u) U := by
    refine hV.regs hH hErr H (fun b => by subst hU; exact hV.good b) (fun b => by subst hU; rfl)
      (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
      (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
      (by rw [u30, u30]) (fun b => uK b _ (by decide) (by decide)) (by rw [uP, uP])
  refine reach_putJ hH hErr H hJ uP u30 site_bad (by decide) (fun i hi => ?_) (r := 101)
    (by decide) (fun b => ?_) (fun b => ?_) (H.cred u) (fun T N hT tP tK tL => ?_)
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4) with
        h | h | h | h | h
      · left; bv_omega
      · right; left; bv_omega
      · right; right; left; bv_omega
      · right; right; right; left; bv_omega
      · right; right; right; right; bv_omega
    subst hU
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have tR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (V b).regs.read i := fun b i h1 h2 =>
    (tK b i h1 h2).trans (uK b i (by omega) (by rintro rfl; simp at h2))
  refine stepA_q806x 0x1005d34#64 0x4d34 (.logicalShift .W32 .ORR (.gpr 23#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good tP
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x1005d38#64 0x4d38 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  have ep : ∀ b, (T b).pc + 4#64 + 4#64 = 0x1005d3c#64 := fun b => by rw [tP b]; rfl
  have rr : ∀ b (i : BitVec 5), i ≠ 22#5 → i ≠ 23#5 →
      (((T b).regs.write 23#5 0#64).write 22#5 0#64).read i = (T b).regs.read i :=
    fun b i h1 h2 => by rw [rd_ne _ _ _ _ h1, rd_ne _ _ _ _ h2]
  have hm : ∀ b a, InRange B 0x270 a ∨ InLive (arrLx p u) a →
      (T b).mem.read8 a = (V b).mem.read8 a := fun b a h => (tL b a h).trans (by subst hU; rfl)
  refine free_end hH hErr hM hOs H (hT.regs hH hErr H (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (by rw [rr false _ (by decide) (by decide), rr true _ (by decide) (by decide)]; exact hT.x30 H)
      (fun b => rr b _ (by decide) (by decide)) (by simp only [ep])) ep
    (fun b => ?_) (fun hn b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (v := 0#64) (fun b => rd_same _ _ _) (fun b => by rw [rd_ne _ _ _ _ (by decide), rd_same])
    (Or.inl ⟨rfl, hok⟩)
  · show (T b).mem.read64 (B + 0x70#64) = _
    rw [read64_congr (P := fun a => InRange B 0x270 a ∨ InLive (arrLx p u) a) (hm b) _
      (fun i hi => Or.inl (by unfold InRange; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_of_q806x _ _ (by omega)]; omega))]
    exact h70 b
  · rw [readLe_congr' 8 _ (fun i hi => ?_)]
    · exact hpfx hn b
    · refine hm b _ (Or.inr (inLive_blk hn ?_))
      obtain ⟨-, -, -, hb48, -⟩ := hV.fresh hn b
      unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · show (((T b).regs.write 23#5 0#64).write 22#5 0#64).read 20#5 = _
    rw [rr b _ (by decide) (by decide), tR b _ (by decide) (by decide)]; exact hR.r20 b
  · show (((T b).regs.write 23#5 0#64).write 22#5 0#64).read 21#5 = _
    rw [rr b _ (by decide) (by decide), tR b _ (by decide) (by decide)]; exact hR.r21 b
  · show (((T b).regs.write 23#5 0#64).write 22#5 0#64).read 24#5 = _
    rw [rr b _ (by decide) (by decide), tR b _ (by decide) (by decide)]; exact hR.r24 b
  · show (((T b).regs.write 23#5 0#64).write 22#5 0#64).read 19#5 = _
    rw [rr b _ (by decide) (by decide), tR b _ (by decide) (by decide)]; exact hR.r19 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXLib2
/-!
# q798 `EVP_AEAD_CTX_openv`: flag and select lemmas
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem cond_csX (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).snd = decide (y.toNat ≤ x.toNat) := by
  show (AddWithCarry64 x (~~~y) true).2.c = _
  rw [addWC_c]

theorem cond_eqX (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).snd = decide (x = y) := addWC_z x y

theorem cond_hiX (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).snd = decide (y.toNat < x.toNat) := by
  show ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _
  rw [addWC_c, addWC_z]
  by_cases h2 : x = y
  · subst h2; simp
  · have h3 : x.toNat ≠ y.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : y.toNat ≤ x.toNat
    · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true (show y.toNat < x.toNat by omega)]
      rfl
    · rw [decide_eq_false h1, decide_eq_false (show ¬ y.toNat < x.toNat by omega)]; rfl

theorem cond_lsX (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).snd = decide (x.toNat ≤ y.toNat) := by
  have h := cond_hiX x y
  show (!((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z)) = _
  change ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _ at h
  rw [h]; by_cases h1 : y.toNat < x.toNat
  · rw [decide_eq_true h1, decide_eq_false (show ¬ x.toNat ≤ y.toNat by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true (show x.toNat ≤ y.toNat by omega)]; rfl

theorem exec_cselX (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with
          regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyL
/-!
# q798 `EVP_AEAD_CTX_openv`: lemmas for `CopyFrom` and `GetAndRemoveSuffix`

Instruction lemmas (`umaddl` with a zero factor, `ccmp`), memory lemmas at `base + o`
(`r8w64`, `r64w8`, `r8w8`, `r64w128`), the iovec array from `JN` states, and `IK` across
writes away from the inputs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem exec_umaddl0 (s : State) (d n m a : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (ha : (a == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr m) (.gpr a)) s
      = { s with regs := s.regs.write d (s.regs.read a), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, ha, h]

theorem exec_ccmp (s : State) (n m : BitVec 5) (c : CondCode) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.condCompareReg .W64 true (.gpr n) (.gpr m) 0#4 c) s
      = { s with
          pstate := if ConditionHolds c s.pstate then
            (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).snd
            else PState.ofBits4 0#4,
          pc := s.pc + 4#64 } := by
  by_cases h : ConditionHolds c s.pstate = true
  · simp [execInstPure, execCondCompare, evalAddSub, CpuState.readReg, CpuState.readReg64,
      CpuState.setPState, CpuState.advancePC, hn, hm, h]
  · simp [execInstPure, execCondCompare, CpuState.setPState, CpuState.advancePC, h]

theorem cond_hi_zero : ConditionHolds .HI (PState.ofBits4 0#4) = false := by decide

/-! ## Memory at `base + o` -/

theorem r8w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o + 1 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o) =
      m.read8 (base + BitVec.ofNat 64 o) := by
  have := apart_nat base o 1 o' 8 h (by omega) (by omega) 0 (by omega)
  exact read8_write64_off _ _ _ _ (by simpa using this)

theorem r8w8 (m : Memory) (base : BitVec 64) (v : BitVec 8) (o o' : Nat) (h : o ≠ o')
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write8 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o) =
      m.read8 (base + BitVec.ofNat 64 o) := by
  rw [read8_write8, if_neg]
  intro e
  have e2 : BitVec.ofNat 64 o = BitVec.ofNat 64 o' := by simpa using e
  have := congrArg BitVec.toNat e2
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact h this

theorem r64w8 (m : Memory) (base : BitVec 64) (v : BitVec 8) (o o' : Nat)
    (h : o + 8 ≤ o' ∨ o' + 1 ≤ o) (ho : o + 8 < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write8 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o) =
      m.read64 (base + BitVec.ofNat 64 o) :=
  read64_congr (P := fun a => ∃ i, i < 8 ∧ a = base + BitVec.ofNat 64 (o + i))
    (fun a ⟨i, hi, e⟩ => by subst e; exact r8w8 _ _ _ _ _ (by omega) (by omega) ho') _
    (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩)

theorem r8w8s (m : Memory) (base : BitVec 64) (v : BitVec 8) (o : Nat) :
    (m.write8 (base + BitVec.ofNat 64 o) v).read8 (base + BitVec.ofNat 64 o) = v := by
  rw [read8_write8, if_pos rfl]

theorem r64w128_lo (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).read64 a = v.extractLsb' 0 64 := by
  unfold Mem.write128
  simp only
  rw [read64_write64_apart _ _ _ _ (by
    have := apart_nat a 0 8 8 8 (by omega) (by omega) (by omega)
    simpa using this), read64_write64_same]

theorem r64w128_hi (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).read64 (a + 8#64) = v.extractLsb' 64 64 := by
  unfold Mem.write128
  simp only
  rw [read64_write64_same]

theorem r64w128 (m : Memory) (base : BitVec 64) (v : BitVec 128) (o o' : Nat)
    (h : o + 8 ≤ o' ∨ o' + 16 ≤ o) (ho : o + 8 < 2 ^ 31) (ho' : o' + 16 < 2 ^ 31) :
    (m.write128 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o) =
      m.read64 (base + BitVec.ofNat 64 o) := by
  unfold Mem.write128
  simp only
  rw [nf8, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
    r64w64 _ _ _ _ _ (by omega) (by omega) (by omega)]

theorem r8w128 (m : Memory) (base : BitVec 64) (v : BitVec 128) (o o' : Nat)
    (h : o + 1 ≤ o' ∨ o' + 16 ≤ o) (ho : o < 2 ^ 31) (ho' : o' + 16 < 2 ^ 31) :
    (m.write128 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o) =
      m.read8 (base + BitVec.ofNat 64 o) := by
  unfold Mem.write128
  simp only
  rw [nf8, r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
    r8w64 _ _ _ _ _ (by omega) (by omega) (by omega)]

theorem lo_of_read128 (m : Memory) (a : BitVec 64) :
    (m.read128 a).extractLsb' 0 64 = m.read64 a := by
  unfold Mem.read128; simp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

theorem hi_of_read128 (m : Memory) (a : BitVec 64) :
    (m.read128 a).extractLsb' 64 64 = m.read64 (a + 8#64) := by
  unfold Mem.read128; simp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyL2
/-!
# q798 `EVP_AEAD_CTX_openv`: the iovec array and stack quadword stores from `JN` states, `IK`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}

theorem JN.arrX (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) {x : Buf} (hx : x ∈ (openvShape p).arrays)
    {a : BitVec 64} (ha : InBuf x a) :
    (T b).mem.read8 a = (s b).mem.read8 a ∧ IsReadable (T b).mem a := by
  have hk := (hT.acc b).1.1 a (H.notFpArr hH b hx ha)
  exact ⟨hk.2.2, isReadable_congr ⟨hk.1, hk.2.1⟩
    (H.rdIn b (List.mem_append_right _ hx) ha)⟩

/-- The iovec array from `JN` states: readable, as at entry. -/
theorem JN.iovX (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx SP T) (b : Bool) {j o n : Nat} (hj : j < p.iov.length)
    (ho : o + n ≤ 24) :
    (T b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + o)) n = true ∧
    (n = 8 → (T b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) =
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o))) := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hin : ∀ i, i < n → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  refine ⟨canRead_r (fun i hi => (hT.arrX hH H b mem_arr_iov (hin i hi)).2), fun hn => ?_⟩
  subst hn
  exact read64_congr (P := InBuf (p.iovAt, 24 * p.iov.length))
    (fun a ha => (hT.arrX hH H b mem_arr_iov ha).1) _ hin

/-- Input bytes: caller memory, off the stack below the entry `sp`, off the image. -/
theorem insA_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (ha : InsA p a) :
    CallerMem env p.L p.O a ∧ ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) ∧
      ¬ InImage a := by
  obtain ⟨x, hx, hin⟩ := ha
  obtain ⟨hcm, hns, -, -⟩ := H.bufs false (mem_all_of_ins hx) hin
  refine ⟨hcm, fun ⟨h1, h2⟩ => hns ?_, (callerMem_facts hH H hcm).1⟩
  rw [H.sp false]; unfold stackBelow; rw [toNat_add_of_q806x _ _ (by have := H.h48; omega)]; omega

theorem read8_w64_out (m : Memory) (x v a : BitVec 64) {lo hi : Nat} (hx1 : lo ≤ x.toNat)
    (hx2 : x.toNat + 8 ≤ hi) (hhi : hi ≤ 2 ^ 48) (ha : ¬ (lo ≤ a.toNat ∧ a.toNat < hi)) :
    (m.write64 x v).read8 a = m.read8 a := by
  refine read8_write64_off _ _ _ _ ?_
  unfold Off; rw [BitVec.toNat_sub]
  have := a.isLt
  by_cases h : a.toNat < lo
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - x.toNat + a.toNat = (a.toNat - x.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem read8_w8_out (m : Memory) (x a : BitVec 64) (v : BitVec 8) {lo hi : Nat}
    (hx1 : lo ≤ x.toNat) (hx2 : x.toNat + 1 ≤ hi) (ha : ¬ (lo ≤ a.toNat ∧ a.toNat < hi)) :
    (m.write8 x v).read8 a = m.read8 a := by
  rw [read8_write8, if_neg]; rintro rfl; omega

theorem read8_w128_out (m : Memory) (x a : BitVec 64) (v : BitVec 128) {lo hi : Nat}
    (hx1 : lo ≤ x.toNat) (hx2 : x.toNat + 16 ≤ hi) (hhi : hi ≤ 2 ^ 48)
    (ha : ¬ (lo ≤ a.toNat ∧ a.toNat < hi)) :
    (m.write128 x v).read8 a = m.read8 a := by
  unfold Mem.write128; simp only
  rw [read8_w64_out _ _ _ _ (lo := lo) (hi := hi) (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
    (by rw [toNat_add_of_q806x _ _ (by omega)]; omega) hhi ha,
    read8_w64_out _ _ _ _ hx1 (by omega) hhi ha]

/-- `IK` across byte-level changes away from the stack below the entry `sp`. -/
theorem IK.out (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T T' : Bool → State}
    (hik : IK p s T)
    (hm : ∀ b a, ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) →
      (T' b).mem.read8 a = (T b).mem.read8 a) : IK p s T' :=
  fun b a ha => (hm b a (insA_facts hH H ha).2.1).trans (hik b a ha)

end

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}
  {Q : (Bool → State) → Prop}

/-- `str q_t, [x_n], #off` into the stack from `SP` up to the saved registers. -/
theorem jStrQS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (hlo : p.stackLo.toNat ≤ SP.toNat)
    (pcv : BitVec 64) (o : Nat) (vt n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.strSimd .Q128 vt (.PostIndex (.gpr n) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hn : (n == 31#5) = false) (hn30 : n ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ea : BitVec 64) (hea : ∀ b, (T b).regs.read n = ea)
    (he1 : SP.toNat ≤ ea.toNat) (he2 : ea.toNat + 16 ≤ B.toNat + 0x210)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) →
      (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write n (ea + off)) →
      (∀ b, (U b).mem = (T b).mem.write128 ea ((T b).vregs.read vt)) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h48 := H.h48
  have hF : ∀ a, InRange ea 16 a → stackBelow p.stackLo (B + 0x270#64) a := fun a ha =>
    H.aboveStk hlo (by unfold InRange at ha; unfold Above; omega)
  exact jStrQPost hH hErr H hT pcv o vt n off hdec ha ho h4 hn hn30 hpc hra ea hea
    (fun b => hT.rwStk H hlo b he1 (by omega)) (by omega)
    (fun b a ha => Or.inl (Or.inl (by rw [H.sp b]; exact hF a ha)))
    (fun a ha hs => by
      unfold InRange at ha hs; rw [toNat_add_of_q806x _ _ (by omega)] at hs; omega)
    (fun a ha => (H.stkRw false a (hF a ha)).2)
    (fun a ha hn => absurd (Or.inr (Or.inr (Or.inl (hF a ha)))) hn) h hm

/-- A register-only instruction (`pc + 4`). -/
theorem jR (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State} (hT : JN HInv EInv env p s B w Lx SP T)
    (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (R : Bool → RegFile)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := R b, pc := (T b).pc + 4#64 })
    (h30 : (R false).read 30#5 = (R true).read 30#5)
    (h31 : ∀ b, (R b).read 31#5 = (T b).regs.read 31#5)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w Lx SP U → (∀ b, (U b).vregs = (T b).vregs) →
      (∀ b, (U b).pstate = (T b).pstate) → (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = R b) → (∀ b, (U b).mem = (T b).mem) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q :=
  jGen hH hErr H hT pcv o i hdec ha ho h4 hi hcov hbase hpc hra R (fun b => (T b).pstate)
    (pcv + 4#64) (fun b => by rw [hx b, hpc b]) h30 h31
    (fun U hU hv hp hr hf hm => h U hU hv hf hp hr hm) hm

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyLoop
/-!
# q798 `EVP_AEAD_CTX_openv`: the inline copy loop of `CopyFrom` (0x1005e2c-0x1005e40)

```
1005e2c ldr x10, [x1, #0x10]      ; iovec[j].len
1005e30 ldr q0, [x1], #0x18       ; iovec[j].out, .in
1005e34 subs x8, x8, #0x18
1005e38 str x10, [x9, #0x10]
1005e3c str q0, [x9], #0x18       ; into the inline array
1005e40 b.ne 1005e2c
```
`LI … U j T`: `CopyFrom`'s frame at `C = B - 0x20` (`[C+8]` the return address, `[C+16]` the
caller's `x19`), `j` entries copied to `C + 0xa0` (`= B + 0x80`), the header still empty.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f' read64_of_readLe)

theorem addOff (C : BitVec 64) (a b : Nat) :
    C + BitVec.ofNat 64 a + BitVec.ofNat 64 b = C + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sub24 (m : Nat) (h : 24 * (m + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (24 * (m + 1)) - (0x018#12).zeroExtend 64 = BitVec.ofNat 64 (24 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show ((0x018#12).zeroExtend 64 : BitVec 64).toNat = 24 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ne_flag24 (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := ne_flag m h1

set_option maxHeartbeats 16000000 in
/-- One round of the copy loop. -/
theorem cpy_body {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {U : Bool → State}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {j : Nat} {T : Bool → State} (hT : LI HInv EInv env p s B U j T)
    (hpc : ∀ b, (T b).pc = 0x1005e2c#64) (hj : j < p.iov.length) (hn : p.iov.length ≤ 16)
    (hcont : ∀ T', LI HInv EInv env p s B U (j + 1) T' →
      (∀ b, (T' b).pc = if j + 1 < p.iov.length then 0x1005e2c#64 else 0x1005e44#64) →
      Reach k s T' Q) : Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hloC : p.stackLo.toNat ≤ (B - 0x20#64).toNat := by rw [hC]; omega
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have eaC : ∀ o, o < 0x300 → (B - 0x20#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x20 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]
  have hJ := hT.jn
  -- ldr x10, [x1, #0x10]
  have eL : p.iovAt + BitVec.ofNat 64 (24 * j) + 0x10#64 = p.iovAt + BitVec.ofNat 64 (24 * j + 16) :=
    addOff _ _ _
  refine jLdrR hH hErr H hJ 0x1005e2c#64 0x4e2c .W64 .X64 10#5 (.Offset (.gpr 1#5) 0x10#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl (by decide) hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg rfl, hT.r1 b, eL])
    (fun b => (hJ.iovX hH H b hj (o := 16) (n := 8) (by omega)).1)
    (fun b => by
      show (T b).mem.read64 _ = _
      rw [(hJ.iovX hH H b hj (o := 16) (n := 8) (by omega)).2 rfl, H.iovLen b hj]) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  -- ldr q0, [x1], #0x18
  refine jLdrQPost hH hErr H hU1 0x1005e30#64 0x4e30 0#5 1#5 0x18#64 (by rfl) rfl (by omega)
    (by omega) rfl (by decide) (by decide) (fun b => by rw [pU1 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (p.iovAt + BitVec.ofNat 64 (24 * j))
    (fun b => by rw [rU1 b, rd_ne _ _ _ _ (by decide), hT.r1 b])
    (fun b => by
      rw [mU1 b]
      have := (hJ.iovX hH H b hj (o := 0) (n := 16) (by omega)).1
      rwa [Nat.add_zero] at this) ?_
  intro U2 hU2 fU2 pU2 rU2 vU2 mU2
  -- subs x8, x8, #0x18
  refine jGen hH hErr H hU2 0x1005e34#64 0x4e34 (.addSubImm .W64 .SUBS (.gpr 8#5) (.gpr 8#5) 0x018#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs.write 8#5 ((U2 b).regs.read 8#5 - (0x018#12).zeroExtend 64))
    (fun b => (AddWithCarry64 ((U2 b).regs.read 8#5) (~~~((0x018#12).zeroExtend 64)) true).snd)
    0x1005e38#64 (fun b => by rw [exec_subsi _ _ _ _ rfl rfl, pU2 b]; rfl)
    (by simp (config := { decide := true }) only [rU2, rU1, rd_write_q806x, ↓reduceIte]
        exact hJ.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U3 hU3 vU3 pU3 rU3 fU3 mU3
  -- str x10, [x9, #0x10]
  have r9 : ∀ b, (U3 b).regs.read 9#5 = B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * j) := fun b => by
    rw [rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b,
      rd_ne _ _ _ _ (by decide), hT.r9 b]
  have r10 : ∀ b, (U3 b).regs.read 10#5 = BitVec.ofNat 64 (p.iov[j]'hj).2.2 := fun b => by
    rw [rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_same]
  refine jStrS hH hErr H hU3 hloC 0x1005e38#64 0x4e38 .X64 (Or.inl rfl) (.gpr 10#5)
    (.Offset (.gpr 9#5) 0x10#64) (B - 0x20#64 + BitVec.ofNat 64 (0xb0 + 24 * j))
    (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2) (by rfl) rfl (by omega) (by omega) pU3
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, r9 b, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addOff,
        show 0xa0 + 24 * j + 16 = 0xb0 + 24 * j by omega])
    (by rw [eaC _ (by omega)]; omega) (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by simp only [CpuState.readReg64]; exact r10 b) ?_
  intro U4 hU4 vU4 fU4 pU4 rU4 mU4
  -- str q0, [x9], #0x18
  refine jStrQS hH hErr H hU4 hloC 0x1005e3c#64 0x4e3c 0#5 9#5 0x18#64 (by rfl) rfl (by omega)
    (by omega) rfl (by decide) (fun b => by rw [pU4 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * j))
    (fun b => by rw [rU4 b, r9 b]) (by rw [eaC _ (by omega)]; omega)
    (by rw [eaC _ (by omega)]; omega) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  have hv0 : ∀ b, (U4 b).vregs.read 0#5 = (T b).mem.read128 (p.iovAt + BitVec.ofNat 64 (24 * j)) :=
    fun b => by
      rw [vU4 b, vU3 b, vU2 b, vread_write_eqX, mU1 b]
  -- b.ne
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length - j = m + 1 := ⟨p.iov.length - j - 1, by omega⟩
  have r8T : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 (24 * (m + 1)) := fun b => by
    rw [hT.r8 b, hm]
  have f5 : ∀ b, (U5 b).pstate = (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd := fun b => by
    rw [fU5 b, fU4 b, fU3 b, rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_ne _ _ _ _ (by decide),
      r8T b]
  have hne : ∀ b, ConditionHolds .NE (U5 b).pstate = decide (j + 1 < p.iov.length) := fun b => by
    rw [f5 b, ne_flag24 m (by omega)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have fin : ∀ V : Bool → State, JN HInv EInv env p s B ([], p.Q) [] (B - 0x20#64) V →
      (∀ b, (V b).regs = (U5 b).regs) → (∀ b, (V b).mem = (U5 b).mem) →
      LI HInv EInv env p s B U (j + 1) V := by
    intro V hV rV mV
    have rr : ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 →
        (V b).regs.read i = (T b).regs.read i := fun b i n1 n8 n9 n10 => by
      rw [rV b, rU5 b, rd_ne _ _ _ _ n9, rU4 b, rU3 b, rd_ne _ _ _ _ n8, rU2 b,
        rd_ne _ _ _ _ n1, rU1 b, rd_ne _ _ _ _ n10]
    have mm : ∀ b, (V b).mem = ((T b).mem.write64 (B - 0x20#64 + BitVec.ofNat 64 (0xb0 + 24 * j))
        (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).write128 (B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * j))
        ((T b).mem.read128 (p.iovAt + BitVec.ofNat 64 (24 * j))) := fun b => by
      rw [mV b, mU5 b, ← hv0 b, mU4 b, mU3 b, mU2 b, mU1 b]; rfl
    have k64 : ∀ b o, (o + 8 ≤ 0xa0 + 24 * j ∨ 0xb8 + 24 * j ≤ o) → o + 8 < 2 ^ 31 →
        (V b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) =
          (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) := fun b o h1 h2 => by
      rw [mm b, r64w128 _ _ _ _ _ (by omega) h2 (by omega),
        r64w64 _ _ _ _ _ (by omega) (by omega) (by omega)]
    refine ⟨hV, fun b => ?_, fun b => (rr b _ (by decide) (by decide) (by decide) (by decide)).trans
      (hT.r2 b), fun b => ?_, fun b => ?_,
      fun b => (rr b _ (by decide) (by decide) (by decide) (by decide)).trans (hT.r19 b),
      fun b i h1 h2 => (rr b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
        (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)).trans (hT.rU b i h1 h2),
      fun b => (k64 b 8 (by omega) (by omega)).trans (hT.m8 b),
      fun b => (k64 b 16 (by omega) (by omega)).trans (hT.m16 b),
      fun b => (k64 b 0x90 (by omega) (by omega)).trans (hT.m90 b),
      fun b => (k64 b 0x98 (by omega) (by omega)).trans (hT.m98 b), fun b => ?_,
      fun b k hk hkj => ?_, ?_⟩
    · rw [rV b, rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b,
        rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addOff]
      all_goals (congr 2; try omega)
    · rw [rV b, rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rU3 b, rd_same, rU2 b,
        rd_ne _ _ _ _ (by decide), rU1 b, rd_ne _ _ _ _ (by decide), r8T b, sub24 m (by omega)]
      all_goals (congr 2; try omega)
    · rw [rV b, rU5 b, rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addOff]
      all_goals (congr 2; try omega)
    · rw [mm b, r8w128 _ _ _ _ _ (by omega) (by omega) (by omega),
        r8w64 _ _ _ _ _ (by omega) (by omega) (by omega)]
      exact hT.m220 b
    · by_cases hkj' : k < j
      · rw [k64 b _ (by omega) (by omega), k64 b _ (by omega) (by omega),
          k64 b _ (by omega) (by omega)]
        exact hT.ent b k hk hkj'
      · obtain rfl : k = j := by omega
        have e0 := (hJ.iovX hH H b hj (o := 0) (n := 8) (by omega)).2 rfl
        have e1 := (hJ.iovX hH H b hj (o := 8) (n := 8) (by omega)).2 rfl
        rw [Nat.add_zero] at e0
        have o0 := H.iovOut b hj
        rw [Nat.add_zero] at o0
        have ea8 : B - 0x20#64 + BitVec.ofNat 64 (0xa8 + 24 * k) =
            B - 0x20#64 + BitVec.ofNat 64 (0xa0 + 24 * k) + 8#64 := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
          all_goals (congr 2; try omega)
        have ia8 : p.iovAt + BitVec.ofNat 64 (24 * k) + 8#64 =
            p.iovAt + BitVec.ofNat 64 (24 * k + 8) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
        refine ⟨?_, ?_, ?_⟩
        · rw [mm b, r64w128_lo, lo_of_read128, e0, o0]
        · rw [mm b, ea8, r64w128_hi, hi_of_read128, ia8, e1, H.iovIn b hj]
        · rw [mm b, r64w128 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
    · refine hT.ik.out hH H fun b a ha => ?_
      rw [mm b, read8_w128_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) (by omega) ha,
        read8_w64_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) (by omega) ha]
  by_cases hjn : j + 1 < p.iov.length
  · refine jGen hH hErr H hU5 0x1005e40#64 0x4e40 (.bCond .NE 0xffffffffffffffec#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1005e2c#64
      (fun b => by rw [exec_bcond_t' _ _ _ (by rw [hne b]; exact decide_eq_true hjn), pU5 b]; rfl)
      (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hcont V (fin V hV rV (fun b => by rw [mV b])) (fun b => by rw [pV b, if_pos hjn])
  · refine jGen hH hErr H hU5 0x1005e40#64 0x4e40 (.bCond .NE 0xffffffffffffffec#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1005e44#64
      (fun b => by rw [exec_bcond_f' _ _ _ (by rw [hne b]; exact decide_eq_false hjn), pU5 b]; rfl)
      (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hcont V (fin V hV rV (fun b => by rw [mV b])) (fun b => by rw [pV b, if_neg hjn])

/-- The copy loop, from round `j` to its exit at 0x1005e44. -/
theorem cpy_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {U : Bool → State}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hn : p.iov.length ≤ 16)
    (hcont : ∀ T', LI HInv EInv env p s B U p.iov.length T' → (∀ b, (T' b).pc = 0x1005e44#64) →
      Reach k s T' Q) :
    ∀ d j (T : Bool → State), p.iov.length - j = d + 1 → LI HInv EInv env p s B U j T →
      (∀ b, (T b).pc = 0x1005e2c#64) → Reach k s T Q := by
  intro d
  induction d with
  | zero =>
    intro j T hd hT hpc
    refine cpy_body hH hErr H hT hpc (by omega) hn fun T' hT' hpc' => ?_
    have e : j + 1 = p.iov.length := by omega
    rw [e] at hT'
    exact hcont T' hT' (fun b => by rw [hpc' b, if_neg (by omega)])
  | succ d ih =>
    intro j T hd hT hpc
    refine cpy_body hH hErr H hT hpc (by omega) hn fun T' hT' hpc' => ?_
    exact ih (j + 1) T' (by omega) hT' (fun b => by rw [hpc' b, if_pos (by omega)])

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyPro
/-!
# q798 `EVP_AEAD_CTX_openv`: `CopyFrom`'s prologue and the inline checks (0x1005de4-0x1005e28)

```
1005de4 stp x29, x30, [sp, #-0x20]!; str x19, [sp, #0x10]
1005dec cmp x2, #0x10; mov x19, x0; mov x29, sp
1005df8 b.hi 1005e5c              ; more than 16: Array::CopyFrom
1005dfc add x8, x2, x2, lsl #1; ldrb w10, [x19, #0x190]; mov w11, #0x18; add x9, x19, #0x10
1005e0c lsl x8, x8, #3; umaddl x10, w10, w11, x9; add x11, x8, x1
1005e18 cmp x11, x9; ccmp x10, x1, #0, hi; b.hi abort    ; never: the iovecs are off the frame
1005e24 strb wzr, [x19, #0x190]; cbz x2, 1005e44
```
`HS0 … U T`: `CopyFrom`'s frame at `C = B - 0x20`, the header empty.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem lsl24 (n : Nat) (h : n < 2 ^ 48) :
    (len64 n + len64 n <<< 1) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [len64, BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  omega

/-- The iovec array lies below the stack or above the frame. -/
theorem Hyp.iovOff {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (H : Hyp HInv EInv env p s B) :
    p.iov.length = 0 ∨ p.iovAt.toNat + 24 * p.iov.length ≤ p.stackLo.toNat ∨
      B.toNat + 0x270 ≤ p.iovAt.toNat := by
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have h48 := H.h48
  have hns : ∀ i, i < 24 * p.iov.length →
      ¬ (p.stackLo.toNat ≤ p.iovAt.toNat + i ∧ p.iovAt.toNat + i < B.toNat + 0x270) := by
    intro i hi ⟨h1, h2⟩
    have hin : InBuf (p.iovAt, 24 * p.iov.length) (p.iovAt + BitVec.ofNat 64 i) := by
      unfold InBuf InRange; dsimp only; rw [toNat_add_of_q806x _ _ (by omega)]; omega
    apply (H.bufs false (mem_all_of_arrays mem_arr_iov) hin).2.1
    rw [H.sp false]; unfold stackBelow
    rw [toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by omega)]; omega
  by_cases h0 : p.iov.length = 0
  · exact Or.inl h0
  · right
    by_cases ha : p.iovAt.toNat < p.stackLo.toNat
    · left
      by_contra hc
      exact hns (p.stackLo.toNat - p.iovAt.toNat) (by omega) ⟨by omega, by have := H.lo; omega⟩
    · right
      by_contra hc
      exact hns 0 (by omega) ⟨by omega, by omega⟩

set_option maxHeartbeats 16000000 in
/-- `CopyFrom`'s prologue: to the heap path (`HS0` at 0x1005e5c) or the inline loop (`LI … 0`). -/
theorem cpy_pro {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B ([], p.Q) [] U) (hR : RB p U)
    (hpc : ∀ b, (U b).pc = 0x1005de4#64) (h30 : ∀ b, (U b).regs.read 30#5 = 0x1005c3c#64)
    (h0 : ∀ b, (U b).regs.read 0#5 = B + 0x70#64) (h1 : ∀ b, (U b).regs.read 1#5 = p.iovAt)
    (h2 : ∀ b, (U b).regs.read 2#5 = len64 p.iov.length)
    (h70 : ∀ b, (U b).mem.read64 (B + 0x70#64) = 0#64)
    (h78 : ∀ b, (U b).mem.read64 (B + 0x78#64) = 0#64)
    (h200 : ∀ b, (U b).mem.read8 (B + 0x200#64) = 0#8) (hik : IK p s U)
    (hin : p.iov.length ≤ 16 → ∀ T, LI HInv EInv env p s B U 0 T →
      (∀ b, (T b).pc = if 0 < p.iov.length then 0x1005e2c#64 else 0x1005e44#64) → Reach k s T Q)
    (hhp : 16 < p.iov.length → ∀ T, HS0 HInv EInv env p s B U T →
      (∀ b, (T b).pc = 0x1005e5c#64) → Reach k s T Q) :
    Reach k s U Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by rw [BitVec.toNat_sub]; simp; omega
  have hloC : p.stackLo.toNat ≤ (B - 0x20#64).toNat := by rw [hC]; omega
  have eaC : ∀ o, o < 0x300 → (B - 0x20#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x20 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]
  have bC : ∀ o, B + BitVec.ofNat 64 o = B - 0x20#64 + BitVec.ofNat 64 (o + 0x20) := fun o => by
    rw [← addOff, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  -- stp x29, x30, [sp, #-0x20]!
  refine jStpPre hH hErr H hU 0x1005de4#64 0x4de4 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64
    (B - 0x20#64) (fun b => (U b).regs.read 29#5) (fun _ => 0x1005c3c#64) (by rfl) rfl (by omega)
    (by omega) hpc (fun b => H.hra b _ (by decide) (by decide)) (by bv_omega) hal hloC
    (by rw [hC]; omega) (by omega) (fun b => rfl) (fun b => by
      simp only [CpuState.readReg64]; exact h30 b) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  -- str x19, [sp, #0x10]
  refine jStrS hH hErr H hU1 hloC 0x1005de8#64 0x4de8 .X64 (Or.inl rfl) (.gpr 19#5)
    (.Offset .sp 0x10#64) (B - 0x20#64 + BitVec.ofNat 64 16) (fun _ => p.cell) (by rfl) rfl
    (by omega) (by omega) (fun b => by rw [pU1 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hU1.sp b) (by rw [hC]; omega) _) (fun b => ea_sp (hU1.sp b) _)
    (by rw [eaC _ (by omega)]; omega) (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by simp only [CpuState.readReg64]; rw [rU1 b]; exact hR.r19 b) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  -- cmp x2, #0x10
  refine jGen hH hErr H hU2 0x1005dec#64 0x4dec (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs)
    (fun b => (AddWithCarry64 ((U2 b).regs.read 2#5) (~~~((0x010#12).zeroExtend 64)) true).snd)
    0x1005df0#64 (fun b => by rw [exec_cmpi _ _ _ rfl, pU2 b]; rfl)
    (hU2.x30 H) (fun b => rfl) ?_
  intro U3 hU3 vU3 pU3 rU3 fU3 mU3
  -- mov x19, x0
  refine jR hH hErr H hU3 0x1005df0#64 0x4df0 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U3 b).regs.write 19#5 ((U3 b).regs.read 0#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 19#5 by decide)]; exact hU3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U4 hU4 vU4 fU4 pU4 rU4 mU4
  -- mov x29, sp
  refine jR hH hErr H hU4 0x1005df4#64 0x4df4 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U4 b).regs.write 29#5 ((U4 b).sp + (0x000#12).zeroExtend 64))
    (fun b => exec_addfromsp_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 29#5 by decide)]; exact hU4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  -- facts so far
  have r2 : ∀ b, (U5 b).regs.read 2#5 = len64 p.iov.length := fun b => by
    rw [rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rd_ne _ _ _ _ (by decide), rU3 b, rU2 b, rU1 b,
      h2 b]
  have r1 : ∀ b, (U5 b).regs.read 1#5 = p.iovAt := fun b => by
    rw [rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rd_ne _ _ _ _ (by decide), rU3 b, rU2 b, rU1 b,
      h1 b]
  have r19 : ∀ b, (U5 b).regs.read 19#5 = B - 0x20#64 + BitVec.ofNat 64 0x90 := fun b => by
    rw [rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rd_same, rU3 b, rU2 b, rU1 b, h0 b, bC]
  have rUU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (U5 b).regs.read i = (U b).regs.read i := fun b i h1 h2 => by
    rw [rU5 b, rd_ne _ _ _ _ (by rintro rfl; simp at h2), rU4 b,
      rd_ne _ _ _ _ (by rintro rfl; simp at h1), rU3 b, rU2 b, rU1 b]
  have mm : ∀ b, (U5 b).mem = (((U b).mem.write64 (B - 0x20#64) ((U b).regs.read 29#5)).write64
      (B - 0x20#64 + 8#64) 0x1005c3c#64).write64 (B - 0x20#64 + BitVec.ofNat 64 16) p.cell :=
    fun b => by rw [mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]; rfl
  have kU : ∀ b o, 0x18 ≤ o → o + 8 < 0x300 →
      (U5 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) =
        (U b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) := fun b o h1 h2 => by
    rw [mm b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega)]
    have := r64w64 ((U b).mem) (B - 0x20#64) ((U b).regs.read 29#5) o 0 (by omega) (by omega)
      (by omega)
    have e0 : B - 0x20#64 + BitVec.ofNat 64 0 = B - 0x20#64 := by simp
    rwa [e0] at this
  have k8U : ∀ b o, 0x18 ≤ o → o < 0x300 →
      (U5 b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 o) =
        (U b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 o) := fun b o h1 h2 => by
    rw [mm b, r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega)]
    have := r8w64 ((U b).mem) (B - 0x20#64) ((U b).regs.read 29#5) o 0 (by omega) (by omega)
      (by omega)
    have e0 : B - 0x20#64 + BitVec.ofNat 64 0 = B - 0x20#64 := by simp
    rwa [e0] at this
  have m8 : ∀ b, (U5 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 8) = 0x1005c3c#64 := fun b => by
    rw [mm b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, read64_write64_same]
  have m16 : ∀ b, (U5 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 16) = p.cell := fun b => by
    rw [mm b, read64_write64_same]
  have m90 : ∀ b, (U5 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x90) = 0#64 := fun b => by
    rw [kU b _ (by omega) (by omega), ← bC]; exact h70 b
  have m98 : ∀ b, (U5 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x98) = 0#64 := fun b => by
    rw [kU b _ (by omega) (by omega), ← bC]; exact h78 b
  have m220 : ∀ b, (U5 b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 0x220) = 0#8 := fun b => by
    rw [k8U b _ (by omega) (by omega), ← bC]; exact h200 b
  have ik5 : IK p s U5 := hik.out hH H fun b a ha => by
    rw [mm b, read8_w64_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) (by omega) ha,
      read8_w64_out _ _ _ _ (by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]; omega) (by
        rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]; omega) (by omega) ha,
      read8_w64_out _ _ _ _ (by rw [hC]; omega) (by rw [hC]; omega) (by omega) ha]
  have f5 : ∀ b, (U5 b).pstate = (AddWithCarry64 (len64 p.iov.length)
      (~~~((0x010#12).zeroExtend 64)) true).snd := fun b => by
    rw [fU5 b, fU4 b, fU3 b, rU2 b, rU1 b, h2 b]
  have hhi : ∀ b, ConditionHolds .HI (U5 b).pstate = decide (16 < p.iov.length) := fun b => by
    rw [f5 b, cond_hiX]
    simp only [len64, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  by_cases hn : 16 < p.iov.length
  · -- b.hi taken
    refine jGen hH hErr H hU5 0x1005df8#64 0x4df8 (.bCond .HI 0x64#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1005e5c#64
      (fun b => by rw [exec_bcond_t' _ _ _ (by rw [hhi b]; exact decide_eq_true hn), pU5 b]; rfl)
      (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    refine hhp hn V ⟨hV, fun b => by rw [rV b]; exact r1 b, fun b => by rw [rV b]; exact r2 b,
      fun b => by rw [rV b]; exact r19 b, fun b i h1 h2 => by rw [rV b]; exact rUU b i h1 h2,
      fun b => by rw [mV b]; exact m8 b, fun b => by rw [mV b]; exact m16 b,
      fun b => by rw [mV b]; exact m90 b, fun b => by rw [mV b]; exact m98 b,
      fun b => by rw [mV b]; exact m220 b, fun b a ha => by rw [mV b]; exact ik5 b a ha⟩ pV
  -- b.hi not taken
  refine jGen hH hErr H hU5 0x1005df8#64 0x4df8 (.bCond .HI 0x64#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1005dfc#64
    (fun b => by rw [exec_bcond_f' _ _ _ (by rw [hhi b]; exact decide_eq_false hn), pU5 b]; rfl)
    (hU5.x30 H) (fun b => rfl) ?_
  intro V0 hV0 vV0 pV0 rV0 fV0 mV0
  have hn16 : p.iov.length ≤ 16 := by omega
  -- add x8, x2, x2, lsl #1
  refine jR hH hErr H hV0 0x1005dfc#64 0x4dfc (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV0
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V0 b).regs.write 8#5 ((V0 b).regs.read 2#5 + (V0 b).regs.read 2#5 <<< 1))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV0.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- ldrb w10, [x19, #0x190]
  refine jLdr hH hErr H hV1 0x1005e00#64 0x4e00 .W32 .B8 10#5 (.Offset (.gpr 19#5) 0x190#64)
    (B - 0x20#64 + BitVec.ofNat 64 0x220) (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) rfl
    (by decide) pV1 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, rV1 b, rd_ne _ _ _ _ (by decide), rV0 b, r19 b,
        show (0x190#64 : BitVec 64) = BitVec.ofNat 64 0x190 from rfl, addOff])
    (fun b => hV1.rwStk H hloC b (by rw [eaC _ (by omega)]; omega)
      (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega))
    (fun b => ldrb_valX _ _ 0 (by rw [mV1 b, mV0 b, m220 b]; rfl)) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- mov w11, #0x18
  refine jR hH hErr H hV2 0x1005e04#64 0x4e04 (.moveWide .W32 .MOVZ (.gpr 11#5) 0x0018#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV2
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V2 b).regs.write 11#5 ((0x0018#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 11#5 by decide)]; exact hV2.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V3 hV3 vV3 fV3 pV3 rV3 mV3
  -- add x9, x19, #0x10
  refine jR hH hErr H hV3 0x1005e08#64 0x4e08 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 0x010#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V3 b).regs.write 9#5 ((V3 b).regs.read 19#5 + (0x010#12).zeroExtend 64))
    (fun b => exec_addi _ _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 9#5 by decide)]; exact hV3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V4 hV4 vV4 fV4 pV4 rV4 mV4
  -- lsl x8, x8, #3
  refine jR hH hErr H hV4 0x1005e0c#64 0x4e0c (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 61 60)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V4 b).regs.write 8#5 ((V4 b).regs.read 8#5 <<< 3)) (fun b => exec_lsl3 _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V5 hV5 vV5 fV5 pV5 rV5 mV5
  have regs5 : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
      (V5 b).regs.read i = (U5 b).regs.read i := fun b i n8 n9 n10 n11 => by
    rw [rV5 b, rd_ne _ _ _ _ n8, rV4 b, rd_ne _ _ _ _ n9, rV3 b, rd_ne _ _ _ _ n11, rV2 b,
      rd_ne _ _ _ _ n10, rV1 b, rd_ne _ _ _ _ n8, rV0 b]
  have x8 : ∀ b, (V5 b).regs.read 8#5 = BitVec.ofNat 64 (24 * p.iov.length) := fun b => by
    rw [rV5 b, rd_same, rV4 b, rd_ne _ _ _ _ (by decide), rV3 b, rd_ne _ _ _ _ (by decide), rV2 b,
      rd_ne _ _ _ _ (by decide), rV1 b, rd_same, rV0 b, r2 b, lsl24 _ (by omega)]
  have x9 : ∀ b, (V5 b).regs.read 9#5 = B - 0x20#64 + BitVec.ofNat 64 0xa0 := fun b => by
    rw [rV5 b, rd_ne _ _ _ _ (by decide), rV4 b, rd_same, rV3 b, rd_ne _ _ _ _ (by decide), rV2 b,
      rd_ne _ _ _ _ (by decide), rV1 b, rd_ne _ _ _ _ (by decide), rV0 b, r19 b,
      show ((0x010#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addOff]
  have x10 : ∀ b, (V5 b).regs.read 10#5 = 0#64 := fun b => by
    rw [rV5 b, rd_ne _ _ _ _ (by decide), rV4 b, rd_ne _ _ _ _ (by decide), rV3 b,
      rd_ne _ _ _ _ (by decide), rV2 b, rd_same]
  have mem5 : ∀ b, (V5 b).mem = (U5 b).mem := fun b => by
    rw [mV5 b, mV4 b, mV3 b, mV2 b, mV1 b, mV0 b]
  -- umaddl x10, w10, w11, x9
  refine jR hH hErr H hV5 0x1005e10#64 0x4e10 (.dataProc3 .W64 .UMADDL (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) (.gpr 9#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV5
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V5 b).regs.write 10#5 ((V5 b).regs.read 9#5))
    (fun b => exec_umaddl0 _ _ _ _ _ rfl rfl rfl rfl (x10 b))
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 10#5 by decide)]; exact hV5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V6 hV6 vV6 fV6 pV6 rV6 mV6
  -- add x11, x8, x1
  refine jR hH hErr H hV6 0x1005e14#64 0x4e14 (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 8#5) (.gpr 1#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV6
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V6 b).regs.write 11#5 ((V6 b).regs.read 8#5 + (V6 b).regs.read 1#5))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 11#5 by decide)]; exact hV6.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V7 hV7 vV7 fV7 pV7 rV7 mV7
  have y1 : ∀ b, (V7 b).regs.read 1#5 = p.iovAt := fun b => by
    rw [rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide),
      regs5 b _ (by decide) (by decide) (by decide) (by decide), r1 b]
  have y9 : ∀ b, (V7 b).regs.read 9#5 = B - 0x20#64 + BitVec.ofNat 64 0xa0 := fun b => by
    rw [rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide), x9 b]
  have y10 : ∀ b, (V7 b).regs.read 10#5 = B - 0x20#64 + BitVec.ofNat 64 0xa0 := fun b => by
    rw [rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_same, x9 b]
  have y11 : ∀ b, (V7 b).regs.read 11#5 = BitVec.ofNat 64 (24 * p.iov.length) + p.iovAt :=
    fun b => by
      rw [rV7 b, rd_same, rV6 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), x8 b,
        regs5 b _ (by decide) (by decide) (by decide) (by decide), r1 b]
  -- cmp x11, x9
  refine jGen hH hErr H hV7 0x1005e18#64 0x4e18 (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 9#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV7 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V7 b).regs)
    (fun b => (AddWithCarry64 ((V7 b).regs.read 11#5) (~~~((V7 b).regs.read 9#5)) true).snd)
    0x1005e1c#64 (fun b => by rw [exec_cmp _ _ _ rfl rfl, pV7 b]; rfl)
    (hV7.x30 H) (fun b => rfl) ?_
  intro V8 hV8 vV8 pV8 rV8 fV8 mV8
  -- ccmp x10, x1, #0, hi
  refine jGen hH hErr H hV8 0x1005e1c#64 0x4e1c (.condCompareReg .W64 true (.gpr 10#5) (.gpr 1#5) 0x0#4 .HI)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV8 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V8 b).regs)
    (fun b => if ConditionHolds .HI (V8 b).pstate then
      (AddWithCarry64 ((V8 b).regs.read 10#5) (~~~((V8 b).regs.read 1#5)) true).snd
      else PState.ofBits4 0#4)
    0x1005e20#64 (fun b => by rw [exec_ccmp _ _ _ _ rfl rfl, pV8 b]; rfl)
    (hV8.x30 H) (fun b => rfl) ?_
  intro V9 hV9 vV9 pV9 rV9 fV9 mV9
  have nhi : ∀ b, ConditionHolds .HI (V9 b).pstate = false := fun b => by
    rw [fV9 b, fV8 b, rV8 b, y11 b, y9 b]
    rw [cond_hiX]
    have e11 : (BitVec.ofNat 64 (24 * p.iov.length) + p.iovAt).toNat =
        p.iovAt.toNat + 24 * p.iov.length := by
      rw [BitVec.add_comm, toNat_add_of_q806x _ _ (by omega)]
    rw [e11, eaC _ (by omega)]
    by_cases hc : B.toNat - 0x20 + 0xa0 < p.iovAt.toNat + 24 * p.iov.length
    · rw [decide_eq_true hc, if_pos rfl, cond_hiX, y10 b, y1 b, eaC _ (by omega)]
      apply decide_eq_false
      rcases H.iovOff with h0 | h0 | h0 <;> omega
    · rw [decide_eq_false hc, if_neg (by simp)]; exact cond_hi_zero
  -- b.hi abort (not taken)
  refine jGen hH hErr H hV9 0x1005e20#64 0x4e20 (.bCond .HI 0x64#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV9 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V9 b).regs) (fun b => (V9 b).pstate) 0x1005e24#64
    (fun b => by rw [exec_bcond_f' _ _ _ (nhi b), pV9 b]; rfl)
    (hV9.x30 H) (fun b => rfl) ?_
  intro V10 hV10 vV10 pV10 rV10 fV10 mV10
  have z10 : ∀ b, (V10 b).regs = (V7 b).regs := fun b => by rw [rV10 b, rV9 b, rV8 b]
  have zm10 : ∀ b, (V10 b).mem = (U5 b).mem := fun b => by
    rw [mV10 b, mV9 b, mV8 b, mV7 b, mV6 b, mem5 b]
  -- strb wzr, [x19, #0x190]
  refine jStrS hH hErr H hV10 hloC 0x1005e24#64 0x4e24 .B8 (Or.inr rfl) .xzr
    (.Offset (.gpr 19#5) 0x190#64) (B - 0x20#64 + BitVec.ofNat 64 0x220) (fun _ => 0#64) (by rfl) rfl
    (by omega) (by omega) pV10 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, z10 b, rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide),
        regs5 b _ (by decide) (by decide) (by decide) (by decide), r19 b,
        show (0x190#64 : BitVec 64) = BitVec.ofNat 64 0x190 from rfl, addOff])
    (by rw [eaC _ (by omega)]; omega) (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => rfl) ?_
  intro V11 hV11 vV11 fV11 pV11 rV11 mV11
  have z11 : ∀ b, (V11 b).regs = (V7 b).regs := fun b => by rw [rV11 b, z10 b]
  have zm11 : ∀ b, (V11 b).mem = (U5 b).mem.write8 (B - 0x20#64 + BitVec.ofNat 64 0x220) 0#8 :=
    fun b => by rw [mV11 b, zm10 b]; rfl
  have q2 : ∀ b, (V11 b).regs.read 2#5 = len64 p.iov.length := fun b => by
    rw [z11 b, rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide),
      regs5 b _ (by decide) (by decide) (by decide) (by decide), r2 b]
  have hli : ∀ T : Bool → State, JN HInv EInv env p s B ([], p.Q) [] (B - 0x20#64) T →
      (∀ b, (T b).regs = (V11 b).regs) → (∀ b, (T b).mem = (V11 b).mem) →
      LI HInv EInv env p s B U 0 T := fun T hT rT mT => by
    refine ⟨hT, fun b => ?_, fun b => by rw [rT b]; exact q2 b, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b k hk hk0 => absurd hk0 (Nat.not_lt_zero _), ?_⟩
    · rw [rT b, z11 b, y1 b]; simp
    · rw [rT b, z11 b, rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide), x8 b,
        Nat.sub_zero]
    · rw [rT b, z11 b, y9 b]
    · rw [rT b, z11 b, rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide),
        regs5 b _ (by decide) (by decide) (by decide) (by decide), r19 b]
    · rw [rT b, z11 b, rV7 b, rd_ne _ _ _ _ (by rintro rfl; simp at h1), rV6 b,
        rd_ne _ _ _ _ (by rintro rfl; simp at h1),
        regs5 b _ (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
          (by rintro rfl; simp at h1) (by rintro rfl; simp at h1), rUU b i h1 h2]
    · rw [mT b, zm11 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]; exact m8 b
    · rw [mT b, zm11 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]; exact m16 b
    · rw [mT b, zm11 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]; exact m90 b
    · rw [mT b, zm11 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]; exact m98 b
    · rw [mT b, zm11 b, r8w8s]
    · exact ik5.out hH H fun b a ha => by
        rw [mT b, zm11 b, read8_w8_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
          (by rw [eaC _ (by omega)]; omega) ha]
  -- cbz x2, 1005e44
  by_cases hz : p.iov.length = 0
  · refine jGen hH hErr H hV11 0x1005e28#64 0x4e28 (.cbz .W64 false (.gpr 2#5) 0x1c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pV11 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (V11 b).regs) (fun b => (V11 b).pstate) 0x1005e44#64
      (fun b => by rw [exec_cbz_z'' _ _ _ rfl (by rw [q2 b, hz]; rfl), pV11 b]; rfl)
      (hV11.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hin hn16 V (hli V hV rV mV) (fun b => by rw [pV b, if_neg (by omega)])
  · refine jGen hH hErr H hV11 0x1005e28#64 0x4e28 (.cbz .W64 false (.gpr 2#5) 0x1c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pV11 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (V11 b).regs) (fun b => (V11 b).pstate) 0x1005e2c#64
      (fun b => by
        rw [exec_cbz_nz'' _ _ _ rfl (by
          rw [q2 b]; intro e
          have := congrArg BitVec.toNat e
          simp only [len64, BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega), pV11 b]; rfl)
      (hV11.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hin hn16 V (hli V hV rV mV) (fun b => by rw [pV b, if_pos (by omega)])

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyEpi
/-!
# q798 `EVP_AEAD_CTX_openv`: `CopyFrom`'s epilogue (0x1005e78-0x1005e80)

```
1005e78 ldr x19, [sp, #0x10]; ldp x29, x30, [sp], #0x20; ret
```
`cpy_epi`: from `CopyFrom`'s frame at `C = B - 0x20` back to `J` at the return 0x1005c3c.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem exec_retX (s : State) (tgt : BitVec 64) (h : s.regs.read 30#5 = tgt) :
    execInstPure (.ret (.gpr 30#5)) s = { s with pc := tgt } := by
  show s.setPC (s.readReg64 (.gpr 30#5)) = _
  rw [show s.readReg64 (.gpr 30#5) = s.regs.read 30#5 from rfl, h]; rfl

set_option maxHeartbeats 4000000 in
/-- `CopyFrom`'s epilogue. -/
theorem cpy_epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx (B - 0x20#64) T) (hpc : ∀ b, (T b).pc = 0x1005e78#64)
    (m8 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 8) = 0x1005c3c#64)
    (m16 : ∀ b, (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 16) = p.cell)
    (hcont : ∀ V : Bool → State, J HInv EInv env p s B w Lx V → (∀ b, (V b).pc = 0x1005c3c#64) →
      (∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 → (V b).regs.read i = (T b).regs.read i) →
      (∀ b, (V b).regs.read 19#5 = p.cell) → (∀ b, (V b).mem = (T b).mem) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by rw [BitVec.toNat_sub]; simp; omega
  have hloC : p.stackLo.toNat ≤ (B - 0x20#64).toNat := by rw [hC]; omega
  have alC : (B - 0x20#64).toNat % 16 = 0 := by rw [hC]; omega
  have eaC : ∀ o, o < 0x300 → (B - 0x20#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x20 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]
  -- ldr x19, [sp, #0x10]
  refine jLdr hH hErr H hT 0x1005e78#64 0x4e78 .W64 .X64 19#5 (.Offset .sp 0x10#64)
    (B - 0x20#64 + BitVec.ofNat 64 16) (fun _ => p.cell) (by rfl) rfl (by omega) (by omega) rfl
    (by decide) hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) alC _) (fun b => ea_sp (hT.sp b) _)
    (fun b => hT.rwStk H hloC b (by rw [eaC _ (by omega)]; omega)
      (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [m16 b]) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  -- ldp x29, x30, [sp], #0x20
  refine jLdpPost hH hErr H hU1 0x1005e7c#64 0x4e7c 0x20#64 (fun b => (T b).mem.read64 (B - 0x20#64))
    0x1005c3c#64 (by rfl) rfl (by omega) (by omega) (fun b => by rw [pU1 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) alC hloC
    (by rw [BitVec.sub_add_cancel]; exact Nat.le_refl _)
    (by rw [BitVec.sub_add_cancel, hC]; omega) (fun b => by rw [mU1 b])
    (fun b => by rw [mU1 b]; exact m8 b) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  rw [BitVec.sub_add_cancel] at hU2
  -- ret
  refine jGen hH hErr H hU2 0x1005e80#64 0x4e80 (.ret (.gpr 30#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs) (fun b => (U2 b).pstate) 0x1005c3c#64
    (fun b => by rw [exec_retX _ _ (by rw [rU2 b, rd_same])])
    (hU2.x30 H) (fun b => rfl) ?_
  intro V hV vV pV rV fV mV
  refine hcont V hV pV (fun b i h19 h29 h30 => ?_) (fun b => ?_) (fun b => by rw [mV b, mU2 b, mU1 b])
  · rw [rV b, rU2 b, rd_ne _ _ _ _ h30, rd_ne _ _ _ _ h29, rU1 b,
      rd_ne _ _ _ _ h19]
  · rw [rV b, rU2 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rU1 b, rd_same]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpyIn
/-!
# q798 `EVP_AEAD_CTX_openv`: the end of `CopyFrom`'s inline case (0x1005e44-0x1005e58)

```
1005e44 ldr x0, [x19]             ; the old heap pointer: 0
1005e48 strb w2, [x19, #0x190]    ; the count
1005e4c bl OPENSSL_free
1005e50 stp xzr, xzr, [x19]
1005e54 mov w0, #1
1005e58 b 1005e78                 ; the epilogue
```
`cpy_inl`: from the loop's end (`LI … n`) to `cpy_run`'s continuation with `u = 0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem site_free_cpy : (0x1005e50#64 : BitVec 64) ∈ returnSites osslFreeAddr := by decide +kernel

theorem bCX (B : BitVec 64) (o : Nat) :
    B + BitVec.ofNat 64 o = B - 0x20#64 + BitVec.ofNat 64 (o + 0x20) := by
  rw [← addOff, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

theorem lensOf_getD_dup1 (p : ApiArgs) (j : Nat) (hj : j < p.iov.length) :
    (lensOf p).getD j 0 = (p.iov[j]'hj).2.2 := by
  simp [lensOf, List.getD_eq_getElem?_getD, hj]

set_option maxHeartbeats 16000000 in
/-- The inline case's end. -/
theorem cpy_inl {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hR : RB p U) {T : Bool → State} (hT : LI HInv EInv env p s B U p.iov.length T)
    (hpc : ∀ b, (T b).pc = 0x1005e44#64) (hn : p.iov.length ≤ 16)
    (hcont : ∀ (V : Bool → State) (u : BitVec 64), J HInv EInv env p s B ([], p.Q) (arrLx p u) V →
      RB p V → (∀ b, (V b).pc = 0x1005c3c#64) → (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ArrSt p B u (lensOf p) (V b).mem) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by rw [BitVec.toNat_sub]; simp; omega
  have hloC : p.stackLo.toNat ≤ (B - 0x20#64).toNat := by rw [hC]; omega
  have alC : (B - 0x20#64).toNat % 16 = 0 := by rw [hC]; omega
  have eaC : ∀ o, o < 0x300 → (B - 0x20#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x20 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]
  have hJ := hT.jn
  -- ldr x0, [x19]
  refine jLdr hH hErr H hJ 0x1005e44#64 0x4e44 .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64)
    (B - 0x20#64 + BitVec.ofNat 64 0x90) (fun _ => 0#64) (by rfl) rfl (by omega) (by omega) rfl
    (by decide) hpc (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, hT.r19 b, BitVec.add_zero])
    (fun b => hJ.rwStk H hloC b (by rw [eaC _ (by omega)]; omega)
      (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [hT.m90 b]) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- strb w2, [x19, #0x190]
  refine jStrS hH hErr H hV1 hloC 0x1005e48#64 0x4e48 .B8 (Or.inr rfl) (.gpr 2#5)
    (.Offset (.gpr 19#5) 0x190#64) (B - 0x20#64 + BitVec.ofNat 64 0x220)
    (fun _ => len64 p.iov.length) (by rfl) rfl (by omega) (by omega) pV1
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, rV1 b, rd_ne _ _ _ _ (by decide), hT.r19 b,
        show (0x190#64 : BitVec 64) = BitVec.ofNat 64 0x190 from rfl, addOff])
    (by rw [eaC _ (by omega)]; omega) (by rw [eaC _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by
      show (V1 b).regs.read 2#5 = _
      rw [rV1 b, rd_ne _ _ _ _ (by decide)]; exact hT.r2 b) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- bl OPENSSL_free
  refine jGen hH hErr H hV2 0x1005e4c#64 0x4e4c (.bl 0x34c#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pV2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V2 b).regs.write 30#5 0x1005e50#64) (fun b => (V2 b).pstate) osslFreeAddr
    (fun b => by rw [exec_bl_q806x, pV2 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V3 hV3 vV3 pV3 rV3 fV3 mV3
  refine reach_freeNN hH hErr hOs H (SP := B - 0x20#64) (by rw [hC]; omega)
    (by rw [hC]; unfold osslStackNeed heapStackNeed; omega) alC hV3 pV3
    (fun b => by
      rw [rV3 b]; show ((V2 b).regs.write 30#5 _).read 30#5 = _; rw [rd_same]) site_free_cpy (by decide)
    (fun b => by
      rw [rV3 b, rd_ne _ _ _ _ (by decide), rV2 b, rV1 b, rd_same]) ?_
  intro T4 hT4 pT4 rT4 aT4 iT4
  -- stp xzr, xzr, [x19]
  have x19_4 : ∀ b, (T4 b).regs.read 19#5 = B - 0x20#64 + BitVec.ofNat 64 0x90 := fun b => by
    rw [rT4 b _ (by decide) (by decide), rV3 b, rd_ne _ _ _ _ (by decide), rV2 b, rV1 b,
      rd_ne _ _ _ _ (by decide), hT.r19 b]
  refine jStpS hH hErr H hT4 hloC 0x1005e50#64 0x4e50 .xzr .xzr (.Offset (.gpr 19#5) 0#64)
    (B - 0x20#64 + BitVec.ofNat 64 0x90) (fun _ => 0#64) (fun _ => 0#64) (by rfl) rfl (by omega)
    (by omega) pT4 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, x19_4 b, BitVec.add_zero])
    (by rw [eaC _ (by omega)]; omega) (by rw [eaC _ (by omega)]; omega)
    (fun b => rfl) (fun b => rfl) ?_
  intro T5 hT5 vT5 fT5 pT5 rT5 mT5
  -- mov w0, #1
  refine jR hH hErr H hT5 0x1005e54#64 0x4e54 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pT5
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T5 b).regs.write 0#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hT5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T6 hT6 vT6 fT6 pT6 rT6 mT6
  -- b 1005e78
  refine jGen hH hErr H hT6 0x1005e58#64 0x4e58 (.b 0x20#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pT6 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T6 b).regs) (fun b => (T6 b).pstate) 0x1005e78#64
    (fun b => by rw [exec_b, pT6 b]; rfl) (hT6.x30 H) (fun b => rfl) ?_
  intro T7 hT7 vT7 pT7 rT7 fT7 mT7
  -- memory from `T` to `T7`
  have mm7 : ∀ b, (T7 b).mem = ((T4 b).mem.write64 (B - 0x20#64 + BitVec.ofNat 64 0x90) 0#64).write64
      (B - 0x20#64 + BitVec.ofNat 64 0x90 + 8#64) 0#64 := fun b => by
    rw [mT7 b, mT6 b, mT5 b]
  have mm3 : ∀ b, (V3 b).mem = (T b).mem.write8 (B - 0x20#64 + BitVec.ofNat 64 0x220)
      (BitVec.ofNat 8 p.iov.length) := fun b => by
    rw [mV3 b, mV2 b, mV1 b]
    show Mem.write8 _ _ ((len64 p.iov.length).truncate 8) = _
    congr 1
    apply BitVec.eq_of_toNat_eq; simp [len64]
  have e98 : B - 0x20#64 + BitVec.ofNat 64 0x90 + 8#64 = B - 0x20#64 + BitVec.ofNat 64 0x98 :=
    addOff _ 0x90 8
  have hAb : ∀ o, o < 0x290 → Above B (B - 0x20#64) (B - 0x20#64 + BitVec.ofNat 64 o) := by
    intro o ho; unfold Above; rw [eaC _ (by omega)]; omega
  have k64 : ∀ b o, (o + 8 ≤ 0x90 ∨ 0xa0 ≤ o) → o + 8 ≤ 0x220 →
      (T7 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) =
        (T b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 o) := fun b o h1 h2 => by
    rw [mm7 b, e98, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega)]
    rw [read64_congr (P := Above B (B - 0x20#64)) (aT4 b) _ (fun i hi => by
      rw [addOff]; exact hAb _ (by omega)), mm3 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]
  have k8 : ∀ b, (T7 b).mem.read8 (B - 0x20#64 + BitVec.ofNat 64 0x220) =
      BitVec.ofNat 8 p.iov.length := fun b => by
    rw [mm7 b, e98, r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega), aT4 b _ (hAb _ (by omega)), mm3 b, r8w8s]
  have ik7 : IK p s T7 := by
    have ik3 : IK p s V3 := hT.ik.out hH H fun b a ha => by
      rw [mm3 b, read8_w8_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) ha]
    have ik4 : IK p s T4 := fun b a ha => (iT4 b a ha).trans (ik3 b a ha)
    exact ik4.out hH H fun b a ha => by
      rw [mm7 b, e98, read8_w64_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) (by omega) ha,
        read8_w64_out _ _ _ _ (by rw [eaC _ (by omega)]; omega)
        (by rw [eaC _ (by omega)]; omega) (by omega) ha]
  have m70 : ∀ b, (T7 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x90) = 0#64 := fun b => by
    rw [mm7 b, e98, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  have m78 : ∀ b, (T7 b).mem.read64 (B - 0x20#64 + BitVec.ofNat 64 0x98) = 0#64 := fun b => by
    rw [mm7 b, e98, read64_write64_same]
  have r7 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (T7 b).regs.read i = (U b).regs.read i := fun b i h1 h2 => by
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [rT7 b, rT6 b, rd_ne _ _ _ _ n0, rT5 b, rT4 b i (by omega) (by omega), rV3 b,
      rd_ne _ _ _ _ n30, rV2 b, rV1 b, rd_ne _ _ _ _ n0, hT.rU b i h1 h2]
  refine cpy_epi hH hErr H hT7 pT7 (fun b => by rw [k64 b _ (by omega) (by omega)]; exact hT.m8 b)
    (fun b => by rw [k64 b _ (by omega) (by omega)]; exact hT.m16 b) ?_
  intro V hV pV rV r19 mV
  have hn' : ¬ 16 < p.iov.length := by omega
  have rU' : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (V b).regs.read i = (U b).regs.read i := fun b i h1 h2 => by
    rw [rV b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h2)
      (by rintro rfl; simp at h2), r7 b i h1 h2]
  have hA : arrAt p B 0#64 = B - 0x20#64 + BitVec.ofNat 64 0xa0 := by
    unfold arrAt; rw [if_neg hn']; exact bCX B 0x80
  refine hcont V 0#64 (by rw [arrLx_neg hn']; exact hV)
    ⟨r19, fun b => (rU' b 20#5 (by decide) (by decide)).trans (hR.r20 b),
      fun b => (rU' b 21#5 (by decide) (by decide)).trans (hR.r21 b),
      fun b => (rU' b 22#5 (by decide) (by decide)).trans (hR.r22 b),
      fun b => (rU' b 23#5 (by decide) (by decide)).trans (hR.r23 b),
      fun b => (rU' b 24#5 (by decide) (by decide)).trans (hR.r24 b),
      fun b => (rU' b 25#5 (by decide) (by decide)).trans (hR.r25 b),
      fun b => (rU' b 26#5 (by decide) (by decide)).trans (hR.r26 b),
      fun b => (rU' b 28#5 (by decide) (by decide)).trans (hR.r28 b)⟩
    pV (fun b => by
      rw [rV b _ (by decide) (by decide) (by decide), rT7 b, rT6 b, rd_same]; rfl)
    (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) (fun h => absurd h hn')
    (fun b a ha => by rw [mV b]; exact ik7 b a ha)
  · rw [if_neg hn', mV b, show B + 0x70#64 = B - 0x20#64 + BitVec.ofNat 64 0x90 from bCX B 0x70]
    exact m70 b
  · rw [if_neg hn', mV b, show B + 0x78#64 = B - 0x20#64 + BitVec.ofNat 64 0x98 from bCX B 0x78]
    exact m78 b
  · rw [if_neg hn', mV b, show B + 0x200#64 = B - 0x20#64 + BitVec.ofNat 64 0x220 from bCX B 0x200]
    exact k8 b
  · intro j hj
    rw [mV b, hA, addOff, k64 b _ (by omega) (by omega)]
    exact (hT.ent b j hj hj).1
  · intro j hj
    rw [mV b, hA, addOff, show 0xa0 + (24 * j + 8) = 0xa8 + 24 * j by omega,
      k64 b _ (by omega) (by omega)]
    exact (hT.ent b j hj hj).2.1
  · intro j hj
    rw [mV b, hA, addOff, show 0xa0 + (24 * j + 16) = 0xb0 + 24 * j by omega,
      k64 b _ (by omega) (by omega), lensOf_getD_dup1 p j hj]
    exact (hT.ent b j hj hj).2.2

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXHp1
/-!
# q798 `EVP_AEAD_CTX_openv`: the heap case of `CopyFrom`, up to `OPENSSL_free` (0x1005e5c-0x1006098)

```
1005e5c mov x0, x19; bl Array::CopyFrom
1006058 stp x29, x30, [sp, #-0x30]!; stp x22, x21, [sp, #0x10]; mov x22, x0; mov w8, #0x18
1006068 ldp x0, x9, [x0]           ; the old array: (0, 0)
100606c add x10, x2, x2, lsl #1; stp x20, x19, [sp, #0x20]; mov x29, sp; lsl x19, x10, #3
100607c madd x8, x9, x8, x0; add x9, x19, x1; cmp x9, x0; ccmp x8, x1, #0, hi
100608c b.hi abort                 ; never: the old array is empty
1006090 mov x21, x2; mov x20, x1; bl OPENSSL_free
```
`HP2 … U T`: at `OPENSSL_free`'s entry, `Array::CopyFrom`'s frame at `D = B - 0x50`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem exec_madd0 (s : State) (d n m a : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (ha : (a == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) (.gpr a)) s
      = { s with regs := s.regs.write d (s.regs.read a), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, ha, h]

/-- `C + o = D + (o + 0x30)`. -/
theorem cD (B : BitVec 64) (o : Nat) :
    B - 0x20#64 + BitVec.ofNat 64 o = B - 0x50#64 + BitVec.ofNat 64 (o + 0x30) := by
  have e : B - 0x20#64 = B - 0x50#64 + BitVec.ofNat 64 0x30 := by bv_omega
  rw [e, ← addOff, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 0x30)]

set_option maxHeartbeats 16000000 in
/-- From `HS0` at 0x1005e5c to `OPENSSL_free`'s entry. -/
theorem hp_pre {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {U : Bool → State} {T : Bool → State}
    (hT : HS0 HInv EInv env p s B U T) (hpc : ∀ b, (T b).pc = 0x1005e5c#64)
    (hn : 16 < p.iov.length)
    (hcont : ∀ W, HP2 HInv EInv env p s B U W → (∀ b, (W b).pc = osslFreeAddr) → Reach k s W Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by rw [BitVec.toNat_sub]; simp; omega
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have alC : (B - 0x20#64).toNat % 16 = 0 := by rw [hC]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have eaD : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]
  have hJ := hT.jn
  -- mov x0, x19
  refine jR hH hErr H hJ 0x1005e5c#64 0x4e5c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 0#5 ((T b).regs.read 19#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hJ.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- bl Array::CopyFrom
  refine jGen hH hErr H hV1 0x1005e60#64 0x4e60 (.bl 0x1f8#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV1 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V1 b).regs.write 30#5 0x1005e64#64) (fun b => (V1 b).pstate) 0x1006058#64
    (fun b => by rw [exec_bl_q806x, pV1 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V2 hV2 vV2 pV2 rV2 fV2 mV2
  -- stp x29, x30, [sp, #-0x30]!
  refine jStpPre hH hErr H hV2 0x1006058#64 0x5058 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffd0#64
    (B - 0x50#64) (fun b => (V2 b).regs.read 29#5) (fun _ => 0x1005e64#64) (by rfl) rfl (by omega)
    (by omega) pV2 (fun b => H.hra b _ (by decide) (by decide)) (by bv_omega) alC hloD
    (by rw [hD, hC]; omega) (by rw [hC]; omega) (fun b => rfl) (fun b => by
      simp only [CpuState.readReg64]; rw [rV2 b, rd_same]; rfl) ?_
  intro V3 hV3 vV3 fV3 pV3 rV3 mV3
  -- stp x22, x21, [sp, #0x10]
  refine jStpS hH hErr H hV3 hloD 0x100605c#64 0x505c (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x10#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x10) (fun b => (U b).regs.read 22#5)
    (fun b => (U b).regs.read 21#5) (by rfl) rfl (by omega) (by omega) pV3
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV3.sp b) alD _)
    (fun b => ea_sp (hV3.sp b) _) (by rw [eaD _ (by omega)]; omega)
    (by rw [eaD _ (by omega)]; omega)
    (fun b => by
      simp only [CpuState.readReg64]
      rw [rV3 b, rV2 b, rd_ne _ _ _ _ (by decide), rV1 b, rd_ne _ _ _ _ (by decide)]
      exact hT.rU b _ (by decide) (by decide))
    (fun b => by
      simp only [CpuState.readReg64]
      rw [rV3 b, rV2 b, rd_ne _ _ _ _ (by decide), rV1 b, rd_ne _ _ _ _ (by decide)]
      exact hT.rU b _ (by decide) (by decide)) ?_
  intro V4 hV4 vV4 fV4 pV4 rV4 mV4
  -- mov x22, x0
  refine jR hH hErr H hV4 0x1006060#64 0x5060 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V4 b).regs.write 22#5 ((V4 b).regs.read 0#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hV4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V5 hV5 vV5 fV5 pV5 rV5 mV5
  -- mov w8, #0x18
  refine jR hH hErr H hV5 0x1006064#64 0x5064 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0018#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV5
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V5 b).regs.write 8#5 ((0x0018#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V6 hV6 vV6 fV6 pV6 rV6 mV6
  -- the frame writes so far
  have x0_6 : ∀ b, (V6 b).regs.read 0#5 = B - 0x50#64 + BitVec.ofNat 64 0xc0 := fun b => by
    rw [rV6 b, rd_ne _ _ _ _ (by decide), rV5 b, rd_ne _ _ _ _ (by decide), rV4 b, rV3 b, rV2 b,
      rd_ne _ _ _ _ (by decide), rV1 b, rd_same, hT.r19 b, cD]
  have mm6 : ∀ b, (V6 b).mem = ((((T b).mem.write64 (B - 0x50#64) ((V2 b).regs.read 29#5)).write64
      (B - 0x50#64 + BitVec.ofNat 64 8) 0x1005e64#64).write64 (B - 0x50#64 + BitVec.ofNat 64 0x10)
        ((U b).regs.read 22#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x18)
        ((U b).regs.read 21#5) := fun b => by
    rw [mV6 b, mV5 b, mV4 b, ← addOff _ 0x10 8, mV3 b, mV2 b, mV1 b]
  have k6 : ∀ b a, ¬ ((B - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (B - 0x50#64).toNat + 0x30) →
      (V6 b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    have q : ∀ o, o + 8 ≤ 0x30 → (B - 0x50#64).toNat ≤ (B - 0x50#64 + BitVec.ofNat 64 o).toNat ∧
        (B - 0x50#64 + BitVec.ofNat 64 o).toNat + 8 ≤ (B - 0x50#64).toNat + 0x30 := fun o ho => by
      rw [eaD _ (by omega), hD]; omega
    rw [mm6 b, read8_w64_out _ _ _ _ (q 0x18 (by omega)).1 (q 0x18 (by omega)).2 (by omega) ha,
      read8_w64_out _ _ _ _ (q 0x10 (by omega)).1 (q 0x10 (by omega)).2 (by omega) ha,
      read8_w64_out _ _ _ _ (q 8 (by omega)).1 (q 8 (by omega)).2 (by omega) ha,
      read8_w64_out _ _ _ _ (Nat.le_refl _) (by omega) (by omega) ha]
  have k64_6 : ∀ b o, 0x30 ≤ o → o + 8 < 0x300 →
      (V6 b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
        (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o h1 h2 =>
    read64_congr (P := fun a => ¬ ((B - 0x50#64).toNat ≤ a.toNat ∧
      a.toNat < (B - 0x50#64).toNat + 0x30)) (k6 b) _ (fun i hi => by
        rw [addOff, eaD _ (by omega), hD]; omega)
  -- ldp x0, x9, [x0]
  refine jLdp hH hErr H hV6 0x1006068#64 0x5068 0#5 9#5 (.Offset (.gpr 0#5) 0#64)
    (B - 0x50#64 + BitVec.ofNat 64 0xc0) (fun _ => 0#64) (fun _ => 0#64) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV6 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg rfl, x0_6 b, BitVec.add_zero])
    (fun b => hV6.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV6.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => by rw [k64_6 b _ (by omega) (by omega), ← cD]; exact hT.m90 b)
    (fun b => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff,
        k64_6 b _ (by omega) (by omega), ← cD]; exact hT.m98 b) ?_
  intro V7 hV7 vV7 fV7 pV7 rV7 mV7
  -- add x10, x2, x2, lsl #1
  refine jR hH hErr H hV7 0x100606c#64 0x506c (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV7
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V7 b).regs.write 10#5 ((V7 b).regs.read 2#5 + (V7 b).regs.read 2#5 <<< 1))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 10#5 by decide)]; exact hV7.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V8 hV8 vV8 fV8 pV8 rV8 mV8
  -- stp x20, x19, [sp, #0x20]
  refine jStpS hH hErr H hV8 hloD 0x1006070#64 0x5070 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x20#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x20) (fun b => (U b).regs.read 20#5)
    (fun b => B - 0x50#64 + BitVec.ofNat 64 0xc0) (by rfl) rfl (by omega) (by omega) pV8
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV8.sp b) alD _)
    (fun b => ea_sp (hV8.sp b) _) (by rw [eaD _ (by omega)]; omega)
    (by rw [eaD _ (by omega)]; omega)
    (fun b => by
      simp only [CpuState.readReg64]
      rw [rV8 b, rd_ne _ _ _ _ (by decide), rV7 b, rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide), rV5 b,
        rd_ne _ _ _ _ (by decide), rV4 b, rV3 b, rV2 b, rd_ne _ _ _ _ (by decide), rV1 b,
        rd_ne _ _ _ _ (by decide)]
      exact hT.rU b _ (by decide) (by decide))
    (fun b => by
      simp only [CpuState.readReg64]
      rw [rV8 b, rd_ne _ _ _ _ (by decide), rV7 b, rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide), rV5 b,
        rd_ne _ _ _ _ (by decide), rV4 b, rV3 b, rV2 b, rd_ne _ _ _ _ (by decide), rV1 b,
        rd_ne _ _ _ _ (by decide), hT.r19 b, cD]; rfl) ?_
  intro V9 hV9 vV9 fV9 pV9 rV9 mV9
  have rr9 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 22#5 → i ≠ 30#5 →
      (V9 b).regs.read i = (T b).regs.read i := fun b i n0 n8 n9 n10 n22 n30 => by
    rw [rV9 b, rV8 b, rd_ne _ _ _ _ n10, rV7 b, rd_ne _ _ _ _ n9, rd_ne _ _ _ _ n0, rV6 b,
      rd_ne _ _ _ _ n8, rV5 b, rd_ne _ _ _ _ n22, rV4 b, rV3 b, rV2 b, rd_ne _ _ _ _ n30, rV1 b,
      rd_ne _ _ _ _ n0]
  have x10_9 : ∀ b, (V9 b).regs.read 10#5 = len64 p.iov.length + len64 p.iov.length <<< 1 :=
    fun b => by
      rw [rV9 b, rV8 b, rd_same, rV7 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rV6 b, rd_ne _ _ _ _ (by decide), rV5 b, rd_ne _ _ _ _ (by decide), rV4 b, rV3 b, rV2 b,
        rd_ne _ _ _ _ (by decide), rV1 b, rd_ne _ _ _ _ (by decide), hT.r2 b]
  have x0_9 : ∀ b, (V9 b).regs.read 0#5 = 0#64 := fun b => by
    rw [rV9 b, rV8 b, rd_ne _ _ _ _ (by decide), rV7 b, rd_ne _ _ _ _ (by decide), rd_same]
  have x9_9 : ∀ b, (V9 b).regs.read 9#5 = 0#64 := fun b => by
    rw [rV9 b, rV8 b, rd_ne _ _ _ _ (by decide), rV7 b, rd_same]
  have x22_9 : ∀ b, (V9 b).regs.read 22#5 = B - 0x50#64 + BitVec.ofNat 64 0xc0 := fun b => by
    rw [rV9 b, rV8 b, rd_ne _ _ _ _ (by decide), rV7 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rV6 b, rd_ne _ _ _ _ (by decide), rV5 b, rd_same, rV4 b, rV3 b,
      rV2 b, rd_ne _ _ _ _ (by decide), rV1 b, rd_same, hT.r19 b, cD]
  have x1_9 : ∀ b, (V9 b).regs.read 1#5 = p.iovAt := fun b => by
    rw [rr9 b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hT.r1 b]
  have x2_9 : ∀ b, (V9 b).regs.read 2#5 = len64 p.iov.length := fun b => by
    rw [rr9 b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hT.r2 b]
  have mm9 : ∀ b, (V9 b).mem = ((V6 b).mem.write64 (B - 0x50#64 + BitVec.ofNat 64 0x20)
      ((U b).regs.read 20#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x28)
        (B - 0x50#64 + BitVec.ofNat 64 0xc0) := fun b => by
    rw [mV9 b, mV8 b, mV7 b, addOff]
  -- mov x29, sp
  refine jR hH hErr H hV9 0x1006074#64 0x5074 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV9
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V9 b).regs.write 29#5 ((V9 b).sp + (0x000#12).zeroExtend 64))
    (fun b => exec_addfromsp_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 29#5 by decide)]; exact hV9.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V10 hV10 vV10 fV10 pV10 rV10 mV10
  -- lsl x19, x10, #3
  refine jR hH hErr H hV10 0x1006078#64 0x5078 (.bitfield .W64 .UBFM (.gpr 19#5) (.gpr 10#5) 61 60)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV10
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V10 b).regs.write 19#5 ((V10 b).regs.read 10#5 <<< 3))
    (fun b => exec_lsl3 _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 19#5 by decide)]; exact hV10.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V11 hV11 vV11 fV11 pV11 rV11 mV11
  have x19_11 : ∀ b, (V11 b).regs.read 19#5 = BitVec.ofNat 64 (24 * p.iov.length) := fun b => by
    rw [rV11 b, rd_same, rV10 b, rd_ne _ _ _ _ (by decide), x10_9 b, lsl24 _ (by omega)]
  -- madd x8, x9, x8, x0
  refine jR hH hErr H hV11 0x100607c#64 0x507c (.dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) (.gpr 0#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV11
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V11 b).regs.write 8#5 ((V11 b).regs.read 0#5))
    (fun b => exec_madd0 _ _ _ _ _ rfl rfl rfl rfl (by
      rw [rV11 b, rd_ne _ _ _ _ (by decide), rV10 b, rd_ne _ _ _ _ (by decide), x9_9 b]))
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV11.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V12 hV12 vV12 fV12 pV12 rV12 mV12
  -- add x9, x19, x1
  refine jR hH hErr H hV12 0x1006080#64 0x5080 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 19#5) (.gpr 1#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV12
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V12 b).regs.write 9#5 ((V12 b).regs.read 19#5 + (V12 b).regs.read 1#5))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 9#5 by decide)]; exact hV12.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V13 hV13 vV13 fV13 pV13 rV13 mV13
  have rr13 : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 19#5 → i ≠ 29#5 →
      (V13 b).regs.read i = (V9 b).regs.read i := fun b i n8 n9 n19 n29 => by
    rw [rV13 b, rd_ne _ _ _ _ n9, rV12 b, rd_ne _ _ _ _ n8, rV11 b, rd_ne _ _ _ _ n19, rV10 b,
      rd_ne _ _ _ _ n29]
  have x8_13 : ∀ b, (V13 b).regs.read 8#5 = 0#64 := fun b => by
    rw [rV13 b, rd_ne _ _ _ _ (by decide), rV12 b, rd_same, rV11 b, rd_ne _ _ _ _ (by decide),
      rV10 b, rd_ne _ _ _ _ (by decide), x0_9 b]
  have x1_13 : ∀ b, (V13 b).regs.read 1#5 = p.iovAt := fun b => by
    rw [rr13 b _ (by decide) (by decide) (by decide) (by decide), x1_9 b]
  -- cmp x9, x0
  refine jGen hH hErr H hV13 0x1006084#64 0x5084 (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 0#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV13 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V13 b).regs)
    (fun b => (AddWithCarry64 ((V13 b).regs.read 9#5) (~~~((V13 b).regs.read 0#5)) true).snd)
    0x1006088#64 (fun b => by rw [exec_cmp _ _ _ rfl rfl, pV13 b]; rfl)
    (hV13.x30 H) (fun b => rfl) ?_
  intro V14 hV14 vV14 pV14 rV14 fV14 mV14
  -- ccmp x8, x1, #0, hi
  refine jGen hH hErr H hV14 0x1006088#64 0x5088 (.condCompareReg .W64 true (.gpr 8#5) (.gpr 1#5) 0x0#4 .HI)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV14 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V14 b).regs)
    (fun b => if ConditionHolds .HI (V14 b).pstate then
      (AddWithCarry64 ((V14 b).regs.read 8#5) (~~~((V14 b).regs.read 1#5)) true).snd
      else PState.ofBits4 0#4)
    0x100608c#64 (fun b => by rw [exec_ccmp _ _ _ _ rfl rfl, pV14 b]; rfl)
    (hV14.x30 H) (fun b => rfl) ?_
  intro V15 hV15 vV15 pV15 rV15 fV15 mV15
  have nhi : ∀ b, ConditionHolds .HI (V15 b).pstate = false := fun b => by
    rw [fV15 b]
    split
    · rw [rV14 b, x8_13 b, x1_13 b, cond_hiX]; simp
    · exact cond_hi_zero
  -- b.hi abort (not taken)
  refine jGen hH hErr H hV15 0x100608c#64 0x508c (.bCond .HI 0x90#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV15 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V15 b).regs) (fun b => (V15 b).pstate) 0x1006090#64
    (fun b => by rw [exec_bcond_f' _ _ _ (nhi b), pV15 b]; rfl)
    (hV15.x30 H) (fun b => rfl) ?_
  intro V16 hV16 vV16 pV16 rV16 fV16 mV16
  have rr16 : ∀ b, (V16 b).regs = (V13 b).regs := fun b => by rw [rV16 b, rV15 b, rV14 b]
  -- mov x21, x2
  refine jR hH hErr H hV16 0x1006090#64 0x5090 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV16
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V16 b).regs.write 21#5 ((V16 b).regs.read 2#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 21#5 by decide)]; exact hV16.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V17 hV17 vV17 fV17 pV17 rV17 mV17
  -- mov x20, x1
  refine jR hH hErr H hV17 0x1006094#64 0x5094 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV17
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V17 b).regs.write 20#5 ((V17 b).regs.read 1#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 20#5 by decide)]; exact hV17.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V18 hV18 vV18 fV18 pV18 rV18 mV18
  -- bl OPENSSL_free
  refine jGen hH hErr H hV18 0x1006098#64 0x5098 (.bl 0x100#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV18 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V18 b).regs.write 30#5 0x100609c#64) (fun b => (V18 b).pstate) osslFreeAddr
    (fun b => by rw [exec_bl_q806x, pV18 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro W hW vW pW rW fW mW
  have rrW : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 →
      i ≠ 29#5 → i ≠ 30#5 → (W b).regs.read i = (V9 b).regs.read i :=
    fun b i n8 n9 n19 n20 n21 n29 n30 => by
      rw [rW b, rd_ne _ _ _ _ n30, rV18 b, rd_ne _ _ _ _ n20, rV17 b, rd_ne _ _ _ _ n21, rr16 b,
        rr13 b i n8 n9 n19 n29]
  have mW9 : ∀ b, (W b).mem = (V9 b).mem := fun b => by
    rw [mW b, mV18 b, mV17 b, mV16 b, mV15 b, mV14 b, mV13 b, mV12 b, mV11 b, mV10 b]
  have q : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o := eaD
  have k9 : ∀ b a, ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) →
      (W b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    rw [mW9 b, mm9 b, read8_w64_out _ _ _ _ (by rw [q _ (by omega)]; omega)
        (by rw [q _ (by omega)]; omega) (by omega) ha,
      read8_w64_out _ _ _ _ (by rw [q _ (by omega)]; omega) (by rw [q _ (by omega)]; omega)
        (by omega) ha, k6 b a (by rw [hD]; omega)]
  refine hcont W ⟨hW, fun b => ?_, fun b => by rw [rW b, rd_same], fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    hT.ik.out hH H k9⟩ pW
  · rw [rrW b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x0_9 b]
  · rw [rW b, rd_ne _ _ _ _ (by decide), rV18 b, rd_ne _ _ _ _ (by decide), rV17 b,
      rd_ne _ _ _ _ (by decide), rr16 b, rV13 b, rd_ne _ _ _ _ (by decide), rV12 b,
      rd_ne _ _ _ _ (by decide), x19_11 b]
  · rw [rW b, rd_ne _ _ _ _ (by decide), rV18 b, rd_same, rV17 b, rd_ne _ _ _ _ (by decide),
      rr16 b, x1_13 b]
  · rw [rW b, rd_ne _ _ _ _ (by decide), rV18 b, rd_ne _ _ _ _ (by decide), rV17 b, rd_same,
      rr16 b, rr13 b _ (by decide) (by decide) (by decide) (by decide), x2_9 b]
  · rw [rrW b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x22_9 b]
  · have n : ∀ j : BitVec 5, j.toNat < 23 → i ≠ j := fun j hj => by rintro rfl; omega
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    have n29 : i ≠ 29#5 := by rintro rfl; simp at h2
    rw [rrW b i (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))
      (n _ (by decide)) n29 n30, rr9 b i (n _ (by decide)) (n _ (by decide)) (n _ (by decide))
      (n _ (by decide)) (n _ (by decide)) n30, hT.rU b i (by omega) h2]
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), mm6 b,
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), mm6 b,
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), mm6 b, read64_write64_same]
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · rw [mW9 b, mm9 b, read64_write64_same]
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), k64_6 b _ (by omega) (by omega), ← cD]
    exact hT.m8 b
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), k64_6 b _ (by omega) (by omega), ← cD]
    exact hT.m16 b
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), k64_6 b _ (by omega) (by omega), ← cD]
    exact hT.m90 b
  · rw [mW9 b, mm9 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), k64_6 b _ (by omega) (by omega), ← cD]
    exact hT.m98 b
  · rw [mW9 b, mm9 b, r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega), k6 b _ (by rw [q _ (by omega)]; omega),
      ← cD]
    exact hT.m220 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXHp2
/-!
# q798 `EVP_AEAD_CTX_openv`: the heap case of `CopyFrom`, `OPENSSL_free` to the copy loop
(0x1006098-0x10060ec)

```
1006098 bl OPENSSL_free            ; of the old (empty) array
100609c stp xzr, xzr, [x22]; cbz x21, ...
10060a4 mov x8, #0x0aaaaaaaaaaaaaab; cmp x21, x8; b.cc 10060dc
10060dc mov x0, x19; bl OPENSSL_malloc
10060e4 str x0, [x22]; cbz x0, ...; str x21, [x22, #8]
```
`LH … U u j T`: round `j` of the heap copy loop (0x10060f0) into the block `u`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem exec_movk64X (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat)
    (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVK (.gpr d) imm hw) s
      = { s with regs := s.regs.write d ((s.regs.read d &&& ~~~(0xffff#64 <<< hw)) |||
          imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true, if_false]
  try rfl

theorem cond_ccX (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).snd = decide (x.toNat < y.toNat) := by
  show (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [addWC_c]; by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_false (show ¬ x.toNat < y.toNat by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (show x.toNat < y.toNat by omega)]; rfl

theorem site_free_hp : (0x100609c#64 : BitVec 64) ∈ returnSites osslFreeAddr := by decide +kernel

theorem site_malloc_hp : (0x10060e4#64 : BitVec 64) ∈ returnSites osslMallocAddr := by
  decide +kernel

/-- The block's numbers. -/
theorem blk_nat {others : BitVec 64 → Prop} {L : Live} {m : Memory} {u : BitVec 64} {N : Nat}
    (hf : FreshBlock others L m (u - 8#64) N) :
    (u - 8#64).toNat + 8 = u.toNat ∧ (u - 8#64).toNat + N ≤ 2 ^ 48 ∧ u.toNat % 16 = 8 := by
  obtain ⟨-, -, hal, hle, -⟩ := hf
  have e : u = u - 8#64 + 8#64 := by rw [BitVec.sub_add_cancel]
  have e2 : u.toNat = (u - 8#64).toNat + 8 := by
    conv => lhs; rw [e]
    exact toNat_add_of_q806x _ 8 (by omega)
  omega

/-- Block bytes are off the stack below the entry `sp`. -/
theorem blk_off {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (H : Hyp HInv EInv env p s B) {L : Live} {m : Memory}
    {x : BitVec 64} {N : Nat} (hf : FreshBlock env.others L m x N) {a : BitVec 64}
    (ha : InRange x N a) : ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) := by
  intro ⟨h1, h2⟩
  have := H.h48
  apply (hf.2.2.2.2 a ha).2.2.1
  exact H.stkO false a (by
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

set_option maxHeartbeats 16000000 in
/-- From `OPENSSL_free`'s entry to the copy loop. -/
theorem hp_mid {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    {W : Bool → State} (hW : HP2 HInv EInv env p s B U W) (hpc : ∀ b, (W b).pc = osslFreeAddr)
    (hn : 16 < p.iov.length)
    (hcont : ∀ u T, LH HInv EInv env p s B U u 0 T → (∀ b, (T b).pc = 0x10060f0#64) →
      Reach k s T Q) :
    Reach k s W Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have eaD : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]
  have hAb : ∀ o, o < 0x2c0 → Above B (B - 0x50#64) (B - 0x50#64 + BitVec.ofNat 64 o) := by
    intro o ho; unfold Above; rw [eaD _ (by omega)]; omega
  have nlen : len64 p.iov.length ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- OPENSSL_free(NULL)
  refine reach_freeNN hH hErr hOs H (SP := B - 0x50#64) (by rw [hD]; omega)
    (by rw [hD]; unfold osslStackNeed heapStackNeed; omega) alD hW.jn hpc
    hW.r30 site_free_hp (by decide) hW.r0 ?_
  intro T1 hT1 pT1 rT1 aT1 iT1
  have k1 : ∀ b o, o < 0x2b8 → (T1 b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
      (W b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o ho =>
    read64_congr (P := Above B (B - 0x50#64)) (aT1 b) _ (fun i hi => by
      rw [addOff]; exact hAb _ (by omega))
  -- stp xzr, xzr, [x22]
  refine jStpS hH hErr H hT1 hloD 0x100609c#64 0x509c .xzr .xzr (.Offset (.gpr 22#5) 0#64)
    (B - 0x50#64 + BitVec.ofNat 64 0xc0) (fun _ => 0#64) (fun _ => 0#64) (by rfl) rfl (by omega)
    (by omega) pT1 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, rT1 b _ (by decide) (by decide), hW.r22 b, BitVec.add_zero])
    (by rw [eaD _ (by omega)]; omega) (by rw [eaD _ (by omega)]; omega)
    (fun b => rfl) (fun b => rfl) ?_
  intro T2 hT2 vT2 fT2 pT2 rT2 mT2
  have r2 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T2 b).regs.read i = (W b).regs.read i := fun b i h1 h2 => by rw [rT2 b, rT1 b i h1 h2]
  -- cbz x21 (not taken)
  refine jGen hH hErr H hT2 0x10060a0#64 0x50a0 (.cbz .W64 false (.gpr 21#5) 0x68#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pT2 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T2 b).regs) (fun b => (T2 b).pstate) 0x10060a4#64
    (fun b => by
      rw [exec_cbz_nz'' _ _ _ rfl (by rw [r2 b _ (by decide) (by decide), hW.r21 b]; exact nlen),
        pT2 b]; rfl)
    (hT2.x30 H) (fun b => rfl) ?_
  intro T3 hT3 vT3 pT3 rT3 fT3 mT3
  -- mov x8, #0xaaaaaaaaaaaaaaaa; movk x8, #0xaaab; movk x8, #0x0aaa, lsl #48
  refine jR hH hErr H hT3 0x10060a4#64 0x50a4 (.logicalImm .W64 .ORR (.gpr 8#5) .xzr 0xaaaaaaaaaaaaaaaa#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pT3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T3 b).regs.write 8#5 0xaaaaaaaaaaaaaaaa#64) (fun b => exec_movimm _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T4 hT4 vT4 fT4 pT4 rT4 mT4
  refine jR hH hErr H hT4 0x10060a8#64 0x50a8 (.moveWide .W64 .MOVK (.gpr 8#5) 0xaaab#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pT4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T4 b).regs.write 8#5 (((T4 b).regs.read 8#5 &&& ~~~(0xffff#64 <<< 0)) |||
      (0xaaab#16).zeroExtend 64 <<< 0)) (fun b => exec_movk64X _ _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T5 hT5 vT5 fT5 pT5 rT5 mT5
  refine jR hH hErr H hT5 0x10060ac#64 0x50ac (.moveWide .W64 .MOVK (.gpr 8#5) 0x0aaa#16 48)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pT5
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T5 b).regs.write 8#5 (((T5 b).regs.read 8#5 &&& ~~~(0xffff#64 <<< 48)) |||
      (0x0aaa#16).zeroExtend 64 <<< 48)) (fun b => exec_movk64X _ _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T6 hT6 vT6 fT6 pT6 rT6 mT6
  have x8_6 : ∀ b, (T6 b).regs.read 8#5 = 0x0aaaaaaaaaaaaaab#64 := fun b => by
    rw [rT6 b, rd_same, rT5 b, rd_same, rT4 b, rd_same]; decide
  have r6 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T6 b).regs.read i = (W b).regs.read i := fun b i h1 h2 => by
    have n8 : i ≠ 8#5 := by rintro rfl; simp at h1
    rw [rT6 b, rd_ne _ _ _ _ n8, rT5 b, rd_ne _ _ _ _ n8, rT4 b, rd_ne _ _ _ _ n8, rT3 b,
      r2 b i h1 h2]
  -- cmp x21, x8
  refine jGen hH hErr H hT6 0x10060b0#64 0x50b0 (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 8#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pT6 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T6 b).regs)
    (fun b => (AddWithCarry64 ((T6 b).regs.read 21#5) (~~~((T6 b).regs.read 8#5)) true).snd)
    0x10060b4#64 (fun b => by rw [exec_cmp _ _ _ rfl rfl, pT6 b]; rfl)
    (hT6.x30 H) (fun b => rfl) ?_
  intro T7 hT7 vT7 pT7 rT7 fT7 mT7
  have cc : ∀ b, ConditionHolds .CC (T7 b).pstate = true := fun b => by
    rw [fT7 b, x8_6 b, r6 b _ (by decide) (by decide), hW.r21 b, cond_ccX]
    apply decide_eq_true
    simp only [len64, BitVec.toNat_ofNat]; omega
  -- b.cc 10060dc (taken)
  refine jGen hH hErr H hT7 0x10060b4#64 0x50b4 (.bCond .CC 0x28#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pT7 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T7 b).regs) (fun b => (T7 b).pstate) 0x10060dc#64
    (fun b => by rw [exec_bcond_t' _ _ _ (cc b), pT7 b]; rfl)
    (hT7.x30 H) (fun b => rfl) ?_
  intro T8 hT8 vT8 pT8 rT8 fT8 mT8
  -- mov x0, x19
  refine jR hH hErr H hT8 0x10060dc#64 0x50dc (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pT8 b])
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T8 b).regs.write 0#5 ((T8 b).regs.read 19#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hT8.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T9 hT9 vT9 fT9 pT9 rT9 mT9
  -- bl OPENSSL_malloc
  refine jGen hH hErr H hT9 0x10060e0#64 0x50e0 (.bl 0x40#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pT9 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T9 b).regs.write 30#5 0x10060e4#64) (fun b => (T9 b).pstate) osslMallocAddr
    (fun b => by rw [exec_bl_q806x, pT9 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro T10 hT10 vT10 pT10 rT10 fT10 mT10
  have r10 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T10 b).regs.read i = (W b).regs.read i := fun b i h1 h2 => by
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [rT10 b, rd_ne _ _ _ _ n30, rT9 b, rd_ne _ _ _ _ n0, rT8 b, rT7 b, r6 b i h1 h2]
  have m10 : ∀ b, (T10 b).mem = (T2 b).mem := fun b => by
    rw [mT10 b, mT9 b, mT8 b, mT7 b, mT6 b, mT5 b, mT4 b, mT3 b]
  refine reach_mallocN hH hErr hOs H (SP := B - 0x50#64) (by rw [hD]; omega)
    (by rw [hD]; unfold osslStackNeed heapStackNeed; omega) alD hn hT10 pT10
    (fun b => by rw [rT10 b]; show ((T9 b).regs.write 30#5 _).read 30#5 = _; rw [rd_same])
    site_malloc_hp (by decide)
    (fun b => by
      rw [rT10 b, rd_ne _ _ _ _ (by decide), rT9 b, rd_same, rT8 b, rT7 b,
        r6 b _ (by decide) (by decide), hW.r19 b]) ?_
  intro T11 u hT11 pT11 rT11 aT11 x0_11 pre11 fr11 iT11
  obtain ⟨bu1, bu2, bu3⟩ := blk_nat fr11
  have r11 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T11 b).regs.read i = (W b).regs.read i := fun b i h1 h2 => by
    rw [rT11 b i h1 h2, r10 b i h1 h2]
  -- str x0, [x22]
  refine jStrS hH hErr H hT11 hloD 0x10060e4#64 0x50e4 .X64 (Or.inl rfl) (.gpr 0#5)
    (.Offset (.gpr 22#5) 0#64) (B - 0x50#64 + BitVec.ofNat 64 0xc0) (fun _ => u) (by rfl) rfl
    (by omega) (by omega) pT11 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, r11 b _ (by decide) (by decide), hW.r22 b, BitVec.add_zero])
    (by rw [eaD _ (by omega)]; omega) (by rw [eaD _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by simp only [CpuState.readReg64]; exact x0_11 b) ?_
  intro T12 hT12 vT12 fT12 pT12 rT12 mT12
  -- cbz x0 (not taken)
  have nu : u ≠ 0#64 := by
    intro e; subst e; simp at bu1
  refine jGen hH hErr H hT12 0x10060e8#64 0x50e8 (.cbz .W64 false (.gpr 0#5) 0x24#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pT12 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T12 b).regs) (fun b => (T12 b).pstate) 0x10060ec#64
    (fun b => by
      rw [exec_cbz_nz'' _ _ _ rfl (by rw [rT12 b, x0_11 b]; exact nu), pT12 b]; rfl)
    (hT12.x30 H) (fun b => rfl) ?_
  intro T13 hT13 vT13 pT13 rT13 fT13 mT13
  -- str x21, [x22, #8]
  refine jStrS hH hErr H hT13 hloD 0x10060ec#64 0x50ec .X64 (Or.inl rfl) (.gpr 21#5)
    (.Offset (.gpr 22#5) 8#64) (B - 0x50#64 + BitVec.ofNat 64 0xc8) (fun _ => len64 p.iov.length)
    (by rfl) rfl (by omega) (by omega) pT13 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, rT13 b, rT12 b, r11 b _ (by decide) (by decide), hW.r22 b,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff])
    (by rw [eaD _ (by omega)]; omega) (by rw [eaD _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by
      simp only [CpuState.readReg64]
      rw [rT13 b, rT12 b, r11 b _ (by decide) (by decide), hW.r21 b]; rfl) ?_
  intro T14 hT14 vT14 fT14 pT14 rT14 mT14
  have rr14 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T14 b).regs.read i = (W b).regs.read i := fun b i h1 h2 => by
    rw [rT14 b, rT13 b, rT12 b, r11 b i h1 h2]
  have mm14 : ∀ b, (T14 b).mem = ((T11 b).mem.write64 (B - 0x50#64 + BitVec.ofNat 64 0xc0) u).write64
      (B - 0x50#64 + BitVec.ofNat 64 0xc8) (len64 p.iov.length) := fun b => by
    rw [mT14 b, mT13 b, mT12 b]; rfl
  have mm2 : ∀ b, (T2 b).mem = ((T1 b).mem.write64 (B - 0x50#64 + BitVec.ofNat 64 0xc0) 0#64).write64
      (B - 0x50#64 + BitVec.ofNat 64 0xc8) 0#64 := fun b => by
    rw [mT2 b, addOff]
  -- stack bytes below 0xc0, from `W`
  have kk : ∀ b o, o + 8 ≤ 0xc0 → (T14 b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
      (W b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o ho => by
    rw [mm14 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      read64_congr (P := Above B (B - 0x50#64)) (aT11 b) _ (fun i hi => by
        rw [addOff]; exact hAb _ (by omega)), m10 b, mm2 b,
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), k1 b _ (by omega)]
  have hstk : ∀ b a, ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) →
      (T14 b).mem.read8 a = (T11 b).mem.read8 a := fun b a ha => by
    rw [mm14 b, read8_w64_out _ _ _ _ (by rw [eaD _ (by omega)]; omega)
        (by rw [eaD _ (by omega)]; omega) (by omega) ha,
      read8_w64_out _ _ _ _ (by rw [eaD _ (by omega)]; omega)
        (by rw [eaD _ (by omega)]; omega) (by omega) ha]
  have ik14 : IK p s T14 := by
    have ik1 : IK p s T1 := fun b a ha => (iT1 b a ha).trans (hW.ik b a ha)
    have ik2 : IK p s T2 := ik1.out hH H fun b a ha => by
      rw [mm2 b, read8_w64_out _ _ _ _ (by rw [eaD _ (by omega)]; omega)
          (by rw [eaD _ (by omega)]; omega) (by omega) ha,
        read8_w64_out _ _ _ _ (by rw [eaD _ (by omega)]; omega)
          (by rw [eaD _ (by omega)]; omega) (by omega) ha]
    have ik11 : IK p s T11 := fun b a ha => (iT11 b a ha).trans (by rw [m10 b]; exact ik2 b a ha)
    exact ik11.out hH H hstk
  refine hcont u T14 ⟨hT14, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i h1 h2 => by rw [rr14 b i (by omega) (by omega)]; exact hW.rU b i h1 h2,
    fun b => by rw [kk b _ (by omega)]; exact hW.s8 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.s10 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.s18 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.s20 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.s28 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.m38 b,
    fun b => by rw [kk b _ (by omega)]; exact hW.m40 b,
    fun b => by rw [mm14 b, r64w64 _ _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same],
    fun b => by rw [mm14 b, read64_write64_same], fun b => ?_, fun b => ?_,
    fun b k hk hk0 => absurd hk0 (Nat.not_lt_zero _), ik14⟩ pT14
  · rw [rT14 b, rT13 b, rT12 b, x0_11 b]; simp
  · rw [rr14 b _ (by decide) (by decide), hW.r19 b, Nat.sub_zero]
  · rw [rr14 b _ (by decide) (by decide), hW.r20 b]; simp
  · rw [mm14 b, r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega), aT11 b _ (hAb _ (by omega)), m10 b, mm2 b,
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega),
      r8w64 _ _ _ _ _ (by omega) (by omega) (by omega), aT1 b _ (hAb _ (by omega))]
    exact hW.m250 b
  · rw [readLe_congr' 8 (u - 8#64) (fun i hi => hstk b _ (blk_off H fr11 (by
      unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega)))]
    exact pre11 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXHpLoop
/-!
# q798 `EVP_AEAD_CTX_openv`: the heap copy loop of `Array::CopyFrom` (0x10060f0-0x1006104)

```
10060f0 ldr x8, [x20, #0x10]      ; iovec[j].len
10060f4 ldr q0, [x20], #0x18      ; iovec[j].out, .in
10060f8 subs x19, x19, #0x18
10060fc str x8, [x0, #0x10]
1006100 str q0, [x0], #0x18       ; into the block
1006104 b.ne 10060f0
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f' read8_write64_cong)

theorem r8_w64_far (m : Memory) (x v a : BitVec 64) (hx : x.toNat + 8 ≤ 2 ^ 48)
    (h : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) : (m.write64 x v).read8 a = m.read8 a :=
  read8_w64_out _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) hx (by omega)

theorem r8_w128_far (m : Memory) (x a : BitVec 64) (v : BitVec 128) (hx : x.toNat + 16 ≤ 2 ^ 48)
    (h : a.toNat < x.toNat ∨ x.toNat + 16 ≤ a.toNat) : (m.write128 x v).read8 a = m.read8 a :=
  read8_w128_out _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) hx (by omega)

theorem r64_w64_far (m : Memory) (x v y : BitVec 64) (hx : x.toNat + 8 ≤ 2 ^ 48)
    (hy : y.toNat + 8 < 2 ^ 64) (h : y.toNat + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ y.toNat) :
    (m.write64 x v).read64 y = m.read64 y :=
  read64_congr (P := fun a => a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat)
    (fun a ha => r8_w64_far _ _ _ _ hx ha) _ (fun i hi => by
      show _ ∨ _; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

theorem r64_w128_far (m : Memory) (x y : BitVec 64) (v : BitVec 128) (hx : x.toNat + 16 ≤ 2 ^ 48)
    (hy : y.toNat + 8 < 2 ^ 64) (h : y.toNat + 8 ≤ x.toNat ∨ x.toNat + 16 ≤ y.toNat) :
    (m.write128 x v).read64 y = m.read64 y :=
  read64_congr (P := fun a => a.toNat < x.toNat ∨ x.toNat + 16 ≤ a.toNat)
    (fun a ha => r8_w128_far _ _ _ _ hx ha) _ (fun i hi => by
      show _ ∨ _; rw [toNat_add_of_q806x _ _ (by omega)]; omega)

theorem w64_in_eq (m m' : Memory) (x v a : BitVec 64) (hx : x.toNat + 8 < 2 ^ 64)
    (h : InRange x 8 a) : (m.write64 x v).read8 a = (m'.write64 x v).read8 a := by
  refine read8_write64_cong _ _ _ _ _ (fun hn => absurd ?_ (hn (a.toNat - x.toNat) (by
    unfold InRange at h; omega)))
  apply BitVec.eq_of_toNat_eq; unfold InRange at h; rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem w128_in_eq (m m' : Memory) (x a : BitVec 64) (v : BitVec 128) (hx : x.toNat + 16 < 2 ^ 64)
    (h : InRange x 16 a) : (m.write128 x v).read8 a = (m'.write128 x v).read8 a := by
  unfold Mem.write128; simp only
  have e8 : (x + 8#64).toNat = x.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  by_cases h8 : x.toNat + 8 ≤ a.toNat
  · exact w64_in_eq _ _ _ _ _ (by omega) (by unfold InRange at h ⊢; rw [e8]; omega)
  · refine read8_write64_cong _ _ _ _ _ (fun _ => ?_)
    exact w64_in_eq _ _ _ _ _ (by omega) (by unfold InRange at h ⊢; omega)

/-- An input byte is not in a fresh block. -/
theorem ins_not_blk {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B)
    {m : Memory} {x : BitVec 64} {N : Nat} (hf : FreshBlock env.others p.L m x N) {a : BitVec 64}
    (ha : InsA p a) (hb : InRange x N a) : False := by
  obtain ⟨-, hnl, hno, -⟩ := hf.2.2.2.2 a hb
  rcases (callerMem_facts hH H (insA_facts hH H ha).1).2.2 with h | h
  · exact hno h
  · exact hnl h

theorem JN.blk {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP u : BitVec 64}
    {T : Bool → State} (hT : JN HInv EInv env p s B w [blkU p u] SP T) (b : Bool) :
    FreshBlock env.others p.L (T b).mem (u - 8#64) (24 * p.iov.length + 8) :=
  (hT.acc b).2.2.1 (blkU p u) (by simp [blkU])

set_option maxHeartbeats 16000000 in
/-- One round of the heap copy loop. -/
theorem hp_body {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {U : Bool → State}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {u : BitVec 64} {j : Nat} {T : Bool → State}
    (hT : LH HInv EInv env p s B U u j T)
    (hpc : ∀ b, (T b).pc = 0x10060f0#64) (hj : j < p.iov.length)
    (hcont : ∀ T', LH HInv EInv env p s B U u (j + 1) T' →
      (∀ b, (T' b).pc = if j + 1 < p.iov.length then 0x10060f0#64 else 0x1006108#64) →
      Reach k s T' Q) : Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hJ := hT.jn
  obtain ⟨bu1, bu2, bu3⟩ := blk_nat (hJ.blk false)
  have eu : ∀ o, o ≤ 24 * p.iov.length → (u + BitVec.ofNat 64 o).toNat = u.toNat + o :=
    fun o ho => toNat_add_of_q806x _ _ (by omega)
  have inB : ∀ a, u.toNat ≤ a.toNat → a.toNat < u.toNat + 24 * p.iov.length →
      InRange (u - 8#64) (24 * p.iov.length + 8) a := fun a h1 h2 => by unfold InRange; omega
  have iovJ : ∀ b o, o + 8 ≤ 24 → (T b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) =
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + o)) := fun b o ho =>
    (hJ.iovX hH H b hj (o := o) (n := 8) (by omega)).2 rfl
  -- ldr x8, [x20, #0x10]
  have eL : p.iovAt + BitVec.ofNat 64 (24 * j) + 0x10#64 = p.iovAt + BitVec.ofNat 64 (24 * j + 16) :=
    addOff _ _ _
  refine jLdrR hH hErr H hJ 0x10060f0#64 0x50f0 .W64 .X64 8#5 (.Offset (.gpr 20#5) 0x10#64)
    (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2)
    (by rfl) rfl (by omega) (by omega) rfl (by decide) hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg rfl, hT.r20 b, eL])
    (fun b => (hJ.iovX hH H b hj (o := 16) (n := 8) (by omega)).1)
    (fun b => by
      show (T b).mem.read64 _ = _
      rw [iovJ b 16 (by omega), H.iovLen b hj]) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  -- ldr q0, [x20], #0x18
  refine jLdrQPost hH hErr H hU1 0x10060f4#64 0x50f4 0#5 20#5 0x18#64 (by rfl) rfl (by omega)
    (by omega) rfl (by decide) (by decide) (fun b => by rw [pU1 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (p.iovAt + BitVec.ofNat 64 (24 * j))
    (fun b => by rw [rU1 b, rd_ne _ _ _ _ (by decide), hT.r20 b])
    (fun b => by
      rw [mU1 b]
      have := (hJ.iovX hH H b hj (o := 0) (n := 16) (by omega)).1
      rwa [Nat.add_zero] at this) ?_
  intro U2 hU2 fU2 pU2 rU2 vU2 mU2
  -- subs x19, x19, #0x18
  refine jGen hH hErr H hU2 0x10060f8#64 0x50f8 (.addSubImm .W64 .SUBS (.gpr 19#5) (.gpr 19#5) 0x018#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs.write 19#5 ((U2 b).regs.read 19#5 - (0x018#12).zeroExtend 64))
    (fun b => (AddWithCarry64 ((U2 b).regs.read 19#5) (~~~((0x018#12).zeroExtend 64)) true).snd)
    0x10060fc#64 (fun b => by rw [exec_subsi _ _ _ _ rfl rfl, pU2 b]; rfl)
    (by simp (config := { decide := true }) only [rU2, rU1, rd_write_q806x, ↓reduceIte]
        exact hJ.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U3 hU3 vU3 pU3 rU3 fU3 mU3
  -- str x8, [x0, #0x10]
  have r0 : ∀ b, (U3 b).regs.read 0#5 = u + BitVec.ofNat 64 (24 * j) := fun b => by
    rw [rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b,
      rd_ne _ _ _ _ (by decide), hT.r0 b]
  have r8 : ∀ b, (U3 b).regs.read 8#5 = BitVec.ofNat 64 (p.iov[j]'hj).2.2 := fun b => by
    rw [rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_same]
  have mm3 : ∀ b, (U3 b).mem = (T b).mem := fun b => by rw [mU3 b, mU2 b, mU1 b]
  have eaL : u + BitVec.ofNat 64 (24 * j) + 0x10#64 = u + BitVec.ofNat 64 (24 * j + 16) :=
    addOff _ _ _
  have e16 := eu (24 * j + 16) (by omega)
  refine jStr64 hH hErr H hU3 0x10060fc#64 0x50fc (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64)
    (u + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 (p.iov[j]'hj).2.2) (by rfl) rfl
    (by omega) (by omega) pU3 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, r0 b, eaL])
    (fun b i hi => ((hU3.blk b).2.2.2.2 _ (inB _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      (by rw [toNat_add_of_q806x _ _ (by omega)]; omega))).1) (by omega)
    (fun b => by simp only [CpuState.readReg64]; exact r8 b)
    (fun b a ha => Or.inr ⟨blkU p u, List.mem_singleton_self _, inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega)⟩)
    (fun a ha hf => blk_off H (hU3.blk false) (inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega)) (by
        unfold InRange at hf; rw [toNat_add_of_q806x _ _ (by omega)] at hf; omega))
    (fun a ha => ((hU3.blk false).2.2.2.2 a (inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega))).2.2.2)
    (fun a ha _ => w64_in_eq _ _ _ _ _ (by omega) ha) ?_
  intro U4 hU4 vU4 fU4 pU4 rU4 mU4
  -- str q0, [x0], #0x18
  have e0 := eu (24 * j) (by omega)
  have hq : ∀ b, (U4 b).vregs.read 0#5 = (T b).mem.read128 (p.iovAt + BitVec.ofNat 64 (24 * j)) :=
    fun b => by rw [vU4 b, vU3 b, vU2 b, vread_write_eqX, mU1 b]
  have ia8 : p.iovAt + BitVec.ofNat 64 (24 * j) + 8#64 = p.iovAt + BitVec.ofNat 64 (24 * j + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
  have q128 : ∀ b, (T b).mem.read128 (p.iovAt + BitVec.ofNat 64 (24 * j)) =
      (p.iov[j]'hj).2.1 ++ (p.iov[j]'hj).1 := fun b => by
    unfold Mem.read128; simp only
    have e0' := iovJ b 0 (by omega)
    rw [Nat.add_zero] at e0'
    have o0 := H.iovOut b hj
    rw [Nat.add_zero] at o0
    rw [ia8, iovJ b 8 (by omega), H.iovIn b hj, e0', o0]
  refine jStrQPost hH hErr H hU4 0x1006100#64 0x5100 0#5 0#5 0x18#64 (by rfl) rfl (by omega)
    (by omega) rfl (by decide) (fun b => by rw [pU4 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (u + BitVec.ofNat 64 (24 * j))
    (fun b => by rw [rU4 b, r0 b])
    (fun b i hi => ((hU4.blk b).2.2.2.2 _ (inB _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      (by rw [toNat_add_of_q806x _ _ (by omega)]; omega))).1) (by omega)
    (fun b a ha => Or.inr ⟨blkU p u, List.mem_singleton_self _, inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega)⟩)
    (fun a ha hf => blk_off H (hU4.blk false) (inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega)) (by
        unfold InRange at hf; rw [toNat_add_of_q806x _ _ (by omega)] at hf; omega))
    (fun a ha => ((hU4.blk false).2.2.2.2 a (inB a (by unfold InRange at ha; omega)
      (by unfold InRange at ha; omega))).2.2.2)
    (fun a ha _ => by
      rw [hq false, hq true, q128 false, q128 true]
      exact w128_in_eq _ _ _ _ _ (by omega) ha) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  -- b.ne
  obtain ⟨m, hm⟩ : ∃ m, p.iov.length - j = m + 1 := ⟨p.iov.length - j - 1, by omega⟩
  have r19T : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 (24 * (m + 1)) := fun b => by
    rw [hT.r19 b, hm]
  have f5 : ∀ b, (U5 b).pstate = (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd := fun b => by
    rw [fU5 b, fU4 b, fU3 b, rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_ne _ _ _ _ (by decide),
      r19T b]
  have hne : ∀ b, ConditionHolds .NE (U5 b).pstate = decide (j + 1 < p.iov.length) := fun b => by
    rw [f5 b, ne_flag24 m (by omega)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have fin : ∀ V : Bool → State, JN HInv EInv env p s B ([], p.Q) [blkU p u] (B - 0x50#64) V →
      (∀ b, (V b).regs = (U5 b).regs) → (∀ b, (V b).mem = (U5 b).mem) →
      LH HInv EInv env p s B U u (j + 1) V := by
    intro V hV rV mV
    have rr : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 20#5 →
        (V b).regs.read i = (T b).regs.read i := fun b i n0 n8 n19 n20 => by
      rw [rV b, rU5 b, rd_ne _ _ _ _ n0, rU4 b, rU3 b, rd_ne _ _ _ _ n19, rU2 b,
        rd_ne _ _ _ _ n20, rU1 b, rd_ne _ _ _ _ n8]
    have mm : ∀ b, (V b).mem = ((T b).mem.write64 (u + BitVec.ofNat 64 (24 * j + 16))
        (BitVec.ofNat 64 (p.iov[j]'hj).2.2)).write128 (u + BitVec.ofNat 64 (24 * j))
        ((T b).mem.read128 (p.iovAt + BitVec.ofNat 64 (24 * j))) := fun b => by
      rw [mV b, mU5 b, ← hq b, mU4 b, mm3 b]
    -- bytes off the round's 24 bytes
    have off : ∀ b a, (a.toNat < u.toNat + 24 * j ∨ u.toNat + 24 * j + 24 ≤ a.toNat) →
        (V b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
      rw [mm b, r8_w128_far _ _ _ _ (by omega) (by omega), r8_w64_far _ _ _ _ (by omega) (by omega)]
    have stk : ∀ b a, p.stackLo.toNat ≤ a.toNat → a.toNat < B.toNat + 0x270 →
        (V b).mem.read8 a = (T b).mem.read8 a := fun b a h1 h2 => by
      refine off b a ?_
      by_contra hc
      exact blk_off H (hJ.blk false) (inB a (by omega) (by omega)) ⟨h1, h2⟩
    have kS : ∀ b o, o + 8 ≤ 0x2c0 → (V b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
        (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o ho =>
      read64_congr (P := fun a => p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270)
        (fun a ha => stk b a ha.1 ha.2) _ (fun i hi => by
          rw [addOff, toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]; omega)
    refine ⟨hV, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b i h1 h2 => (rr b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
        (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)).trans (hT.rU b i h1 h2),
      fun b => (kS b _ (by omega)).trans (hT.s8 b), fun b => (kS b _ (by omega)).trans (hT.s10 b),
      fun b => (kS b _ (by omega)).trans (hT.s18 b), fun b => (kS b _ (by omega)).trans (hT.s20 b),
      fun b => (kS b _ (by omega)).trans (hT.s28 b), fun b => (kS b _ (by omega)).trans (hT.m38 b),
      fun b => (kS b _ (by omega)).trans (hT.m40 b), fun b => (kS b _ (by omega)).trans (hT.mc0 b),
      fun b => (kS b _ (by omega)).trans (hT.mc8 b),
      fun b => (stk b _ (by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]; omega)
        (by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]; omega)).trans (hT.m250 b),
      fun b => ?_, fun b k hk hkj => ?_, ?_⟩
    · rw [rV b, rU5 b, rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addOff]
      all_goals (congr 2; try omega)
    · rw [rV b, rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rU3 b, rd_same, rU2 b,
        rd_ne _ _ _ _ (by decide), rU1 b, rd_ne _ _ _ _ (by decide), r19T b, sub24 m (by omega)]
      all_goals (congr 2; try omega)
    · rw [rV b, rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b,
        rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addOff]
      all_goals (congr 2; try omega)
    · rw [readLe_congr' 8 (u - 8#64) (fun i hi => off b _ (by
        rw [toNat_add_of_q806x _ _ (by omega)]; omega))]
      exact hT.pre b
    · by_cases hkj' : k < j
      · have ek : ∀ o, o + 8 ≤ 24 → (V b).mem.read64 (u + BitVec.ofNat 64 (24 * k + o)) =
            (T b).mem.read64 (u + BitVec.ofNat 64 (24 * k + o)) := fun o ho =>
          read64_congr (P := fun a => a.toNat < u.toNat + 24 * j ∨ u.toNat + 24 * j + 24 ≤ a.toNat)
            (fun a ha => off b a ha) _ (fun i hi => by
              show _ ∨ _; rw [addOff, eu _ (by omega)]; omega)
        have := hT.ent b k hk hkj'
        rw [show 24 * k = 24 * k + 0 from rfl] at this ⊢
        rw [ek 0 (by omega), ek 8 (by omega), ek 16 (by omega)]
        simpa using this
      · obtain rfl : k = j := by omega
        have ea8 : u + BitVec.ofNat 64 (24 * k + 8) = u + BitVec.ofNat 64 (24 * k) + 8#64 := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
        refine ⟨?_, ?_, ?_⟩
        · have e0' := iovJ b 0 (by omega)
          rw [Nat.add_zero] at e0'
          have o0 := H.iovOut b hj
          rw [Nat.add_zero] at o0
          rw [mm b, r64w128_lo, lo_of_read128, e0', o0]
        · rw [mm b, ea8, r64w128_hi, hi_of_read128, ia8, iovJ b 8 (by omega), H.iovIn b hj]
        · rw [mm b, r64_w128_far _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
    · exact fun b a ha => (off b a (by
        by_contra hc
        exact ins_not_blk hH H (hJ.blk false) ha (inB a (by omega) (by omega)))).trans
        (hT.ik b a ha)
  by_cases hjn : j + 1 < p.iov.length
  · refine jGen hH hErr H hU5 0x1006104#64 0x5104 (.bCond .NE 0xffffffffffffffec#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x10060f0#64
      (fun b => by rw [exec_bcond_t' _ _ _ (by rw [hne b]; exact decide_eq_true hjn), pU5 b]; rfl)
      (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hcont V (fin V hV rV (fun b => by rw [mV b])) (fun b => by rw [pV b, if_pos hjn])
  · refine jGen hH hErr H hU5 0x1006104#64 0x5104 (.bCond .NE 0xffffffffffffffec#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU5 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1006108#64
      (fun b => by rw [exec_bcond_f' _ _ _ (by rw [hne b]; exact decide_eq_false hjn), pU5 b]; rfl)
      (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact hcont V (fin V hV rV (fun b => by rw [mV b])) (fun b => by rw [pV b, if_neg hjn])

/-- The heap copy loop, from round `j` to its exit at 0x1006108. -/
theorem hp_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {U : Bool → State}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {u : BitVec 64}
    (hcont : ∀ T', LH HInv EInv env p s B U u p.iov.length T' → (∀ b, (T' b).pc = 0x1006108#64) →
      Reach k s T' Q) :
    ∀ d j (T : Bool → State), p.iov.length - j = d + 1 → LH HInv EInv env p s B U u j T →
      (∀ b, (T b).pc = 0x10060f0#64) → Reach k s T Q := by
  intro d
  induction d with
  | zero =>
    intro j T hd hT hpc
    refine hp_body hH hErr H hT hpc (by omega) fun T' hT' hpc' => ?_
    have e : j + 1 = p.iov.length := by omega
    rw [e] at hT'
    exact hcont T' hT' (fun b => by rw [hpc' b, if_neg (by omega)])
  | succ d ih =>
    intro j T hd hT hpc
    refine hp_body hH hErr H hT hpc (by omega) fun T' hT' hpc' => ?_
    exact ih (j + 1) T' (by omega) hT' (fun b => by rw [hpc' b, if_pos (by omega)])

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXHpEnd
/-!
# q798 `EVP_AEAD_CTX_openv`: the end of `CopyFrom`'s heap case (0x1006108-0x1005e70)

```
1006108 mov w0, #1; ldp x20, x19, [sp, #0x20]; ldp x22, x21, [sp, #0x10]
1006114 ldp x29, x30, [sp], #0x30; ret
1005e64 tbz w0, #0, ...; mov w0, #1; strb wzr, [x19, #0x190]; b 1005e78
```
`cpy_heap`: from `HS0` at 0x1005e5c to `cpy_run`'s continuation.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

set_option maxHeartbeats 16000000 in
/-- From the heap loop's exit to `cpy_run`'s continuation. -/
theorem hp_end {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {U : Bool → State} (hR : RB p U) {u : BitVec 64}
    {T : Bool → State} (hT : LH HInv EInv env p s B U u p.iov.length T)
    (hpc : ∀ b, (T b).pc = 0x1006108#64) (hn : 16 < p.iov.length)
    (hcont : ∀ (V : Bool → State) (u : BitVec 64), J HInv EInv env p s B ([], p.Q) (arrLx p u) V →
      RB p V → (∀ b, (V b).pc = 0x1005c3c#64) → (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ArrSt p B u (lensOf p) (V b).mem) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have eaD : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]
  have hJ := hT.jn
  obtain ⟨bu1, bu2, bu3⟩ := blk_nat (hJ.blk false)
  -- mov w0, #1
  refine jR hH hErr H hJ 0x1006108#64 0x5108 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 0#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hJ.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- ldp x20, x19, [sp, #0x20]
  refine jLdp hH hErr H hV1 0x100610c#64 0x510c 20#5 19#5 (.Offset .sp 0x20#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x20) (fun b => (U b).regs.read 20#5)
    (fun _ => B - 0x50#64 + BitVec.ofNat 64 0xc0) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV1 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV1.sp b) alD _) (fun b => ea_sp (hV1.sp b) _)
    (fun b => hV1.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV1.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => by rw [mV1 b]; exact hT.s20 b)
    (fun b => by
      rw [mV1 b, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]; exact hT.s28 b) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- ldp x22, x21, [sp, #0x10]
  refine jLdp hH hErr H hV2 0x1006110#64 0x5110 22#5 21#5 (.Offset .sp 0x10#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x10) (fun b => (U b).regs.read 22#5)
    (fun b => (U b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV2 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV2.sp b) alD _) (fun b => ea_sp (hV2.sp b) _)
    (fun b => hV2.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV2.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => by rw [mV2 b, mV1 b]; exact hT.s10 b)
    (fun b => by
      rw [mV2 b, mV1 b, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
      exact hT.s18 b) ?_
  intro V3 hV3 vV3 fV3 pV3 rV3 mV3
  -- ldp x29, x30, [sp], #0x30
  refine jLdpPost hH hErr H hV3 0x1006114#64 0x5114 0x30#64
    (fun b => (T b).mem.read64 (B - 0x50#64)) 0x1005e64#64 (by rfl) rfl (by omega) (by omega) pV3
    (fun b => H.hra b _ (by decide) (by decide)) alD hloD
    (by rw [show B - 0x50#64 + 0x30#64 = B - 0x20#64 by bv_omega, BitVec.toNat_sub]; simp; omega)
    (by rw [show B - 0x50#64 + 0x30#64 = B - 0x20#64 by bv_omega, hD, BitVec.toNat_sub]; simp; omega)
    (fun b => by rw [mV3 b, mV2 b, mV1 b])
    (fun b => by
      rw [mV3 b, mV2 b, mV1 b, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact hT.s8 b) ?_
  intro V4 hV4 vV4 fV4 pV4 rV4 mV4
  rw [show B - 0x50#64 + 0x30#64 = B - 0x20#64 by bv_omega] at hV4
  -- ret
  refine jGen hH hErr H hV4 0x1006118#64 0x5118 (.ret (.gpr 30#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV4 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V4 b).regs) (fun b => (V4 b).pstate) 0x1005e64#64
    (fun b => by rw [exec_retX _ _ (by rw [rV4 b, rd_same])])
    (hV4.x30 H) (fun b => rfl) ?_
  intro V5 hV5 vV5 pV5 rV5 fV5 mV5
  have rr5 : ∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 → i ≠ 29#5 →
      i ≠ 30#5 → i ≠ 0#5 → (V5 b).regs.read i = (T b).regs.read i :=
    fun b i n19 n20 n21 n22 n29 n30 n0 => by
      rw [rV5 b, rV4 b, rd_ne _ _ _ _ n30, rd_ne _ _ _ _ n29, rV3 b, rd_ne _ _ _ _ n21,
        rd_ne _ _ _ _ n22, rV2 b, rd_ne _ _ _ _ n19, rd_ne _ _ _ _ n20, rV1 b, rd_ne _ _ _ _ n0]
  have x0_5 : ∀ b, (V5 b).regs.read 0#5 = 1#64 := fun b => by
    rw [rV5 b, rV4 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV3 b,
      rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV2 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rV1 b, rd_same]; rfl
  have x19_5 : ∀ b, (V5 b).regs.read 19#5 = B - 0x50#64 + BitVec.ofNat 64 0xc0 := fun b => by
    rw [rV5 b, rV4 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV3 b,
      rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV2 b, rd_same]
  have x20_5 : ∀ b, (V5 b).regs.read 20#5 = (U b).regs.read 20#5 := fun b => by
    rw [rV5 b, rV4 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV3 b,
      rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV2 b, rd_ne _ _ _ _ (by decide),
      rd_same]
  have x21_5 : ∀ b, (V5 b).regs.read 21#5 = (U b).regs.read 21#5 := fun b => by
    rw [rV5 b, rV4 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV3 b, rd_same]
  have x22_5 : ∀ b, (V5 b).regs.read 22#5 = (U b).regs.read 22#5 := fun b => by
    rw [rV5 b, rV4 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV3 b,
      rd_ne _ _ _ _ (by decide), rd_same]
  have mm5 : ∀ b, (V5 b).mem = (T b).mem := fun b => by rw [mV5 b, mV4 b, mV3 b, mV2 b, mV1 b]
  -- tbz w0, #0 (not taken)
  refine jGen hH hErr H hV5 0x1005e64#64 0x4e64 (.tbz .W32 false (.gpr 0#5) 0 0x10#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV5 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V5 b).regs) (fun b => (V5 b).pstate) 0x1005e68#64
    (fun b => by rw [exec_tbz_1 _ _ _ rfl (x0_5 b), pV5 b]; rfl)
    (hV5.x30 H) (fun b => rfl) ?_
  intro V6 hV6 vV6 pV6 rV6 fV6 mV6
  -- mov w0, #1
  refine jR hH hErr H hV6 0x1005e68#64 0x4e68 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV6
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V6 b).regs.write 0#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hV6.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V7 hV7 vV7 fV7 pV7 rV7 mV7
  have hC : (B - 0x20#64).toNat = B.toNat - 0x20 := by rw [BitVec.toNat_sub]; simp; omega
  have hloC : p.stackLo.toNat ≤ (B - 0x20#64).toNat := by rw [hC]; omega
  have eaC : ∀ o, o < 0x300 → (B - 0x20#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x20 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hC]; omega), hC]
  -- strb wzr, [x19, #0x190]
  refine jStrS hH hErr H hV7 hloC 0x1005e6c#64 0x4e6c .B8 (Or.inr rfl) .xzr
    (.Offset (.gpr 19#5) 0x190#64) (B - 0x50#64 + BitVec.ofNat 64 0x250) (fun _ => 0#64) (by rfl) rfl
    (by omega) (by omega) pV7 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg rfl, rV7 b, rd_ne _ _ _ _ (by decide), rV6 b, x19_5 b,
        show (0x190#64 : BitVec 64) = BitVec.ofNat 64 0x190 from rfl, addOff])
    (by rw [eaD _ (by omega), hC]; omega) (by rw [eaD _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => rfl) ?_
  intro V8 hV8 vV8 fV8 pV8 rV8 mV8
  have mm8 : ∀ b, (V8 b).mem = (T b).mem.write8 (B - 0x50#64 + BitVec.ofNat 64 0x250) 0#8 :=
    fun b => by rw [mV8 b, mV7 b, mV6 b, mm5 b]; rfl
  -- b 1005e78
  refine jGen hH hErr H hV8 0x1005e70#64 0x4e70 (.b 0x8#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pV8 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V8 b).regs) (fun b => (V8 b).pstate) 0x1005e78#64
    (fun b => by rw [exec_b, pV8 b]; rfl) (hV8.x30 H) (fun b => rfl) ?_
  intro V9 hV9 vV9 pV9 rV9 fV9 mV9
  have mm9 : ∀ b, (V9 b).mem = (T b).mem.write8 (B - 0x50#64 + BitVec.ofNat 64 0x250) 0#8 :=
    fun b => by rw [mV9 b, mm8 b]
  have hx1 : p.stackLo.toNat ≤ (B - 0x50#64 + BitVec.ofNat 64 0x250).toNat := by
    rw [eaD _ (by omega)]; omega
  have hx2 : (B - 0x50#64 + BitVec.ofNat 64 0x250).toNat + 1 ≤ B.toNat + 0x270 := by
    rw [eaD _ (by omega)]; omega
  have offS : ∀ b a, ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270) →
      (V9 b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    rw [mm9 b, read8_w8_out _ _ _ _ hx1 hx2 ha]
  have kS : ∀ b o, o + 8 ≤ 0x250 → (V9 b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
      (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o ho => by
    rw [mm9 b, r64w8 _ _ _ _ _ (by omega) (by omega) (by omega)]
  have inB : ∀ a, u.toNat ≤ a.toNat → a.toNat < u.toNat + 24 * p.iov.length →
      InRange (u - 8#64) (24 * p.iov.length + 8) a := fun a h1 h2 => by unfold InRange; omega
  have kB : ∀ b o, o + 8 ≤ 24 * p.iov.length → (V9 b).mem.read64 (u + BitVec.ofNat 64 o) =
      (T b).mem.read64 (u + BitVec.ofNat 64 o) := fun b o ho =>
    read64_congr (P := fun a => ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x270))
      (offS b) _ (fun i hi => blk_off H (hJ.blk false) (inB _
        (by rw [addOff, toNat_add_of_q806x _ _ (by omega)]; omega)
        (by rw [addOff, toNat_add_of_q806x _ _ (by omega)]; omega)))
  have e8 : B - 0x20#64 + BitVec.ofNat 64 8 = B - 0x50#64 + BitVec.ofNat 64 0x38 := cD B 8
  have e16 : B - 0x20#64 + BitVec.ofNat 64 16 = B - 0x50#64 + BitVec.ofNat 64 0x40 := cD B 16
  refine cpy_epi hH hErr H hV9 pV9 (fun b => by rw [e8, kS b _ (by omega)]; exact hT.m38 b)
    (fun b => by rw [e16, kS b _ (by omega)]; exact hT.m40 b) ?_
  intro V hV pV rV r19 mV
  have rr : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 19#5 → i ≠ 29#5 → i ≠ 30#5 →
      (V b).regs.read i = (V5 b).regs.read i := fun b i n0 n19 n29 n30 => by
    rw [rV b i n19 n29 n30, rV9 b, rV8 b, rV7 b, rd_ne _ _ _ _ n0, rV6 b]
  have rUi : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (V b).regs.read i = (U b).regs.read i := fun b i h1 h2 => by
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have n19 : i ≠ 19#5 := by rintro rfl; simp at h1
    have n29 : i ≠ 29#5 := by rintro rfl; simp at h2
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [rr b i n0 n19 n29 n30]
    by_cases h20 : i = 20#5
    · subst h20; exact x20_5 b
    by_cases h21 : i = 21#5
    · subst h21; exact x21_5 b
    by_cases h22 : i = 22#5
    · subst h22; exact x22_5 b
    have h23 : 23 ≤ i.toNat := by
      have : i.toNat ≠ 20 := fun e => h20 (BitVec.eq_of_toNat_eq (by simp [e]))
      have : i.toNat ≠ 21 := fun e => h21 (BitVec.eq_of_toNat_eq (by simp [e]))
      have : i.toNat ≠ 22 := fun e => h22 (BitVec.eq_of_toNat_eq (by simp [e]))
      omega
    rw [rr5 b i n19 h20 h21 h22 n29 n30 n0]; exact hT.rU b i h23 h2
  have hA : arrAt p B u = u := by unfold arrAt; rw [if_pos hn]
  refine hcont V u (by rw [arrLx_pos hn]; exact hV)
    ⟨r19, fun b => (rUi b 20#5 (by decide) (by decide)).trans (hR.r20 b),
      fun b => (rUi b 21#5 (by decide) (by decide)).trans (hR.r21 b),
      fun b => (rUi b 22#5 (by decide) (by decide)).trans (hR.r22 b),
      fun b => (rUi b 23#5 (by decide) (by decide)).trans (hR.r23 b),
      fun b => (rUi b 24#5 (by decide) (by decide)).trans (hR.r24 b),
      fun b => (rUi b 25#5 (by decide) (by decide)).trans (hR.r25 b),
      fun b => (rUi b 26#5 (by decide) (by decide)).trans (hR.r26 b),
      fun b => (rUi b 28#5 (by decide) (by decide)).trans (hR.r28 b)⟩
    pV (fun b => by
      rw [rV b _ (by decide) (by decide) (by decide), rV9 b, rV8 b, rV7 b, rd_same]; rfl)
    (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
    (fun _ b => by
      rw [mV b, readLe_congr' 8 (u - 8#64) (fun i hi => offS b _ (blk_off H (hJ.blk false) (by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega)))]
      exact hT.pre b)
    (fun b a ha => by
      rw [mV b, offS b a (insA_facts hH H ha).2.1]; exact hT.ik b a ha)
  · rw [if_pos hn, mV b, show B + 0x70#64 = B - 0x50#64 + BitVec.ofNat 64 0xc0 by
      rw [bCX B 0x70, cD], kS b _ (by omega)]
    exact hT.mc0 b
  · rw [if_pos hn, mV b, show B + 0x78#64 = B - 0x50#64 + BitVec.ofNat 64 0xc8 by
      rw [bCX B 0x78, cD], kS b _ (by omega)]
    exact hT.mc8 b
  · rw [if_pos hn, mV b, show B + 0x200#64 = B - 0x50#64 + BitVec.ofNat 64 0x250 by
      rw [bCX B 0x200, cD], mm9 b, r8w8s]
  · intro j hj
    rw [mV b, hA, kB b _ (by omega)]
    exact (hT.ent b j hj hj).1
  · intro j hj
    rw [mV b, hA, kB b _ (by omega)]
    exact (hT.ent b j hj hj).2.1
  · intro j hj
    rw [mV b, hA, kB b _ (by omega), lensOf_getD_dup1 p j hj]
    exact (hT.ent b j hj hj).2.2

set_option maxHeartbeats 4000000 in
/-- `CopyFrom`'s heap case. -/
theorem cpy_heap {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hR : RB p U) {T : Bool → State} (hT : HS0 HInv EInv env p s B U T)
    (hpc : ∀ b, (T b).pc = 0x1005e5c#64) (hn : 16 < p.iov.length)
    (hcont : ∀ (V : Bool → State) (u : BitVec 64), J HInv EInv env p s B ([], p.Q) (arrLx p u) V →
      RB p V → (∀ b, (V b).pc = 0x1005c3c#64) → (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ArrSt p B u (lensOf p) (V b).mem) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s T Q :=
  hp_pre hH hErr H hT hpc hn fun W hW pW =>
    hp_mid hH hErr hOs H hW pW hn fun u T0 hT0 p0 =>
      hp_loop hH hErr H (fun T' hT' p' => hp_end hH hErr H hR hT' p' hn hcont)
        (p.iov.length - 1) 0 T0 (by omega) hT0 p0

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXCpy
/-!
# q798 `EVP_AEAD_CTX_openv`: `MaybeInplaceArray::CopyFrom` (0x1005de4-0x1005e80)

`cpy_run`: from the call of `CopyFrom` (empty array) to its return at 0x1005c3c with `w0 = 1`
and the iovecs copied (`ArrSt`), inline or into the `OPENSSL_malloc`ed block `u`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem cpy_run {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hOs : OsslOk (kernelProgram k) HInv) (H : Hyp HInv EInv env p s B) {U : Bool → State}
    (hU : J HInv EInv env p s B ([], p.Q) [] U) (hR : RB p U)
    (hpc : ∀ b, (U b).pc = 0x1005de4#64) (h30 : ∀ b, (U b).regs.read 30#5 = 0x1005c3c#64)
    (h0 : ∀ b, (U b).regs.read 0#5 = B + 0x70#64) (h1 : ∀ b, (U b).regs.read 1#5 = p.iovAt)
    (h2 : ∀ b, (U b).regs.read 2#5 = len64 p.iov.length)
    (h70 : ∀ b, (U b).mem.read64 (B + 0x70#64) = 0#64)
    (h78 : ∀ b, (U b).mem.read64 (B + 0x78#64) = 0#64)
    (h200 : ∀ b, (U b).mem.read8 (B + 0x200#64) = 0#8) (hik : IK p s U)
    (hcont : ∀ (V : Bool → State) (u : BitVec 64), J HInv EInv env p s B ([], p.Q) (arrLx p u) V →
      RB p V → (∀ b, (V b).pc = 0x1005c3c#64) → (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ArrSt p B u (lensOf p) (V b).mem) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s U Q := by
  refine cpy_pro hH hErr H hU hR hpc h30 h0 h1 h2 h70 h78 h200 hik (fun hn16 T hT hpcT => ?_)
    (fun hn T hT hp => cpy_heap hH hErr hOs H hR hT hp hn hcont)
  by_cases hz : p.iov.length = 0
  · have hT' : LI HInv EInv env p s B U p.iov.length T := by rw [hz]; exact hT
    exact cpy_inl hH hErr hOs H hR hT' (fun b => by rw [hpcT b, if_neg (by omega)]) hn16 hcont
  · exact cpy_loop hH hErr H hn16 (fun T' hT' p' => cpy_inl hH hErr hOs H hR hT' p' hn16 hcont)
      (p.iov.length - 1) 0 T (by omega) hT (fun b => by rw [hpcT b, if_pos (by omega)])

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG1
/-!
# q798 `EVP_AEAD_CTX_openv`: list facts for `GetAndRemoveSuffix`

`clampLens_getD`: chunk `k` keeps `min l_k (c - Σ_{<k})`. `drop_cut`: the last `t` bytes of the
concatenated chunks are the tail `rem` bytes of chunk `i` and all chunks after it, when those after
it hold `t - rem` bytes.
-/

namespace Q798.OpenvX

theorem clampLens_getD (ls : List Nat) (c k : Nat) :
    (clampLens ls c).getD k 0 = min (ls.getD k 0) (c - (ls.take k).sum) := by
  induction ls generalizing c k with
  | nil => simp [clampLens]
  | cons l ls ih =>
    cases k with
    | zero => simp [clampLens]
    | succ k =>
      simp only [clampLens, List.getD_cons_succ, List.take_succ_cons, List.sum_cons, ih]
      congr 1; omega

theorem sum_split (ls : List Nat) (k : Nat) (hk : k < ls.length) :
    ls.sum = (ls.take k).sum + ls.getD k 0 + (ls.drop (k + 1)).sum := by
  induction ls generalizing k with
  | nil => simp at hk
  | cons l ls ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.sum_cons, List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons]
      rw [ih k (by simpa using hk)]; omega

/-- Chunk `k`'s kept length when the chunks after it hold `S` bytes. -/
theorem clamp_cut (ls : List Nat) (t k : Nat) (hk : k < ls.length) (ht : t ≤ ls.sum) :
    (clampLens ls (ls.sum - t)).getD k 0 = ls.getD k 0 - (t - (ls.drop (k + 1)).sum) := by
  rw [clampLens_getD]
  have := sum_split ls k hk
  omega

theorem flatten_split {α : Type} (cs : List (List α)) (i : Nat) (h : i < cs.length) :
    cs.flatten = (cs.take i).flatten ++ cs[i] ++ (cs.drop (i + 1)).flatten := by
  conv => lhs; rw [← List.take_append_drop i cs]
  rw [List.flatten_append, List.drop_eq_getElem_cons h, List.flatten_cons, List.append_assoc]

theorem length_flatten_take {α : Type} (cs : List (List α)) (i : Nat) :
    (cs.take i).flatten.length = ((cs.map List.length).take i).sum := by
  rw [List.length_flatten, List.map_take]

/-- The last `t` bytes. -/
theorem drop_cut {α : Type} (cs : List (List α)) (t rem i : Nat) (h : i < cs.length)
    (hS : ((cs.drop (i + 1)).map List.length).sum + rem = t) (hr : rem ≤ (cs[i]).length) :
    cs.flatten.drop ((cs.map List.length).sum - t) =
      (cs[i]).drop ((cs[i]).length - rem) ++ (cs.drop (i + 1)).flatten := by
  have hs := sum_split (cs.map List.length) i (by simpa using h)
  have e1 : (cs.map List.length).getD i 0 = (cs[i]).length := by simp [h]
  have e2 : (cs.map List.length).drop (i + 1) = (cs.drop (i + 1)).map List.length := by
    rw [List.map_drop]
  rw [e1, e2] at hs
  have e3 : (cs.map List.length).sum - t =
      (cs.take i).flatten.length + ((cs[i]).length - rem) := by
    rw [length_flatten_take]; omega
  rw [flatten_split cs i h, List.append_assoc, e3, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (by omega)]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXMmv
/-!
# q798 `EVP_AEAD_CTX_openv`: `memmove` from input bytes into the stack (for `GetAndRemoveSuffix`)

`reach_mmv`: from `JN` states at `SP`, `memmove(dst, src, n)` with `dst` in the frame below the
saved registers and `src` inside an input buffer: `JN` after, `dst` holding the source bytes,
other bytes kept off the stack below `SP`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (lowEq_mono)

set_option maxHeartbeats 4000000 in
/-- `memmove(dst, src, n)` from `JN` states, `dst` in the frame, `src` in an input buffer. -/
theorem reach_mmv {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live} {SP : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B)
    (hSP : SP.toNat ≤ B.toNat) (hneed : p.stackLo.toNat + 256 ≤ SP.toNat) (hal : SP.toNat % 16 = 0)
    {U : Bool → State}
    (hU : JN HInv EInv env p s B w Lx SP U) (hpc : ∀ b, (U b).pc = memmoveAddr) {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memmoveAddr)
    (hne : memmoveAddr ≠ ret) {dst src : BitVec 64} {n : Nat}
    (hd1 : B.toNat ≤ dst.toNat) (hd2 : dst.toNat + n ≤ B.toNat + 0x210)
    {x : Buf} (hx : x ∈ (openvShape p).ins) (hs : ∀ a, InRange src n a → InBuf x a)
    (hsn : src.toNat + n ≤ 2 ^ 48)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = src)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, JN HInv EInv env p s B w Lx SP T → (∀ b, (T b).pc = ret) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (U b).regs.read i) →
      (∀ b, readBytes (T b).mem dst n = readBytes (U b).mem src n) →
      (∀ b a, ¬ InRange dst n a → ¬ stackBelow p.stackLo SP a →
        (T b).mem.read8 a = (U b).mem.read8 a) →
      Reach k s T Q) : Reach k s U Q := by
  have hlo := H.lo
  have h48 := H.h48
  have hall := mem_all_of_ins hx
  have hsb : ∀ a, stackBelow p.stackLo SP a → stackBelow p.stackLo (B + 0x270#64) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo SP a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hdS : ∀ a, InRange dst n a → stackBelow p.stackLo (B + 0x270#64) a := by
    intro a ha; unfold InRange at ha; unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hdNS : ∀ a, InRange dst n a → ¬ stackBelow p.stackLo SP a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h; omega
  have hframeNS : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ stackBelow p.stackLo SP a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h
    rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
  have hframeD : ∀ a, InRange (B + 0x210#64) 0x60 a → ¬ InRange dst n a := by
    intro a ha h; unfold InRange at ha h
    rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega
  have hsrcNS : ∀ b a, InRange src n a → ¬ stackBelow p.stackLo (s b).sp a := fun b a ha =>
    (H.bufs b hall (hs a ha)).2.1
  refine reach_call hM.memmove (mmvArgs p B dst src n) hpc (fun b => (hU.good b).2.1) hU.il
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_) (fun b w s' h => h.1.1.1)
    (fun T w' hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, hx30 b] at h; exact hne h
    · rw [(hU.good b).2.1] at h; cases h
    · rw [(hU.good b).2.1] at h; cases h
  · refine ⟨hU.envOk H b, (hU.good b).2.2, by rw [hU.sp b]; exact hal,
      by rw [hx30 b]; exact hret, ?_, ?_⟩
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
        by simp [copyShape], by simp [copyShape], fun i hi h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · simp only [copyShape, mmvArgs, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hx0 b
        · exact hx1 b
        · exact hx2 b
      · have : i.toNat < 3 := by simpa [copyShape] using hi
        exact absurd h.1 (by omega)
      · rcases h.2 with h | h
        · exact absurd h (by decide)
        · exact H.x30 h
      · intro y hy
        simp only [copyShape, mmvArgs, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨by show n < 2 ^ 64; omega, by show src.toNat + n ≤ 2 ^ 64; omega⟩
        · exact ⟨by show n < 2 ^ 64; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
      · intro y hy a ha
        simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        have hk := (hU.acc b).1.2.1 a (by
          rcases (callerMem_facts hH H (H.bufs b hall (hs a ha)).1).2.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, id⟩)
        exact isReadable_congr ⟨hk.1, hk.2⟩ (H.rdIn b (List.mem_append_left _ hx) (hs a ha))
      · intro y hy a ha
        simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        simp only [mmvArgs, InBuf, InRange] at ha
        have := hU.rwStk' H b (n := 1) (ea := a) (by omega) (by omega) 0 (by omega)
        rwa [BitVec.add_zero] at this
      · intro y hy a ha h
        simp only [copyShape, mmvArgs, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        rw [hU.sp b] at h
        rcases hy with rfl | rfl
        · exact hsrcNS b a ha (hsbs b a h)
        · exact hdNS a ha h
      · intro y hy a ha hf
        simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        exact (H.stkRw b a (hdS a ha)).2 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [hU.sp b]; omega,
          by rw [hU.sp b]; omega, fun a ha => ?_⟩
        rw [hU.sp b] at ha
        have hf := hsb a ha
        have hk := (hU.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
        exact ⟨isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1, (H.stkRw b _ hf).2⟩
    · show n ≤ 2 ^ 63; omega
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hU.low
    refine ⟨fun i hi => ?_, lvlo, lvhi, lfl, lperm, lvm,
      lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
    by_cases h3 : 3 ≤ i.toNat
    · exact lreg i (fun h => hi ⟨h3, h.symm⟩)
    · have := i.isLt
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2) with e | e | e
      · have : i = 0#5 := by bv_omega
        subst this; rw [hx0, hx0]
      · have : i = 1#5 := by bv_omega
        subst this; rw [hx1, hx1]
      · have : i = 2#5 := by bv_omega
        subst this; rw [hx2, hx2]
  · rw [hU.sp b, H.spn b]; omega
  · have pp := fun b => (hpT b).2.2.1
    have hfr : ∀ b a, InRange (B + 0x210#64) 0x60 a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨y, hy, hin⟩ | hs')
      · simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact hframeD a ha hin
      · rw [hU.sp b] at hs'; exact hframeNS a ha hs'
    have hc : JN HInv EInv env p s B w Lx SP T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b => slots_congr (hU.slot b) (by omega) (hfr b), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2)⟩
      · refine accX_quiet hH hErr (H.A b) H.obj (hU.acc b) (gwx_of_gw (quiet_of_plainPost (pp b) ?_))
        rintro a (⟨y, hy, hin⟩ | hs')
        · simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          exact Or.inl (by rw [H.sp b]; exact hdS a hin)
        · rw [hU.sp b] at hs'
          exact Or.inl (hsbs b a hs')
      · refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
          · exact h2.symm
          · exact Or.inr (by omega)
        · rcases h with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
        · rcases h with ⟨h, -⟩ | h | ⟨h, -⟩
          · exact h
          · rw [hU.sp false] at h
            exact Or.inr (Or.inr (Or.inl (hsb a h)))
          · exact Or.inr (Or.inr (Or.inl (hdS a h)))
    refine hcont T hc (fun b => (pp b).1.2.1.trans (hx30 b))
      (fun b i h1 h2 => (pp b).1.2.2.2.1 i h1 h2) (fun b => (hpT b).2.2.2.2) (fun b a h1 h2 => ?_)
    refine ((pp b).2.1 a ?_).2.2
    rintro (⟨y, hy, hin⟩ | hs')
    · simp only [copyShape, mmvArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact h1 hin
    · rw [hU.sp b] at hs'; exact h2 hs'

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG2
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s frame and epilogue (0x1005f6c-0x1005f84)

```
1005f6c strb w8, [x19, #0x10]      ; has
1005f70 ldp x20, x19, [sp, #0x40]; ldp x22, x21, [sp, #0x30]; ldr x25, [sp, #0x10]
1005f7c ldp x24, x23, [sp, #0x20]; ldp x29, x30, [sp], #0x50; ret
```
`GS … W T`: the saved registers in the frame at `G = B - 0x50`, `x19 = B + 0x18`, and `x26`-`x28`
as at the call `W`. `gars_epi`: from 0x1005f6c back to `J` at 0x1005c74.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

/-- `GS` across changes keeping the frame bytes and `x19`, `x26`-`x28`. -/
theorem GS.mono {B : BitVec 64} {W T T' : Bool → State} (h : GS B W T)
    (hm : ∀ b a, (B - 0x50#64).toNat ≤ a.toNat → a.toNat < (B - 0x50#64).toNat + 0x50 →
      (T' b).mem.read8 a = (T b).mem.read8 a)
    (hb : (B - 0x50#64).toNat + 0x50 ≤ 2 ^ 48)
    (hr : ∀ b (i : BitVec 5), i = 19#5 ∨ 26 ≤ i.toNat ∧ i.toNat ≤ 28 →
      (T' b).regs.read i = (T b).regs.read i) : GS B W T' := by
  have k : ∀ b o, o + 8 ≤ 0x50 → (T' b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) =
      (T b).mem.read64 (B - 0x50#64 + BitVec.ofNat 64 o) := fun b o ho =>
    read64_congr (P := fun a => (B - 0x50#64).toNat ≤ a.toNat ∧
      a.toNat < (B - 0x50#64).toNat + 0x50) (fun a ha => hm b a ha.1 ha.2) _ (fun i hi => by
        show _ ∧ _
        rw [addOff, toNat_add_of_q806x _ _ (by omega)]; omega)
  have k0 : ∀ b, (T' b).mem.read64 (B - 0x50#64) = (T b).mem.read64 (B - 0x50#64) := fun b => by
    have := k b 0 (by omega)
    rwa [show B - 0x50#64 + BitVec.ofNat 64 0 = B - 0x50#64 by simp] at this
  exact ⟨fun b => (k0 b).trans (h.m0 b), fun b => (k b _ (by omega)).trans (h.m8 b),
    fun b => (k b _ (by omega)).trans (h.m10 b), fun b => (k b _ (by omega)).trans (h.m20 b),
    fun b => (k b _ (by omega)).trans (h.m28 b), fun b => (k b _ (by omega)).trans (h.m30 b),
    fun b => (k b _ (by omega)).trans (h.m38 b), fun b => (k b _ (by omega)).trans (h.m40 b),
    fun b => (k b _ (by omega)).trans (h.m48 b),
    fun b => (hr b _ (Or.inl rfl)).trans (h.r19 b),
    fun b => (hr b _ (Or.inr (by decide))).trans (h.r26 b),
    fun b => (hr b _ (Or.inr (by decide))).trans (h.r27 b),
    fun b => (hr b _ (Or.inr (by decide))).trans (h.r28 b)⟩

set_option maxHeartbeats 16000000 in
/-- `GetAndRemoveSuffix`'s epilogue: `has = w8`, the registers back, the return to 0x1005c74. -/
theorem gars_epi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State}
    (hT : JN HInv EInv env p s B w Lx (B - 0x50#64) T) (hG : GS B W T)
    (hpc : ∀ b, (T b).pc = 0x1005f6c#64) {v : BitVec 8} (h8 : ∀ b, ((T b).regs.read 8#5).setWidth 8 = v)
    (hcont : ∀ V : Bool → State, J HInv EInv env p s B w Lx V → (∀ b, (V b).pc = 0x1005c74#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (W b).regs.read i) →
      (∀ b, (V b).mem = (T b).mem.write8 (B + 0x28#64) v) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have eaD : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]
  -- strb w8, [x19, #0x10]
  refine jStrS hH hErr H hT hloD 0x1005f6c#64 0x4f6c .B8 (Or.inr rfl) (.gpr 8#5)
    (.Offset (.gpr 19#5) 0x10#64) (B + 0x28#64) (fun b => (T b).regs.read 8#5) (by rfl) rfl
    (by omega) (by omega) hpc (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, hG.r19 b, BitVec.add_assoc]; rfl)
    (by rw [hD, toNat_add_of_q806x _ 0x28 (by omega)]; omega)
    (by rw [toNat_add_of_q806x _ 0x28 (by omega)]; simp only [MemWidth.bytes]; omega) (fun b => rfl) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  have mm1 : ∀ b, (V1 b).mem = (T b).mem.write8 (B + 0x28#64) v := fun b => by
    rw [mV1 b]; show Mem.write8 _ _ (((T b).regs.read 8#5).truncate 8) = _; rw [← h8 b]
  have hG1 : GS B W V1 := hG.mono (fun b a h1 h2 => by
      rw [mm1 b, read8_write8, if_neg]; rintro rfl
      rw [toNat_add_of_q806x _ 0x28 (by omega), hD] at h1 h2; omega) (by rw [hD]; omega)
    (fun b i _ => by rw [rV1 b])
  -- ldp x20, x19, [sp, #0x40]
  refine jLdp hH hErr H hV1 0x1005f70#64 0x4f70 20#5 19#5 (.Offset .sp 0x40#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x40) (fun b => (W b).regs.read 20#5)
    (fun b => (W b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV1 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV1.sp b) alD _) (fun b => ea_sp (hV1.sp b) _)
    (fun b => hV1.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV1.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => hG1.m40 b)
    (fun b => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]; exact hG1.m48 b) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- ldp x22, x21, [sp, #0x30]
  refine jLdp hH hErr H hV2 0x1005f74#64 0x4f74 22#5 21#5 (.Offset .sp 0x30#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x30) (fun b => (W b).regs.read 22#5)
    (fun b => (W b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV2 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV2.sp b) alD _) (fun b => ea_sp (hV2.sp b) _)
    (fun b => hV2.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV2.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => by rw [mV2 b]; exact hG1.m30 b)
    (fun b => by
      rw [mV2 b, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]; exact hG1.m38 b) ?_
  intro V3 hV3 vV3 fV3 pV3 rV3 mV3
  -- ldr x25, [sp, #0x10]
  refine jLdr hH hErr H hV3 0x1005f78#64 0x4f78 .W64 .X64 25#5 (.Offset .sp 0x10#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x10) (fun b => (W b).regs.read 25#5) (by rfl) rfl (by omega)
    (by omega) rfl (by decide) pV3 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV3.sp b) alD _) (fun b => ea_sp (hV3.sp b) _)
    (fun b => hV3.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; simp [MemWidth.bytes]; omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [mV3 b, mV2 b]; exact hG1.m10 b) ?_
  intro V4 hV4 vV4 fV4 pV4 rV4 mV4
  -- ldp x24, x23, [sp, #0x20]
  refine jLdp hH hErr H hV4 0x1005f7c#64 0x4f7c 24#5 23#5 (.Offset .sp 0x20#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x20) (fun b => (W b).regs.read 24#5)
    (fun b => (W b).regs.read 23#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) pV4 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV4.sp b) alD _) (fun b => ea_sp (hV4.sp b) _)
    (fun b => hV4.rwStk H hloD b (by rw [eaD _ (by omega)]; omega)
      (by rw [eaD _ (by omega)]; omega))
    (fun b => hV4.rwStk H hloD b (by rw [addOff, eaD _ (by omega)]; omega)
      (by rw [addOff, eaD _ (by omega)]; omega))
    (fun b => by rw [mV4 b, mV3 b, mV2 b]; exact hG1.m20 b)
    (fun b => by
      rw [mV4 b, mV3 b, mV2 b, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addOff]
      exact hG1.m28 b) ?_
  intro V5 hV5 vV5 fV5 pV5 rV5 mV5
  have mm5 : ∀ b, (V5 b).mem = (V1 b).mem := fun b => by rw [mV5 b, mV4 b, mV3 b, mV2 b]
  -- ldp x29, x30, [sp], #0x50
  refine jLdpPost hH hErr H hV5 0x1005f80#64 0x4f80 0x50#64 (fun b => (W b).regs.read 29#5)
    0x1005c74#64 (by rfl) rfl (by omega) (by omega) pV5
    (fun b => H.hra b _ (by decide) (by decide)) alD hloD
    (by rw [BitVec.sub_add_cancel]; exact Nat.le_refl _)
    (by rw [BitVec.sub_add_cancel, hD]; omega) (fun b => by rw [mm5 b]; exact hG1.m0 b)
    (fun b => by rw [mm5 b]; exact hG1.m8 b) ?_
  intro V6 hV6 vV6 fV6 pV6 rV6 mV6
  rw [BitVec.sub_add_cancel] at hV6
  -- ret
  refine jGen hH hErr H hV6 0x1005f84#64 0x4f84 (.ret (.gpr 30#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pV6 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V6 b).regs) (fun b => (V6 b).pstate) 0x1005c74#64
    (fun b => by rw [exec_retX _ _ (by rw [rV6 b, rd_same])])
    (hV6.x30 H) (fun b => rfl) ?_
  intro V hV vV pV rV fV mV
  refine hcont V hV pV (fun b i h1 h2 => ?_) (fun b => by rw [mV b, mV6 b, mm5 b, mm1 b])
  have hi : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
      i = 26#5 ∨ i = 27#5 ∨ i = 28#5 := by
    have := i.isLt
    rcases (by omega : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
      i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28) with
      e | e | e | e | e | e | e | e | e | e <;> simp [← BitVec.toNat_inj, e]
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [rV b, rV6 b, rV5 b, rV4 b, rV3 b, rV2 b, rV1 b,
      rd_write_q806x, ↓reduceIte]
  · exact hG.r26 b
  · exact hG.r27 b
  · exact hG.r28 b

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG3
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix` finds fewer bytes than the tag (0x1005ed8)

```
1005ed8 mov w8, wzr; strb wzr, [x19]; b 1005f6c   ; has = 0
```
`gars_bad`: from 0x1005ed8 (frame `GS`) to `gars_run`'s `hbad`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem exec_madd (s : State) (d n m a : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (ha : (a == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) (.gpr a)) s
      = { s with regs := s.regs.write d ((s.regs.read a) + (s.regs.read n) * (s.regs.read m)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, ha]

theorem exec_movw0zr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem RB.of28 {p : ApiArgs} {X X' : Bool → State} (h : RB p X)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → (X' b).regs.read i = (X b).regs.read i) :
    RB p X' :=
  ⟨fun b => (hr b _ (by decide) (by decide)).trans (h.r19 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r20 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r21 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r22 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r23 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r24 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r25 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r26 b),
    fun b => (hr b _ (by decide) (by decide)).trans (h.r28 b)⟩

/-- A stack byte from `B` up is not a block byte. -/
theorem blk_ne_stk {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (H : Hyp HInv EInv env p s B) {L : Live} {m : Memory}
    {x : BitVec 64} {N : Nat} (hf : FreshBlock env.others L m x N) {a o : BitVec 64}
    (ha : InRange x N a) (ho1 : p.stackLo.toNat ≤ o.toNat) (ho2 : o.toNat < B.toNat + 0x270) :
    a ≠ o := by
  rintro rfl; exact blk_off H hf ha ⟨ho1, ho2⟩

set_option maxHeartbeats 16000000 in
/-- Fewer input bytes than the tag: `has = 0`. -/
theorem gars_bad {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State} (hRW : RB p W)
    (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hG : GS B W T)
    (hpc : ∀ b, (T b).pc = 0x1005ed8#64)
    (h70 : ∀ b, (T b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hlt : (lensOf p).sum < p.tagLen)
    (hbad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 0#8) →
      (∀ b, (V b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  -- mov w8, wzr
  refine jR hH hErr H hT 0x1005ed8#64 0x4ed8 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 8#5 0#64) (fun b => exec_movw0zr _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- strb wzr, [x19]
  refine jStrS hH hErr H hV1 hloD 0x1005edc#64 0x4edc .B8 (Or.inr rfl) .xzr
    (.Offset (.gpr 19#5) 0#64) (B + 0x18#64) (fun _ => 0#64) (by rfl) rfl
    (by omega) (by omega) pV1 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, rV1 b, rd_ne _ _ _ _ (by decide), hG.r19 b, BitVec.add_zero])
    (by rw [hD, toNat_add_of_q806x _ 0x18 (by omega)]; omega)
    (by rw [toNat_add_of_q806x _ 0x18 (by omega)]; simp only [MemWidth.bytes]; omega) (fun b => rfl) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- b 1005f6c
  refine jGen hH hErr H hV2 0x1005ee0#64 0x4ee0 (.b 0x8c#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pV2 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V2 b).regs) (fun b => (V2 b).pstate) 0x1005f6c#64
    (fun b => by rw [exec_b, pV2 b]; rfl) (hV2.x30 H) (fun b => rfl) ?_
  intro V3 hV3 vV3 pV3 rV3 fV3 mV3
  have mm3 : ∀ b, (V3 b).mem = (T b).mem.write8 (B + 0x18#64) 0#8 := fun b => by
    rw [mV3 b, mV2 b, mV1 b]; rfl
  have hG3 : GS B W V3 := hG.mono (fun b a h1 h2 => by
      rw [mm3 b, read8_write8, if_neg]; rintro rfl
      rw [toNat_add_of_q806x _ 0x18 (by omega), hD] at h1 h2; omega) (by rw [hD]; omega)
    (fun b i hi => by
      rw [rV3 b, rV2 b, rV1 b, rd_ne _ _ _ _ (by
        rcases hi with rfl | hi
        · decide
        · rintro rfl; simp at hi)])
  refine gars_epi hH hErr H hV3 hG3 pV3 (v := 0#8)
    (fun b => by rw [rV3 b, rV2 b, rV1 b, rd_same]; rfl) ?_
  intro V hV pV rV mV
  have hne : ∀ b a, a ≠ B + 0x18#64 → a ≠ B + 0x28#64 → (V b).mem.read8 a = (T b).mem.read8 a :=
    fun b a h1 h2 => by rw [mV b, read8_write8, if_neg h2, mm3 b, read8_write8, if_neg h1]
  refine hbad hlt V hV (hRW.of28 rV) pV (fun b => (rV b _ (by decide) (by decide)).trans (h27 b))
    (fun b => by rw [mV b, read8_write8, if_pos rfl]) (fun b => ?_) (fun hn b => ?_)
  · rw [← h70 b]
    refine read64_congr (P := fun a => B.toNat + 0x70 ≤ a.toNat ∧ a.toNat < B.toNat + 0x78)
      (fun a ha => hne b a (by rintro rfl; rw [toNat_add_of_q806x _ 0x18 (by omega)] at ha; omega)
        (by rintro rfl; rw [toNat_add_of_q806x _ 0x28 (by omega)] at ha; omega)) _ (fun i hi => by
          show _ ∧ _
          rw [show B + 0x70#64 = B + BitVec.ofNat 64 0x70 from rfl, addOff,
            toNat_add_of_q806x _ _ (by omega)]; omega)
  · have hf := hT.fresh hn false
    obtain ⟨bu1, bu2, -⟩ := blk_nat hf
    rw [← hpfx hn b]
    refine readLe_congr' 8 _ (fun i hi => ?_)
    have hin : InRange (u - 8#64) (24 * p.iov.length + 8) (u - 8#64 + BitVec.ofNat 64 i) := by
      unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
    exact hne b _ (blk_ne_stk H hf hin (by rw [toNat_add_of_q806x _ 0x18 (by omega)]; omega)
        (by rw [toNat_add_of_q806x _ 0x18 (by omega)]; omega))
      (blk_ne_stk H hf hin (by rw [toNat_add_of_q806x _ 0x28 (by omega)]; omega)
        (by rw [toNat_add_of_q806x _ 0x28 (by omega)]; omega))

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXGArr
/-!
# q798 `EVP_AEAD_CTX_openv`: the copied iovec array during `GetAndRemoveSuffix`

The array is at `arrAt p B u`: the frame's `B + 0x80` (at most 16 iovecs) or the heap block `u`.
`JN.arrRw`: its bytes are read-write; `JN.arrW`: `JN` across a write of a public doubleword into
an entry's length; `jArrStr`, `jArrStrPost`: `str x_t, [x_n]` and `str xzr, [x_n], #off` there.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem arrAt_pos {p : ApiArgs} {B u : BitVec 64} (hn : 16 < p.iov.length) : arrAt p B u = u := by
  unfold arrAt; rw [if_pos hn]

theorem arrAt_neg {p : ApiArgs} {B u : BitVec 64} (hn : ¬ 16 < p.iov.length) :
    arrAt p B u = B + BitVec.ofNat 64 0x80 := by
  unfold arrAt; rw [if_neg hn]

theorem ea_regU {X : State} {n : BitVec 5} (hn : (n == 31#5) = false) (off : BitVec 64) :
    evalAddrMode X (.UnscaledOffset (.gpr n) off) = (X.regs.read n + off, none) := by
  simp only [evalAddrMode, CpuState.readReg64, hn]; rfl

theorem exec_strXzrPost (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (hw : s.mem.canWrite (s.regs.read n) 8 = true) :
    execInstPure (.str .X64 .xzr (.PostIndex (.gpr n) off)) s
      = { s with
          regs := s.regs.write n (s.regs.read n + off),
          mem := s.mem.write64 (s.regs.read n) 0#64,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hw, Mem.writeSized, CpuState.setMem,
    CpuState.writeReg64, CpuState.advancePC, hn]

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP u : BitVec 64}
  {Q : (Bool → State) → Prop}

theorem arr_fit (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) :
    (arrAt p B u).toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  have h48 := H.h48
  by_cases hn : 16 < p.iov.length
  · rw [arrAt_pos hn]; obtain ⟨h1, h2, -⟩ := blk_nat (hT.fresh hn false); omega
  · rw [arrAt_neg hn, toNat_add_of_q806x _ _ (by omega)]; omega

theorem arr_toNat (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {x : Nat} (hx : x ≤ 24 * p.iov.length) :
    (arrAt p B u + BitVec.ofNat 64 x).toNat = (arrAt p B u).toNat + x :=
  toNat_add_of_q806x _ _ (by have := arr_fit H hT; omega)

/-- The array's bytes, by case. -/
theorem arr_cases (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {a : BitVec 64}
    (ha : (arrAt p B u).toNat ≤ a.toNat ∧ a.toNat < (arrAt p B u).toNat + 24 * p.iov.length) :
    (16 < p.iov.length ∧ ∀ b, InRange (u - 8#64) (24 * p.iov.length + 8) a ∧
        FreshBlock env.others p.L (T b).mem (u - 8#64) (24 * p.iov.length + 8)) ∨
      (¬ 16 < p.iov.length ∧ B.toNat + 0x80 ≤ a.toNat ∧ a.toNat < B.toNat + 0x200) := by
  have h48 := H.h48
  by_cases hn : 16 < p.iov.length
  · rw [arrAt_pos hn] at ha
    refine Or.inl ⟨hn, fun b => ⟨?_, hT.fresh hn b⟩⟩
    obtain ⟨h1, h2, -⟩ := blk_nat (hT.fresh hn false)
    unfold InRange; omega
  · rw [arrAt_neg hn, toNat_add_of_q806x _ _ (by omega)] at ha
    exact Or.inr ⟨hn, by omega, by omega⟩

theorem JN.arrRw (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) (hlo : p.stackLo.toNat ≤ SP.toNat)
    (hSP : SP.toNat ≤ B.toNat) (b : Bool) {x n : Nat} (hx : x + n ≤ 24 * p.iov.length) :
    RwN (T b).mem (arrAt p B u + BitVec.ofNat 64 x) n := by
  have h48 := H.h48
  have hf := arr_fit H hT
  intro i hi
  have e : (arrAt p B u + BitVec.ofNat 64 x + BitVec.ofNat 64 i).toNat =
      (arrAt p B u).toNat + x + i := by
    rw [addOff, toNat_add_of_q806x _ _ (by omega)]; omega
  rcases arr_cases H hT (a := arrAt p B u + BitVec.ofNat 64 x + BitVec.ofNat 64 i)
    (by rw [e]; omega) with ⟨-, h⟩ | ⟨-, h1, h2⟩
  · exact ((h b).2.2.2.2.2 _ (h b).1).1
  · have := hT.rwStk H hlo b (ea := arrAt p B u + BitVec.ofNat 64 x + BitVec.ofNat 64 i) (n := 1)
      (by rw [e]; omega) (by rw [e]; omega) 0 (by omega)
    rwa [BitVec.add_zero] at this

theorem arr_noImg (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {a : BitVec 64}
    (ha : (arrAt p B u).toNat ≤ a.toNat ∧ a.toNat < (arrAt p B u).toNat + 24 * p.iov.length) :
    ¬ InImage a := by
  have h48 := H.h48
  have hlo := H.lo
  rcases arr_cases H hT ha with ⟨-, h⟩ | ⟨-, h1, h2⟩
  · exact ((h false).2.2.2.2.2 _ (h false).1).2.2.2
  · exact (H.stkRw false a (by
      unfold stackBelow; rw [toNat_add_of_q806x _ 0x270 (by omega)]; omega)).2

/-- `JN` across a write of a public doubleword into the array, from `SP ≤ B`. -/
theorem JN.arrW (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T T' : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) (hlo : p.stackLo.toNat ≤ SP.toNat)
    (hSP : SP.toNat ≤ B.toNat) {x : Nat} (hx : x + 8 ≤ 24 * p.iov.length) (v : BitVec 64)
    (hm : ∀ b, (T' b).mem = (T b).mem.write64 (arrAt p B u + BitVec.ofNat 64 x) v)
    (hg : Good T') (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : JN HInv EInv env p s B w (arrLx p u) SP T' := by
  have h48 := H.h48
  have hF := arr_fit H hT
  set ea := arrAt p B u + BitVec.ofNat 64 x with hea
  have eE : ea.toNat = (arrAt p B u).toNat + x := arr_toNat H hT (by omega)
  have hin : ∀ a, InRange ea 8 a →
      (arrAt p B u).toNat ≤ a.toNat ∧ a.toNat < (arrAt p B u).toNat + 24 * p.iov.length :=
    fun a ha => by unfold InRange at ha; omega
  have hw : ∀ b, Wrote (InRange ea 8) (T b).mem (T' b).mem := fun b => by
    rw [hm b]
    exact Wrote.w64 _ (fun i hi => by unfold InRange; rw [toNat_add_of_q806x ea i (by omega)]; omega)
      (hT.arrRw H hlo hSP b hx)
  by_cases hn : 16 < p.iov.length
  · have hfr := hT.fresh hn false
    have inB : ∀ a, InRange ea 8 a → InRange (u - 8#64) (24 * p.iov.length + 8) a := fun a ha => by
      rcases arr_cases H hT (hin a ha) with ⟨-, h⟩ | ⟨h, -⟩
      · exact (h false).1
      · exact absurd hn h
    refine hT.gen hH hErr H (A := InRange ea 8) hg hw
      (fun b a ha => Or.inr (inLive_blk hn (inB a ha)))
      (fun a ha hf' => blk_off H hfr (inB a ha) (by
        have := H.lo
        unfold InRange at hf'; rw [toNat_add_of_q806x _ _ (by omega)] at hf'; omega))
      (fun a ha => arr_noImg H hT (hin a ha))
      (fun a ha _ => by rw [hm, hm]; exact w64_in_eq _ _ _ _ _ (by omega) ha)
      (fun b => (hsp b).trans (hT.sp b)) hos htp (fun b i _ _ => by rw [hv b]) hf he h30 h31 hpc
  · have hS := hT.stkW hH hErr H hlo (A := InRange ea 8) hg hw (fun a ha => by
      rcases arr_cases H hT (hin a ha) with ⟨h, -⟩ | ⟨-, h1, h2⟩
      · exact absurd h hn
      · omega) hsp hos htp hv hf he h30 h31 hpc
    exact hS

/-- `str x_t, [...]` of a public doubleword into the array. -/
theorem jArrStr (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) (hlo : p.stackLo.toNat ≤ SP.toNat)
    (hSP : SP.toNat ≤ B.toNat) (pcv : BitVec 64) (o : Nat) (rt : Reg) (addr : AddrMode)
    {x : Nat} (hx : x + 8 ≤ 24 * p.iov.length) (v : BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (arrAt p B u + BitVec.ofNat 64 x, none))
    (hv : ∀ b, (T b).readReg64 rt = v)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w (arrLx p u) SP U →
      (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) →
      (∀ b, (U b).pc = pcv + 4#64) → (∀ b, (U b).regs = (T b).regs) →
      (∀ b, (U b).mem = (T b).mem.write64 (arrAt p B u + BitVec.ofNat 64 x) v) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have hF := arr_fit H hT
  have eE : (arrAt p B u + BitVec.ofNat 64 x).toNat = (arrAt p B u).toNat + x :=
    arr_toNat H hT (by omega)
  refine stepStr_q806x pcv o .X64 rt addr _ (fun _ => v) hdec ha ho h4 hT.good hpc hra hal hea
    (fun b => hT.arrRw H hlo hSP b hx) hv ?_ hm
  refine reach_named fun U hU => ?_
  have hw : ∀ b, Wrote (InRange (arrAt p B u + BitVec.ofNat 64 x) 8) (T b).mem
      ((T b).mem.write64 (arrAt p B u + BitVec.ofNat 64 x) v) := fun b =>
    Wrote.w64 _ (fun i hi => by unfold InRange; rw [toNat_add_of_q806x (arrAt p B u + BitVec.ofNat 64 x) i (by omega)]; omega)
      (hT.arrRw H hlo hSP b hx)
  subst hU
  refine h _ ?_ (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
  exact hT.arrW hH hErr H hlo hSP hx v (fun b => rfl)
    (fun b => ⟨code_wrote_q806x (hT.good b).1 (hw b) (fun a ha => arr_noImg H hT (by
      unfold InRange at ha; omega)), (hT.good b).2.1, (hT.good b).2.2⟩)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (hT.x30 H) (fun b => rfl) rfl

/-- `str xzr, [x_n], #off` into the array. -/
theorem jArrStrPost (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) (hlo : p.stackLo.toNat ≤ SP.toNat)
    (hSP : SP.toNat ≤ B.toNat) (pcv : BitVec 64) (o : Nat) (n : BitVec 5) (off : BitVec 64)
    {x : Nat} (hx : x + 8 ≤ 24 * p.iov.length)
    (hdec : decode (word o) = some (.str .X64 .xzr (.PostIndex (.gpr n) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hn : (n == 31#5) = false) (hn30 : n ≠ 30#5)
    (hpc : ∀ b, (T b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hea : ∀ b, (T b).regs.read n = arrAt p B u + BitVec.ofNat 64 x)
    (h : ∀ U : Bool → State, JN HInv EInv env p s B w (arrLx p u) SP U →
      (∀ b, (U b).vregs = (T b).vregs) → (∀ b, (U b).pstate = (T b).pstate) →
      (∀ b, (U b).pc = pcv + 4#64) →
      (∀ b, (U b).regs = (T b).regs.write n (arrAt p B u + BitVec.ofNat 64 x + off)) →
      (∀ b, (U b).mem = (T b).mem.write64 (arrAt p B u + BitVec.ofNat 64 x) 0#64) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s T Q := by
  have h31n : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  have hF := arr_fit H hT
  set ea := arrAt p B u + BitVec.ofNat 64 x with hdef
  have eE : ea.toNat = (arrAt p B u).toNat + x := arr_toNat H hT (by omega)
  have hrw := fun b => hT.arrRw H hlo hSP b hx
  have hw : ∀ b, Wrote (InRange ea 8) (T b).mem ((T b).mem.write64 ea 0#64) := fun b =>
    Wrote.w64 _ (fun i hi => by unfold InRange; rw [toNat_add_of_q806x ea i (by omega)]; omega) (hrw b)
  refine step pcv o _ [.memWrite ea 8]
    (fun b t => { t with
      regs := t.regs.write n (ea + off),
      mem := t.mem.write64 ea 0#64,
      pc := t.pc + 4#64 })
    hdec ha ho h4 (by simp) hT.good hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) ?_ hm
  · rw [exec_strXzrPost _ _ _ hn (by rw [hea b]; exact canWrite_rw (hrw b)), hea b]
  · simp only [instEffects, (hT.good b).2.2, isDitCovered, Bool.and_true, if_true,
      instEffectsBase, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      CpuState.readReg64, hn, hea b, MemWidth.bytes, Bool.false_eq_true,
      if_false, Bool.not_true]
    simp
    exact canWrite_rw (hrw b)
  refine reach_named fun U hU => ?_
  subst hU
  refine h _ ?_ (fun b => rfl) (fun b => rfl) (fun b => by dsimp only; rw [hpc b]) (fun b => rfl)
    (fun b => rfl)
  exact hT.arrW hH hErr H hlo hSP hx 0#64 (fun b => rfl)
    (fun b => ⟨code_wrote_q806x (hT.good b).1 (hw b) (fun a ha => arr_noImg H hT (by
      unfold InRange at ha; omega)), (hT.good b).2.1, (hT.good b).2.2⟩)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (by simp only [rd_ne _ _ _ _ (Ne.symm hn30)]
        exact hT.low.1 30#5 (fun h => h.elim H.x30 (by decide)))
    (fun b => rd_ne _ _ _ _ h31n) (by simp only [hpc])

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG4
/-!
# q798 `EVP_AEAD_CTX_openv`: what `GetAndRemoveSuffix` writes

`GWr`: the stack below `B + 0x40` (its frame, scratch below it, the result `B + 0x18` and the tag
buffer `B + 0x30`) and the entries' lengths. `GT … W T`: the frame (`GS`), memory as at the call `W` off `GWr`. `GT.arrSt`: the array state from the
entries' lengths; `GT.h70`, `GT.pfx`, `GT.ik`: the header, the heap block's prefix, the inputs.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP u : BitVec 64}

/-- A byte of the array at offset `≥ y` within an entry... : not written unless in a slot. -/
theorem ngw (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {a : BitVec 64}
    (hs : ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x40))
    (hslot : ∀ j, j < p.iov.length → (arrAt p B u).toNat + 24 * j + 16 ≤ a.toNat →
      a.toNat < (arrAt p B u).toNat + 24 * j + 24 → False) : ¬ GWr p B u a := by
  rintro (h | ⟨j, hj, hin⟩)
  · exact hs h
  · unfold InRange at hin
    rw [arr_toNat H hT (by omega)] at hin
    exact hslot j hj (by omega) (by omega)

/-- A stack byte from `B + 0x40` up to `B + 0x80`, or a stack byte when the array is on the heap. -/
theorem ngw_stk (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {a : BitVec 64}
    (h1 : B.toNat + 0x40 ≤ a.toNat) (h2 : a.toNat < B.toNat + 0x270)
    (h3 : ¬ 16 < p.iov.length → a.toNat < B.toNat + 0x80 ∨ B.toNat + 0x200 ≤ a.toNat) :
    ¬ GWr p B u a := by
  have hlo := H.lo
  have hF := arr_fit H hT
  refine ngw H hT (by omega) (fun j hj e1 e2 => ?_)
  rcases arr_cases H hT (a := a) (by omega) with ⟨hn, h⟩ | ⟨hn, -, -⟩
  · exact blk_off H (h false).2 (h false).1 ⟨by omega, h2⟩
  · rw [arrAt_neg hn, toNat_add_of_q806x _ _ (by have := H.h48; omega)] at e1 e2
    rcases h3 hn with h | h <;> omega

/-- An entry's `out`/`in` doubleword bytes. -/
theorem ngw_hdr (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {j o i : Nat} (hj : j < p.iov.length)
    (hoi : o + i < 16) :
    ¬ GWr p B u (arrAt p B u + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i) := by
  have hF := arr_fit H hT
  have hlo := H.lo
  have e : (arrAt p B u + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i).toNat =
      (arrAt p B u).toNat + 24 * j + o + i := by
    rw [addOff, arr_toNat H hT (by omega)]; omega
  refine ngw H hT (fun h => ?_) (fun j' hj' e1 e2 => by rw [e] at e1 e2; omega)
  rcases arr_cases H hT (a := arrAt p B u + BitVec.ofNat 64 (24 * j + o) + BitVec.ofNat 64 i)
    (by rw [e]; omega) with ⟨-, h'⟩ | ⟨-, h1, -⟩
  · exact blk_off H (h' false).2 (h' false).1 ⟨h.1, by omega⟩
  · omega

/-- The heap block's prefix. -/
theorem ngw_pfx (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) (hn : 16 < p.iov.length) {i : Nat}
    (hi : i < 8) : ¬ GWr p B u (u - 8#64 + BitVec.ofNat 64 i) := by
  have hf := hT.fresh hn false
  obtain ⟨bu1, bu2, -⟩ := blk_nat hf
  have e : (u - 8#64 + BitVec.ofNat 64 i).toNat = (u - 8#64).toNat + i :=
    toNat_add_of_q806x _ _ (by omega)
  have hb : InRange (u - 8#64) (24 * p.iov.length + 8) (u - 8#64 + BitVec.ofNat 64 i) := by
    unfold InRange; omega
  refine ngw H hT (fun h => blk_off H hf hb ⟨h.1, by omega⟩) (fun j hj e1 e2 => ?_)
  rw [arrAt_pos hn] at e1; omega

/-- Input bytes. -/
theorem ngw_ins {prog : Program} (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B)
    {T : Bool → State} (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {a : BitVec 64}
    (ha : InsA p a) : ¬ GWr p B u a := by
  have hF := arr_fit H hT
  have hs := (insA_facts hH H ha).2.1
  refine ngw H hT (fun h => hs ⟨h.1, by omega⟩) (fun j hj e1 e2 => ?_)
  rcases arr_cases H hT (a := a) (by omega) with ⟨-, h⟩ | ⟨-, h1, h2⟩
  · exact ins_not_blk hH H (h false).2 ha (h false).1
  · exact hs ⟨by have := H.lo; omega, by omega⟩

theorem GK.r64 {W T : Bool → State} (hG : GK p B u W T) (b : Bool) {x : BitVec 64}
    (hx : ∀ i, i < 8 → ¬ GWr p B u (x + BitVec.ofNat 64 i)) :
    (T b).mem.read64 x = (W b).mem.read64 x :=
  read64_congr (P := fun a => ¬ GWr p B u a) (fun a ha => hG b a ha) x hx

theorem GK.h70 (H : Hyp HInv EInv env p s B) {X W T : Bool → State}
    (hX : JN HInv EInv env p s B w (arrLx p u) SP X) (hG : GK p B u W T) (b : Bool) :
    (T b).mem.read64 (B + 0x70#64) = (W b).mem.read64 (B + 0x70#64) := by
  have h48 := H.h48
  refine hG.r64 b (fun i hi => ?_)
  have e : (B + 0x70#64 + BitVec.ofNat 64 i).toNat = B.toNat + 0x70 + i := by
    rw [show B + 0x70#64 = B + BitVec.ofNat 64 0x70 from rfl, addOff, toNat_add_of_q806x _ _ (by omega)]
    omega
  exact ngw_stk H hX (by rw [e]; omega) (by rw [e]; omega) (fun _ => Or.inl (by rw [e]; omega))

theorem GK.pfx (H : Hyp HInv EInv env p s B) {X W T : Bool → State}
    (hX : JN HInv EInv env p s B w (arrLx p u) SP X) (hG : GK p B u W T)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length) :
    16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length := by
  intro hn b
  rw [← hpfx hn b]
  exact readLe_congr' 8 _ (fun i hi => hG b _ (ngw_pfx H hX hn hi))

theorem GK.ik {prog : Program} (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B)
    {X W T : Bool → State} (hX : JN HInv EInv env p s B w (arrLx p u) SP X) (hG : GK p B u W T)
    (hik : IK p s W) : IK p s T :=
  fun b a ha => (hG b a (ngw_ins hH H hX ha)).trans (hik b a ha)

theorem GK.arrSt (H : Hyp HInv EInv env p s B) {X W T : Bool → State}
    (hX : JN HInv EInv env p s B w (arrLx p u) SP X) (hG : GK p B u W T) {ls ls' : List Nat}
    (hA : ∀ b, ArrSt p B u ls (W b).mem)
    (hl : ∀ b j (hj : j < p.iov.length),
      (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) =
        BitVec.ofNat 64 (ls'.getD j 0)) (b : Bool) : ArrSt p B u ls' (T b).mem := by
  have h48 := H.h48
  have hF := arr_fit H hX
  have e78 : ∀ i, i < 8 → (B + 0x78#64 + BitVec.ofNat 64 i).toNat = B.toNat + 0x78 + i :=
    fun i hi => by
      rw [show B + 0x78#64 = B + BitVec.ofNat 64 0x78 from rfl, addOff,
        toNat_add_of_q806x _ _ (by omega)]; omega
  refine ⟨(hG.h70 H hX b).trans (hA b).h70, (hG.r64 b (fun i hi => ngw_stk H hX
      (by rw [e78 i hi]; omega) (by rw [e78 i hi]; omega)
      (fun _ => Or.inl (by rw [e78 i hi]; omega)))).trans (hA b).h78, ?_,
    fun j hj => ?_, fun j hj => ?_, hl b⟩
  · rw [← (hA b).h200]
    have e : (B + 0x200#64).toNat = B.toNat + 0x200 := toNat_add_of_q806x _ 0x200 (by omega)
    exact hG b _ (ngw_stk H hX (by rw [e]; omega) (by rw [e]; omega)
      (fun _ => Or.inr (by rw [e]; omega)))
  · rw [← (hA b).out j hj]
    refine hG.r64 b (fun i hi => ?_)
    have := ngw_hdr H hX (o := 0) (i := i) hj (by omega)
    rwa [Nat.add_zero] at this
  · rw [← (hA b).inp j hj]
    exact hG.r64 b (fun i hi => ngw_hdr H hX hj (by omega))

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG5
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s prologue (0x1005e88-0x1005ec0)

```
1005e88 stp x29, x30, [sp, #-0x50]!; stp x22, x21, [sp, #0x30]; mov x21, x0; mov x29, sp
1005e98 stp x20, x19, [sp, #0x40]; mov x19, x8; str x25, [sp, #0x10]; stp x24, x23, [sp, #0x20]
1005ea8 cbz x1, ...                 ; never: t ≥ 1
1005eac mov x22, x3; cbz x3, 1005ed8
1005eb4 mov w8, #0x18; mov x20, x1; madd x8, x22, x8, x2; sub x24, x8, #8
```
`SK … i`: the skip loop's state at 0x1005ec4 (entries from `i` on are empty). `gt_bad`: from `GT`
at 0x1005ed8 to `hbad`. `gars_pro`: the prologue.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem exec_cbnz_t (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_f (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem r64w64_0 (m : Memory) (base v : BitVec 64) (o : Nat) (h : 8 ≤ o) (ho : o < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o) v).read64 base = m.read64 base := by
  have := r64w64 m base v 0 o (Or.inl h) (by omega) ho
  simpa using this

theorem k_frame (m : Memory) (G v a : BitVec 64) (o : Nat) (ho : o + 8 ≤ 0x50)
    (hG : G.toNat + 0x50 ≤ 2 ^ 48) (ha : ¬ (G.toNat ≤ a.toNat ∧ a.toNat < G.toNat + 0x50)) :
    (m.write64 (G + BitVec.ofNat 64 o) v).read8 a = m.read8 a :=
  read8_w64_out _ _ _ _ (lo := G.toNat) (hi := G.toNat + 0x50)
    (by rw [toNat_add_of_q806x _ _ (by omega)]; omega) (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
    hG ha

theorem k_frame0 (m : Memory) (G v a : BitVec 64)
    (hG : G.toNat + 0x50 ≤ 2 ^ 48) (ha : ¬ (G.toNat ≤ a.toNat ∧ a.toNat < G.toNat + 0x50)) :
    (m.write64 G v).read8 a = m.read8 a :=
  read8_w64_out _ _ _ _ (lo := G.toNat) (hi := G.toNat + 0x50) (Nat.le_refl _) (by omega) hG ha

set_option maxHeartbeats 4000000 in
/-- From `GT` at 0x1005ed8 with fewer input bytes than the tag to `hbad`. -/
theorem gt_bad {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State} (hRW : RB p W)
    (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hG : GT p B u W T)
    (hpc : ∀ b, (T b).pc = 0x1005ed8#64) (hlt : (lensOf p).sum < p.tagLen)
    (hbad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 0#8) →
      (∀ b, (V b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      Reach k s V Q) :
    Reach k s T Q :=
  gars_bad hH hErr H hRW h27 hT hG.gs hpc (fun b => (hG.kept.h70 H hT b).trans (hA b).h70)
    (hG.kept.pfx H hT hpfx) hlt hbad

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG6
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s prologue (0x1005e88-0x1005ec0)

`gars_pro`: from the call `W` (`J` at 0x1005e88) to `GT` at 0x1005ed8 (no iovecs) or `SK … n`
at 0x1005ec4.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem exec_subiX (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

set_option maxHeartbeats 16000000 in
theorem gars_pro {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W : Bool → State}
    (hW : J HInv EInv env p s B ([], p.Q) (arrLx p u) W)
    (hpc : ∀ b, (W b).pc = 0x1005e88#64) (h30 : ∀ b, (W b).regs.read 30#5 = 0x1005c74#64)
    (h0 : ∀ b, (W b).regs.read 0#5 = B + 0x30#64)
    (h1 : ∀ b, (W b).regs.read 1#5 = BitVec.ofNat 64 p.tagLen)
    (h2 : ∀ b, (W b).regs.read 2#5 = arrAt p B u)
    (h3 : ∀ b, (W b).regs.read 3#5 = len64 p.iov.length)
    (h8 : ∀ b, (W b).regs.read 8#5 = B + 0x18#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hz : p.iov.length = 0 → ∀ T : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → GT p B u W T →
      (∀ b, (T b).pc = 0x1005ed8#64) → Reach k s T Q)
    (hsk : ∀ T : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → SK p B u W T p.iov.length →
      (∀ b, (T b).pc = 0x1005ec4#64) → Reach k s T Q) :
    Reach k s W Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have htl := H.tl16
  have ht1 := H.tl1
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have eaD : ∀ o, o < 0x300 → (B - 0x50#64 + BitVec.ofNat 64 o).toNat = B.toNat - 0x50 + o :=
    fun o ho => by rw [toNat_add_of_q806x _ _ (by rw [hD]; omega), hD]
  have hF := arr_fit H hW
  -- stp x29, x30, [sp, #-0x50]!
  refine jStpPre hH hErr H hW 0x1005e88#64 0x4e88 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffb0#64
    (B - 0x50#64) (fun b => (W b).regs.read 29#5) (fun _ => 0x1005c74#64) (by rfl) rfl (by omega)
    (by omega) hpc (fun b => H.hra b _ (by decide) (by decide)) (by bv_omega) hal hloD
    (by rw [hD]; omega) (by omega) (fun b => rfl) (fun b => by
      simp only [CpuState.readReg64]; exact h30 b) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  -- stp x22, x21, [sp, #0x30]
  refine jStpS hH hErr H hV1 hloD 0x1005e8c#64 0x4e8c (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x30#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x30) (fun b => (W b).regs.read 22#5)
    (fun b => (W b).regs.read 21#5) (by rfl) rfl (by omega) (by omega) pV1
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV1.sp b) alD _)
    (fun b => ea_sp (hV1.sp b) _) (by rw [eaD _ (by omega)]; omega)
    (by rw [eaD _ (by omega)]; omega)
    (fun b => by simp only [CpuState.readReg64]; rw [rV1 b]; rfl)
    (fun b => by simp only [CpuState.readReg64]; rw [rV1 b]; rfl) ?_
  intro V2 hV2 vV2 fV2 pV2 rV2 mV2
  -- mov x21, x0
  refine jR hH hErr H hV2 0x1005e90#64 0x4e90 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV2
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V2 b).regs.write 21#5 ((V2 b).regs.read 0#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 21#5 by decide)]; exact hV2.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V3 hV3 vV3 fV3 pV3 rV3 mV3
  -- mov x29, sp
  refine jR hH hErr H hV3 0x1005e94#64 0x4e94 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V3 b).regs.write 29#5 ((V3 b).sp + (0x000#12).zeroExtend 64))
    (fun b => exec_addfromsp_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 29#5 by decide)]; exact hV3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V4 hV4 vV4 fV4 pV4 rV4 mV4
  have r4 : ∀ b (i : BitVec 5), i ≠ 21#5 → i ≠ 29#5 → (V4 b).regs.read i = (W b).regs.read i :=
    fun b i n21 n29 => by
      rw [rV4 b, rd_ne _ _ _ _ n29, rV3 b, rd_ne _ _ _ _ n21, rV2 b, rV1 b]
  -- stp x20, x19, [sp, #0x40]
  refine jStpS hH hErr H hV4 hloD 0x1005e98#64 0x4e98 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x40#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x40) (fun b => (W b).regs.read 20#5)
    (fun b => (W b).regs.read 19#5) (by rfl) rfl (by omega) (by omega) pV4
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV4.sp b) alD _)
    (fun b => ea_sp (hV4.sp b) _) (by rw [eaD _ (by omega)]; omega)
    (by rw [eaD _ (by omega)]; omega)
    (fun b => by simp only [CpuState.readReg64]; exact r4 b _ (by decide) (by decide))
    (fun b => by simp only [CpuState.readReg64]; exact r4 b _ (by decide) (by decide)) ?_
  intro V5 hV5 vV5 fV5 pV5 rV5 mV5
  -- mov x19, x8
  refine jR hH hErr H hV5 0x1005e9c#64 0x4e9c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 8#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV5
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V5 b).regs.write 19#5 ((V5 b).regs.read 8#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 19#5 by decide)]; exact hV5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V6 hV6 vV6 fV6 pV6 rV6 mV6
  have r6 : ∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 21#5 → i ≠ 29#5 →
      (V6 b).regs.read i = (W b).regs.read i := fun b i n19 n21 n29 => by
    rw [rV6 b, rd_ne _ _ _ _ n19, rV5 b, r4 b i n21 n29]
  -- str x25, [sp, #0x10]
  refine jStrS hH hErr H hV6 hloD 0x1005ea0#64 0x4ea0 .X64 (Or.inl rfl) (.gpr 25#5)
    (.Offset .sp 0x10#64) (B - 0x50#64 + BitVec.ofNat 64 0x10) (fun b => (W b).regs.read 25#5)
    (by rfl) rfl (by omega) (by omega) pV6 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV6.sp b) alD _) (fun b => ea_sp (hV6.sp b) _)
    (by rw [eaD _ (by omega)]; omega) (by rw [eaD _ (by omega)]; simp [MemWidth.bytes]; omega)
    (fun b => by simp only [CpuState.readReg64]; exact r6 b _ (by decide) (by decide) (by decide)) ?_
  intro V7 hV7 vV7 fV7 pV7 rV7 mV7
  -- stp x24, x23, [sp, #0x20]
  refine jStpS hH hErr H hV7 hloD 0x1005ea4#64 0x4ea4 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x20#64)
    (B - 0x50#64 + BitVec.ofNat 64 0x20) (fun b => (W b).regs.read 24#5)
    (fun b => (W b).regs.read 23#5) (by rfl) rfl (by omega) (by omega) pV7
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV7.sp b) alD _)
    (fun b => ea_sp (hV7.sp b) _) (by rw [eaD _ (by omega)]; omega)
    (by rw [eaD _ (by omega)]; omega)
    (fun b => by simp only [CpuState.readReg64]; rw [rV7 b]; exact r6 b _ (by decide) (by decide) (by decide))
    (fun b => by simp only [CpuState.readReg64]; rw [rV7 b]; exact r6 b _ (by decide) (by decide) (by decide)) ?_
  intro V8 hV8 vV8 fV8 pV8 rV8 mV8
  have r8 : ∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 21#5 → i ≠ 29#5 →
      (V8 b).regs.read i = (W b).regs.read i := fun b i n19 n21 n29 => by
    rw [rV8 b, rV7 b, r6 b i n19 n21 n29]
  -- the frame
  have mm8 : ∀ b, (V8 b).mem = ((((((((((W b).mem.write64 (B - 0x50#64) ((W b).regs.read 29#5)).write64
      (B - 0x50#64 + BitVec.ofNat 64 8) 0x1005c74#64).write64 (B - 0x50#64 + BitVec.ofNat 64 0x30)
        ((W b).regs.read 22#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x38)
        ((W b).regs.read 21#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x40)
        ((W b).regs.read 20#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x48)
        ((W b).regs.read 19#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x10)
        ((W b).regs.read 25#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x20)
        ((W b).regs.read 24#5)).write64 (B - 0x50#64 + BitVec.ofNat 64 0x28)
        ((W b).regs.read 23#5)) := fun b => by
    rw [mV8 b, mV7 b, mV6 b, mV5 b, mV4 b, mV3 b, mV2 b, mV1 b]
    simp only [nf8, Mem.writeSized]
  have hGb : (B - 0x50#64).toNat + 0x50 ≤ 2 ^ 48 := by rw [hD]; omega
  have k8 : ∀ b a, ¬ ((B - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (B - 0x50#64).toNat + 0x50) →
      (V8 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => by
    rw [mm8 b]
    simp (disch := omega) only [k_frame, k_frame0]
  have gs8 : GS B W V8 := by
    refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    all_goals first
      | (rw [mm8 b]; simp (disch := omega) only [r64w64, r64w64_0, read64_write64_same])
      | skip
    · rw [rV8 b, rV7 b, rV6 b, rd_same, rV5 b, r4 b _ (by decide) (by decide), h8 b]
    · exact r8 b _ (by decide) (by decide) (by decide)
    · exact r8 b _ (by decide) (by decide) (by decide)
    · exact r8 b _ (by decide) (by decide) (by decide)
  -- cbz x1 (never: t ≥ 1)
  have x1_8 : ∀ b, (V8 b).regs.read 1#5 = BitVec.ofNat 64 p.tagLen := fun b => by
    rw [r8 b _ (by decide) (by decide) (by decide), h1 b]
  have t0 : BitVec.ofNat 64 p.tagLen ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  refine jGen hH hErr H hV8 0x1005ea8#64 0x4ea8 (.cbz .W64 false (.gpr 1#5) 0x3c#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pV8 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V8 b).regs) (fun b => (V8 b).pstate) 0x1005eac#64
    (fun b => by rw [exec_cbz_nz'' _ _ _ rfl (by rw [x1_8 b]; exact t0), pV8 b]; rfl)
    (hV8.x30 H) (fun b => rfl) ?_
  intro V9 hV9 vV9 pV9 rV9 fV9 mV9
  -- mov x22, x3
  refine jR hH hErr H hV9 0x1005eac#64 0x4eac (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 3#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV9
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V9 b).regs.write 22#5 ((V9 b).regs.read 3#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hV9.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V10 hV10 vV10 fV10 pV10 rV10 mV10
  have x3_10 : ∀ b, (V10 b).regs.read 3#5 = len64 p.iov.length := fun b => by
    rw [rV10 b, rd_ne _ _ _ _ (by decide), rV9 b, r8 b _ (by decide) (by decide) (by decide), h3 b]
  have m10 : ∀ b, (V10 b).mem = (V8 b).mem := fun b => by rw [mV10 b, mV9 b]
  have gt10 : ∀ (X : Bool → State), (∀ b, (X b).mem = (V8 b).mem) →
      (∀ b, (X b).regs.read 19#5 = B + 0x18#64) →
      (∀ b (i : BitVec 5), 26 ≤ i.toNat ∧ i.toNat ≤ 28 → (X b).regs.read i = (W b).regs.read i) →
      GT p B u W X := fun X hm h19 hr =>
    ⟨gs8.mono (fun b a _ _ => by rw [hm b]) hGb (fun b i hi => by
        rcases hi with rfl | hi
        · rw [h19 b, gs8.r19 b]
        · rw [hr b i hi, r8 b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
            (by rintro rfl; simp at hi)]),
      fun b a ha => by
        rw [hm b, k8 b a (by
          intro ⟨e1, e2⟩; apply ha; left; rw [hD] at e1 e2; exact ⟨by omega, by omega⟩)]⟩
  have x21_8 : ∀ b, (V8 b).regs.read 21#5 = B + 0x30#64 := fun b => by
    rw [rV8 b, rV7 b, rV6 b, rd_ne _ _ _ _ (by decide), rV5 b, rV4 b, rd_ne _ _ _ _ (by decide),
      rV3 b, rd_same, rV2 b, rV1 b, h0 b]
  have x19_8 : ∀ b, (V8 b).regs.read 19#5 = B + 0x18#64 := gs8.r19
  by_cases hn0 : p.iov.length = 0
  · -- cbz x3: taken
    refine jGen hH hErr H hV10 0x1005eb0#64 0x4eb0 (.cbz .W64 false (.gpr 3#5) 0x28#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pV10 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (V10 b).regs) (fun b => (V10 b).pstate) 0x1005ed8#64
      (fun b => by rw [exec_cbz_z'' _ _ _ rfl (by rw [x3_10 b, hn0]; rfl), pV10 b]; rfl)
      (hV10.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    refine hz hn0 V hV (gt10 V (fun b => by rw [mV b, m10 b]) (fun b => ?_) (fun b i hi => ?_)) pV
    · rw [rV b, rV10 b, rd_ne _ _ _ _ (by decide), rV9 b, x19_8 b]
    · rw [rV b, rV10 b, rd_ne _ _ _ _ (by rintro rfl; simp at hi), rV9 b,
        r8 b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)]
  -- cbz x3: not taken
  refine jGen hH hErr H hV10 0x1005eb0#64 0x4eb0 (.cbz .W64 false (.gpr 3#5) 0x28#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pV10 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V10 b).regs) (fun b => (V10 b).pstate) 0x1005eb4#64
    (fun b => by
      rw [exec_cbz_nz'' _ _ _ rfl (by
        rw [x3_10 b]; intro e; have := congrArg BitVec.toNat e
        simp [len64] at this; have := H.lt48 (mem_all_of_arrays mem_arr_iov); omega), pV10 b]; rfl)
    (hV10.x30 H) (fun b => rfl) ?_
  intro V11 hV11 vV11 pV11 rV11 fV11 mV11
  -- mov w8, #0x18
  refine jR hH hErr H hV11 0x1005eb4#64 0x4eb4 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0018#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV11
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V11 b).regs.write 8#5 ((0x0018#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV11.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V12 hV12 vV12 fV12 pV12 rV12 mV12
  -- mov x20, x1
  refine jR hH hErr H hV12 0x1005eb8#64 0x4eb8 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV12
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V12 b).regs.write 20#5 ((V12 b).regs.read 1#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 20#5 by decide)]; exact hV12.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V13 hV13 vV13 fV13 pV13 rV13 mV13
  -- madd x8, x22, x8, x2
  refine jR hH hErr H hV13 0x1005ebc#64 0x4ebc (.dataProc3 .W64 .MADD (.gpr 8#5) (.gpr 22#5) (.gpr 8#5) (.gpr 2#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV13
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V13 b).regs.write 8#5 ((V13 b).regs.read 2#5 + (V13 b).regs.read 22#5 * (V13 b).regs.read 8#5))
    (fun b => exec_madd _ _ _ _ _ rfl rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hV13.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V14 hV14 vV14 fV14 pV14 rV14 mV14
  -- sub x24, x8, #8
  refine jR hH hErr H hV14 0x1005ec0#64 0x4ec0 (.addSubImm .W64 .SUB (.gpr 24#5) (.gpr 8#5) 0x008#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pV14
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (V14 b).regs.write 24#5 ((V14 b).regs.read 8#5 - (0x008#12).zeroExtend 64))
    (fun b => exec_subiX _ _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 24#5 by decide)]; exact hV14.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V hV vV fV pV rV mV
  have mm : ∀ b, (V b).mem = (V8 b).mem := fun b => by
    rw [mV b, mV14 b, mV13 b, mV12 b, mV11 b, m10 b]
  have rr : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 20#5 → i ≠ 22#5 → i ≠ 24#5 →
      (V b).regs.read i = (V8 b).regs.read i := fun b i n8 n20 n22 n24 => by
    rw [rV b, rd_ne _ _ _ _ n24, rV14 b, rd_ne _ _ _ _ n8, rV13 b, rd_ne _ _ _ _ n20, rV12 b,
      rd_ne _ _ _ _ n8, rV11 b, rV10 b, rd_ne _ _ _ _ n22, rV9 b]
  have x22 : ∀ b, (V b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [rV b, rd_ne _ _ _ _ (by decide), rV14 b, rd_ne _ _ _ _ (by decide), rV13 b,
      rd_ne _ _ _ _ (by decide), rV12 b, rd_ne _ _ _ _ (by decide), rV11 b, rV10 b, rd_same,
      rV9 b, r8 b _ (by decide) (by decide) (by decide), h3 b]; rfl
  have hn1 : 1 ≤ p.iov.length := by omega
  have hnl : 24 * p.iov.length < 2 ^ 64 := by omega
  refine hsk V hV ⟨gt10 V mm (fun b => ?_) (fun b i hi => ?_), fun b => ?_, fun b => ?_, x22,
    fun b => ?_, hn1, Nat.le_refl _, fun j hj => ?_, fun b j hj => ?_⟩ pV
  · rw [rr b _ (by decide) (by decide) (by decide) (by decide), x19_8 b]
  · rw [rr b _ (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi), r8 b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi)]
  · rw [rV b, rd_ne _ _ _ _ (by decide), rV14 b, rd_ne _ _ _ _ (by decide), rV13 b,
      rd_same, rV12 b, rd_ne _ _ _ _ (by decide), rV11 b, rV10 b, rd_ne _ _ _ _ (by decide),
      rV9 b, x1_8 b]
  · rw [rr b _ (by decide) (by decide) (by decide) (by decide), x21_8 b]
  · rw [rV b, rd_same, rV14 b, rd_same, rV13 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rV12 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rd_same, rV11 b, rV10 b, rd_ne _ _ _ _ (by decide), rd_same,
      rV9 b, r8 b _ (by decide) (by decide) (by decide), h2 b,
      r8 b _ (by decide) (by decide) (by decide), h3 b]
    simp only [len64]
    have e : BitVec.ofNat 64 p.iov.length * BitVec.zeroExtend 64 24#16 =
        BitVec.ofNat 64 (24 * (p.iov.length - 1) + 16) + BitVec.zeroExtend 64 8#12 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp
      omega
    rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · simp only [lensOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [mm b, ← (hA b).len j hj]
    refine read64_congr (P := fun a => ¬ ((B - 0x50#64).toNat ≤ a.toNat ∧
      a.toNat < (B - 0x50#64).toNat + 0x50)) (k8 b) _ (fun i hi => ?_)
    have e : (arrAt p B u + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i).toNat =
        (arrAt p B u).toNat + 24 * j + 16 + i := by
      rw [addOff, arr_toNat H hW (by omega)]; omega
    rintro ⟨e1, e2⟩
    rw [hD] at e1 e2
    rcases arr_cases H hW (a := arrAt p B u + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i)
      (by rw [e]; omega) with ⟨-, h⟩ | ⟨-, h1, -⟩
    · exact blk_off H (h false).2 (h false).1 ⟨by omega, by omega⟩
    · omega

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG7
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s skip loop (0x1005ec4-0x1005ed4)

```
1005ec4 ldr x8, [x24]; cbnz x8, 1005eec     ; the last non-empty entry
1005ecc sub x22, x22, #1; sub x24, x24, #0x18; cbnz x22, 1005ec4
```
`FD … j`: entry `j` is the last non-empty one, at 0x1005eec. `gars_skip`: from `SK … i` to
`FD` or (all empty) `GT` at 0x1005ed8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem lensOf_getD {p : ApiArgs} {j : Nat} (hj : j < p.iov.length) :
    (lensOf p).getD j 0 = (p.iov[j]'hj).2.2 := by
  simp [lensOf, hj]

theorem lens_le {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} (H : Hyp HInv EInv env p s B) (j : Nat) :
    (lensOf p).getD j 0 ≤ 2 ^ 48 := by
  by_cases hj : j < p.iov.length
  · rw [lensOf_getD hj]
    have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
    simp only [Iovec.inBuf] at li
    omega
  · simp only [lensOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp

theorem sum_zero_of (ls : List Nat) (h : ∀ i, (ls.getD i 0) = 0) : ls.sum = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have h0 := h 0
    simp at h0
    simp only [List.sum_cons, h0, Nat.zero_add]
    exact ih (fun i => by have := h (i + 1); simpa using this)

set_option maxHeartbeats 16000000 in
theorem gars_skip {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W : Bool → State}
    (hz : (lensOf p).sum = 0 → ∀ T : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → GT p B u W T →
      (∀ b, (T b).pc = 0x1005ed8#64) → Reach k s T Q)
    (hfd : ∀ (T : Bool → State) (j : Nat),
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → FD p B u W T j →
      (∀ b, (T b).pc = 0x1005eec#64) → Reach k s T Q) :
    ∀ (i : Nat) (T : Bool → State),
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → SK p B u W T i →
      (∀ b, (T b).pc = 0x1005ec4#64) → Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  intro i
  induction i with
  | zero => intro T _ hS; exact absurd hS.i1 (by omega)
  | succ i ih =>
  intro T hT hS hpc
  have hF := arr_fit H hT
  have hiN := hS.iN
  have hl := lens_le H i
  -- ldr x8, [x24]
  refine jLdr hH hErr H hT 0x1005ec4#64 0x4ec4 .W64 .X64 8#5 (.Offset (.gpr 24#5) 0#64)
    (arrAt p B u + BitVec.ofNat 64 (24 * i + 16)) (fun _ => BitVec.ofNat 64 ((lensOf p).getD i 0))
    (by rfl) rfl (by omega) (by omega) rfl (by decide) hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg rfl, hS.r24 b, BitVec.add_zero]; rfl)
    (fun b => hT.arrRw H hloD hSPD b (by simp only [MemWidth.bytes]; omega))
    (fun b => by show (T b).mem.read64 _ = _; exact hS.ln b i (by omega)) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  by_cases hz0 : (lensOf p).getD i 0 = 0
  · -- cbnz x8: not taken
    refine jGen hH hErr H hU1 0x1005ec8#64 0x4ec8 (.cbz .W64 true (.gpr 8#5) 0x24#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU1 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U1 b).regs) (fun b => (U1 b).pstate) 0x1005ecc#64
      (fun b => by rw [exec_cbnz_f _ _ _ rfl (by rw [rU1 b, rd_same, hz0]), pU1 b]; rfl)
      (hU1.x30 H) (fun b => rfl) ?_
    intro U2 hU2 vU2 pU2 rU2 fU2 mU2
    -- sub x22, x22, #1
    refine jR hH hErr H hU2 0x1005ecc#64 0x4ecc (.addSubImm .W64 .SUB (.gpr 22#5) (.gpr 22#5) 0x001#12 false)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U2 b).regs.write 22#5 ((U2 b).regs.read 22#5 - (0x001#12).zeroExtend 64))
      (fun b => exec_subiX _ _ _ _ rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hU2.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U3 hU3 vU3 fU3 pU3 rU3 mU3
    -- sub x24, x24, #0x18
    refine jR hH hErr H hU3 0x1005ed0#64 0x4ed0 (.addSubImm .W64 .SUB (.gpr 24#5) (.gpr 24#5) 0x018#12 false)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U3 b).regs.write 24#5 ((U3 b).regs.read 24#5 - (0x018#12).zeroExtend 64))
      (fun b => exec_subiX _ _ _ _ rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 24#5 by decide)]; exact hU3.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U4 hU4 vU4 fU4 pU4 rU4 mU4
    have x22 : ∀ b, (U4 b).regs.read 22#5 = BitVec.ofNat 64 i := fun b => by
      rw [rU4 b, rd_ne _ _ _ _ (by decide), rU3 b, rd_same, rU2 b, rU1 b, rd_ne _ _ _ _ (by decide),
        hS.r22 b]
      apply BitVec.eq_of_toNat_eq; simp; omega
    have mm : ∀ b, (U4 b).mem = (T b).mem := fun b => by rw [mU4 b, mU3 b, mU2 b, mU1 b]
    have rr : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 22#5 → j ≠ 24#5 →
        (U4 b).regs.read j = (T b).regs.read j := fun b j n8 n22 n24 => by
      rw [rU4 b, rd_ne _ _ _ _ n24, rU3 b, rd_ne _ _ _ _ n22, rU2 b, rU1 b, rd_ne _ _ _ _ n8]
    have zero' : ∀ j, i ≤ j → (lensOf p).getD j 0 = 0 := fun j hj => by
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact hz0
      · exact hS.zero j (by omega)
    have gt4 : GT p B u W U4 := ⟨hS.gt.gs.mono (fun b a _ _ => by rw [mm b]) (by rw [hD]; omega)
        (fun b j hj => rr b j (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
          (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
          (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])),
      fun b a ha => by rw [mm b]; exact hS.gt.kept b a ha⟩
    by_cases hi0 : i = 0
    · -- cbnz x22: not taken
      subst hi0
      refine jGen hH hErr H hU4 0x1005ed4#64 0x4ed4 (.cbz .W64 true (.gpr 22#5) 0xfffffffffffffff0#64)
        (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
        (fun b => by rw [pU4 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
        (fun b => (U4 b).regs) (fun b => (U4 b).pstate) 0x1005ed8#64
        (fun b => by rw [exec_cbnz_f _ _ _ rfl (by rw [x22 b]), pU4 b]; rfl)
        (hU4.x30 H) (fun b => rfl) ?_
      intro V hV vV pV rV fV mV
      exact hz (sum_zero_of _ (fun j => zero' j (by omega))) V hV
        ⟨gt4.gs.mono (fun b a _ _ => by rw [mV b]) (by rw [hD]; omega) (fun b j _ => by rw [rV b]),
          fun b a ha => by rw [mV b]; exact gt4.kept b a ha⟩ pV
    · -- cbnz x22: taken
      refine jGen hH hErr H hU4 0x1005ed4#64 0x4ed4 (.cbz .W64 true (.gpr 22#5) 0xfffffffffffffff0#64)
        (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
        (fun b => by rw [pU4 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
        (fun b => (U4 b).regs) (fun b => (U4 b).pstate) 0x1005ec4#64
        (fun b => by
          rw [exec_cbnz_t _ _ _ rfl (by
            rw [x22 b]; intro e; have := congrArg BitVec.toNat e; simp at this; omega), pU4 b]; rfl)
        (hU4.x30 H) (fun b => rfl) ?_
      intro V hV vV pV rV fV mV
      refine ih V hV ⟨⟨gt4.gs.mono (fun b a _ _ => by rw [mV b]) (by rw [hD]; omega)
          (fun b j _ => by rw [rV b]), fun b a ha => by rw [mV b]; exact gt4.kept b a ha⟩,
        fun b => by rw [rV b, rr b _ (by decide) (by decide) (by decide), hS.r20 b],
        fun b => by rw [rV b, rr b _ (by decide) (by decide) (by decide), hS.r21 b],
        fun b => by rw [rV b, x22 b],
        fun b => ?_, by omega, by omega, zero', fun b j hj => by rw [mV b, mm b]; exact hS.ln b j hj⟩ pV
      rw [rV b, rU4 b, rd_same, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rU1 b,
        rd_ne _ _ _ _ (by decide), hS.r24 b]
      have e : BitVec.ofNat 64 (24 * (i + 1 - 1) + 16) =
          BitVec.ofNat 64 (24 * (i - 1) + 16) + (0x018#12).zeroExtend 64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · -- cbnz x8: taken
    have ne0 : BitVec.ofNat 64 ((lensOf p).getD i 0) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact hz0 this
    refine jGen hH hErr H hU1 0x1005ec8#64 0x4ec8 (.cbz .W64 true (.gpr 8#5) 0x24#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU1 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U1 b).regs) (fun b => (U1 b).pstate) 0x1005eec#64
      (fun b => by rw [exec_cbnz_t _ _ _ rfl (by rw [rU1 b, rd_same]; exact ne0), pU1 b]; rfl)
      (hU1.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have rr : ∀ b (j : BitVec 5), j ≠ 8#5 → (V b).regs.read j = (T b).regs.read j :=
      fun b j n8 => by rw [rV b, rU1 b, rd_ne _ _ _ _ n8]
    have mm : ∀ b, (V b).mem = (T b).mem := fun b => by rw [mV b, mU1 b]
    refine hfd V i hV ⟨⟨hS.gt.gs.mono (fun b a _ _ => by rw [mm b]) (by rw [hD]; omega)
        (fun b j hj => rr b j (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])),
        fun b a ha => by rw [mm b]; exact hS.gt.kept b a ha⟩,
      fun b => by rw [rV b, rU1 b, rd_same],
      fun b => by rw [rr b _ (by decide), hS.r20 b],
      fun b => by rw [rr b _ (by decide), hS.r21 b],
      fun b => by rw [rr b _ (by decide), hS.r22 b],
      fun b => by rw [rr b _ (by decide), hS.r24 b]; simp,
      by omega, hz0, fun j hj => hS.zero j (by omega),
      fun b j hj => by rw [mm b]; exact hS.ln b j hj⟩ pV

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG8
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s success (0x1005f68)

```
1005f68 mov w8, #1                  ; has = 1, then the epilogue
```
`gars_ok`: from `GT` at 0x1005f68 with the clamped lengths, the result `(tp, t)` at `B + 0x18`
and the tag at `tp` to `gars_run`'s `hgood`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

theorem rbC {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (n : Nat) (hx : ∀ j, j < n → P (x + BitVec.ofNat 64 j)) :
    readBytes m' x n = readBytes m x n := by
  unfold readBytes
  exact List.map_congr_left fun i hi => h _ (hx i (List.mem_range.mp hi))

theorem rbAdd (m : Memory) (a : BitVec 64) (i n : Nat) :
    readBytes m a (i + n) = readBytes m a i ++ readBytes m (a + BitVec.ofNat 64 i) n := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]

/-- Tag bytes are written only through `GWr`'s tag buffer: off `B + 0x28`. -/
theorem tag_ne28 {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {prog : Program} (hH : HeapOk prog HInv)
    (H : Hyp HInv EInv env p s B) {tp : BitVec 64} (htl : TagLoc p B tp) {j : Nat}
    (hj : j < p.tagLen) : tp + BitVec.ofNat 64 j ≠ B + 0x28#64 := by
  have h48 := H.h48
  have t16 := H.tl16
  have e28 : (B + 0x28#64).toNat = B.toNat + 0x28 := toNat_add_of_q806x _ 0x28 (by omega)
  rcases htl with rfl | ⟨i, hi, rfl, hc⟩
  · intro e; have := congrArg BitVec.toNat e
    rw [e28, show B + 0x30#64 = B + BitVec.ofNat 64 0x30 from rfl, addOff,
      toNat_add_of_q806x _ _ (by omega)] at this; omega
  · intro e
    have li := H.lt48 (mem_all_of_ins (mem_ins_iov hi))
    simp only [Iovec.inBuf] at li
    have hin : InsA p (B + 0x28#64) := ⟨_, mem_ins_iov hi, by
      rw [← e]; unfold InBuf InRange; dsimp only [Iovec.inBuf]
      rw [addOff, toNat_add_of_q806x _ _ (by omega)]; omega⟩
    exact (insA_facts hH H hin).2.1 ⟨by have := H.lo; omega, by omega⟩

set_option maxHeartbeats 16000000 in
theorem gars_ok {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State} (hRW : RB p W)
    (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s W)
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hG : GT p B u W T)
    (hpc : ∀ b, (T b).pc = 0x1005f68#64) (hle : p.tagLen ≤ (lensOf p).sum)
    (hln : ∀ b j, j < p.iov.length →
      (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) =
        BitVec.ofNat 64 ((clampOf p).getD j 0))
    {tp : BitVec 64} (m18 : ∀ b, (T b).mem.read64 (B + 0x18#64) = tp)
    (m20 : ∀ b, (T b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen)
    (htl : TagLoc p B tp)
    (htag : ∀ b, readBytes (T b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p))
    (hgood : p.tagLen ≤ (lensOf p).sum → ∀ (V : Bool → State) (tp : BitVec 64),
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8) →
      (∀ b, ArrSt p B u (clampOf p) (V b).mem) →
      (∀ b, (V b).mem.read64 (B + 0x18#64) = tp) →
      (∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) → TagLoc p B tp →
      (∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p)) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hF := arr_fit H hT
  -- mov w8, #1
  refine jR hH hErr H hT 0x1005f68#64 0x4f68 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 8#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro V1 hV1 vV1 fV1 pV1 rV1 mV1
  have gs1 : GS B W V1 := hG.gs.mono (fun b a _ _ => by rw [mV1 b]) (by rw [hD]; omega)
    (fun b i hi => by
      rw [rV1 b, rd_ne _ _ _ _ (by rcases hi with rfl | hi <;> [decide; (rintro rfl; simp at hi)])])
  refine gars_epi hH hErr H hV1 gs1 pV1 (v := 1#8) (fun b => by rw [rV1 b, rd_same]; rfl) ?_
  intro V hV pV rV mV
  have e28 : (B + 0x28#64).toNat = B.toNat + 0x28 := toNat_add_of_q806x _ 0x28 (by omega)
  have kk : ∀ b a, a ≠ B + 0x28#64 → (V b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    rw [mV b, read8_write8, if_neg ha, mV1 b]
  have gkV : GK p B u W V := fun b a ha => by
    rw [kk b a (by rintro rfl; exact ha (Or.inl ⟨by omega, by omega⟩))]; exact hG.kept b a ha
  refine hgood hle V tp hV (hRW.of28 rV) pV (fun b => (rV b _ (by decide) (by decide)).trans (h27 b))
    (fun b => by rw [mV b, read8_write8, if_pos rfl]) (fun b => gkV.arrSt H hT hA (fun b j hj => ?_) b)
    (fun b => ?_) (fun b => ?_) htl (fun b => ?_) (gkV.pfx H hT hpfx) (gkV.ik hH H hT hik)
  · rw [← hln b j hj]
    refine read64_congr (P := fun a => a ≠ B + 0x28#64) (fun a ha => kk b a ha) _
      (fun i hi e => ?_)
    have := congrArg BitVec.toNat e
    rw [e28, addOff, arr_toNat H hT (by omega)] at this
    rcases arr_cases H hT (a := B + 0x28#64) (by rw [e28]; omega) with ⟨-, h⟩ | ⟨-, h1, -⟩
    · exact blk_off H (h false).2 (h false).1 ⟨by rw [e28]; omega, by rw [e28]; omega⟩
    · omega
  · rw [← m18 b]
    refine read64_congr (P := fun a => a ≠ B + 0x28#64) (fun a ha => kk b a ha) _
      (fun i hi e => ?_)
    have := congrArg BitVec.toNat e
    rw [e28, show B + 0x18#64 = B + BitVec.ofNat 64 0x18 from rfl, addOff,
      toNat_add_of_q806x _ _ (by omega)] at this; omega
  · rw [← m20 b]
    refine read64_congr (P := fun a => a ≠ B + 0x28#64) (fun a ha => kk b a ha) _
      (fun i hi e => ?_)
    have := congrArg BitVec.toNat e
    rw [e28, show B + 0x20#64 = B + BitVec.ofNat 64 0x20 from rfl, addOff,
      toNat_add_of_q806x _ _ (by omega)] at this; omega
  · rw [← htag b]
    exact rbC (P := fun a => a ≠ B + 0x28#64) (fun a ha => kk b a ha) _ _
      (fun j hj => tag_ne28 hH H htl hj)

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG9
/-!
# q798 `EVP_AEAD_CTX_openv`: list facts for `GetAndRemoveSuffix`

`csOf p m`: the input chunks; lengths, drops and the tag's bytes.
-/

open Arm64 ChachaPolyCt

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem rb_length (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem csOf_len (p : ApiArgs) (m : Memory) : (csOf p m).map List.length = lensOf p := by
  simp [csOf, lensOf, bufBytes, Iovec.inBuf, Function.comp_def, rb_length]

theorem csOf_get (p : ApiArgs) (m : Memory) {j : Nat} (hj : j < (csOf p m).length) :
    (csOf p m)[j] = readBytes m (p.iov[j]'(by rwa [csOf_length] at hj)).2.1
      (p.iov[j]'(by rwa [csOf_length] at hj)).2.2 := by
  simp [csOf, bufBytes, Iovec.inBuf]

theorem rb_drop (m : Memory) (a : BitVec 64) {l d : Nat} (h : d ≤ l) :
    (readBytes m a l).drop d = readBytes m (a + BitVec.ofNat 64 d) (l - d) := by
  have := rbAdd m a d (l - d)
  rw [Nat.add_sub_cancel' h] at this
  rw [this, List.drop_left' (rb_length _ _ _)]

theorem getD_drop (ls : List Nat) (i k : Nat) : (ls.drop i).getD k 0 = ls.getD (i + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem drop_sum_zero (ls : List Nat) (i : Nat) (h : ∀ k, i ≤ k → ls.getD k 0 = 0) :
    (ls.drop i).sum = 0 :=
  sum_zero_of _ (fun k => by rw [getD_drop]; exact h _ (by omega))

theorem drop_sum_ge (ls : List Nat) {k j : Nat} (hkj : k < j) (hj : j < ls.length) :
    ls.getD j 0 ≤ (ls.drop (k + 1)).sum := by
  have := sum_split (ls.drop (k + 1)) (j - (k + 1)) (by simp; omega)
  rw [getD_drop, show k + 1 + (j - (k + 1)) = j by omega] at this
  omega

theorem flat_nil (cs : List Bytes) (i : Nat)
    (h : ((cs.map List.length).drop i).sum = 0) : (cs.drop i).flatten = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [List.length_flatten, List.map_drop]; exact h

theorem drop_succ_flatten (cs : List Bytes) {i : Nat} (hi : i < cs.length) :
    (cs.drop i).flatten = cs[i] ++ (cs.drop (i + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons]

/-- The clamped length of entry `k`, with entries after `j` empty and `t ≤ l_j`. -/
theorem clamp_inplace (p : ApiArgs) {j t : Nat} (hj : j < p.iov.length)
    (hz : ∀ i, j < i → (lensOf p).getD i 0 = 0) (ht : t ≤ (lensOf p).getD j 0)
    (hct : cutOf p = (lensOf p).sum - t) (k : Nat) (hk : k < p.iov.length) :
    (clampOf p).getD k 0 =
      if k < j then (lensOf p).getD k 0 else if k = j then (lensOf p).getD j 0 - t else 0 := by
  have hl : (lensOf p).length = p.iov.length := by simp [lensOf]
  have hsum : t ≤ (lensOf p).sum := by
    have := sum_split (lensOf p) j (by omega); omega
  unfold clampOf; rw [hct, clamp_cut _ _ _ (by omega) hsum]
  by_cases h1 : k < j
  · rw [if_pos h1]; have := drop_sum_ge (lensOf p) h1 (by omega); omega
  · rw [if_neg h1]
    by_cases h2 : k = j
    · subst h2; rw [if_pos rfl, drop_sum_zero _ _ (fun i hi => hz i (by omega))]; omega
    · rw [if_neg h2, hz k (by omega)]; simp

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG10
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s last entry (0x1005eec)

```
1005eec subs x8, x8, x20; b.cs 1005f2c  ; l_j ≥ t: in place
1005ef4 mov x23, x20; b 1005f0c          ; else copy
1005f2c ldur x9, [x24, #-8]; str x8, [x24]; add x8, x9, x8; stp x8, x20, [x19]; b 1005f68
```
`CP … i rem`: the copy loop's state at 0x1005f0c (`rem` bytes left; the tag's last `t - rem` bytes
copied to `B + 0x30 + rem`; entries from `i` on emptied). `gars_fd`: from `FD` to `gars_ok` or `CP`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem exec_subsrX (s : State) (d x y : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (x == 31#5) = false) (hm : (y == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr d) (.gpr x) (.gpr y) .LSL 0) s
      = { s with
          regs := s.regs.write d (s.regs.read x - s.regs.read y),
          pstate := (AddWithCarry64 (s.regs.read x) (~~~(s.regs.read y)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, hm,
    addWC_sub]

theorem ofNat_sub' (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem sub8 (x : BitVec 64) (a : Nat) (h : a + 8 < 2 ^ 64) :
    x + BitVec.ofNat 64 (a + 8) + 0xfffffffffffffff8#64 = x + BitVec.ofNat 64 a := by
  have e2 : BitVec.ofNat 64 (a + 8) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    have e : (0xfffffffffffffff8#64 : BitVec 64).toNat = 2 ^ 64 - 8 := rfl
    rw [BitVec.toNat_add, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, e2]

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {SP u : BitVec 64}

/-- An entry's length slot is off the stack below `B + 0x80`. -/
theorem slot_off (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : JN HInv EInv env p s B w (arrLx p u) SP T) {k : Nat} (hk : k < p.iov.length) :
    (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat + 8 ≤ p.stackLo.toNat ∨
      B.toNat + 0x80 ≤ (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat := by
  have hF := arr_fit H hT
  have hlo := H.lo
  have h48 := H.h48
  rw [arr_toNat H hT (by omega)]
  have c0 := arr_cases H hT (a := arrAt p B u + BitVec.ofNat 64 (24 * k + 16))
    (by rw [arr_toNat H hT (by omega)]; omega)
  have c7 := arr_cases H hT (a := arrAt p B u + BitVec.ofNat 64 (24 * k + 16 + 7))
    (by rw [arr_toNat H hT (by omega)]; omega)
  rw [arr_toNat H hT (by omega)] at c0 c7
  rcases c0 with ⟨hn0, h0⟩ | ⟨hn, h1, -⟩
  · rcases c7 with ⟨-, h7⟩ | ⟨hn, -, -⟩
    · have n0 := blk_off H (h0 false).2 (h0 false).1
      have n7 := blk_off H (h7 false).2 (h7 false).1
      rw [arr_toNat H hT (by omega)] at n0 n7
      omega
    · exact absurd hn0 hn
  · omega

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG11
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix` from the last non-empty entry (0x1005eec)

`gars_fd`: from `FD … j` in place (`t ≤ l_j`) to `gars_ok`, or to the copy loop's `CP … (j+1) t`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem w64_notin (m : Memory) (x v a : BitVec 64) (hx : x.toNat + 8 ≤ 2 ^ 48)
    (ha : ¬ InRange x 8 a) : (m.write64 x v).read8 a = m.read8 a :=
  read8_w64_out _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) hx (by unfold InRange at ha; omega)

set_option maxHeartbeats 32000000 in
theorem gars_fd {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State} (hRW : RB p W)
    (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s W) {j : Nat}
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hS : FD p B u W T j)
    (hpc : ∀ b, (T b).pc = 0x1005eec#64)
    (hgood : p.tagLen ≤ (lensOf p).sum → ∀ (V : Bool → State) (tp : BitVec 64),
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8) →
      (∀ b, ArrSt p B u (clampOf p) (V b).mem) →
      (∀ b, (V b).mem.read64 (B + 0x18#64) = tp) →
      (∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) → TagLoc p B tp →
      (∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p)) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q)
    (hcp : ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → CP p s B u W V (j + 1) p.tagLen →
      (∀ b, (V b).pc = 0x1005f0c#64) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have t16 := H.tl16
  have t1 := H.tl1
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  have hF := arr_fit H hT
  have hj := hS.jN
  set l := (lensOf p).getD j 0 with hl_def
  have hl48 : l ≤ 2 ^ 48 := lens_le H j
  have hlj : l = (p.iov[j]'hj).2.2 := lensOf_getD hj
  have hsum : (lensOf p).sum = ((lensOf p).take j).sum + l := by
    have := sum_split (lensOf p) j (by simp [lensOf]; omega)
    rw [drop_sum_zero _ _ (fun i hi => hS.zero i (by omega))] at this; omega
  -- subs x8, x8, x20
  refine jGen hH hErr H hT 0x1005eec#64 0x4eec (.addSubShift .W64 .SUBS (.gpr 8#5) (.gpr 8#5) (.gpr 20#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 8#5 ((T b).regs.read 8#5 - (T b).regs.read 20#5))
    (fun b => (AddWithCarry64 ((T b).regs.read 8#5) (~~~((T b).regs.read 20#5)) true).snd)
    0x1005ef0#64 (fun b => by rw [exec_subsrX _ _ _ _ rfl rfl rfl, hpc b]; rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U1 hU1 vU1 pU1 rU1 fU1 mU1
  have cs1 : ∀ b, ConditionHolds .CS (U1 b).pstate = decide (p.tagLen ≤ l) := fun b => by
    rw [fU1 b, hS.r8 b, hS.r20 b, cond_csX, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have r1 : ∀ b (i : BitVec 5), i ≠ 8#5 → (U1 b).regs.read i = (T b).regs.read i :=
    fun b i h => by rw [rU1 b, rd_ne _ _ _ _ h]
  by_cases hlt : p.tagLen ≤ l
  · -- b.cs: taken
    refine jGen hH hErr H hU1 0x1005ef0#64 0x4ef0 (.bCond .CS 0x3c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U1 b).regs) (fun b => (U1 b).pstate) 0x1005f2c#64
      (fun b => by rw [exec_bcond_t' _ _ _ (by rw [cs1 b]; exact decide_eq_true hlt), pU1 b]; rfl)
      (hU1.x30 H) (fun b => rfl) ?_
    intro U2 hU2 vU2 pU2 rU2 fU2 mU2
    have r2 : ∀ b (i : BitVec 5), i ≠ 8#5 → (U2 b).regs.read i = (T b).regs.read i :=
      fun b i h => by rw [rU2 b, r1 b i h]
    have m2 : ∀ b, (U2 b).mem = (T b).mem := fun b => by rw [mU2 b, mU1 b]
    have x8_2 : ∀ b, (U2 b).regs.read 8#5 = BitVec.ofNat 64 (l - p.tagLen) := fun b => by
      rw [rU2 b, rU1 b, rd_same, hS.r8 b, hS.r20 b, ofNat_sub' _ _ hlt (by omega)]
    have inJ : ∀ b, (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 8)) =
        (p.iov[j]'hj).2.1 := fun b => by
      rw [← (hA b).inp j hj]; exact hS.gt.kept.r64 b (fun i hi => ngw_hdr H hT hj (by omega))
    -- ldur x9, [x24, #-8]
    refine jLdr hH hErr H hU2 0x1005f2c#64 0x4f2c .W64 .X64 9#5
      (.UnscaledOffset (.gpr 24#5) 0xfffffffffffffff8#64)
      (arrAt p B u + BitVec.ofNat 64 (24 * j + 8)) (fun _ => (p.iov[j]'hj).2.1)
      (by rfl) rfl (by omega) (by omega) rfl (by decide) pU2 (fun b => H.hra b _ (by decide) (by decide))
      (fun b => rfl) (fun b => by
        rw [ea_regU rfl, r2 b _ (by decide), hS.r24 b, show 24 * j + 16 = 24 * j + 8 + 8 by omega,
          sub8 _ _ (by omega)])
      (fun b => hU2.arrRw H hloD hSPD b (by simp only [MemWidth.bytes]; omega))
      (fun b => by show (U2 b).mem.read64 _ = _; rw [m2 b, inJ b]) ?_
    intro U3 hU3 vU3 fU3 pU3 rU3 mU3
    -- str x8, [x24]
    refine jArrStr hH hErr H hU3 hloD hSPD 0x1005f30#64 0x4f30 (.gpr 8#5) (.Offset (.gpr 24#5) 0#64)
      (x := 24 * j + 16) (by omega) (BitVec.ofNat 64 (l - p.tagLen)) (by rfl) rfl (by omega)
      (by omega) pU3 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
      (fun b => by rw [ea_reg rfl, rU3 b, rd_ne _ _ _ _ (by decide), r2 b _ (by decide), hS.r24 b,
        BitVec.add_zero])
      (fun b => by simp only [CpuState.readReg64]; rw [rU3 b, rd_ne _ _ _ _ (by decide), x8_2 b]; rfl) ?_
    intro U4 hU4 vU4 fU4 pU4 rU4 mU4
    -- add x8, x9, x8
    refine jR hH hErr H hU4 0x1005f34#64 0x4f34 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU4
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U4 b).regs.write 8#5 ((U4 b).regs.read 9#5 + (U4 b).regs.read 8#5))
      (fun b => exec_addr _ _ _ _ rfl rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hU4.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U5 hU5 vU5 fU5 pU5 rU5 mU5
    set tp := (p.iov[j]'hj).2.1 + BitVec.ofNat 64 (l - p.tagLen) with htp
    have x8_5 : ∀ b, (U5 b).regs.read 8#5 = tp := fun b => by
      rw [rU5 b, rd_same, rU4 b, rU3 b, rd_same, rd_ne _ _ _ _ (by decide), x8_2 b]
    have r5 : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → (U5 b).regs.read i = (T b).regs.read i :=
      fun b i n8 n9 => by rw [rU5 b, rd_ne _ _ _ _ n8, rU4 b, rU3 b, rd_ne _ _ _ _ n9, r2 b i n8]
    -- stp x8, x20, [x19]
    refine jStpS hH hErr H hU5 hloD 0x1005f38#64 0x4f38 (.gpr 8#5) (.gpr 20#5)
      (.Offset (.gpr 19#5) 0#64) (B + 0x18#64) (fun _ => tp) (fun _ => BitVec.ofNat 64 p.tagLen)
      (by rfl) rfl (by omega) (by omega) pU5 (fun b => H.hra b _ (by decide) (by decide))
      (fun b => chk_reg _)
      (fun b => by rw [ea_reg rfl, r5 b _ (by decide) (by decide), hS.gt.gs.r19 b, BitVec.add_zero])
      (by rw [hD, toNat_add_of_q806x _ 0x18 (by omega)]; omega)
      (by rw [toNat_add_of_q806x _ 0x18 (by omega)]; omega)
      (fun b => by simp only [CpuState.readReg64]; exact x8_5 b)
      (fun b => by simp only [CpuState.readReg64]; rw [r5 b _ (by decide) (by decide), hS.r20 b]; rfl) ?_
    intro U6 hU6 vU6 fU6 pU6 rU6 mU6
    -- b 1005f68
    refine jGen hH hErr H hU6 0x1005f3c#64 0x4f3c (.b 0x2c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU6 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U6 b).regs) (fun b => (U6 b).pstate) 0x1005f68#64
      (fun b => by rw [exec_b, pU6 b]; rfl) (hU6.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have e20 : B + 0x18#64 + 8#64 = B + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have mm : ∀ b, (V b).mem = (((T b).mem.write64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16))
        (BitVec.ofNat 64 (l - p.tagLen))).write64 (B + 0x18#64) tp).write64 (B + 0x20#64)
        (BitVec.ofNat 64 p.tagLen) := fun b => by
      rw [mV b, mU6 b, mU5 b, mU4 b, mU3 b, m2 b, e20]
    have e18 : (B + 0x18#64).toNat = B.toNat + 0x18 := toNat_add_of_q806x _ 0x18 (by omega)
    have e20' : (B + 0x20#64).toNat = B.toNat + 0x20 := toNat_add_of_q806x _ 0x20 (by omega)
    have esj : (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)).toNat =
        (arrAt p B u).toNat + (24 * j + 16) := arr_toNat H hT (by omega)
    have offj := slot_off H hT hj
    have gk : GK p B u W V := fun b a ha => by
      have h1 : ¬ InRange (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) 8 a :=
        fun h => ha (Or.inr ⟨j, hj, h⟩)
      have h2 : ¬ InRange (B + 0x18#64) 8 a := fun h => ha (Or.inl (by
        unfold InRange at h; rw [e18] at h; omega))
      have h3 : ¬ InRange (B + 0x20#64) 8 a := fun h => ha (Or.inl (by
        unfold InRange at h; rw [e20'] at h; omega))
      rw [mm b, w64_notin _ _ _ _ (by omega) h3, w64_notin _ _ _ _ (by omega) h2,
        w64_notin _ _ _ _ (by omega) h1]
      exact hS.gt.kept b a ha
    have gs : GS B W V := hS.gt.gs.mono (fun b a h1 h2 => by
        rw [hD] at h1 h2
        rw [mm b, read8_w64_out _ _ _ _ (lo := B.toNat + 0x20) (hi := B.toNat + 0x28) (by omega)
            (by omega) (by omega) (by omega),
          read8_w64_out _ _ _ _ (lo := B.toNat + 0x18) (hi := B.toNat + 0x20) (by omega)
            (by omega) (by omega) (by omega),
          read8_w64_out _ _ _ _ (lo := (arrAt p B u).toNat + (24 * j + 16))
            (hi := (arrAt p B u).toNat + (24 * j + 16) + 8) (by omega) (by omega) (by omega)
            (by omega)])
      (by rw [hD]; omega)
      (fun b i hi => by
        rw [rV b, rU6 b, r5 b i (by rcases hi with rfl | hi <;> [decide; (rintro rfl; simp at hi)])
          (by rcases hi with rfl | hi <;> [decide; (rintro rfl; simp at hi)])])
    have hcl := clamp_inplace p hj hS.zero hlt rfl
    have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
    simp only [Iovec.inBuf] at li
    refine gars_ok hH hErr H hRW h27 hA hpfx hik hV ⟨gs, gk⟩ pV (by omega) (fun b k hk => ?_) (tp := tp)
      (fun b => ?_) (fun b => ?_) (Or.inr ⟨j, hj, ?_, ?_⟩) (fun b => ?_) hgood
    · have esk : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat =
          (arrAt p B u).toNat + (24 * k + 16) := arr_toNat H hT (by omega)
      have offk := slot_off H hT hk
      rw [mm b, r64_w64_far _ _ _ _ (by omega) (by omega) (by omega),
        r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), hcl k hk]
      by_cases hkj : k = j
      · subst hkj; rw [read64_write64_same, if_neg (Nat.lt_irrefl _), if_pos rfl]
      · rw [r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), hS.ln b k hk]
        by_cases h : k < j
        · rw [if_pos h]
        · rw [if_neg h, if_neg hkj, hS.zero k (by omega)]
    · rw [mm b, r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
    · rw [mm b, read64_write64_same]
    · rw [hcl j hj, if_neg (Nat.lt_irrefl _), if_pos rfl]
    · rw [hcl j hj, if_neg (Nat.lt_irrefl _), if_pos rfl]; omega
    · have k1 : readBytes (V b).mem tp p.tagLen = readBytes (s b).mem tp p.tagLen :=
        rbC (P := InsA p) (fun a ha => (gk b a (ngw_ins hH H hT ha)).trans (hik b a ha)) _ _
          (fun i hi => ⟨_, mem_ins_iov hj, by
            unfold InBuf InRange; dsimp only [Iovec.inBuf]
            rw [htp, addOff, toNat_add_of_q806x _ _ (by omega)]; omega⟩)
      rw [k1]
      have hcs : j < (csOf p (s b).mem).length := by rw [csOf_length]; exact hj
      have hz0 : ((lensOf p).drop (j + 1)).sum = 0 :=
        drop_sum_zero _ _ (fun i hi => hS.zero i (by omega))
      have dc := drop_cut (csOf p (s b).mem) p.tagLen p.tagLen j hcs (by
          rw [List.map_drop, csOf_len, hz0]; omega)
        (by rw [csOf_get, rb_length]; omega)
      show _ = (csOf p (s b).mem).flatten.drop ((lensOf p).sum - p.tagLen)
      rw [← csOf_len p (s b).mem, dc, flat_nil _ _ (by rw [csOf_len]; exact hz0),
        List.append_nil, csOf_get, rb_length, rb_drop _ _ (by omega), htp, hlj]
      congr 1; omega
  · -- b.cs: not taken
    refine jGen hH hErr H hU1 0x1005ef0#64 0x4ef0 (.bCond .CS 0x3c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U1 b).regs) (fun b => (U1 b).pstate) 0x1005ef4#64
      (fun b => by rw [exec_bcond_f' _ _ _ (by rw [cs1 b]; exact decide_eq_false hlt), pU1 b]; rfl)
      (hU1.x30 H) (fun b => rfl) ?_
    intro U2 hU2 vU2 pU2 rU2 fU2 mU2
    -- mov x23, x20
    refine jR hH hErr H hU2 0x1005ef4#64 0x4ef4 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 20#5) .LSL 0)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U2 b).regs.write 23#5 ((U2 b).regs.read 20#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 23#5 by decide)]; exact hU2.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U3 hU3 vU3 fU3 pU3 rU3 mU3
    -- b 1005f0c
    refine jGen hH hErr H hU3 0x1005ef8#64 0x4ef8 (.b 0x14#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => by rw [pU3 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U3 b).regs) (fun b => (U3 b).pstate) 0x1005f0c#64
      (fun b => by rw [exec_b, pU3 b]; rfl) (hU3.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have mm : ∀ b, (V b).mem = (T b).mem := fun b => by rw [mV b, mU3 b, mU2 b, mU1 b]
    have rr : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 23#5 → (V b).regs.read i = (T b).regs.read i :=
      fun b i n8 n23 => by rw [rV b, rU3 b, rd_ne _ _ _ _ n23, rU2 b, r1 b i n8]
    have hz0 : ((lensOf p).drop (j + 1)).sum = 0 := drop_sum_zero _ _ (fun i hi => hS.zero i (by omega))
    refine hcp V hV ⟨⟨hS.gt.gs.mono (fun b a _ _ => by rw [mm b]) (by rw [hD]; omega)
        (fun b i hi => rr b i (by rcases hi with rfl | hi <;> [decide; (rintro rfl; simp at hi)])
          (by rcases hi with rfl | hi <;> [decide; (rintro rfl; simp at hi)])),
        fun b a ha => by rw [mm b]; exact hS.gt.kept b a ha⟩,
      fun b => by rw [rr b _ (by decide) (by decide), hS.r20 b],
      fun b => by rw [rr b _ (by decide) (by decide), hS.r21 b],
      fun b => by rw [rr b _ (by decide) (by decide), hS.r22 b],
      fun b => by rw [rV b, rU3 b, rd_same, rU2 b, r1 b _ (by decide), hS.r20 b],
      fun b => by rw [rr b _ (by decide) (by decide), hS.r24 b]; simp,
      by omega, by omega, t1, Nat.le_refl _, by omega,
      fun b k hk => ?_, fun b => ?_⟩ pV
    · rw [mm b, hS.ln b k hk]
      by_cases h : k < j + 1
      · rw [if_pos h]
      · rw [if_neg h, hS.zero k (by omega)]
    · rw [Nat.sub_self, flat_nil]
      · rfl
      · rw [csOf_len]; exact hz0

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG12
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s copy loop, the test (0x1005f0c-0x1005f14)

```
1005f0c ldp x1, x2, [x24, #-8]; subs x25, x23, x2; b.ls 1005f40  ; rem ≤ l: the last piece
```
`FN … j rem`: at 0x1005f40, entry `j` holds the tag's first `rem` bytes. `cp_test`: from `CP … i rem`
to `FN … (i-1) rem` or (`l < rem`) to 0x1005f18 (`CQ`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem site_mmv1 : (0x1005f28#64 : BitVec 64) ∈ returnSites memmoveAddr := by decide +kernel
theorem site_mmv2 : (0x1005f58#64 : BitVec 64) ∈ returnSites memmoveAddr := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem cp_test {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State}
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem) {i rem : Nat}
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hC : CP p s B u W T i rem)
    (hpc : ∀ b, (T b).pc = 0x1005f0c#64)
    (hfn : ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → FN p s B u W V (i - 1) rem →
      (∀ b, (V b).pc = 0x1005f40#64) → Reach k s V Q)
    (hcq : ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → CQ p s B u W V i rem →
      (∀ b, (V b).pc = 0x1005f18#64) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have t16 := H.tl16
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  have hF := arr_fit H hT
  have i1 := hC.i1
  have iN := hC.iN
  have remT := hC.remT
  have hj : i - 1 < p.iov.length := by omega
  set l := (lensOf p).getD (i - 1) 0 with hl_def
  have hl48 : l ≤ 2 ^ 48 := lens_le H (i - 1)
  have inJ : ∀ b, (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 8)) =
      (p.iov[i - 1]'hj).2.1 := fun b => by
    rw [← (hA b).inp _ hj]; exact hC.gt.kept.r64 b (fun i hi => ngw_hdr H hT hj (by omega))
  -- ldp x1, x2, [x24, #-8]
  refine jLdp hH hErr H hT 0x1005f0c#64 0x4f0c 1#5 2#5 (.Offset (.gpr 24#5) 0xfffffffffffffff8#64)
    (arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 8)) (fun _ => (p.iov[i - 1]'hj).2.1)
    (fun _ => BitVec.ofNat 64 l) (by rfl) rfl (by omega)
    (by omega) rfl rfl (by decide) (by decide) hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by
      rw [ea_reg rfl, hC.r24 b, show 24 * (i - 1) + 16 = 24 * (i - 1) + 8 + 8 by omega,
        sub8 _ _ (by omega)])
    (fun b => hT.arrRw H hloD hSPD b (by omega))
    (fun b => by rw [nf8]; exact hT.arrRw H hloD hSPD b (by omega))
    (fun b => inJ b)
    (fun b => by rw [nf8, show 24 * (i - 1) + 8 + 8 = 24 * (i - 1) + 16 by omega, hC.ln b _ hj,
      if_pos (by omega)]) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  have r1 : ∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 2#5 → (U1 b).regs.read j = (T b).regs.read j :=
    fun b j n1 n2 => by rw [rU1 b, rd_ne _ _ _ _ n2, rd_ne _ _ _ _ n1]
  have x2_1 : ∀ b, (U1 b).regs.read 2#5 = BitVec.ofNat 64 l := fun b => by rw [rU1 b, rd_same]
  have x1_1 : ∀ b, (U1 b).regs.read 1#5 = (p.iov[i - 1]'hj).2.1 := fun b => by
    rw [rU1 b, rd_ne _ _ _ _ (by decide), rd_same]
  -- subs x25, x23, x2
  refine jGen hH hErr H hU1 0x1005f10#64 0x4f10 (.addSubShift .W64 .SUBS (.gpr 25#5) (.gpr 23#5) (.gpr 2#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pU1 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U1 b).regs.write 25#5 ((U1 b).regs.read 23#5 - (U1 b).regs.read 2#5))
    (fun b => (AddWithCarry64 ((U1 b).regs.read 23#5) (~~~((U1 b).regs.read 2#5)) true).snd)
    0x1005f14#64 (fun b => by rw [exec_subsrX _ _ _ _ rfl rfl rfl, pU1 b]; rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 25#5 by decide)]; exact hU1.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U2 hU2 vU2 pU2 rU2 fU2 mU2
  have x23 : ∀ b, (U1 b).regs.read 23#5 = BitVec.ofNat 64 rem := fun b => by
    rw [r1 b _ (by decide) (by decide), hC.r23 b]
  have ls2 : ∀ b, ConditionHolds .LS (U2 b).pstate = decide (rem ≤ l) := fun b => by
    rw [fU2 b, x23 b, x2_1 b, cond_lsX, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hC.remT; omega), Nat.mod_eq_of_lt (by omega)]
  have r2 : ∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 →
      (U2 b).regs.read j = (T b).regs.read j := fun b j n1 n2 n25 => by
    rw [rU2 b, rd_ne _ _ _ _ n25, r1 b j n1 n2]
  have m2 : ∀ b, (U2 b).mem = (T b).mem := fun b => by rw [mU2 b, mU1 b]
  have gt2 : ∀ (X : Bool → State), (∀ b, (X b).mem = (T b).mem) →
      (∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 → (X b).regs.read j = (T b).regs.read j) →
      GT p B u W X := fun X hm hr =>
    ⟨hC.gt.gs.mono (fun b a _ _ => by rw [hm b]) (by rw [hD]; omega)
        (fun b j hj => hr b j
          (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
          (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
          (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])),
      fun b a ha => by rw [hm b]; exact hC.gt.kept b a ha⟩
  by_cases hle : rem ≤ l
  · -- b.ls: taken
    refine jGen hH hErr H hU2 0x1005f14#64 0x4f14 (.bCond .LS 0x2c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U2 b).regs) (fun b => (U2 b).pstate) 0x1005f40#64
      (fun b => by rw [exec_bcond_t' _ _ _ (by rw [ls2 b]; exact decide_eq_true hle), pU2 b]; rfl)
      (hU2.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have mm : ∀ b, (V b).mem = (T b).mem := fun b => by rw [mV b, m2 b]
    have rr : ∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 →
        (V b).regs.read j = (T b).regs.read j := fun b j n1 n2 n25 => by rw [rV b, r2 b j n1 n2 n25]
    refine hfn V hV ⟨hj, gt2 V mm rr, fun b => by rw [rV b, rU2 b, rd_ne _ _ _ _ (by decide), x1_1 b],
      fun b => by rw [rV b, rU2 b, rd_ne _ _ _ _ (by decide), x2_1 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r20 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r21 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r23 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r24 b],
      hC.rem1, hle, by rw [show i - 1 + 1 = i by omega]; exact hC.sumS,
      fun b k hk => by rw [mm b, hC.ln b k hk, show i - 1 + 1 = i by omega],
      fun b => by rw [mm b, hC.tag b, show i - 1 + 1 = i by omega]⟩ pV
  · -- b.ls: not taken
    refine jGen hH hErr H hU2 0x1005f14#64 0x4f14 (.bCond .LS 0x2c#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U2 b).regs) (fun b => (U2 b).pstate) 0x1005f18#64
      (fun b => by rw [exec_bcond_f' _ _ _ (by rw [ls2 b]; exact decide_eq_false hle), pU2 b]; rfl)
      (hU2.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have mm : ∀ b, (V b).mem = (T b).mem := fun b => by rw [mV b, m2 b]
    have rr : ∀ b (j : BitVec 5), j ≠ 1#5 → j ≠ 2#5 → j ≠ 25#5 →
        (V b).regs.read j = (T b).regs.read j := fun b j n1 n2 n25 => by rw [rV b, r2 b j n1 n2 n25]
    refine hcq V hV ⟨⟨gt2 V mm rr,
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r20 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r21 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r22 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r23 b],
      fun b => by rw [rr b _ (by decide) (by decide) (by decide), hC.r24 b],
      i1, iN, hC.rem1, hC.remT, hC.sumS,
      fun b k hk => by rw [mm b, hC.ln b k hk], fun b => by rw [mm b, hC.tag b]⟩,
      fun b => by rw [rV b, rU2 b, rd_ne _ _ _ _ (by decide), x1_1 b],
      fun b => by rw [rV b, rU2 b, rd_ne _ _ _ _ (by decide), x2_1 b],
      fun b => by rw [rV b, rU2 b, rd_same, x23 b, x2_1 b, ofNat_sub' _ _ (by omega) (by omega)],
      by omega⟩ pV

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG13
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s copy loop, a whole entry (0x1005f18-0x1005f28)

```
1005f18 cbz x2, 1005efc
1005f1c add x8, x21, x23; sub x0, x8, x2; bl memmove   ; memmove(out + rem - l, in, l)
1005f28 b 1005efc
```
`CE … i rem`: at 0x1005efc, entry `i - 1` copied (`rem` is the new count). `cp_copy`: from `CQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem exec_subrX (s : State) (d x y : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (x == 31#5) = false) (hm : (y == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr x) (.gpr y) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read x - s.regs.read y), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_sub]

theorem drop_sum_pred (ls : List Nat) {i : Nat} (h1 : 1 ≤ i) (h : i ≤ ls.length) :
    (ls.drop (i - 1)).sum = ls.getD (i - 1) 0 + (ls.drop i).sum := by
  rw [List.drop_eq_getElem_cons (by omega), List.sum_cons, show i - 1 + 1 = i by omega]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < ls.length by omega)]

set_option maxHeartbeats 32000000 in
theorem cp_copy {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {W T : Bool → State}
    (hik : IK p s W) {i rem : Nat}
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hC : CQ p s B u W T i rem)
    (hpc : ∀ b, (T b).pc = 0x1005f18#64)
    (hce : ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V →
      CE p s B u W V i (rem - (lensOf p).getD (i - 1) 0) →
      (∀ b, (V b).pc = 0x1005efc#64) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have t16 := H.tl16
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have hF := arr_fit H hT
  have i1 := hC.cp.i1
  have iN := hC.cp.iN
  have remT := hC.cp.remT
  have hlt := hC.lt
  have hj : i - 1 < p.iov.length := by omega
  set l := (lensOf p).getD (i - 1) 0 with hl_def
  have hlj : l = (p.iov[i - 1]'hj).2.2 := lensOf_getD hj
  have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
  simp only [Iovec.inBuf] at li
  have e30 : ∀ x, x ≤ 0x40 → (B + 0x30#64 + BitVec.ofNat 64 x).toNat = B.toNat + 0x30 + x :=
    fun x hx => by
      rw [show B + 0x30#64 = B + BitVec.ofNat 64 0x30 from rfl, addOff,
        toNat_add_of_q806x _ _ (by omega)]; omega
  have sumS' : ((lensOf p).drop (i - 1)).sum + (rem - l) = p.tagLen := by
    have := drop_sum_pred (lensOf p) i1 (by simp [lensOf]; omega)
    have := hC.cp.sumS; omega
  -- the common ending: `CE` from a state with the same memory off `[dst, dst + l)` and below
  have fin : ∀ (V : Bool → State),
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V →
      (∀ b, (V b).pc = 0x1005efc#64) →
      (∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (V b).regs.read j = (T b).regs.read j) →
      (∀ b a, ¬ InRange (B + 0x30#64 + BitVec.ofNat 64 (rem - l)) l a →
        ¬ stackBelow p.stackLo (B - 0x50#64) a → (V b).mem.read8 a = (T b).mem.read8 a) →
      (∀ b, readBytes (V b).mem (B + 0x30#64 + BitVec.ofNat 64 (rem - l)) l =
        readBytes (s b).mem (p.iov[i - 1]'hj).2.1 l) → Reach k s V Q := by
    intro V hV pV rV kV cV
    have offF : ∀ a, (B - 0x50#64).toNat ≤ a.toNat → a.toNat < B.toNat + 0x30 →
        ¬ InRange (B + 0x30#64 + BitVec.ofNat 64 (rem - l)) l a ∧
        ¬ stackBelow p.stackLo (B - 0x50#64) a := fun a h1 h2 =>
      ⟨fun h => by unfold InRange at h; rw [e30 _ (by omega)] at h; omega,
       fun h => by unfold stackBelow at h; omega⟩
    have gk : GK p B u W V := fun b a ha => by
      rw [kV b a (fun h => ha (Or.inl (by
          unfold InRange at h; rw [e30 _ (by omega)] at h; omega)))
        (fun h => ha (Or.inl (by unfold stackBelow at h; rw [hD] at h; omega)))]
      exact hC.cp.gt.kept b a ha
    refine hce V hV ⟨⟨hC.cp.gt.gs.mono (fun b a h1 h2 => by
          rw [hD] at h1 h2; exact kV b a (offF a (by rw [hD]; omega) (by omega)).1
            (offF a (by rw [hD]; omega) (by omega)).2)
        (by rw [hD]; omega)
        (fun b j hj => rV b j (by rcases hj with rfl | hj <;> [decide; omega])
          (by rcases hj with rfl | hj <;> [decide; omega])), gk⟩,
      fun b => by rw [rV b _ (by decide) (by decide), hC.cp.r20 b],
      fun b => by rw [rV b _ (by decide) (by decide), hC.cp.r21 b],
      fun b => by rw [rV b _ (by decide) (by decide), hC.cp.r22 b],
      fun b => by rw [rV b _ (by decide) (by decide), hC.cp.r24 b],
      fun b => by rw [rV b _ (by decide) (by decide), hC.r25 b],
      i1, iN, by omega, by omega, sumS', fun b k hk => ?_, fun b => ?_⟩ pV
    · rw [← hC.cp.ln b k hk]
      have offk := slot_off H hT hk
      have esk : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat =
          (arrAt p B u).toNat + (24 * k + 16) := arr_toNat H hT (by omega)
      refine read64_congr (P := fun a => ¬ InRange (B + 0x30#64 + BitVec.ofNat 64 (rem - l)) l a ∧
        ¬ stackBelow p.stackLo (B - 0x50#64) a) (fun a ha => kV b a ha.1 ha.2) _ (fun j hj => ?_)
      have ea : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16) + BitVec.ofNat 64 j).toNat =
          (arrAt p B u).toNat + (24 * k + 16) + j := by
        rw [toNat_add_of_q806x _ _ (by omega), esk]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · unfold InRange at h; rw [e30 _ (by omega), ea] at h; omega
      · unfold stackBelow at h; rw [hD, ea] at h; omega
    · have hcs : i - 1 < (csOf p (s b).mem).length := by rw [csOf_length]; exact hj
      rw [show p.tagLen - (rem - l) = l + (p.tagLen - rem) by omega, rbAdd, cV b, addOff,
        show rem - l + l = rem by omega, drop_succ_flatten _ hcs, show i - 1 + 1 = i by omega,
        csOf_get, ← hlj, ← hC.cp.tag b]
      congr 1
      refine rbC (P := fun a => ¬ InRange (B + 0x30#64 + BitVec.ofNat 64 (rem - l)) l a ∧
        ¬ stackBelow p.stackLo (B - 0x50#64) a) (fun a ha => kV b a ha.1 ha.2) _ _ (fun j hj => ?_)
      have ea : (B + 0x30#64 + BitVec.ofNat 64 rem + BitVec.ofNat 64 j).toNat =
          B.toNat + 0x30 + rem + j := by
        rw [addOff, e30 _ (by omega)]; omega
      refine ⟨fun h => ?_, fun h => ?_⟩
      · unfold InRange at h; rw [e30 _ (by omega), ea] at h; omega
      · unfold stackBelow at h; rw [hD, ea] at h; omega
  have x2T : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 l := hC.r2
  by_cases hl0 : l = 0
  · -- cbz x2: taken
    refine jGen hH hErr H hT 0x1005f18#64 0x4f18 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffe4#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hpc (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (T b).regs) (fun b => (T b).pstate) 0x1005efc#64
      (fun b => by rw [exec_cbz_z'' _ _ _ rfl (by rw [x2T b, hl0]), hpc b]; rfl)
      (hT.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    exact fin V hV pV (fun b j _ _ => by rw [rV b]) (fun b a _ _ => by rw [mV b])
      (fun b => by simp only [hl0]; rfl)
  · -- cbz x2: not taken
    refine jGen hH hErr H hT 0x1005f18#64 0x4f18 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffe4#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      hpc (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (T b).regs) (fun b => (T b).pstate) 0x1005f1c#64
      (fun b => by
        rw [exec_cbz_nz'' _ _ _ rfl (by
          rw [x2T b]; intro e; have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact hl0 this), hpc b]; rfl)
      (hT.x30 H) (fun b => rfl) ?_
    intro U1 hU1 vU1 pU1 rU1 fU1 mU1
    -- add x8, x21, x23
    refine jR hH hErr H hU1 0x1005f1c#64 0x4f1c (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 21#5) (.gpr 23#5) .LSL 0)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U1 b).regs.write 8#5 ((U1 b).regs.read 21#5 + (U1 b).regs.read 23#5))
      (fun b => exec_addr _ _ _ _ rfl rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hU1.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U2 hU2 vU2 fU2 pU2 rU2 mU2
    -- sub x0, x8, x2
    refine jR hH hErr H hU2 0x1005f20#64 0x4f20 (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .LSL 0)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U2 b).regs.write 0#5 ((U2 b).regs.read 8#5 - (U2 b).regs.read 2#5))
      (fun b => exec_subrX _ _ _ _ rfl rfl rfl)
      (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hU2.x30 H)
      (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U3 hU3 vU3 fU3 pU3 rU3 mU3
    -- bl memmove
    refine jGen hH hErr H hU3 0x1005f24#64 0x4f24 (.bl 0x79e0#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      pU3 (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U3 b).regs.write 30#5 0x1005f28#64) (fun b => (U3 b).pstate) memmoveAddr
      (fun b => by rw [exec_bl_q806x, pU3 b]; rfl)
      (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
    intro U4 hU4 vU4 pU4 rU4 fU4 mU4
    have r4 : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 8#5 → j ≠ 30#5 →
        (U4 b).regs.read j = (T b).regs.read j := fun b j n0 n8 n30 => by
      rw [rU4 b, rd_ne _ _ _ _ n30, rU3 b, rd_ne _ _ _ _ n0, rU2 b, rd_ne _ _ _ _ n8, rU1 b]
    have m4 : ∀ b, (U4 b).mem = (T b).mem := fun b => by rw [mU4 b, mU3 b, mU2 b, mU1 b]
    have hdst : ∀ b, (U4 b).regs.read 0#5 = B + 0x30#64 + BitVec.ofNat 64 (rem - l) := fun b => by
      rw [rU4 b, rd_ne _ _ _ _ (by decide), rU3 b, rd_same, rU2 b, rd_same, rd_ne _ _ _ _ (by decide),
        rU1 b, hC.cp.r21 b, hC.cp.r23 b, x2T b]
      have e : BitVec.ofNat 64 rem = BitVec.ofNat 64 (rem - l) + BitVec.ofNat 64 l := by
        rw [← BitVec.ofNat_add, show rem - l + l = rem by omega]
      rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have e0 : (B + 0x30#64 + BitVec.ofNat 64 (rem - l)).toNat = B.toNat + 0x30 + (rem - l) :=
      e30 _ (by omega)
    refine reach_mmv hH hErr hM H (SP := B - 0x50#64) hSPD (by rw [hD]; omega) alD hU4 pU4
      (ret := 0x1005f28#64) (fun b => by rw [rU4 b]; show ((U3 b).regs.write 30#5 _).read 30#5 = _; rw [rd_same]) site_mmv1 (by decide)
      (dst := B + 0x30#64 + BitVec.ofNat 64 (rem - l)) (src := (p.iov[i - 1]'hj).2.1) (n := l)
      (by rw [e0]; omega) (by rw [e0]; omega) (mem_ins_iov hj)
      (fun a ha => by unfold InBuf; dsimp only [Iovec.inBuf]; rw [← hlj]; exact ha) (by omega)
      hdst (fun b => by rw [r4 b _ (by decide) (by decide) (by decide), hC.r1 b])
      (fun b => by rw [r4 b _ (by decide) (by decide) (by decide), x2T b]; rfl) ?_
    intro U5 hU5 pU5 rU5 cU5 kU5
    -- b 1005efc
    refine jGen hH hErr H hU5 0x1005f28#64 0x4f28 (.b 0xffffffffffffffd4#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      pU5 (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U5 b).regs) (fun b => (U5 b).pstate) 0x1005efc#64
      (fun b => by rw [exec_b, pU5 b]; rfl) (hU5.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    refine fin V hV pV (fun b j h1 h2 => by
        rw [rV b, rU5 b j h1 h2, r4 b j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
          (by rintro rfl; simp at h2)])
      (fun b a h1 h2 => by rw [mV b, kU5 b a h1 h2, m4 b])
      (fun b => by
        rw [mV b, cU5 b, m4 b]
        exact rbC (P := InsA p) (fun a ha => (hC.cp.gt.kept b a (ngw_ins hH H hT ha)).trans
          (hik b a ha)) _ _ (fun j hj' => ⟨_, mem_ins_iov hj, by
            unfold InBuf InRange; dsimp only [Iovec.inBuf]
            rw [toNat_add_of_q806x _ _ (by omega)]; omega⟩))

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG14
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s copy loop, the latch (0x1005efc-0x1005f08)

```
1005efc subs x22, x22, #1; mov x23, x25; str xzr, [x24], #-0x18; b.eq 1005ed8
```
`cp_latch`: from `CE … i rem` to `CP … (i-1) rem`, or (`i = 1`: fewer input bytes than the tag)
to `GT` at 0x1005ed8.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

set_option maxHeartbeats 32000000 in
theorem cp_latch {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {W T : Bool → State} {i rem : Nat}
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hC : CE p s B u W T i rem)
    (hpc : ∀ b, (T b).pc = 0x1005efc#64)
    (hbad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → GT p B u W V →
      (∀ b, (V b).pc = 0x1005ed8#64) → Reach k s V Q)
    (hcp : ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → CP p s B u W V (i - 1) rem →
      (∀ b, (V b).pc = 0x1005f0c#64) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have t16 := H.tl16
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  have hF := arr_fit H hT
  have i1 := hC.i1
  have iN := hC.iN
  have remT := hC.remT
  have hj : i - 1 < p.iov.length := by omega
  -- subs x22, x22, #1
  refine jGen hH hErr H hT 0x1005efc#64 0x4efc (.addSubImm .W64 .SUBS (.gpr 22#5) (.gpr 22#5) 0x001#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs.write 22#5 ((T b).regs.read 22#5 - (0x001#12).zeroExtend 64))
    (fun b => (AddWithCarry64 ((T b).regs.read 22#5) (~~~((0x001#12).zeroExtend 64)) true).snd)
    0x1005f00#64 (fun b => by rw [exec_subsi _ _ _ _ rfl rfl, hpc b]; rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U1 hU1 vU1 pU1 rU1 fU1 mU1
  have eq1 : ∀ b, ConditionHolds .EQ (U1 b).pstate = decide (i = 1) := fun b => by
    rw [fU1 b, cond_eqX, hC.r22 b]
    by_cases h : i = 1
    · subst h; rfl
    · rw [decide_eq_false h, decide_eq_false]; intro e
      have := congrArg BitVec.toNat e
      simp at this; omega
  -- mov x23, x25
  refine jR hH hErr H hU1 0x1005f00#64 0x4f00 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 25#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U1 b).regs.write 23#5 ((U1 b).regs.read 25#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 23#5 by decide)]; exact hU1.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  -- str xzr, [x24], #-0x18
  refine jArrStrPost hH hErr H hU2 hloD hSPD 0x1005f04#64 0x4f04 24#5 0xffffffffffffffe8#64
    (x := 24 * (i - 1) + 16) (by omega) (by rfl) rfl (by omega) (by omega) rfl (by decide)
    pU2 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => by rw [rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_ne _ _ _ _ (by decide), hC.r24 b]) ?_
  intro U3 hU3 vU3 fU3 pU3 rU3 mU3
  have r3 : ∀ b (j : BitVec 5), j ≠ 22#5 → j ≠ 23#5 → j ≠ 24#5 →
      (U3 b).regs.read j = (T b).regs.read j := fun b j n22 n23 n24 => by
    rw [rU3 b, rd_ne _ _ _ _ n24, rU2 b, rd_ne _ _ _ _ n23, rU1 b, rd_ne _ _ _ _ n22]
  have esl : (arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)).toNat =
      (arrAt p B u).toNat + (24 * (i - 1) + 16) := arr_toNat H hT (by omega)
  have offj := slot_off H hT hj
  have kk : ∀ b a, ¬ InRange (arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)) 8 a →
      (U3 b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    rw [mU3 b, w64_notin _ _ _ _ (by omega) ha, mU2 b, mU1 b]
  have gt3 : ∀ (X : Bool → State), (∀ b, (X b).mem = (U3 b).mem) →
      (∀ b, (X b).regs = (U3 b).regs) → GT p B u W X := fun X hm hr =>
    ⟨hC.gt.gs.mono (fun b a h1 h2 => by
        rw [hm b, kk b a (by unfold InRange; rw [esl]; rw [hD] at h1 h2; omega)])
        (by rw [hD]; omega)
        (fun b j hj => by
          rw [hr b, r3 b j (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
            (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])
            (by rcases hj with rfl | hj <;> [decide; (rintro rfl; simp at hj)])]),
      fun b a ha => by
        rw [hm b, kk b a (fun h => ha (Or.inr ⟨i - 1, hj, h⟩))]; exact hC.gt.kept b a ha⟩
  by_cases hi1 : i = 1
  · -- b.eq: taken
    refine jGen hH hErr H hU3 0x1005f08#64 0x4f08 (.bCond .EQ 0xffffffffffffffd0#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U3 b).regs) (fun b => (U3 b).pstate) 0x1005ed8#64
      (fun b => by
        rw [exec_bcond_t' _ _ _ (by rw [fU3 b, fU2 b, eq1 b]; exact decide_eq_true hi1), pU3 b]; rfl)
      (hU3.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    have := hC.sumS; have := hC.rem1
    subst hi1
    exact hbad (by simp at *; omega) V hV (gt3 V (fun b => by rw [mV b]) rV) pV
  · -- b.eq: not taken
    refine jGen hH hErr H hU3 0x1005f08#64 0x4f08 (.bCond .EQ 0xffffffffffffffd0#64)
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
      (fun b => H.hra b _ (by decide) (by decide))
      (fun b => (U3 b).regs) (fun b => (U3 b).pstate) 0x1005f0c#64
      (fun b => by
        rw [exec_bcond_f' _ _ _ (by rw [fU3 b, fU2 b, eq1 b]; exact decide_eq_false hi1), pU3 b]; rfl)
      (hU3.x30 H) (fun b => rfl) ?_
    intro V hV vV pV rV fV mV
    refine hcp V hV ⟨gt3 V (fun b => by rw [mV b]) rV,
      fun b => by rw [rV b, r3 b _ (by decide) (by decide) (by decide), hC.r20 b],
      fun b => by rw [rV b, r3 b _ (by decide) (by decide) (by decide), hC.r21 b],
      fun b => ?_, fun b => ?_, fun b => ?_, by omega, by omega, hC.rem1, remT, hC.sumS,
      fun b k hk => ?_, fun b => ?_⟩ pV
    · rw [rV b, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, rd_same,
        hC.r22 b]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [rV b, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_same, rU1 b, rd_ne _ _ _ _ (by decide),
        hC.r25 b]
    · rw [rV b, rU3 b, rd_same]
      have e2 : BitVec.ofNat 64 (24 * (i - 1) + 16) =
          BitVec.ofNat 64 (24 * (i - 1 - 1) + 16) + BitVec.ofNat 64 24 := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [e2, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 24)]
      have e3 : BitVec.ofNat 64 24 + 0xffffffffffffffe8#64 = 0#64 := by decide
      rw [e3, BitVec.add_zero]
    · rw [mV b]
      have esk : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat =
          (arrAt p B u).toNat + (24 * k + 16) := arr_toNat H hT (by omega)
      by_cases hkj : k = i - 1
      · subst hkj
        rw [mU3 b, read64_write64_same, if_neg (by omega)]
      · rw [mU3 b, r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), mU2 b, mU1 b, hC.ln b k hk]
        by_cases h1 : k < i - 1
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · rw [← hC.tag b]
      refine rbC (P := fun a => ¬ InRange (arrAt p B u + BitVec.ofNat 64 (24 * (i - 1) + 16)) 8 a)
        (fun a ha => by rw [mV b]; exact kk b a ha) _ _ (fun j hj' h => ?_)
      have e30 : (B + 0x30#64 + BitVec.ofNat 64 rem + BitVec.ofNat 64 j).toNat =
          B.toNat + 0x30 + rem + j := by
        rw [show B + 0x30#64 = B + BitVec.ofNat 64 0x30 from rfl, addOff, addOff,
          toNat_add_of_q806x _ _ (by omega)]; omega
      unfold InRange at h; rw [e30, esl] at h; omega

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG15
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s last piece (0x1005f40-0x1005f64)

```
1005f40 cbz x23, ...                ; never: rem ≥ 1
1005f44 add x8, x1, x2; mov x0, x21; mov x2, x23; sub x1, x8, x23
1005f54 bl memmove                  ; memmove(out, in_j + l_j - rem, rem)
1005f58 ldr x2, [x24]; sub x8, x2, x23; stp x21, x20, [x19]; str x8, [x24]
```
`clamp_copy`: the clamped lengths; `gars_fin`: from `FN … j rem` to `gars_ok` (`tp = B + 0x30`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

theorem drop_sum_mono (ls : List Nat) {a b : Nat} (h : a ≤ b) :
    (ls.drop b).sum ≤ (ls.drop a).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.drop_drop]
  conv => rhs; rw [← List.take_append_drop c (ls.drop a)]
  rw [List.sum_append]; omega

theorem clamp_copy (p : ApiArgs) {j rem : Nat} (hj : j < p.iov.length)
    (hS : ((lensOf p).drop (j + 1)).sum + rem = p.tagLen) (hr : rem ≤ (lensOf p).getD j 0)
    (k : Nat) (hk : k < p.iov.length) :
    (clampOf p).getD k 0 =
      if k < j then (lensOf p).getD k 0 else if k = j then (lensOf p).getD j 0 - rem else 0 := by
  have hl : (lensOf p).length = p.iov.length := by simp [lensOf]
  have hp := drop_sum_pred (lensOf p) (i := j + 1) (by omega) (by omega)
  rw [show j + 1 - 1 = j by omega] at hp
  have hsum : p.tagLen ≤ (lensOf p).sum := by
    have := drop_sum_mono (lensOf p) (Nat.zero_le j); simp at this; omega
  unfold clampOf cutOf; rw [clamp_cut _ _ _ (by omega) hsum]
  by_cases h1 : k < j
  · rw [if_pos h1]; have := drop_sum_mono (lensOf p) (show k + 1 ≤ j by omega); omega
  · rw [if_neg h1]
    by_cases h2 : k = j
    · subst h2; rw [if_pos rfl]; omega
    · rw [if_neg h2]
      have hp2 := drop_sum_pred (lensOf p) (i := k + 1) (by omega) (by omega)
      rw [show k + 1 - 1 = k by omega] at hp2
      have := drop_sum_mono (lensOf p) (show j + 1 ≤ k by omega)
      omega

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXG16
/-!
# q798 `EVP_AEAD_CTX_openv`: `GetAndRemoveSuffix`'s last piece, the run (0x1005f40-0x1005f64)

`gars_fin`: from `FN … j rem` at 0x1005f40 through `memmove(out, in_j + l_j - rem, rem)` and the
updates of the result and `l_j` to `gars_ok` with `tp = B + 0x30`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_t' exec_bcond_f')

set_option maxHeartbeats 64000000 in
theorem gars_fin {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {W T : Bool → State}
    (hRW : RB p W) (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s W) {j rem : Nat}
    (hT : JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T) (hC : FN p s B u W T j rem)
    (hpc : ∀ b, (T b).pc = 0x1005f40#64)
    (hgood : p.tagLen ≤ (lensOf p).sum → ∀ (V : Bool → State) (tp : BitVec 64),
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8) →
      (∀ b, ArrSt p B u (clampOf p) (V b).mem) →
      (∀ b, (V b).mem.read64 (B + 0x18#64) = tp) →
      (∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) → TagLoc p B tp →
      (∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p)) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hal := H.al
  have t16 := H.tl16
  have hD : (B - 0x50#64).toNat = B.toNat - 0x50 := by rw [BitVec.toNat_sub]; simp; omega
  have hloD : p.stackLo.toNat ≤ (B - 0x50#64).toNat := by rw [hD]; omega
  have hSPD : (B - 0x50#64).toNat ≤ B.toNat := by rw [hD]; omega
  have alD : (B - 0x50#64).toNat % 16 = 0 := by rw [hD]; omega
  have hF := arr_fit H hT
  have hj := hC.jN
  have rem1 := hC.rem1
  have remL := hC.remL
  have sumS := hC.sumS
  set l := (lensOf p).getD j 0 with hl_def
  have hlj : l = (p.iov[j]'hj).2.2 := lensOf_getD hj
  have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
  simp only [Iovec.inBuf] at li
  have remT : rem ≤ p.tagLen := by omega
  have e30 : ∀ x, x ≤ 0x40 → (B + 0x30#64 + BitVec.ofNat 64 x).toNat = B.toNat + 0x30 + x :=
    fun x hx => by
      rw [show B + 0x30#64 = B + BitVec.ofNat 64 0x30 from rfl, addOff,
        toNat_add_of_q806x _ _ (by omega)]; omega
  have e30' : (B + 0x30#64).toNat = B.toNat + 0x30 := toNat_add_of_q806x _ 0x30 (by omega)
  -- cbz x23: not taken
  refine jGen hH hErr H hT 0x1005f40#64 0x4f40 (.cbz .W64 false (.gpr 23#5) 0x1c#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hpc (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs) (fun b => (T b).pstate) 0x1005f44#64
    (fun b => by
      rw [exec_cbz_nz'' _ _ _ rfl (by
        rw [hC.r23 b]; intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega), hpc b]
      rfl)
    (hT.x30 H) (fun b => rfl) ?_
  intro U1 hU1 vU1 pU1 rU1 fU1 mU1
  -- add x8, x1, x2
  refine jR hH hErr H hU1 0x1005f44#64 0x4f44 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 1#5) (.gpr 2#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U1 b).regs.write 8#5 ((U1 b).regs.read 1#5 + (U1 b).regs.read 2#5))
    (fun b => exec_addr _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hU1.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  -- mov x0, x21
  refine jR hH hErr H hU2 0x1005f48#64 0x4f48 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU2
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs.write 0#5 ((U2 b).regs.read 21#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hU2.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U3 hU3 vU3 fU3 pU3 rU3 mU3
  -- mov x2, x23
  refine jR hH hErr H hU3 0x1005f4c#64 0x4f4c (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U3 b).regs.write 2#5 ((U3 b).regs.read 23#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 2#5 by decide)]; exact hU3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U4 hU4 vU4 fU4 pU4 rU4 mU4
  -- sub x1, x8, x23
  refine jR hH hErr H hU4 0x1005f50#64 0x4f50 (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 8#5) (.gpr 23#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U4 b).regs.write 1#5 ((U4 b).regs.read 8#5 - (U4 b).regs.read 23#5))
    (fun b => exec_subrX _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 1#5 by decide)]; exact hU4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  -- bl memmove
  refine jGen hH hErr H hU5 0x1005f54#64 0x4f54 (.bl 0x79b0#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    pU5 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U5 b).regs.write 30#5 0x1005f58#64) (fun b => (U5 b).pstate) memmoveAddr
    (fun b => by rw [exec_bl_q806x, pU5 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U6 hU6 vU6 pU6 rU6 fU6 mU6
  have r6 : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 8#5 → i ≠ 30#5 →
      (U6 b).regs.read i = (T b).regs.read i := fun b i n0 n1 n2 n8 n30 => by
    rw [rU6 b, rd_ne _ _ _ _ n30, rU5 b, rd_ne _ _ _ _ n1, rU4 b, rd_ne _ _ _ _ n2, rU3 b,
      rd_ne _ _ _ _ n0, rU2 b, rd_ne _ _ _ _ n8, rU1 b]
  have m6 : ∀ b, (U6 b).mem = (T b).mem := fun b => by
    rw [mU6 b, mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]
  set src := (p.iov[j]'hj).2.1 + BitVec.ofNat 64 (l - rem) with hsrc
  have hsrcN : src.toNat = (p.iov[j]'hj).2.1.toNat + (l - rem) := toNat_add_of_q806x _ _ (by omega)
  have x1_6 : ∀ b, (U6 b).regs.read 1#5 = src := fun b => by
    rw [rU6 b, rd_ne _ _ _ _ (by decide), rU5 b, rd_same, rU4 b, rd_ne _ _ _ _ (by decide),
      rU3 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rU2 b, rd_same,
      rd_ne _ _ _ _ (by decide), rU1 b, hC.r1 b, hC.r2 b, rd_ne _ _ _ _ (by decide), hC.r23 b,
      hsrc]
    have e : BitVec.ofNat 64 l = BitVec.ofNat 64 (l - rem) + BitVec.ofNat 64 rem := by
      rw [← BitVec.ofNat_add, show l - rem + rem = l by omega]
    rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine reach_mmv hH hErr hM H (SP := B - 0x50#64) hSPD (by rw [hD]; omega) alD hU6 pU6
    (ret := 0x1005f58#64) (fun b => by rw [rU6 b]; show ((U5 b).regs.write 30#5 _).read 30#5 = _; rw [rd_same])
    site_mmv2 (by decide)
    (dst := B + 0x30#64) (src := src) (n := rem)
    (by rw [e30']; omega) (by rw [e30']; omega) (mem_ins_iov hj)
    (fun a ha => by
      unfold InRange at ha; unfold InBuf InRange; dsimp only [Iovec.inBuf]; rw [hsrcN] at ha; omega)
    (by omega)
    (fun b => by
      rw [rU6 b, rd_ne _ _ _ _ (by decide), rU5 b, rd_ne _ _ _ _ (by decide), rU4 b,
        rd_ne _ _ _ _ (by decide), rU3 b, rd_same, rU2 b, rd_ne _ _ _ _ (by decide), rU1 b,
        hC.r21 b])
    x1_6
    (fun b => by
      rw [rU6 b, rd_ne _ _ _ _ (by decide), rU5 b, rd_ne _ _ _ _ (by decide), rU4 b, rd_same,
        rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_ne _ _ _ _ (by decide), rU1 b, hC.r23 b]; rfl) ?_
  intro U7 hU7 pU7 rU7 cU7 kU7
  have r7 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U7 b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => by
      rw [rU7 b i h1 h2, r6 b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
        (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by rintro rfl; simp at h2)]
  have esl : (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)).toNat =
      (arrAt p B u).toNat + (24 * j + 16) := arr_toNat H hT (by omega)
  have offj := slot_off H hT hj
  -- U7 agrees with T off the tag buffer's first `rem` bytes and the stack below the frame
  have k7 : ∀ b a, ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x30 + rem) →
      (U7 b).mem.read8 a = (T b).mem.read8 a := fun b a ha => by
    rw [kU7 b a (fun h => ha (by unfold InRange at h; rw [e30'] at h; omega))
      (fun h => ha (by unfold stackBelow at h; rw [hD] at h; omega)), m6 b]
  have slot7 : ∀ b k, k < p.iov.length →
      (U7 b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)) =
        (T b).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)) := fun b k hk => by
    have esk : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat =
        (arrAt p B u).toNat + (24 * k + 16) := arr_toNat H hT (by omega)
    have offk := slot_off H hT hk
    refine read64_congr (P := fun a => ¬ (p.stackLo.toNat ≤ a.toNat ∧
      a.toNat < B.toNat + 0x30 + rem)) (k7 b) _ (fun i hi => ?_)
    rw [toNat_add_of_q806x _ _ (by omega), esk]; omega
  -- ldr x2, [x24]
  refine jLdr hH hErr H hU7 0x1005f58#64 0x4f58 .W64 .X64 2#5 (.Offset (.gpr 24#5) 0#64)
    (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) (fun _ => BitVec.ofNat 64 l)
    (by rfl) rfl (by omega) (by omega) rfl (by decide) pU7 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by
      rw [ea_reg rfl, r7 b _ (by decide) (by decide), hC.r24 b, BitVec.add_zero])
    (fun b => hU7.arrRw H hloD hSPD b (by simp only [MemWidth.bytes]; omega))
    (fun b => by
      show (U7 b).mem.read64 _ = _
      rw [slot7 b j hj, hC.ln b j hj, if_pos (by omega)]) ?_
  intro U8 hU8 vU8 fU8 pU8 rU8 mU8
  -- sub x8, x2, x23
  refine jR hH hErr H hU8 0x1005f5c#64 0x4f5c (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 2#5) (.gpr 23#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU8
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U8 b).regs.write 8#5 ((U8 b).regs.read 2#5 - (U8 b).regs.read 23#5))
    (fun b => exec_subrX _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hU8.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U9 hU9 vU9 fU9 pU9 rU9 mU9
  have r9 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U9 b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => by
      rw [rU9 b, rd_ne _ _ _ _ (by rintro rfl; simp at h1), rU8 b, rd_ne _ _ _ _ (by rintro rfl; simp at h1),
        r7 b i h1 h2]
  have x8_9 : ∀ b, (U9 b).regs.read 8#5 = BitVec.ofNat 64 (l - rem) := fun b => by
    rw [rU9 b, rd_same, rU8 b, rd_same, rd_ne _ _ _ _ (by decide), r7 b _ (by decide) (by decide),
      hC.r23 b, ofNat_sub' _ _ remL (by omega)]
  -- stp x21, x20, [x19]
  refine jStpS hH hErr H hU9 hloD 0x1005f60#64 0x4f60 (.gpr 21#5) (.gpr 20#5)
    (.Offset (.gpr 19#5) 0#64) (B + 0x18#64) (fun _ => B + 0x30#64) (fun _ => BitVec.ofNat 64 p.tagLen)
    (by rfl) rfl (by omega) (by omega) pU9 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, r9 b _ (by decide) (by decide), hC.gt.gs.r19 b, BitVec.add_zero])
    (by rw [hD, toNat_add_of_q806x _ 0x18 (by omega)]; omega)
    (by rw [toNat_add_of_q806x _ 0x18 (by omega)]; omega)
    (fun b => by simp only [CpuState.readReg64]; rw [r9 b _ (by decide) (by decide), hC.r21 b]; rfl)
    (fun b => by simp only [CpuState.readReg64]; rw [r9 b _ (by decide) (by decide), hC.r20 b]; rfl) ?_
  intro U10 hU10 vU10 fU10 pU10 rU10 mU10
  -- str x8, [x24]
  refine jArrStr hH hErr H hU10 hloD hSPD 0x1005f64#64 0x4f64 (.gpr 8#5) (.Offset (.gpr 24#5) 0#64)
    (x := 24 * j + 16) (by omega) (BitVec.ofNat 64 (l - rem)) (by rfl) rfl (by omega)
    (by omega) (fun b => by rw [pU10 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _)
    (fun b => by rw [ea_reg rfl, rU10 b, r9 b _ (by decide) (by decide), hC.r24 b, BitVec.add_zero])
    (fun b => by simp only [CpuState.readReg64]; rw [rU10 b, x8_9 b]; rfl) ?_
  intro V hV vV fV pV rV mV
  have e20 : B + 0x18#64 + 8#64 = B + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have mm : ∀ b, (V b).mem = ((((U7 b).mem.write64 (B + 0x18#64) (B + 0x30#64)).write64 (B + 0x20#64)
      (BitVec.ofNat 64 p.tagLen)).write64 (arrAt p B u + BitVec.ofNat 64 (24 * j + 16))
      (BitVec.ofNat 64 (l - rem))) := fun b => by
    rw [mV b, mU10 b, mU9 b, mU8 b, e20]
  have e18 : (B + 0x18#64).toNat = B.toNat + 0x18 := toNat_add_of_q806x _ 0x18 (by omega)
  have e20' : (B + 0x20#64).toNat = B.toNat + 0x20 := toNat_add_of_q806x _ 0x20 (by omega)
  -- off the three writes, `V` is `U7`
  have kv : ∀ b a, ¬ InRange (arrAt p B u + BitVec.ofNat 64 (24 * j + 16)) 8 a →
      ¬ (B.toNat + 0x18 ≤ a.toNat ∧ a.toNat < B.toNat + 0x28) →
      (V b).mem.read8 a = (U7 b).mem.read8 a := fun b a h1 h2 => by
    rw [mm b, w64_notin _ _ _ _ (by omega) h1,
      w64_notin _ _ _ _ (by omega) (by unfold InRange; rw [e20']; omega),
      w64_notin _ _ _ _ (by omega) (by unfold InRange; rw [e18]; omega)]
  have gk : GK p B u W V := fun b a ha => by
    rw [kv b a (fun h => ha (Or.inr ⟨j, hj, h⟩)) (fun h => ha (Or.inl ⟨by omega, by omega⟩)),
      k7 b a (fun h => ha (Or.inl ⟨h.1, by omega⟩))]
    exact hC.gt.kept b a ha
  have gs : GS B W V := hC.gt.gs.mono (fun b a h1 h2 => by
      rw [hD] at h1 h2
      rw [kv b a (by unfold InRange; rw [esl]; omega) (by omega),
        kU7 b a (by unfold InRange; rw [e30']; omega) (by unfold stackBelow; rw [hD]; omega), m6 b])
    (by rw [hD]; omega)
    (fun b i hi => by
      rw [rV b, rU10 b]
      rcases hi with rfl | hi
      · exact r9 b _ (by decide) (by decide)
      · exact r9 b _ (by omega) (by omega))
  have hcl := clamp_copy p hj sumS remL
  refine gars_ok hH hErr H hRW h27 hA hpfx hik hV ⟨gs, gk⟩ (fun b => by rw [pV b]; rfl)
    (by
      have hp := drop_sum_pred (lensOf p) (i := j + 1) (by omega) (by simp [lensOf]; omega)
      rw [show j + 1 - 1 = j by omega] at hp
      have := drop_sum_mono (lensOf p) (Nat.zero_le j); simp at this; omega)
    (fun b k hk => ?_) (tp := B + 0x30#64) (fun b => ?_) (fun b => ?_) (Or.inl rfl) (fun b => ?_)
    hgood
  · have esk : (arrAt p B u + BitVec.ofNat 64 (24 * k + 16)).toNat =
        (arrAt p B u).toNat + (24 * k + 16) := arr_toNat H hT (by omega)
    have offk := slot_off H hT hk
    rw [mm b, hcl k hk]
    by_cases hkj : k = j
    · subst hkj; rw [read64_write64_same, if_neg (Nat.lt_irrefl _), if_pos rfl]
    · rw [r64_w64_far _ _ _ _ (by omega) (by omega) (by omega),
        r64_w64_far _ _ _ _ (by omega) (by omega) (by omega),
        r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), slot7 b k hk, hC.ln b k hk]
      by_cases h : k < j
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg hkj, if_neg (by omega)]
  · rw [mm b, r64_w64_far _ _ _ _ (by omega) (by omega) (by omega),
      r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · rw [mm b, r64_w64_far _ _ _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · have k1 : readBytes (V b).mem (B + 0x30#64) p.tagLen = readBytes (U7 b).mem (B + 0x30#64) p.tagLen :=
      rbC (P := fun a => B.toNat + 0x30 ≤ a.toNat ∧ a.toNat < B.toNat + 0x40) (fun a ha => kv b a
        (by unfold InRange; rw [esl]; omega) (by omega)) _ _
        (fun i hi => by rw [toNat_add_of_q806x _ _ (by omega), e30']; omega)
    rw [k1, show p.tagLen = rem + (p.tagLen - rem) by omega, rbAdd, cU7 b]
    have k2 : readBytes (U7 b).mem (B + 0x30#64 + BitVec.ofNat 64 rem) (p.tagLen - rem) =
        readBytes (T b).mem (B + 0x30#64 + BitVec.ofNat 64 rem) (p.tagLen - rem) :=
      rbC (P := fun a => ¬ (p.stackLo.toNat ≤ a.toNat ∧ a.toNat < B.toNat + 0x30 + rem)) (k7 b) _ _
        (fun i hi => by rw [addOff, e30 _ (by omega)]; omega)
    have k3 : readBytes (U6 b).mem src rem = readBytes (s b).mem src rem := by
      rw [m6 b]
      exact rbC (P := InsA p) (fun a ha => (hC.gt.kept b a (ngw_ins hH H hT ha)).trans
        (hik b a ha)) _ _ (fun i hi => ⟨_, mem_ins_iov hj, by
          unfold InBuf InRange; dsimp only [Iovec.inBuf]
          rw [toNat_add_of_q806x _ _ (by omega), hsrcN]; omega⟩)
    rw [k2, hC.tag b, k3]
    have hcs : j < (csOf p (s b).mem).length := by rw [csOf_length]; exact hj
    have dc := drop_cut (csOf p (s b).mem) p.tagLen rem j hcs (by
        rw [List.map_drop, csOf_len]; exact sumS)
      (by rw [csOf_get, rb_length]; omega)
    show _ = (csOf p (s b).mem).flatten.drop ((lensOf p).sum - p.tagLen)
    rw [← csOf_len p (s b).mem, dc, csOf_get, rb_length, rb_drop _ _ (by omega), ← hlj,
      show l - (l - rem) = rem by omega]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXGars
/-!
# q798 `EVP_AEAD_CTX_openv`: `bssl::iovec::GetAndRemoveSuffix` (0x1005e88-0x1005f84)

`gars_run`: from the call (tag buffer `B+0x30`, result `B+0x18`, the copied iovecs) to the
return at 0x1005c74: with fewer input bytes than the tag, `has = 0`; otherwise `has = 1`, the
tag's place `tp` (`TagLoc`) holding the last `tagLen` input bytes, the lengths `clampOf p`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

/-- The copy loop, by the entries left. -/
theorem cp_loop {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {W : Bool → State}
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem) (hik : IK p s W)
    (hbad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → GT p B u W V →
      (∀ b, (V b).pc = 0x1005ed8#64) → Reach k s V Q)
    (hfn : ∀ (V : Bool → State) (j rem : Nat),
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → FN p s B u W V j rem →
      (∀ b, (V b).pc = 0x1005f40#64) → Reach k s V Q) :
    ∀ (i rem : Nat) (T : Bool → State),
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) T → CP p s B u W T i rem →
      (∀ b, (T b).pc = 0x1005f0c#64) → Reach k s T Q := by
  intro i
  induction i with
  | zero => intro rem T _ hC; exact absurd hC.i1 (by omega)
  | succ i ih =>
    intro rem T hT hC hpc
    refine cp_test hH hErr H hA hT hC hpc (fun V hV hF pV => hfn V _ _ hV hF pV) ?_
    intro V hV hQ pV
    refine cp_copy hH hErr hM H hik hV hQ pV ?_
    intro X hX hE pX
    exact cp_latch hH hErr H hX hE pX hbad (fun Y hY hP pY => ih _ Y hY hP pY)

theorem gars_run {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : Hyp HInv EInv env p s B) {W : Bool → State}
    (hW : J HInv EInv env p s B ([], p.Q) (arrLx p u) W) (hR : RB p W)
    (hpc : ∀ b, (W b).pc = 0x1005e88#64) (h30 : ∀ b, (W b).regs.read 30#5 = 0x1005c74#64)
    (h0 : ∀ b, (W b).regs.read 0#5 = B + 0x30#64)
    (h1 : ∀ b, (W b).regs.read 1#5 = BitVec.ofNat 64 p.tagLen)
    (h2 : ∀ b, (W b).regs.read 2#5 = arrAt p B u)
    (h3 : ∀ b, (W b).regs.read 3#5 = len64 p.iov.length)
    (h8 : ∀ b, (W b).regs.read 8#5 = B + 0x18#64)
    (h27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (W b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (W b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s W)
    (hbad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 0#8) →
      (∀ b, (V b).mem.read64 (B + 0x70#64) = if 16 < p.iov.length then u else 0#64) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      Reach k s V Q)
    (hgood : p.tagLen ≤ (lensOf p).sum → ∀ (V : Bool → State) (tp : BitVec 64),
      J HInv EInv env p s B ([], p.Q) (arrLx p u) V → RB p V →
      (∀ b, (V b).pc = 0x1005c74#64) → (∀ b, (V b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8) →
      (∀ b, ArrSt p B u (clampOf p) (V b).mem) →
      (∀ b, (V b).mem.read64 (B + 0x18#64) = tp) →
      (∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) → TagLoc p B tp →
      (∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p)) →
      (16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      IK p s V → Reach k s V Q) :
    Reach k s W Q := by
  have bad : (lensOf p).sum < p.tagLen → ∀ V : Bool → State,
      JN HInv EInv env p s B ([], p.Q) (arrLx p u) (B - 0x50#64) V → GT p B u W V →
      (∀ b, (V b).pc = 0x1005ed8#64) → Reach k s V Q := fun hlt V hV hG pV =>
    gt_bad hH hErr H hR h27 hA hpfx hV hG pV hlt hbad
  have t1 := H.tl1
  refine gars_pro hH hErr H hW hpc h30 h0 h1 h2 h3 h8 hA (fun hn0 T hT hG pT => bad (by
      have : lensOf p = [] := by simp [lensOf]; exact List.eq_nil_of_length_eq_zero hn0
      rw [this]; simp; omega) T hT hG pT) ?_
  intro T hT hS pT
  refine gars_skip hH hErr H (fun h0 V hV hG pV => bad (by omega) V hV hG pV) ?_ _ T hT hS pT
  intro V j hV hF pV
  refine gars_fd hH hErr H hR h27 hA hpfx hik hV hF pV hgood ?_
  intro X hX hC pX
  exact cp_loop hH hErr hM H hA hik bad
    (fun Y j rem hY hN pY => gars_fin hH hErr hM H hR h27 hA hpfx hik hY hN pY hgood) _ _ X hX hC pX

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH1
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's parameter after `GetAndRemoveSuffix`

`iovM p`: the copied iovecs with the shortened lengths `clampOf p`. `mSec`: the secrets at the
call (`CS` without `x0`-`x6`, `x30`, the stack-passed AD span and the copied array). `mP`: the
method's public parameter (the extra block live and its credits spent, the copied array, the tag
`(tp, tagLen)`). `mP_ok`: the method's verdict is `p.ok`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

/-! ## Lists -/

theorem clampLens_sum (ls : List Nat) (c : Nat) : (clampLens ls c).sum = min c ls.sum := by
  induction ls generalizing c with
  | nil => simp [clampLens]
  | cons l ls ih =>
    simp only [clampLens, List.sum_cons, ih]
    omega

theorem clamp_le (p : ApiArgs) (j : Nat) : (clampOf p).getD j 0 ≤ (lensOf p).getD j 0 := by
  unfold clampOf; rw [clampLens_getD]; omega

theorem iovM_get (p : ApiArgs) {j : Nat} (hj : j < (iovM p).length) :
    (iovM p)[j] = ((p.iov[j]'(by rwa [iovM_length] at hj)).1,
      (p.iov[j]'(by rwa [iovM_length] at hj)).2.1, (clampOf p).getD j 0) := by
  have hj' : j < p.iov.length := by rwa [iovM_length] at hj
  have hc : j < (clampOf p).length := by rw [clampOf_length]; exact hj'
  simp only [iovM, List.getElem_zipWith]
  simp [List.getD_eq_getElem?_getD, hc]

theorem zip_lens {xs : List Iovec} {ls : List Nat} (h : ls.length = xs.length) :
    (List.zipWith (fun v l => (v.1, v.2.1, l)) xs ls).map (fun v => v.2.2) = ls := by
  induction xs generalizing ls with
  | nil => cases ls with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih => cases ls with
    | nil => simp at h
    | cons l ls =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact ih (by simpa using h)

theorem iovM_lens (p : ApiArgs) : (iovM p).map (fun v => v.2.2) = clampOf p :=
  zip_lens (clampOf_length p)

theorem take_rb (m : Memory) (a : BitVec 64) {n k : Nat} (h : k ≤ n) :
    (readBytes m a n).take k = readBytes m a k := by
  unfold readBytes
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem flat_clamp (m : Memory) (vs : List Iovec) (c : Nat) :
    ((List.zipWith (fun v l => (v.1, v.2.1, l)) vs
        (clampLens (vs.map fun v => v.2.2) c)).map fun v : Iovec => bufBytes m v.inBuf).flatten =
      ((vs.map fun v : Iovec => bufBytes m v.inBuf).flatten).take c := by
  induction vs generalizing c with
  | nil => simp [clampLens]
  | cons v vs ih =>
    simp only [List.map_cons, clampLens, List.zipWith_cons_cons, List.flatten_cons, ih,
      List.take_append]
    congr 1
    · simp only [bufBytes, Iovec.inBuf]
      rcases Nat.le_total v.2.2 c with h | h
      · rw [Nat.min_eq_left h, List.take_of_length_le (by rw [rb_length]; omega)]
      · rw [Nat.min_eq_right h, take_rb _ _ h]
    · simp only [bufBytes, Iovec.inBuf, rb_length]

theorem lensOf_eq (p : ApiArgs) : lensOf p = p.iov.map fun v => v.2.2 := rfl

/-- The shortened inputs concatenate to the data before the tag. -/
theorem iovM_flat (p : ApiArgs) (m : Memory) :
    ((iovM p).map fun v => bufBytes m v.inBuf).flatten = (dataOf p m).take (cutOf p) := by
  unfold iovM clampOf dataOf
  rw [lensOf_eq]
  exact flat_clamp m p.iov _

theorem clampOf_sum (p : ApiArgs) : (clampOf p).sum ≤ (lensOf p).sum := by
  unfold clampOf; rw [clampLens_sum]; omega

/-! ## The verdict -/

theorem mP_ok {p : ApiArgs} {B u tp : BitVec 64} {c : Ctx} {m m0 : Memory}
    (hok : openvOk c (bufBytes m0 p.nonce) (p.adv.map (bufBytes m0))
      (p.iov.map fun v => bufBytes m0 v.inBuf) = p.ok)
    (hctx : ctxOfBytes p.ae m p.q = c) (htl : c.tagLen = p.tagLen)
    (hn : bufBytes m p.nonce = bufBytes m0 p.nonce)
    (ha : p.adv.map (bufBytes m) = p.adv.map (bufBytes m0))
    (hi : (p.iov.map fun v => bufBytes m v.inBuf) = p.iov.map fun v => bufBytes m0 v.inBuf)
    (ht : readBytes m tp p.tagLen = (dataOf p m0).drop (cutOf p))
    (hle : p.tagLen ≤ (lensOf p).sum)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    glueOpenOk (mP p B u tp) m = (mP p B u tp).ok := by
  show detachedOk (ctxOfBytes p.ae m p.q) (bufBytes m p.nonce) (p.adv.map (bufBytes m)).flatten
    (((iovM p).map fun v => bufBytes m v.inBuf).flatten) (readBytes m tp p.tagLen) = p.ok
  rw [hctx, hn, ha, iovM_flat, ht, ← hok]
  have e1 : dataOf p m = dataOf p m0 := by unfold dataOf; rw [hi]
  rw [e1]
  have hlen : (dataOf p m0).length = (lensOf p).sum := dataOf_length p m0
  unfold openvOk
  simp only []
  rw [Q798.Openvd.ads_lengths, Q798.Openvd.ios_lengths, hs1, hs2, htl]
  change _ = (true && true && decide (p.tagLen ≤ (dataOf p m0).length) &&
    detachedOk c (bufBytes m0 p.nonce) (List.map (bufBytes m0) p.adv).flatten
      ((dataOf p m0).take ((dataOf p m0).length - p.tagLen))
      ((dataOf p m0).drop ((dataOf p m0).length - p.tagLen)))
  rw [hlen, decide_eq_true hle]
  rfl

/-! ## The secrets -/

/-- The secrets after the method lie in `CS`. -/
theorem mSec_sub {p : ApiArgs} {B u : BitVec 64} {M : BitVec 64 → Prop}
    (hM : ∀ a, M a → (CS p (B + 0x270#64)).mem a) :
    Secrets.Sub (Secrets.afterCall (mSec p B u) (fun i => i = 0#5) M) (CS p (B + 0x270#64)) := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨h1, h | h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rcases h with h | h
    · exact h
    · exact Or.inr h
  · rcases h with h | h
    · exact h.1
    · exact hM a h

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH2
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's buffers inside the caller's

`Shr x y`: `x` starts where `y` does and is no longer. The method's inputs are the caller's
(shortened) and the tag; its outputs are the caller's, shortened; its arrays are the copied iovec
array and the caller's AD array.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem Shr.inBuf {x y : Buf} (h : Shr x y) {a : BitVec 64} (ha : InBuf x a) : InBuf y a := by
  obtain ⟨h1, h2⟩ := h; unfold InBuf InRange at *; rw [← h1]; omega

theorem Shr.refl (x : Buf) : Shr x x := ⟨rfl, Nat.le_refl _⟩

section
variable {p : ApiArgs} {B u tp : BitVec 64}

theorem mP_iov_length : (mP p B u tp).iov.length = p.iov.length := iovM_length p

theorem arrays'_eq : (glueOpenShape (mP p B u tp)).arrays =
    [(arrAt p B u, 24 * p.iov.length), (p.advAt, 16 * p.adv.length)] := by
  show [(arrAt p B u, 24 * (iovM p).length), (p.advAt, 16 * p.adv.length)] = _
  rw [iovM_length]

theorem cells'_eq : (glueOpenShape (mP p B u tp)).cells = [] := rfl

theorem shr_iov_in {j : Nat} (hj : j < ((iovM p).map Iovec.inBuf).length) :
    Shr (((iovM p).map Iovec.inBuf)[j])
      ((p.iov.map Iovec.inBuf)[j]'(by simpa [iovM_length] using hj)) := by
  have hj' : j < (iovM p).length := by simpa using hj
  have hjp : j < p.iov.length := by rwa [iovM_length] at hj'
  simp only [List.getElem_map, iovM_get p hj', Iovec.inBuf]
  refine ⟨rfl, ?_⟩
  have := clamp_le p j
  rw [lensOf_getD hjp] at this
  exact this

theorem shr_iov_out {j : Nat} (hj : j < ((iovM p).map Iovec.outBuf).length) :
    Shr (((iovM p).map Iovec.outBuf)[j])
      ((p.iov.map Iovec.outBuf)[j]'(by simpa [iovM_length] using hj)) := by
  have hj' : j < (iovM p).length := by simpa using hj
  have hjp : j < p.iov.length := by rwa [iovM_length] at hj'
  simp only [List.getElem_map, iovM_get p hj', Iovec.outBuf]
  refine ⟨rfl, ?_⟩
  have := clamp_le p j
  rw [lensOf_getD hjp] at this
  exact this

theorem shr_insC {k : Nat} (hk : k < ([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf).length) :
    Shr (([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf)[k])
      ((openvShape p).ins[k]'(by rw [← insC_length]; exact hk)) := by
  have hk2 : k < ([p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf).length := by
    have := insC_length (p := p); rw [ins_eq] at this; omega
  show Shr _ (([p.nonce] ++ p.adv ++ p.iov.map Iovec.inBuf)[k]'hk2)
  rw [List.getElem_append, List.getElem_append]
  by_cases h : k < ([p.nonce] ++ p.adv).length
  · rw [dif_pos h, dif_pos h]; exact Shr.refl _
  · rw [dif_neg h, dif_neg h]; exact shr_iov_in _

theorem shr_ins' {k : Nat} (hk : k < (openvShape p).ins.length) :
    Shr ((glueOpenShape (mP p B u tp)).ins[k]'(by rw [ins'_length]; omega))
      ((openvShape p).ins[k]) := by
  have hk' : k < ([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf).length := by
    rw [insC_length]; exact hk
  have e : (glueOpenShape (mP p B u tp)).ins[k]'(by rw [ins'_length]; omega) =
      ([p.nonce] ++ p.adv ++ (iovM p).map Iovec.inBuf)[k] := by
    simp only [ins'_eq]; rw [List.getElem_append_left hk']
  rw [e]; exact shr_insC hk'

theorem ins'_last :
    (glueOpenShape (mP p B u tp)).ins[(openvShape p).ins.length]'(by rw [ins'_length]; omega) =
      (tp, p.tagLen) := by
  simp only [ins'_eq]
  rw [List.getElem_append_right (by rw [insC_length]; exact Nat.le_refl _)]
  simp [insC_length]

theorem shr_outs' {j : Nat} (hj : j < (glueOpenShape (mP p B u tp)).outs.length) :
    Shr ((glueOpenShape (mP p B u tp)).outs[j])
      ((openvShape p).outs[j]'(by rw [← outs'_length (B := B) (u := u) (tp := tp)]; exact hj)) := by
  simp only [outs'_eq]
  exact shr_iov_out _

theorem mem_ins' {x : Buf} (hx : x ∈ (glueOpenShape (mP p B u tp)).ins) :
    x = (tp, p.tagLen) ∨ ∃ y ∈ (openvShape p).ins, Shr x y := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [ins'_length] at hk
  rcases Nat.lt_or_ge k (openvShape p).ins.length with h | h
  · exact Or.inr ⟨_, List.getElem_mem h, shr_ins' h⟩
  · have e : k = (openvShape p).ins.length := by omega
    subst e; exact Or.inl ins'_last

theorem mem_outs' {x : Buf} (hx : x ∈ (glueOpenShape (mP p B u tp)).outs) :
    ∃ y ∈ (openvShape p).outs, Shr x y := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨_, List.getElem_mem _, shr_outs' hk⟩

theorem mem_arrays' {x : Buf} (hx : x ∈ (glueOpenShape (mP p B u tp)).arrays) :
    x = (arrAt p B u, 24 * p.iov.length) ∨ x = (p.advAt, 16 * p.adv.length) := by
  rw [arrays'_eq] at hx; simpa using hx

/-- Every buffer of the method: a shortened caller buffer, the tag, or the copied array. -/
theorem mem_all' {x : Buf} (hx : x ∈ (glueOpenShape (mP p B u tp)).all) :
    x = (tp, p.tagLen) ∨ x = (arrAt p B u, 24 * p.iov.length) ∨
      ∃ y ∈ (openvShape p).all, Shr x y := by
  unfold Shape.all at hx
  simp only [List.mem_append, cells'_eq, List.map_nil, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | h
  · rcases mem_ins' h with h | ⟨y, hy, hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨y, mem_all_of_ins hy, hs⟩)
  · obtain ⟨y, hy, hs⟩ := mem_outs' h
    exact Or.inr (Or.inr ⟨y, mem_all_of_outs hy, hs⟩)
  · rcases mem_arrays' h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, mem_all_of_arrays mem_arr_adv, h ▸ Shr.refl _⟩)

end

/-! ## The tag's bytes -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {tp : BitVec 64}

/-- The tag is in the tag buffer or in the tail of input `j` past its kept length. -/
theorem tag_cases (H : Hyp HInv EInv env p s B) (htl : TagLoc p B tp) {a : BitVec 64}
    (ha : InBuf (tp, p.tagLen) a) :
    (B.toNat + 0x30 ≤ a.toNat ∧ a.toNat < B.toNat + 0x40) ∨
      ∃ j, ∃ hj : j < p.iov.length, InBuf (p.iov[j]'hj).inBuf a ∧
        (p.iov[j]'hj).2.1.toNat + (clampOf p).getD j 0 ≤ a.toNat := by
  have h48 := H.h48
  have t16 := H.tl16
  unfold InBuf InRange at ha; dsimp only at ha
  rcases htl with rfl | ⟨j, hj, rfl, hcl⟩
  · left; rw [toNat_add_of_q806x _ 0x30 (by omega)] at ha; omega
  · right
    have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
    simp only [Iovec.inBuf] at li
    rw [toNat_add_of_q806x _ _ (by omega)] at ha
    refine ⟨j, hj, ?_, by omega⟩
    unfold InBuf InRange Iovec.inBuf; dsimp only; omega

theorem tag_lt48 (H : Hyp HInv EInv env p s B) (htl : TagLoc p B tp) :
    tp.toNat + p.tagLen ≤ 2 ^ 48 := by
  have h48 := H.h48
  have t16 := H.tl16
  rcases htl with rfl | ⟨j, hj, rfl, hcl⟩
  · rw [toNat_add_of_q806x _ 0x30 (by omega)]; omega
  · have li := H.lt48 (mem_all_of_ins (mem_ins_iov hj))
    simp only [Iovec.inBuf] at li
    rw [toNat_add_of_q806x _ _ (by omega)]; omega

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH3
/-!
# q798 `EVP_AEAD_CTX_openv`: where the method's buffers lie

At the call (`J` with `sp = B`): the method's buffers are caller memory away from the stack below
`B`, the stack-passed AD span and the object; inputs and arrays readable, outputs read-write.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (isReadable_of_rw)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {w : Live × List (BitVec 32)}

/-- Facts of the object's bytes. -/
theorem obj_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (ha : CtxObj p.q a) : InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a := by
  obtain ⟨-, e, he, _, hine⟩ := H.obj
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have := (hlive e he).2 a (hine a ha)
  exact ⟨⟨e, he, hine a ha⟩, this.2.1, this.2.2⟩

/-- Facts of a frame byte. -/
theorem frame_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (h1 : B.toNat ≤ a.toNat) (h2 : a.toNat < B.toNat + 0x270) :
    env.others a ∧ stackBelow p.stackLo (B + 0x270#64) a ∧ ¬ CtxObj p.q a ∧ ¬ InLive p.L a := by
  have hf : stackBelow p.stackLo (B + 0x270#64) a := H.frame (by unfold InRange; omega)
  have ho := H.stkO false a hf
  refine ⟨ho, hf, fun hc => (obj_facts hH H hc).2.1 ho, fun ⟨e, he, hin⟩ => ?_⟩
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  exact ((hlive e he).2 a hin).2.1 ho

/-- Facts of a caller buffer's byte. -/
theorem orig_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {y : Buf}
    (hy : y ∈ (openvShape p).all) {a : BitVec 64} (ha : InBuf y a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (B + 0x270#64) a ∧ ¬ CtxObj p.q a ∧
      (env.others a ∨ InLive p.L a) := by
  obtain ⟨h1, h2, -, h4⟩ := H.bufs false hy ha
  rw [H.sp false] at h2
  exact ⟨h1, h2, h4, (callerMem_facts hH H h1).2.2⟩

/-- The copied array's bytes, by case. -/
theorem arr_facts (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) {a : BitVec 64}
    (ha : InBuf (arrAt p B u, 24 * p.iov.length) a) :
    (¬ 16 < p.iov.length ∧ B.toNat + 0x80 ≤ a.toNat ∧ a.toNat < B.toNat + 0x200) ∨
      (16 < p.iov.length ∧ InLive (arrLx p u) a ∧ ¬ InLive p.L a ∧ ¬ env.others a) := by
  unfold InBuf InRange at ha
  rcases arr_cases H hT ha with ⟨hn, h⟩ | ⟨hn, h1, h2⟩
  · obtain ⟨hr, hf⟩ := h false
    obtain ⟨-, -, -, -, hall⟩ := hf
    exact Or.inr ⟨hn, inLive_blk hn hr, (hall a hr).2.1, (hall a hr).2.2.1⟩
  · exact Or.inl ⟨hn, h1, h2⟩

/-- The copied array is caller memory of the method, away from the stack and the object. -/
theorem arr_bufs (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) {a : BitVec 64}
    (ha : InBuf (arrAt p B u, 24 * p.iov.length) a) :
    CallerMem env (p.L ++ arrLx p u) p.O a ∧ ¬ stackBelow p.stackLo B a ∧ ¬ InRange B 16 a ∧
      ¬ CtxObj p.q a := by
  have h48 := H.h48
  rcases arr_facts hH H hT ha with ⟨-, h1, h2⟩ | ⟨-, hx, hnl, hno⟩
  · obtain ⟨ho, -, hc, -⟩ := frame_facts hH H (a := a) (by omega) (by omega)
    refine ⟨Or.inr ho, fun h => by unfold stackBelow at h; omega,
      fun h => by unfold InRange at h; omega, hc⟩
  · have hOL := (H.A false).2.2.1
    refine ⟨Or.inl ⟨inLive_append.2 (Or.inr hx), fun ⟨e, he, hin⟩ => hnl ⟨e, hOL e he, hin⟩⟩,
      fun h => hno (H.stkO false a ⟨h.1, by rw [toNat_add_of_q806x _ 0x270 (by omega)]; have := h.2; omega⟩),
      fun h => hno (frame_facts hH H (a := a) (by unfold InRange at h; omega)
        (by unfold InRange at h; omega)).1,
      fun h => hnl (obj_facts hH H h).1⟩

/-- A caller buffer has no byte in the copied array. -/
theorem orig_not_arr (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) {y : Buf} (hy : y ∈ (openvShape p).all)
    {a : BitVec 64} (ha : InBuf y a) : ¬ InBuf (arrAt p B u, 24 * p.iov.length) a := by
  intro hb
  have h48 := H.h48
  obtain ⟨-, hns, -, hol⟩ := orig_facts hH H hy ha
  rcases arr_facts hH H hT hb with ⟨-, h1, h2⟩ | ⟨-, -, hnl, hno⟩
  · exact hns (frame_facts hH H (a := a) (by omega) (by omega)).2.1
  · rcases hol with h | h
    · exact hno h
    · exact hnl h

/-- The tag's bytes, by case: the tag buffer, or an input's. -/
theorem tag_facts (H : Hyp HInv EInv env p s B) (htl : TagLoc p B tp) {a : BitVec 64}
    (ha : InBuf (tp, p.tagLen) a) :
    (B.toNat + 0x30 ≤ a.toNat ∧ a.toNat < B.toNat + 0x40) ∨
      ∃ y ∈ (openvShape p).all, InBuf y a ∧ y ∈ (openvShape p).ins := by
  rcases tag_cases H htl ha with h | ⟨j, hj, hin, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, mem_all_of_ins (mem_ins_iov hj), hin, mem_ins_iov hj⟩

/-- Every byte of every buffer of the method. -/
theorem m_bufs (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (htl : TagLoc p B tp) {x : Buf}
    (hx : x ∈ (glueOpenShape (mP p B u tp)).all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env (p.L ++ arrLx p u) p.O a ∧ ¬ stackBelow p.stackLo B a ∧ ¬ InRange B 16 a ∧
      ¬ CtxObj p.q a := by
  have h48 := H.h48
  have ext : ∀ y ∈ (openvShape p).all, InBuf y a →
      CallerMem env (p.L ++ arrLx p u) p.O a ∧ ¬ stackBelow p.stackLo B a ∧ ¬ InRange B 16 a ∧
        ¬ CtxObj p.q a := by
    intro y hy hya
    obtain ⟨hcm, hns, hnc, -⟩ := orig_facts hH H hy hya
    refine ⟨?_, fun h => hns ⟨h.1, by rw [toNat_add_of_q806x _ 0x270 (by omega)]; have := h.2; omega⟩,
      fun h => hns (H.frame (by unfold InRange at h ⊢; omega)), hnc⟩
    rcases hcm with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨inLive_append.2 (Or.inl h1), h2⟩
    · exact Or.inr h
  rcases mem_all' hx with rfl | rfl | ⟨y, hy, hs⟩
  · rcases tag_facts H htl ha with ⟨h1, h2⟩ | ⟨y, hy, hya, -⟩
    · obtain ⟨ho, -, hc, -⟩ := frame_facts hH H (a := a) (by omega) (by omega)
      exact ⟨Or.inr ho, fun h => by unfold stackBelow at h; omega,
        fun h => by unfold InRange at h; omega, hc⟩
    · exact ext y hy hya
  · exact arr_bufs hH H hT ha
  · exact ext y hy (hs.inBuf ha)

theorem m_lt48 (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (htl : TagLoc p B tp) {x : Buf}
    (hx : x ∈ (glueOpenShape (mP p B u tp)).all) : x.1.toNat + x.2 ≤ 2 ^ 48 := by
  rcases mem_all' hx with rfl | rfl | ⟨y, hy, hs⟩
  · exact tag_lt48 H htl
  · exact arr_fit H hT
  · have := H.lt48 hy; obtain ⟨h1, h2⟩ := hs; rw [h1]; omega

/-- Array bytes are read-write. -/
theorem arr_rw (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (b : Bool) {a : BitVec 64}
    (ha : InBuf (arrAt p B u, 24 * p.iov.length) a) : IsRw (T b).mem a := by
  have hlo := H.lo
  have hf := arr_fit H hT
  unfold InBuf InRange at ha; dsimp only at ha
  have e : arrAt p B u + BitVec.ofNat 64 (a.toNat - (arrAt p B u).toNat) + BitVec.ofNat 64 0 = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_zero, toNat_add_of_q806x _ _ (by omega)]
    omega
  have := hT.arrRw H (by omega) (Nat.le_refl _) b (x := a.toNat - (arrAt p B u).toNat) (n := 1)
    (by omega) 0 (by omega)
  rwa [e] at this

theorem m_rd (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (htl : TagLoc p B tp) (b : Bool) {x : Buf}
    (hx : x ∈ (glueOpenShape (mP p B u tp)).ins ++ (glueOpenShape (mP p B u tp)).arrays)
    {a : BitVec 64} (ha : InBuf x a) : IsReadable (T b).mem a := by
  have h48 := H.h48
  have orig : ∀ y ∈ (openvShape p).ins ++ (openvShape p).arrays, InBuf y a →
      IsReadable (T b).mem a := by
    intro y hy hya
    have hall : y ∈ (openvShape p).all := by
      rcases List.mem_append.1 hy with h | h
      · exact mem_all_of_ins h
      · exact mem_all_of_arrays h
    have hk := hT.permC hH H b (orig_facts hH H hall hya).1
    exact isReadable_congr ⟨hk.1, hk.2⟩ (H.rdIn b hy hya)
  rcases List.mem_append.1 hx with h | h
  · rcases mem_ins' h with rfl | ⟨y, hy, hs⟩
    · rcases tag_facts H htl ha with ⟨h1, h2⟩ | ⟨y, -, hya, hy⟩
      · have := hT.rwF H b (a.toNat - B.toNat) 1 (by omega) 0 (by omega)
        rw [BitVec.add_zero] at this
        have e : B + BitVec.ofNat 64 (a.toNat - B.toNat) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_of_q806x _ _ (by omega)]; omega
        rw [e] at this
        exact isReadable_of_rw this
      · exact orig y (List.mem_append_left _ hy) hya
    · exact orig y (List.mem_append_left _ hy) (hs.inBuf ha)
  · rcases mem_arrays' h with rfl | rfl
    · exact isReadable_of_rw (arr_rw H hT b ha)
    · exact orig _ (List.mem_append_right _ mem_arr_adv) ha

theorem m_rw (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (b : Bool) {x : Buf}
    (hx : x ∈ (glueOpenShape (mP p B u tp)).outs ++
      (glueOpenShape (mP p B u tp)).cells.map cellBuf)
    {a : BitVec 64} (ha : InBuf x a) : IsRw (T b).mem a := by
  rw [cells'_eq, List.map_nil, List.append_nil] at hx
  obtain ⟨y, hy, hs⟩ := mem_outs' hx
  exact hT.rwOut hH H b (List.mem_append_left _ hy) (hs.inBuf ha)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH4
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's aliasing conditions

The shortened outputs are disjoint from each other and from the inputs except their own in place;
the tag is disjoint from every output (it lies in the tag buffer, or past the kept part of an
input, where an in-place output stops); no buffer meets the arrays.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem outs_get {p : ApiArgs} {j : Nat} (hj : j < (openvShape p).outs.length) :
    (openvShape p).outs[j] = (p.iov[j]'(by simpa [openvShape] using hj)).outBuf := by
  simp [openvShape]

theorem ins_get_iov {p : ApiArgs} {i : Nat} (hi : i < p.iov.length) :
    (openvShape p).ins[1 + p.adv.length + i]'(by simp [openvShape]; omega) =
      (p.iov[i]'hi).inBuf := by
  simp only [ins_eq]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.getElem_map, List.length_append, List.length_singleton]
  congr 2; omega

theorem outs'_get {p : ApiArgs} {B u tp : BitVec 64} {j : Nat}
    (hj : j < (glueOpenShape (mP p B u tp)).outs.length) :
    (glueOpenShape (mP p B u tp)).outs[j] =
      ((p.iov[j]'(by rw [outs'_length] at hj; simpa [openvShape] using hj)).1,
        (clampOf p).getD j 0) := by
  simp only [outs'_eq, List.getElem_map]
  rw [iovM_get]; rfl

theorem inplace'_eq {p : ApiArgs} {B u tp : BitVec 64} :
    (glueOpenShape (mP p B u tp)).inplace = (openvShape p).inplace := by
  show iovInplace (mP p B u tp) = iovInplace p
  unfold iovInplace
  rw [mP_iov_length]; rfl

theorem BufDisjoint.shr {x y x' y' : Buf} (h : BufDisjoint x y) (hx : Shr x' x) (hy : Shr y' y) :
    BufDisjoint x' y' := fun a h1 h2 => h a (hx.inBuf h1) (hy.inBuf h2)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {w : Live × List (BitVec 32)}

theorem Hyp.outsPw (H : Hyp HInv EInv env p s B) : (openvShape p).outs.Pairwise BufDisjoint := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h

theorem Hyp.outsIns (H : Hyp HInv EInv env p s B) :
    ∀ (j : Nat) (hj : j < (openvShape p).outs.length) (k : Nat)
      (hk : k < (openvShape p).ins.length),
      BufDisjoint ((openvShape p).outs[j]'hj) ((openvShape p).ins[k]'hk) ∨
        ((j, k) ∈ (openvShape p).inplace ∧
          ((openvShape p).outs[j]'hj).1 = ((openvShape p).ins[k]'hk).1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h

theorem m_pw (H : Hyp HInv EInv env p s B) :
    (glueOpenShape (mP p B u tp)).outs.Pairwise BufDisjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := List.pairwise_iff_getElem.1 H.outsPw i j (by rw [← outs'_length (B := B) (u := u) (tp := tp)]; exact hi)
    (by rw [← outs'_length (B := B) (u := u) (tp := tp)]; exact hj) hij
  exact BufDisjoint.shr h (shr_outs' hi) (shr_outs' hj)

/-- An output's kept part and the tag are disjoint. -/
theorem out_tag (H : Hyp HInv EInv env p s B) (htl : TagLoc p B tp) {j : Nat}
    (hj : j < p.iov.length) :
    BufDisjoint ((p.iov[j]'hj).1, (clampOf p).getD j 0) (tp, p.tagLen) := by
  intro a ha ht
  have h48 := H.h48
  have hcl := clamp_le p j
  rw [lensOf_getD hj] at hcl
  have hoj : j < (openvShape p).outs.length := by simpa [openvShape] using hj
  have hout : InBuf ((openvShape p).outs[j]'hoj) a := by
    rw [outs_get]; unfold InBuf InRange Iovec.outBuf at *; dsimp only at *; omega
  rcases tag_cases H htl ht with ⟨h1, h2⟩ | ⟨i, hi, hin, hge⟩
  · have hns := (H.bufs false (mem_all_of_outs (List.getElem_mem hoj)) hout).2.1
    rw [H.sp false] at hns
    exact hns (H.frame (by unfold InRange; omega))
  · have hik : 1 + p.adv.length + i < (openvShape p).ins.length := by simp [openvShape]; omega
    rcases H.outsIns j hoj _ hik with h | ⟨hm, he⟩
    · exact h a hout (by rw [ins_get_iov hi]; exact hin)
    · have e : j = i := by
        simp only [openvShape, iovInplace, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
        obtain ⟨j', -, h1, h2⟩ := hm
        omega
      subst e
      rw [outs_get, ins_get_iov hj] at he
      simp only [Iovec.outBuf, Iovec.inBuf] at he
      unfold InBuf InRange at ha; dsimp only at ha
      rw [he] at ha
      omega

theorem m_inplace (H : Hyp HInv EInv env p s B) (htl : TagLoc p B tp) :
    ∀ (j : Nat) (hj : j < (glueOpenShape (mP p B u tp)).outs.length) (k : Nat)
      (hk : k < (glueOpenShape (mP p B u tp)).ins.length),
      BufDisjoint ((glueOpenShape (mP p B u tp)).outs[j]'hj)
          ((glueOpenShape (mP p B u tp)).ins[k]'hk) ∨
        ((j, k) ∈ (glueOpenShape (mP p B u tp)).inplace ∧
          ((glueOpenShape (mP p B u tp)).outs[j]'hj).1 =
            ((glueOpenShape (mP p B u tp)).ins[k]'hk).1) := by
  intro j hj k hk
  have hj' : j < (openvShape p).outs.length := by rw [← outs'_length (B := B) (u := u) (tp := tp)]; exact hj
  rw [ins'_length] at hk
  rcases Nat.lt_or_ge k (openvShape p).ins.length with hk' | hk'
  · have so := shr_outs' (B := B) (u := u) (tp := tp) hj
    have si := shr_ins' (B := B) (u := u) (tp := tp) hk'
    rcases H.outsIns j hj' k hk' with h | ⟨hm, he⟩
    · exact Or.inl (BufDisjoint.shr h so si)
    · refine Or.inr ⟨by rw [inplace'_eq]; exact hm, ?_⟩
      rw [so.1, si.1]; exact he
  · have e : k = (openvShape p).ins.length := by omega
    subst e
    left
    rw [ins'_last, outs'_get]
    exact out_tag H htl _

theorem m_dis (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (htl : TagLoc p B tp) :
    ∀ o ∈ (glueOpenShape (mP p B u tp)).outs ++ (glueOpenShape (mP p B u tp)).ins,
      ∀ x ∈ (glueOpenShape (mP p B u tp)).cells.map cellBuf ++
        (glueOpenShape (mP p B u tp)).arrays, BufDisjoint o x := by
  have h48 := H.h48
  intro o ho x hx
  rw [cells'_eq, List.map_nil, List.nil_append] at hx
  -- `o` lies in a caller output or input, or is the tag
  have hcase : o = (tp, p.tagLen) ∨
      ∃ y ∈ (openvShape p).outs ++ (openvShape p).ins, Shr o y := by
    rcases List.mem_append.1 ho with h | h
    · obtain ⟨y, hy, hs⟩ := mem_outs' h
      exact Or.inr ⟨y, List.mem_append_left _ hy, hs⟩
    · rcases mem_ins' h with h | ⟨y, hy, hs⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_append_right _ hy, hs⟩
  have yall : ∀ y ∈ (openvShape p).outs ++ (openvShape p).ins, y ∈ (openvShape p).all := by
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact mem_all_of_outs h
    · exact mem_all_of_ins h
  have advMem : (p.advAt, 16 * p.adv.length) ∈ (openvShape p).cells.map cellBuf ++
      (openvShape p).arrays := List.mem_append_right _ mem_arr_adv
  intro a hoa hxa
  rcases mem_arrays' hx with rfl | rfl
  · -- the copied array
    rcases hcase with rfl | ⟨y, hy, hs⟩
    · rcases tag_facts H htl hoa with ⟨h1, h2⟩ | ⟨y, hy, hya, -⟩
      · rcases arr_facts hH H hT hxa with ⟨-, h3, -⟩ | ⟨-, -, -, hno⟩
        · omega
        · exact hno (frame_facts hH H (a := a) (by omega) (by omega)).1
      · exact orig_not_arr hH H hT hy hya hxa
    · exact orig_not_arr hH H hT (yall y hy) (hs.inBuf hoa) hxa
  · -- the AD array
    rcases hcase with rfl | ⟨y, hy, hs⟩
    · rcases tag_facts H htl hoa with ⟨h1, h2⟩ | ⟨y, hy, hya, hyi⟩
      · have := (orig_facts hH H (mem_all_of_arrays mem_arr_adv) hxa).2.1
        exact this (frame_facts hH H (a := a) (by omega) (by omega)).2.1
      · exact H.dis (List.mem_append_right _ hyi) advMem a hya hxa
    · exact H.dis hy advMem a (hs.inBuf hoa) hxa

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSum2
/-!
# q798 `EVP_AEAD_CTX_openv`: the AD length sum (0x1005adc-0x1005afc)

```
1005adc cbz x7, 1005b00
1005ae0 lsl x8, x7, #4
1005ae4 add x9, x6, #0x8          ; &aadvec[0].len
1005ae8 mov x10, #-1
1005aec ldr x11, [x9], #0x10
1005af0 subs x10, x10, x11
1005af4 b.lo 1005b60              ; TOO_LARGE
1005af8 subs x8, x8, #0x10
1005afc b.ne 1005aec
```
(ported from `OpenvdSum2`, registers shifted down by one). `s2_entry`: from `GX` at 0x1005adc to
0x1005b60, or to 0x1005b00 with `sizesValid` of the AD lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64 read64_of_readLe exec_bcond_t' exec_bcond_f' chk_reg ea_reg)

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {w : Live × List (BitVec 32)} {Lx : Live}

/-- The AD array after inner calls: readable, as at entry. -/
theorem J.adv (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {j o : Nat} (hj : j < p.adv.length)
    (ho : o + 8 ≤ 16) :
    (T b).mem.canRead (p.advAt + BitVec.ofNat 64 (16 * j + o)) 8 = true ∧
    (T b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) =
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + o)) := by
  have hl : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_adv)
  have hin : ∀ i, i < 8 → InBuf (p.advAt, 16 * p.adv.length)
      (p.advAt + BitVec.ofNat 64 (16 * j + o) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold InBuf InRange; dsimp only
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨canRead_r (fun i hi => (hT.arr hH H b mem_arr_adv (hin i hi)).2),
    read64_congr (P := InBuf (p.advAt, 16 * p.adv.length))
      (fun a ha => (hT.arr hH H b mem_arr_adv ha).1) _ hin⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH5
/-!
# q798 `EVP_AEAD_CTX_openv`: the method's precondition

`m_pre`: at the call (`J` with `sp = B`, the AD span stored at `[B, B+16)`, the copied array with
the shortened lengths, the tag at `tp`), `ApiPre` of `glueOpenShape`, `GluePre` and the verdict
`glueOpenOk = p.ok` hold for `mP p B u tp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (isReadable_of_rw readLe_read64 read64_of_readLe)
open Q798.Openvd (inBuf_add')

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {w : Live × List (BitVec 32)}

theorem frame_rw (H : Hyp HInv EInv env p s B) {Lx : Live} {T : Bool → State}
    (hT : J HInv EInv env p s B w Lx T) (b : Bool) {a : BitVec 64} (h1 : B.toNat ≤ a.toNat)
    (h2 : a.toNat < B.toNat + 0x270) : IsRw (T b).mem a := by
  have h48 := H.h48
  have := hT.rwF H b (a.toNat - B.toNat) 1 (by omega) 0 (by omega)
  rw [BitVec.add_zero] at this
  have e : B + BitVec.ofNat 64 (a.toNat - B.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q806x _ _ (by omega)]; omega
  rwa [e] at this

theorem m_cred (H : Hyp HInv EInv env p s B) :
    apiPhys (mP p B u tp) (glueOpenShape (mP p B u tp)) ≤ (mP p B u tp).b ∧
    apiCount (mP p B u tp) (glueOpenShape (mP p B u tp)) ≤ (mP p B u tp).n ∧
    apiBytes (mP p B u tp) (glueOpenShape (mP p B u tp)) ≤ (mP p B u tp).t := by
  show apiFirst p * errFirstPhys + 0 ≤ p.b - xPhys (arrLx p u) ∧
    apiFirst p * errFirstCount + 0 ≤ p.n - xCount (arrLx p u) ∧
    apiFirst p * errFirstBytes + 0 ≤ p.t - xBytes (arrLx p u)
  unfold apiFirst
  by_cases hO : p.O = []
  · obtain ⟨c1, c2, c3⟩ := H.cred u hO
    simp only [hO, if_true, Nat.one_mul, Nat.add_zero]; omega
  · simp [hO]

/-- The context the method reads is the precondition's. -/
theorem m_ctx (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (b : Bool) {c : Ctx}
    (hc : CtxHolds Q791.Ctx.CInv env p c (s b)) : ctxOfBytes p.ae (T b).mem p.q = c := by
  obtain ⟨hci, hae, -, hz⟩ := hc
  obtain ⟨h0, hb, -, -⟩ := id hci
  have hk : ∀ a, CtxObj p.q a → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun a ha => (hT.acc b).2.2.2.2.2.1 a ha
  have e : ctxOfBytes p.ae (T b).mem p.q = ctxOfBytes p.ae (s b).mem p.q := by
    unfold ctxOfBytes
    rw [Q791.Ctx.readBytes_congr (P := CtxObj p.q) hk _ _ (fun j hj => by
        rw [show p.q + ctxKeyOff + BitVec.ofNat 64 j = p.q + BitVec.ofNat 64 (8 + j) from
          add_add_ofNat p.q 8 j]
        exact ctxObj_add h0 hb (by unfold ctxSize; omega)),
      show p.q + ctxTagLenOff = p.q + BitVec.ofNat 64 568 from rfl,
      hk _ (ctxObj_add h0 hb (by unfold ctxSize; omega))]
  rw [e, ← hae]
  exact ctxOfBytes_of_cinv hci (hz.trans H.z)

theorem m_glue (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (b : Bool)
    (hA : ArrSt p B u (clampOf p) (T b).mem)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) : GluePre (mP p B u tp) (T b) := by
  obtain ⟨h0, e, he, heO, hine⟩ := H.obj
  refine ⟨⟨h0, e, List.mem_append_left _ he, heO, hine⟩, hT.tagByte H b, H.tl16,
    fun i hi => ?_, fun i hi => ?_, ?_, hs2⟩
  · have hi2 : i < (iovM p).length := hi
    have hi' : i < p.iov.length := by rwa [iovM_length] at hi2
    have hcl := clamp_le p i
    rw [lensOf_getD hi'] at hcl
    have hlen := H.iovLenLt hi'
    show readLe (T b).mem (arrAt p B u + BitVec.ofNat 64 (24 * i)) 8 = ((iovM p)[i]'hi2).1.toNat ∧
      readLe (T b).mem (arrAt p B u + BitVec.ofNat 64 (24 * i + 8)) 8 =
        ((iovM p)[i]'hi2).2.1.toNat ∧
      readLe (T b).mem (arrAt p B u + BitVec.ofNat 64 (24 * i + 16)) 8 = ((iovM p)[i]'hi2).2.2
    rw [iovM_get, ← readLe_read64, ← readLe_read64, ← readLe_read64, hA.out i hi', hA.inp i hi',
      hA.len i hi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · have hi' : i < p.adv.length := hi
    have a0 := (J.adv hH H hT b hi' (o := 0) (by omega)).2
    have a8 := (J.adv hH H hT b hi' (o := 8) (by omega)).2
    rw [Nat.add_zero] at a0
    obtain ⟨e1, e2⟩ := H.adv b i hi'
    show readLe (T b).mem (p.advAt + BitVec.ofNat 64 (16 * i)) 8 = (p.adv[i]'hi').1.toNat ∧
      readLe (T b).mem (p.advAt + BitVec.ofNat 64 (16 * i + 8)) 8 = (p.adv[i]'hi').2
    rw [← readLe_read64, ← readLe_read64, a0, a8, readLe_read64, readLe_read64]
    exact ⟨e1, e2⟩
  · show sizesValid ((iovM p).map fun v => v.2.2) = true
    rw [iovM_lens]
    unfold sizesValid at hs1 ⊢
    rw [← lensOf_eq] at hs1
    have := clampOf_sum p
    simp only [decide_eq_true_eq] at hs1 ⊢
    omega

theorem m_ok (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (b : Bool)
    (htag : readBytes (T b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p))
    (hik : ∀ a, InsA p a → (T b).mem.read8 a = (s b).mem.read8 a)
    (hle : p.tagLen ≤ (lensOf p).sum)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    glueOpenOk (mP p B u tp) (T b).mem = (mP p B u tp).ok := by
  obtain ⟨c, hc, hok⟩ := H.ctx b
  have keep : ∀ x ∈ (openvShape p).ins, bufBytes (T b).mem x = bufBytes (s b).mem x := by
    intro x hx
    exact Q791.Ctx.readBytes_congr (P := InBuf x) (fun a ha => hik a ⟨x, hx, ha⟩) _ _
      (fun j hj => inBuf_add' (H.lt48 (mem_all_of_ins hx)) hj)
  refine mP_ok hok (m_ctx H hT b hc) hc.2.2.1 (keep _ mem_ins_nonce)
    (List.map_congr_left (fun x hx => keep x (mem_ins_adv hx)))
    (List.map_congr_left (fun v hv => keep _ (by
      simp only [openvShape, List.mem_append, List.mem_map]
      exact Or.inr ⟨v, hv, rfl⟩))) htag hle hs1 hs2

set_option maxHeartbeats 8000000 in
/-- `ApiPre`, `GluePre` and the verdict of the method at the call. -/
theorem m_pre (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B ([], p.Q) (arrLx p u) T) (b : Bool) (htl : TagLoc p B tp)
    (r0 : (T b).regs.read 0#5 = p.q) (r1 : (T b).regs.read 1#5 = arrAt p B u)
    (r2 : (T b).regs.read 2#5 = len64 p.iov.length) (r3 : (T b).regs.read 3#5 = p.nonce.1)
    (r4 : (T b).regs.read 4#5 = len64 p.nonce.2) (r5 : (T b).regs.read 5#5 = tp)
    (r6 : (T b).regs.read 6#5 = BitVec.ofNat 64 p.tagLen)
    (hst0 : (T b).mem.read64 B = p.advAt) (hst1 : (T b).mem.read64 (B + 8#64) = len64 p.adv.length)
    (hA : ArrSt p B u (clampOf p) (T b).mem)
    (htag : readBytes (T b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p))
    (hik : ∀ a, InsA p a → (T b).mem.read8 a = (s b).mem.read8 a)
    (hle : p.tagLen ≤ (lensOf p).sum)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    ApiPre HInv EInv env (mP p B u tp) (glueOpenShape (mP p B u tp)) (T b) ∧
      (mP p B u tp).ae = p.ae ∧ GluePre (mP p B u tp) (T b) ∧
      glueOpenOk (mP p B u tp) (T b).mem = (mP p B u tp).ok := by
  have hlo := H.lo
  have h48 := H.h48
  have hsp : (T b).sp = B := hT.sp b
  obtain ⟨c1, c2, c3⟩ := m_cred (u := u) (tp := tp) H
  refine ⟨⟨?_, ?_, fun e he => List.mem_append_left _ ((H.A b).2.2.1 e he), c1, c2, c3,
    (H.A b).2.2.2.2.2.2.1, fun r hr => by simp [glueOpenShape] at hr, accX_hooks hH H b (hT.acc b),
    ⟨fun i h h8 hf => ?_, fun j hj => ?_⟩, fun x hx => m_lt48 H hT htl hx,
    fun x hx a ha => m_rd hH H hT htl b hx ha, fun x hx a ha => m_rw hH H hT b hx ha,
    fun x hx a ha => ?_, m_pw H, m_inplace H htl, m_dis hH H hT htl,
    by rw [cells'_eq]; exact List.Pairwise.nil, fun c hc => by rw [cells'_eq] at hc; simp at hc,
    fun a ha => ?_, fun x hx a ha => ?_, fun a ha => ?_, fun i hi hf h => ?_, ?_, ?_,
    fun a ha => ?_⟩, rfl, m_glue hH H hT b hA hs1 hs2, m_ok H hT b htag hik hle hs1 hs2⟩
  · have := (hT.acc b).2.2.2.1
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, mP] using this
  · have := (hT.acc b).2.2.2.2.1
    simpa [mP] using this
  · have h7 : i ≠ 7 := fun e => hf (by simp [glueOpenShape, e])
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r0
    · exact r1
    · rw [show BitVec.ofNat 5 2 = 2#5 from rfl, r2]
      show len64 p.iov.length = len64 (iovM p).length
      rw [iovM_length]
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact absurd rfl h7
  · have : j = 0 ∨ j = 1 := by simp [glueOpenShape] at hj; omega
    rcases this with rfl | rfl
    · rw [← readLe_read64, hsp]
      show (((T b).mem.read64 (B + 0#64))).toNat = p.advAt.toNat
      rw [BitVec.add_zero, hst0]
    · rw [← readLe_read64, hsp]
      show ((T b).mem.read64 (B + 8#64)).toNat = (len64 p.adv.length).toNat
      rw [hst1]
  · obtain ⟨h1, h2, h3, h4⟩ := m_bufs hH H hT htl hx ha
    refine ⟨h1, by rw [hsp]; exact h2, fun h => h3 ?_, h4⟩
    unfold StackArgBytes at h; rw [hsp] at h; exact h
  · rcases cs_caller hH H ha.1 with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨inLive_append.2 (Or.inl h1), h2⟩
    · exact Or.inr h
  · rw [cells'_eq, List.map_nil, List.nil_append] at hx
    rcases mem_arrays' hx with rfl | rfl
    · exact fun h => h.2.2 ha
    · intro h
      have advMem : (p.advAt, 16 * p.adv.length) ∈ (openvShape p).cells.map cellBuf ++
          (openvShape p).arrays := List.mem_append_right _ mem_arr_adv
      obtain ⟨-, hns, hnc, -⟩ := orig_facts hH H (mem_all_of_arrays mem_arr_adv) ha
      rcases h.1 with hs | ⟨x, hx, hin⟩ | hst | hc | hf
      · exact H.secCA advMem ha hs
      · exact H.dis (List.mem_append_left _ hx) advMem a hin ha
      · exact hns hst
      · exact hnc hc
      · exact hf
  · have h' : InRange B 16 a := by unfold StackArgBytes at ha; rw [hsp] at ha; exact ha
    unfold InRange at h'
    exact ⟨fun h => h.2.1 (by unfold InRange; omega),
      isReadable_of_rw (frame_rw H hT b (by omega) (by omega))⟩
  · have : i.toNat < 8 := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have h7 : i.toNat ≠ 7 := fun e => hf (by simp [glueOpenShape, e])
    have := h.1
    omega
  · rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact H.x30 h
  · refine accX_stk H b (hT.acc b) (by rw [hsp]; exact Nat.le_refl _) ?_
    show p.stackLo.toNat + glueStackNeed ≤ (T b).sp.toNat
    rw [hsp]; unfold glueStackNeed; omega
  · rw [hsp] at ha
    exact H.stkO b a ⟨ha.1, by rw [toNat_add_of_q806x _ 0x270 (by omega)]; have := ha.2; omega⟩

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH6
/-!
# q798 `EVP_AEAD_CTX_openv`: the secrets at the method call, and what the call keeps

`m_low`: the two runs agree outside `mSec` at the call (the argument registers, the AD span and
the copied array are public). `ArrSt.congr`: the array state survives memory that agrees on it.
`m_notExtra`, `m_blkKeep`: the frame and the extra block are outside the method's footprint.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (readLe_read64)

theorem readLe_byteX (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (k : Nat), k < n →
    (m.read8 (a + BitVec.ofNat 64 k)).toNat = readLe m a n / 256 ^ k % 256 := by
  intro n
  induction n with
  | zero => intro a k h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro a k h
    have h0 := (m.read8 a).isLt
    show _ = ((m.read8 a).toNat + 256 * readLe m (a + 1#64) n) / 256 ^ k % 256
    cases k with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a by simp, Nat.pow_zero, Nat.div_one]
      omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1#64) + BitVec.ofNat 64 k := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k)]
      rw [e, ih (a + 1#64) k (by omega), Nat.pow_succ, Nat.mul_comm (256 ^ k),
        ← Nat.div_div_eq_div_mul]
      have q : ((m.read8 a).toNat + 256 * readLe m (a + 1#64) n) / 256
          = readLe m (a + 1#64) n := by omega
      rw [q]

/-- Equal doublewords have equal bytes. -/
theorem r8_of_r64 {m m' : Memory} {x : BitVec 64} (h : m.read64 x = m'.read64 x) {k : Nat}
    (hk : k < 8) : m.read8 (x + BitVec.ofNat 64 k) = m'.read8 (x + BitVec.ofNat 64 k) := by
  apply BitVec.eq_of_toNat_eq
  rw [readLe_byteX m 8 x k hk, readLe_byteX m' 8 x k hk, ← readLe_read64, ← readLe_read64, h]

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {w : Live × List (BitVec 32)}
  {ls : List Nat}

/-- The copied array's bytes agree in the two runs. -/
theorem arr_bytes_eq (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hA : ∀ b, ArrSt p B u ls (T b).mem)
    {a : BitVec 64} (ha : InBuf (arrAt p B u, 24 * p.iov.length) a) :
    (T false).mem.read8 a = (T true).mem.read8 a := by
  have hf := arr_fit H hT
  unfold InBuf InRange at ha; dsimp only at ha
  set d := a.toNat - (arrAt p B u).toNat with hd
  have hj : d / 24 < p.iov.length := by omega
  have word : ∀ (o : Nat), o < 3 → (d % 24) / 8 = o →
      a = arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * o) + BitVec.ofNat 64 (d % 8) := by
    intro o ho hdo
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q806x _ _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega),
      toNat_add_of_q806x _ _ (by omega)]
    omega
  rcases (by omega : (d % 24) / 8 = 0 ∨ (d % 24) / 8 = 1 ∨ (d % 24) / 8 = 2) with h | h | h
  · rw [word 0 (by omega) h]
    have e : (T false).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 0)) =
        (T true).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 0)) := by
      rw [show 24 * (d / 24) + 8 * 0 = 24 * (d / 24) by omega, (hA false).out _ hj,
        (hA true).out _ hj]
    exact r8_of_r64 e (by omega)
  · rw [word 1 (by omega) h]
    have e : (T false).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 1)) =
        (T true).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 1)) := by
      rw [show 24 * (d / 24) + 8 * 1 = 24 * (d / 24) + 8 by omega, (hA false).inp _ hj,
        (hA true).inp _ hj]
    exact r8_of_r64 e (by omega)
  · rw [word 2 (by omega) h]
    have e : (T false).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 2)) =
        (T true).mem.read64 (arrAt p B u + BitVec.ofNat 64 (24 * (d / 24) + 8 * 2)) := by
      rw [show 24 * (d / 24) + 8 * 2 = 24 * (d / 24) + 16 by omega, (hA false).len _ hj,
        (hA true).len _ hj]
    exact r8_of_r64 e (by omega)

/-- `ArrSt` across memory that agrees on the header and the array. -/
theorem ArrSt.congr (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) {m m' : Memory} (h : ArrSt p B u ls m)
    (hm : ∀ a, ((B.toNat + 0x70 ≤ a.toNat ∧ a.toNat < B.toNat + 0x201) ∨
      InBuf (arrAt p B u, 24 * p.iov.length) a) → m'.read8 a = m.read8 a) :
    ArrSt p B u ls m' := by
  have h48 := H.h48
  have hf := arr_fit H hT
  have hdr : ∀ o, 0x70 ≤ o → o + 8 ≤ 0x201 →
      m'.read64 (B + BitVec.ofNat 64 o) = m.read64 (B + BitVec.ofNat 64 o) := fun o h1 h2 =>
    read64_congr (P := fun a => (B.toNat + 0x70 ≤ a.toNat ∧ a.toNat < B.toNat + 0x201) ∨
      InBuf (arrAt p B u, 24 * p.iov.length) a) hm _ (fun i hi => Or.inl (by
        rw [toNat_add_of_q806x _ _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega),
          toNat_add_of_q806x _ _ (by omega)]; omega))
  have hrow : ∀ j o, j < p.iov.length → o + 8 ≤ 24 →
      m'.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + o)) =
        m.read64 (arrAt p B u + BitVec.ofNat 64 (24 * j + o)) := fun j o hj ho =>
    read64_congr (P := fun a => (B.toNat + 0x70 ≤ a.toNat ∧ a.toNat < B.toNat + 0x201) ∨
      InBuf (arrAt p B u, 24 * p.iov.length) a) hm _ (fun i hi => Or.inr (by
        unfold InBuf InRange; dsimp only
        rw [toNat_add_of_q806x _ _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega),
          toNat_add_of_q806x _ _ (by omega)]; omega))
  refine ⟨(hdr 0x70 (by omega) (by omega)).trans h.h70, (hdr 0x78 (by omega) (by omega)).trans h.h78,
    ?_, fun j hj => (hrow j 0 hj (by omega)).trans (by rw [Nat.add_zero]; exact h.out j hj),
    fun j hj => (hrow j 8 hj (by omega)).trans (h.inp j hj),
    fun j hj => (hrow j 16 hj (by omega)).trans (h.len j hj)⟩
  rw [hm _ (Or.inl (by rw [toNat_add_of_q806x _ 0x200 (by omega)]; omega))]
  exact h.h200

/-- The two runs agree outside `mSec` at the call. -/
theorem m_low (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hA : ∀ b, ArrSt p B u ls (T b).mem)
    (hr : ∀ i : BitVec 5, i.toNat < 7 → (T false).regs.read i = (T true).regs.read i)
    (hst : ∀ a, InRange B 16 a → (T false).mem.read8 a = (T true).mem.read8 a) :
    LowEq (mSec p B u) (T false) (T true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hT.low
  refine ⟨fun i hi => ?_, lvlo, fun i h => absurd trivial h, fun h => absurd trivial h, lperm,
    lvm, fun a ha => ?_, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩
  · by_cases h7 : i.toNat < 7
    · exact hr i h7
    · exact lreg i (fun h => hi ⟨by omega, h.symm⟩)
  · by_cases h16 : InRange B 16 a
    · exact hst a h16
    by_cases har : InBuf (arrAt p B u, 24 * p.iov.length) a
    · exact arr_bytes_eq H hT hA har
    · exact lmem a (fun h => ha ⟨h, h16, har⟩)

end

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64}

theorem m_extra_out {a : BitVec 64}
    (h : ∃ x ∈ (glueOpenShape (mP p B u tp)).outs ++
      (glueOpenShape (mP p B u tp)).cells.map cellBuf, InBuf x a) :
    ∃ y ∈ (openvShape p).outs, InBuf y a := by
  obtain ⟨x, hx, hin⟩ := h
  rw [cells'_eq, List.map_nil, List.append_nil] at hx
  obtain ⟨y, hy, hs⟩ := mem_outs' hx
  exact ⟨y, hy, hs.inBuf hin⟩

/-- Frame bytes are not the method's extra footprint. -/
theorem m_notExtra (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {a : BitVec 64}
    (ha : Above B B a) : ¬ mExtra p B u tp a := by
  unfold Above at ha
  obtain ⟨ho, hst, hnc, hnl⟩ := frame_facts hH H (a := a) ha.1 ha.2
  have hni : ¬ InImage a := (H.stkRw false a hst).2
  rintro (h | ⟨e, he, hin⟩ | h | h)
  · exact hni (errStatic_image h)
  · exact hnl ⟨e, (H.A false).2.2.1 e he, hin⟩
  · exact hnc h
  · obtain ⟨y, hy, hin⟩ := m_extra_out h
    exact (orig_facts hH H (mem_all_of_outs hy) hin).2.1 hst

/-- Bytes of the extra block are outside the method's footprint. -/
theorem m_blkKeep (hH : HeapOk prog HInv) (H : Hyp HInv EInv env p s B) {U : State}
    (hsp : U.sp = B) (hn : 16 < p.iov.length)
    (hfr : FreshBlock env.others p.L U.mem (u - 8#64) (24 * p.iov.length + 8)) {a : BitVec 64}
    (ha : InRange (u - 8#64) (24 * p.iov.length + 8) a) :
    ¬ HeapCallFp env (p.L ++ arrLx p u) p.stackLo U (mExtra p B u tp) a := by
  have h48 := H.h48
  obtain ⟨-, -, -, -, hall⟩ := hfr
  obtain ⟨-, hnl, hno, hni⟩ := hall a ha
  rintro (⟨h1, -, -⟩ | h | h | h | h | ⟨e, he, hin⟩ | h | h)
  · exact h1 (inLive_append.2 (Or.inr (inLive_blk hn ha)))
  · exact hni (heapStatic_image h)
  · rw [hsp] at h
    exact hno (H.stkO false a ⟨h.1, by rw [toNat_add_of_q806x _ 0x270 (by omega)]; have := h.2; omega⟩)
  · exact hni (errno_image h)
  · exact hni (errStatic_image h)
  · exact hnl ⟨e, (H.A false).2.2.1 e he, hin⟩
  · exact hnl (obj_facts hH H h).1
  · obtain ⟨y, hy, hin⟩ := m_extra_out h
    rcases (orig_facts hH H (mem_all_of_outs hy) hin).2.2.2 with h | h
    · exact hno h
    · exact hnl h

/-- The secrets after the method lie in `CS`. -/
theorem m_sub (H : Hyp HInv EInv env p s B) {U : State} (hsp : U.sp = B) :
    Secrets.Sub (apiSecOut (mP p B u tp) (glueOpenShape (mP p B u tp)) (fun _ => False) U)
      (CS p (B + 0x270#64)) := by
  have h48 := H.h48
  refine mSec_sub (fun a h => ?_)
  rcases h with h | h | h | h
  · obtain ⟨x, hx, hin⟩ := h
    obtain ⟨y, hy, hs⟩ := mem_outs' hx
    exact Or.inr (Or.inl ⟨y, hy, hs.inBuf hin⟩)
  · rw [hsp, show (mP p B u tp).stackLo = p.stackLo from rfl] at h
    refine Or.inr (Or.inr (Or.inl ?_))
    unfold stackBelow at h ⊢; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact h.elim

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH7
/-!
# q798 `EVP_AEAD_CTX_openv`: the arguments of the method call (0x1005c74-0x1005cac)

```
1005c74 ldrb w8, [sp, #0x28]; tbz w8, #0, 1005d18   ; has = 1
1005c7c ldp x10, x9, [sp, #0x70]; mov x0, x28; ldr x8, [x28]; ldrb w11, [sp, #0x200]
1005c8c mov x3, x23; ldp x5, x6, [sp, #0x18]; mov x4, x22; ldr x8, [x8, #0x30]
1005c9c cmp x9, #0; stp x25, x26, [sp]; csel x1, x27, x10, eq; csel x2, x11, x9, eq
1005cac blr x8
```
`call_args`: from `V` to the state at the method's entry, in `J`, with the arguments in place.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

set_option maxHeartbeats 16000000 in
theorem call_args {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {V : Bool → State}
    (hV : J HInv EInv env p s B ([], p.Q) (arrLx p u) V) (hR : RB p V)
    (hpc : ∀ b, (V b).pc = 0x1005c74#64) (h27 : ∀ b, (V b).regs.read 27#5 = B + 0x80#64)
    (h28 : ∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8)
    (hA : ∀ b, ArrSt p B u (clampOf p) (V b).mem)
    (h18 : ∀ b, (V b).mem.read64 (B + 0x18#64) = tp)
    (h20 : ∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen)
    (hcont : ∀ U : Bool → State, J HInv EInv env p s B ([], p.Q) (arrLx p u) U →
      (∀ b, (U b).pc = glueOpenAddr p.ae) → (∀ b, (U b).regs.read 30#5 = 0x1005cb0#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (V b).regs.read i) →
      (∀ b, (U b).regs.read 0#5 = p.q) → (∀ b, (U b).regs.read 1#5 = arrAt p B u) →
      (∀ b, (U b).regs.read 2#5 = len64 p.iov.length) → (∀ b, (U b).regs.read 3#5 = p.nonce.1) →
      (∀ b, (U b).regs.read 4#5 = len64 p.nonce.2) → (∀ b, (U b).regs.read 5#5 = tp) →
      (∀ b, (U b).regs.read 6#5 = BitVec.ofNat 64 p.tagLen) →
      (∀ b, (U b).mem = ((V b).mem.write64 B p.advAt).write64 (B + 8#64) (len64 p.adv.length)) →
      Reach k s U Q) :
    Reach k s V Q := by
  have hal := H.al
  have h48 := H.h48
  have hlo := H.lo
  have hloB : p.stackLo.toNat ≤ B.toNat := by omega
  -- ldrb w8, [sp, #0x28]
  refine jLdr hH hErr H hV 0x1005c74#64 0x4c74 .W32 .B8 8#5 (.Offset .sp 0x28#64) (B + 0x28#64)
    (fun _ => 1#64) (by rfl) rfl (by omega) (by omega) rfl (by decide) hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV.sp b) hal 0x28#64)
    (fun b => ea_sp (hV.sp b) 0x28#64) (fun b => hV.rwF H b 0x28 1 (by omega))
    (fun b => ldrb_valX _ _ 1 (by rw [h28 b]; rfl)) ?_
  intro U1 hU1 vU1 fU1 pU1 rU1 mU1
  -- tbz w8, #0 (not taken)
  refine jGen hH hErr H hU1 0x1005c78#64 0x4c78 (.tbz .W32 false (.gpr 8#5) 0 0xa0#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U1 b).regs) (fun b => (U1 b).pstate) 0x1005c7c#64
    (fun b => by rw [exec_tbz_1 _ _ _ rfl (by rw [rU1 b, rd_same]), pU1 b]; rfl)
    (hU1.x30 H) (fun b => rfl) ?_
  intro U2 hU2 vU2 pU2 rU2 fU2 mU2
  -- ldp x10, x9, [sp, #0x70]
  have e78 : B + 0x70#64 + 8#64 = B + 0x78#64 := by rw [BitVec.add_assoc]; rfl
  refine jLdp hH hErr H hU2 0x1005c7c#64 0x4c7c 10#5 9#5 (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun _ => if 16 < p.iov.length then u else 0#64)
    (fun _ => if 16 < p.iov.length then len64 p.iov.length else 0#64)
    (by rfl) rfl (by omega) (by omega) rfl rfl (by decide) (by decide) pU2
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hU2.sp b) hal 0x70#64)
    (fun b => ea_sp (hU2.sp b) 0x70#64) (fun b => J.rwF H hU2 b 0x70 8 (by omega))
    (fun b => by rw [e78]; exact J.rwF H hU2 b 0x78 8 (by omega))
    (fun b => by rw [mU2 b, mU1 b]; exact (hA b).h70)
    (fun b => by rw [e78, mU2 b, mU1 b]; exact (hA b).h78) ?_
  intro U3 hU3 vU3 fU3 pU3 rU3 mU3
  -- mov x0, x28
  refine jR hH hErr H hU3 0x1005c80#64 0x4c80 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 28#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU3
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U3 b).regs.write 0#5 ((U3 b).regs.read 28#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 0#5 by decide)]; exact hU3.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U4 hU4 vU4 fU4 pU4 rU4 mU4
  have q4 : ∀ b, (U4 b).regs.read 28#5 = p.q := fun b => by
    rw [rU4 b, rd_ne _ _ _ _ (by decide), rU3 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rU2 b, rU1 b, rd_ne _ _ _ _ (by decide), hR.r28 b]
  -- ldr x8, [x28]
  refine jLdr hH hErr H hU4 0x1005c84#64 0x4c84 .W64 .X64 8#5 (.Offset (.gpr 28#5) 0#64) p.q
    (fun _ => aeadAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl (by decide)
    (fun b => by rw [pU4 b]; rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), q4 b, BitVec.add_zero])
    (fun b => by
      have := hU4.ctxRw hH H b (o := 0) (n := 8) (by unfold ctxSize; omega)
      rwa [show p.q + BitVec.ofNat 64 0 = p.q from BitVec.add_zero _] at this)
    (fun b => by simp only [ldVal, Mem.readSized]; exact hU4.ctx64 H b) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  -- ldrb w11, [sp, #0x200]
  refine jLdr hH hErr H hU5 0x1005c88#64 0x4c88 .W32 .B8 11#5 (.Offset .sp 0x200#64) (B + 0x200#64)
    (fun _ => if 16 < p.iov.length then 0#64 else BitVec.ofNat 64 p.iov.length)
    (by rfl) rfl (by omega) (by omega) rfl (by decide) (fun b => by rw [pU5 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hU5.sp b) hal 0x200#64)
    (fun b => ea_sp (hU5.sp b) 0x200#64) (fun b => J.rwF H hU5 b 0x200 1 (by omega)) (fun b => ?_) ?_
  · rw [mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn]; exact ldrb_valX _ _ 0 (by rw [(hA b).h200, if_pos hn]; rfl)
    · rw [if_neg hn]
      exact ldrb_valX _ _ _ (by
        rw [(hA b).h200, if_neg hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  intro U6 hU6 vU6 fU6 pU6 rU6 mU6
  -- mov x3, x23
  refine jR hH hErr H hU6 0x1005c8c#64 0x4c8c (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 23#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU6
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U6 b).regs.write 3#5 ((U6 b).regs.read 23#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 3#5 by decide)]; exact hU6.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U7 hU7 vU7 fU7 pU7 rU7 mU7
  -- ldp x5, x6, [sp, #0x18]
  have e18 : B + 0x18#64 + 8#64 = B + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  refine jLdp hH hErr H hU7 0x1005c90#64 0x4c90 5#5 6#5 (.Offset .sp 0x18#64) (B + 0x18#64)
    (fun _ => tp) (fun _ => BitVec.ofNat 64 p.tagLen)
    (by rfl) rfl (by omega) (by omega) rfl rfl (by decide) (by decide) pU7
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hU7.sp b) hal 0x18#64)
    (fun b => ea_sp (hU7.sp b) 0x18#64) (fun b => J.rwF H hU7 b 0x18 8 (by omega))
    (fun b => by rw [e18]; exact J.rwF H hU7 b 0x20 8 (by omega))
    (fun b => by rw [mU7 b, mU6 b, mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]; exact h18 b)
    (fun b => by rw [e18, mU7 b, mU6 b, mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]; exact h20 b) ?_
  intro U8 hU8 vU8 fU8 pU8 rU8 mU8
  -- mov x4, x22
  refine jR hH hErr H hU8 0x1005c94#64 0x4c94 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 22#5) .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU8
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U8 b).regs.write 4#5 ((U8 b).regs.read 22#5)) (fun b => exec_movr0_q806x _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 4#5 by decide)]; exact hU8.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U9 hU9 vU9 fU9 pU9 rU9 mU9
  have a9 : ∀ b, (U9 b).regs.read 8#5 = aeadAddr p.ae := fun b => by
    rw [rU9 b, rd_ne _ _ _ _ (by decide), rU8 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rU7 b, rd_ne _ _ _ _ (by decide), rU6 b,
      rd_ne _ _ _ _ (by decide), rU5 b, rd_same]
  -- ldr x8, [x8, #0x30]
  obtain ⟨si, hsi, hsa, hsv⟩ := Q798.Openvd.openv_slot p.ae
  refine jLdrR hH hErr H hU9 0x1005c98#64 0x4c98 .W64 .X64 8#5 (.Offset (.gpr 8#5) 0x30#64)
    (aeadAddr p.ae + 0x30#64) (fun _ => glueOpenAddr p.ae) (by rfl) rfl (by omega) (by omega) rfl
    (by decide) pU9 (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by rw [ea_reg (by rfl), a9 b]) (fun b => by rw [hsa]; exact rodata_canRead (hU9.il b) si 8 hsi)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [hsa, rodata_read64 (hU9.il b) si hsi, hsv]) ?_
  intro U10 hU10 vU10 fU10 pU10 rU10 mU10
  -- cmp x9, #0
  refine jGen hH hErr H hU10 0x1005c9c#64 0x4c9c (.addSubImm .W64 .SUBS .xzr (.gpr 9#5) 0x000#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU10
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U10 b).regs)
    (fun b => (AddWithCarry64 ((U10 b).regs.read 9#5) (~~~((0x000#12).zeroExtend 64)) true).snd)
    0x1005ca0#64 (fun b => by rw [exec_cmpi _ _ _ rfl, pU10 b]; rfl) (hU10.x30 H) (fun b => rfl) ?_
  intro U11 hU11 vU11 pU11 rU11 fU11 mU11
  -- stp x25, x26, [sp]
  have k11 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (U11 b).regs.read i = (V b).regs.read i := fun b i h1 h2 => by
    have n : ∀ j : BitVec 5, j.toNat < 19 → i ≠ j := fun j hj e => by subst e; omega
    rw [rU11 b, rU10 b, rd_ne _ _ _ _ (n 8#5 (by decide)), rU9 b, rd_ne _ _ _ _ (n 4#5 (by decide)),
      rU8 b, rd_ne _ _ _ _ (n 6#5 (by decide)), rd_ne _ _ _ _ (n 5#5 (by decide)), rU7 b,
      rd_ne _ _ _ _ (n 3#5 (by decide)), rU6 b, rd_ne _ _ _ _ (n 11#5 (by decide)), rU5 b,
      rd_ne _ _ _ _ (n 8#5 (by decide)), rU4 b, rd_ne _ _ _ _ (n 0#5 (by decide)), rU3 b,
      rd_ne _ _ _ _ (n 9#5 (by decide)), rd_ne _ _ _ _ (n 10#5 (by decide)), rU2 b, rU1 b,
      rd_ne _ _ _ _ (n 8#5 (by decide))]
  refine jStpS hH hErr H hU11 hloB 0x1005ca0#64 0x4ca0 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0#64) B
    (fun _ => p.advAt) (fun _ => len64 p.adv.length)
    (by rfl) rfl (by omega) (by omega) pU11 (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hU11.sp b) hal 0#64)
    (fun b => (ea_sp (hU11.sp b) 0#64).trans (by rw [BitVec.add_zero])) (Nat.le_refl _) (by omega)
    (fun b => by simp only [CpuState.readReg64]; rw [k11 b _ (by decide) (by decide), hR.r25 b]; rfl)
    (fun b => by simp only [CpuState.readReg64]; rw [k11 b _ (by decide) (by decide), hR.r26 b]; rfl) ?_
  intro U12 hU12 vU12 fU12 pU12 rU12 mU12
  -- the flags of `cmp x9, #0`
  have hlen0 : 16 < p.iov.length → len64 p.iov.length ≠ 0#64 := fun hn h => by
    have := congrArg BitVec.toNat h
    have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
    simp [len64] at this; omega
  have x9v : ∀ b, (U10 b).regs.read 9#5 = if 16 < p.iov.length then len64 p.iov.length else 0#64 :=
    fun b => by
      rw [rU10 b, rd_ne _ _ _ _ (by decide), rU9 b, rd_ne _ _ _ _ (by decide), rU8 b,
        rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rU7 b, rd_ne _ _ _ _ (by decide),
        rU6 b, rd_ne _ _ _ _ (by decide), rU5 b, rd_ne _ _ _ _ (by decide), rU4 b,
        rd_ne _ _ _ _ (by decide), rU3 b, rd_same]
  have eqf : ∀ b, ConditionHolds .EQ (U12 b).pstate = decide (¬ 16 < p.iov.length) := fun b => by
    rw [fU12 b, fU11 b, cond_eqX, x9v b, show (0x000#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl]
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn, decide_eq_false (hlen0 hn), decide_eq_false (not_not.2 hn)]
    · rw [if_neg hn, decide_eq_true rfl, decide_eq_true hn]
  -- csel x1, x27, x10, eq
  refine jR hH hErr H hU12 0x1005ca4#64 0x4ca4 (.condSelect .W64 .CSEL (.gpr 1#5) (.gpr 27#5) (.gpr 10#5) .EQ)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU12 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U12 b).regs.write 1#5 (if ConditionHolds .EQ (U12 b).pstate then (U12 b).regs.read 27#5
        else (U12 b).regs.read 10#5)) (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 1#5 by decide)]; exact hU12.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U13 hU13 vU13 fU13 pU13 rU13 mU13
  -- csel x2, x11, x9, eq
  refine jR hH hErr H hU13 0x1005ca8#64 0x4ca8 (.condSelect .W64 .CSEL (.gpr 2#5) (.gpr 11#5) (.gpr 9#5) .EQ)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU13 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U13 b).regs.write 2#5 (if ConditionHolds .EQ (U13 b).pstate then (U13 b).regs.read 11#5
        else (U13 b).regs.read 9#5)) (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 2#5 by decide)]; exact hU13.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U14 hU14 vU14 fU14 pU14 rU14 mU14
  have a14 : ∀ b, (U14 b).regs.read 8#5 = glueOpenAddr p.ae := fun b => by
    rw [rU14 b, rd_ne _ _ _ _ (by decide), rU13 b, rd_ne _ _ _ _ (by decide), rU12 b, rU11 b,
      rU10 b, rd_same]
  -- blr x8
  refine jGen hH hErr H hU14 0x1005cac#64 0x4cac (.blr (.gpr 8#5))
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU14 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U14 b).regs.write 30#5 0x1005cb0#64) (fun b => (U14 b).pstate) (glueOpenAddr p.ae)
    (fun b => by rw [exec_blr' _ _ rfl, pU14 b, a14 b]; rfl)
    (by rw [rd_same, rd_same]) (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U hU vU pU rU fU mU
  -- the registers at the call
  have r14 : ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 2#5 →
      (U14 b).regs.read i = (U11 b).regs.read i := fun b i n1 n2 => by
    rw [rU14 b, rd_ne _ _ _ _ n2, rU13 b, rd_ne _ _ _ _ n1, rU12 b]
  have rk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (V b).regs.read i :=
    fun b i h1 h2 => by
      rw [rU b, rd_ne _ _ _ _ (by rintro rfl; simp at h2), r14 b i (by rintro rfl; simp at h1)
        (by rintro rfl; simp at h1), k11 b i h1 h2]
  have rd11 : ∀ b (i : BitVec 5), i ≠ 1#5 → i ≠ 2#5 → i ≠ 30#5 →
      (U b).regs.read i = (U11 b).regs.read i := fun b i n1 n2 n30 => by
    rw [rU b, rd_ne _ _ _ _ n30, r14 b i n1 n2]
  have m11 : ∀ b, (U11 b).mem = (V b).mem := fun b => by
    rw [mU11 b, mU10 b, mU9 b, mU8 b, mU7 b, mU6 b, mU5 b, mU4 b, mU3 b, mU2 b, mU1 b]
  refine hcont U hU (fun b => pU b) (fun b => by rw [rU b, rd_same]) rk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b
    rw [rd11 b _ (by decide) (by decide) (by decide), rU11 b, rU10 b, rd_ne _ _ _ _ (by decide),
      rU9 b, rd_ne _ _ _ _ (by decide), rU8 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
      rU7 b, rd_ne _ _ _ _ (by decide), rU6 b, rd_ne _ _ _ _ (by decide), rU5 b,
      rd_ne _ _ _ _ (by decide), rU4 b, rd_same, rU3 b, rd_ne _ _ _ _ (by decide),
      rd_ne _ _ _ _ (by decide), rU2 b, rU1 b, rd_ne _ _ _ _ (by decide), hR.r28 b]
  · intro b
    simp (config := { decide := true }) only [rU b, rU14 b, rU13 b, fU13 b, rd_write_q806x, ↓reduceIte]
    rw [eqf b]
    simp (config := { decide := true }) only [rU12 b, rU11 b, rU10 b, rU9 b, rU8 b, rU7 b, rU6 b,
      rU5 b, rU4 b, rU3 b, rU2 b, rU1 b, rd_write_q806x, ↓reduceIte]
    rw [h27 b]
    unfold arrAt
    by_cases hn : 16 < p.iov.length
    · simp [hn]
    · simp [hn]
  · intro b
    simp (config := { decide := true }) only [rU b, rU14 b, rU13 b, fU13 b, rd_write_q806x, ↓reduceIte]
    rw [eqf b]
    simp (config := { decide := true }) only [rU12 b, rU11 b, rU10 b, rU9 b, rU8 b, rU7 b, rU6 b,
      rU5 b, rU4 b, rU3 b, rU2 b, rU1 b, rd_write_q806x, ↓reduceIte]
    by_cases hn : 16 < p.iov.length
    · simp [hn]
    · simp [hn]; rfl
  · intro b
    rw [rd11 b _ (by decide) (by decide) (by decide), rU11 b, rU10 b, rd_ne _ _ _ _ (by decide),
      rU9 b, rd_ne _ _ _ _ (by decide), rU8 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
      rU7 b, rd_same, rU6 b, rd_ne _ _ _ _ (by decide), rU5 b, rd_ne _ _ _ _ (by decide), rU4 b,
      rd_ne _ _ _ _ (by decide), rU3 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
      rU2 b, rU1 b, rd_ne _ _ _ _ (by decide), hR.r23 b]
  · intro b
    rw [rd11 b _ (by decide) (by decide) (by decide), rU11 b, rU10 b, rd_ne _ _ _ _ (by decide),
      rU9 b, rd_same, rU8 b, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
      rU7 b, rd_ne _ _ _ _ (by decide), rU6 b, rd_ne _ _ _ _ (by decide), rU5 b,
      rd_ne _ _ _ _ (by decide), rU4 b, rd_ne _ _ _ _ (by decide), rU3 b,
      rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rU2 b, rU1 b,
      rd_ne _ _ _ _ (by decide), hR.r22 b]
  · intro b
    rw [rd11 b _ (by decide) (by decide) (by decide), rU11 b, rU10 b, rd_ne _ _ _ _ (by decide),
      rU9 b, rd_ne _ _ _ _ (by decide), rU8 b, rd_ne _ _ _ _ (by decide), rd_same]
  · intro b
    rw [rd11 b _ (by decide) (by decide) (by decide), rU11 b, rU10 b, rd_ne _ _ _ _ (by decide),
      rU9 b, rd_ne _ _ _ _ (by decide), rU8 b, rd_same]
  · intro b
    rw [mU b, mU14 b, mU13 b, mU12 b, m11 b]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH8
/-!
# q798 `EVP_AEAD_CTX_openv`: the method call through `GlueOpenOk` (0x1005cac)

`meth_good`: from `V` at 0x1005c74, the call of `aead->openv_detached` on `mP p B u tp` (the
copied iovecs with the clamped lengths, the tag cut off), back at 0x1005cb0 in `J` with the
verdict in `w0`, the callee-saved registers, the array and the block's size prefix kept.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (inRange16 read8_write64_cong)

theorem site_good (ae : Aead) : (0x1005cb0#64 : BitVec 64) ∈ returnSites (glueOpenAddr ae) := by
  cases ae <;> decide +kernel

set_option maxHeartbeats 16000000 in
theorem meth_good {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hle : p.tagLen ≤ (lensOf p).sum) {V : Bool → State}
    (hV : J HInv EInv env p s B ([], p.Q) (arrLx p u) V) (hR : RB p V)
    (hpc : ∀ b, (V b).pc = 0x1005c74#64) (h27 : ∀ b, (V b).regs.read 27#5 = B + 0x80#64)
    (h28 : ∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8)
    (hA : ∀ b, ArrSt p B u (clampOf p) (V b).mem)
    (h18 : ∀ b, (V b).mem.read64 (B + 0x18#64) = tp)
    (h20 : ∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) (htl : TagLoc p B tp)
    (htag : ∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p))
    (hpfx : 16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s V)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true)
    (hcont : ∀ (T : Bool → State) (w : Live × List (BitVec 32)),
      J HInv EInv env p s B w (arrLx p u) T → RB p T → (∀ b, (T b).pc = 0x1005cb0#64) →
      (∀ b, (T b).regs.read 27#5 = B + 0x80#64) → (∀ b, retInt (T b) = boolInt p.ok) →
      (∀ b, ArrSt p B u (clampOf p) (T b).mem) →
      (16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length) →
      Reach k s T Q) :
    Reach k s V Q := by
  have hal := H.al
  have h48 := H.h48
  have hlo := H.lo
  have hloB : p.stackLo.toNat ≤ B.toNat := by omega
  have hB16 : B.toNat + 16 < 2 ^ 64 := by omega
  refine call_args hH hErr H hV hR hpc h27 h28 hA h18 h20
    fun U hU pU x30 rk r0 r1 r2 r3 r4 r5 r6 mU => ?_
  -- memory at the call
  have kU : ∀ b a, ¬ InRange B 16 a → (U b).mem.read8 a = (V b).mem.read8 a := by
    intro b a ha
    unfold InRange at ha
    rw [mU b, w64_notin _ _ _ _ (by rw [toNat_add_of_q806x _ 8 (by omega)]; omega)
        (by unfold InRange; rw [toNat_add_of_q806x _ 8 (by omega)]; omega),
      w64_notin _ _ _ _ (by omega) (by unfold InRange; omega)]
  have notB16 : ∀ a, B.toNat + 16 ≤ a.toNat → ¬ InRange B 16 a := fun a h h' => by
    unfold InRange at h'; omega
  have insNot : ∀ a, InsA p a → ¬ InRange B 16 a := by
    rintro a ⟨x, hx, hin⟩ h16
    have := (orig_facts hH H (mem_all_of_ins hx) hin).2.1
    exact this (H.frame (by unfold InRange at h16 ⊢; omega))
  have a08 : Apart B 8 (B + 8#64) 8 :=
    apart_of_lt (by omega) (by rw [toNat_add_of_q806x _ _ (by omega)]; omega)
      (Or.inl (by rw [toNat_add_of_q806x _ _ (by omega)]; omega))
  have hst0 : ∀ b, (U b).mem.read64 B = p.advAt := fun b => by
    rw [mU b, read64_write64_apart _ _ _ _ a08, read64_write64_same]
  have hst1 : ∀ b, (U b).mem.read64 (B + 8#64) = len64 p.adv.length := fun b => by
    rw [mU b, read64_write64_same]
  have hAU : ∀ b, ArrSt p B u (clampOf p) (U b).mem := fun b =>
    ArrSt.congr H hU (hA b) (fun a ha => kU b a (by
      rcases ha with h | h
      · exact notB16 a (by omega)
      · exact (arr_bufs hH H hU h).2.2.1))
  have htagU : ∀ b, readBytes (U b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p) := by
    intro b
    rw [← htag b]
    have tl := tag_lt48 H htl
    refine Q791.Ctx.readBytes_congr (P := fun a => ¬ InRange B 16 a) (kU b) _ _ (fun j hj => ?_)
    have hin : InBuf (tp, p.tagLen) (tp + BitVec.ofNat 64 j) := by
      unfold InBuf InRange; dsimp only; rw [toNat_add_of_q806x _ _ (by omega)]; omega
    rcases tag_facts H htl hin with ⟨h1, -⟩ | ⟨y, hy, hya, hyi⟩
    · exact notB16 _ (by omega)
    · exact insNot _ ⟨y, hyi, hya⟩
  have hikU : ∀ b a, InsA p a → (U b).mem.read8 a = (s b).mem.read8 a := fun b a ha =>
    (kU b a (insNot a ha)).trans (hik b a ha)
  -- the secrets at the call
  have hlowU : LowEq (mSec p B u) (U false) (U true) := by
    refine m_low H hU hAU (fun i hi => ?_) (fun a ha => ?_)
    · have e : i = BitVec.ofNat 5 i.toNat := by simp
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨
          i.toNat = 5 ∨ i.toNat = 6) with h | h | h | h | h | h | h <;> rw [h] at e <;> subst e
      · rw [r0, r0]
      · rw [r1, r1]
      · rw [r2, r2]
      · rw [r3, r3]
      · rw [r4, r4]
      · rw [r5, r5]
      · rw [r6, r6]
    · rw [mU false, mU true]
      rcases inRange16 hB16 ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · apply read8_write64_cong
        intro hne
        apply read8_write64_cong
        intro hne'
        exact absurd rfl (hne' i hi)
      · apply read8_write64_cong
        intro hne
        exact absurd rfl (hne i hi)
  have hgU := hU.good
  refine reach_call (hO env p.ae) (mP p B u tp) pU (fun b => (hgU b).2.1) hU.il (fun b => ?_)
    (fun b => ⟨hU.envOk H b, (hgU b).2.2, by rw [hU.sp b]; exact hal,
      by show (U b).regs.read 30#5 ∈ _; rw [x30 b]; exact site_good p.ae,
      m_pre hH H hU b htl (r0 b) (r1 b) (r2 b) (r3 b) (r4 b) (r5 b) (r6 b) (hst0 b) (hst1 b)
        (hAU b) (htagU b) (hikU b) hle hs1 hs2⟩)
    hlowU (fun b => by rw [hU.sp b, H.sp b, toNat_add_of_q806x _ _ (by omega)]; omega)
    (fun b w s' h => h.1.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [pU b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, x30 b] at h
      revert h; cases p.ae <;> decide
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  -- after the method
  have hpost := fun b => (hpT b).2.2.1
  have habi := fun b => (hpost b).1.1
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.sp b, H.sp b, toNat_add_of_q806x _ _ (by omega)]; omega
  have hJ : J HInv EInv env p s B w (arrLx p u) T :=
    J.afterHeap H hU habi hilT (fun b => (hpT b).2.1) (fun b => (hpost b).1.2.1)
      (fun a ha => m_notExtra hH H (by
        unfold Above; unfold InRange at ha; rw [toNat_add_of_q806x _ _ (by omega)] at ha; omega))
      (fun b => accX_meth hH (H.A b) H.obj (p' := mP p B u tp) rfl rfl rfl rfl rfl rfl rfl rfl
        (fun a h => by
          obtain ⟨y, hy, hin⟩ := m_extra_out h
          exact ⟨y, List.mem_append_left _ hy, hin⟩)
        (hU.acc b) (hspU b) (hpost b) (hpT b).1 (hpT b).2.2.2.1)
      hlT (m_sub H (hU.sp false))
  have keepF : ∀ b a, Above B B a → (T b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    ((hpost b).1.2.1 a (notFp_above H hloB (hU.sp b) ha (m_notExtra hH H ha))).2.2
  have keepK : ∀ b a, 16 < p.iov.length → InRange (u - 8#64) (24 * p.iov.length + 8) a →
      (T b).mem.read8 a = (U b).mem.read8 a := fun b a hn ha =>
    ((hpost b).1.2.1 a (m_blkKeep hH H (hU.sp b) hn (hU.fresh hn b) ha)).2.2
  refine hcont T w hJ (RB.congr hR (fun b i h1 h2 => ((habi b).2.2.2.1 i h1 h2).trans (rk b i h1 h2)))
    (fun b => ((habi b).2.1).trans (x30 b))
    (fun b => (((habi b).2.2.2.1 _ (by decide) (by decide)).trans
      (rk b _ (by decide) (by decide))).trans (h27 b))
    (fun b => (hpT b).2.2.2.2) (fun b => ?_) (fun hn b => ?_)
  · refine ArrSt.congr H hJ (hAU b) (fun a ha => ?_)
    rcases ha with h | h
    · exact keepF b a (by unfold Above; omega)
    · have hf := arr_fit H hU
      unfold InBuf InRange at h; dsimp only at h
      rcases arr_cases H hU h with ⟨hn, hb⟩ | ⟨-, h1, h2⟩
      · exact keepK b a hn (hb b).1
      · exact keepF b a (by unfold Above; omega)
  · obtain ⟨hb1, hb2, -⟩ := blk_nat (hU.fresh hn b)
    have hin : ∀ i, i < 8 → InRange (u - 8#64) (24 * p.iov.length + 8) (u - 8#64 + BitVec.ofNat 64 i) :=
      fun i hi => by unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
    rw [readLe_congr' 8 (u - 8#64) (fun i hi => keepK b _ hn (hin i hi)),
      readLe_congr' 8 (u - 8#64) (fun i hi => kU b _ (fun h16 => ?_))]
    · exact hpfx hn b
    · obtain ⟨-, -, -, -, hall⟩ := hU.fresh hn b
      have hno := (hall _ (hin i hi)).2.2.1
      unfold InRange at h16
      exact hno (frame_facts hH H (a := u - 8#64 + BitVec.ofNat 64 i) (by omega) (by omega)).1

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH9
/-!
# q798 `EVP_AEAD_CTX_openv`: the sum of the shortened lengths (0x1005cdc-0x1005ce8)

```
1005cdc ldr x11, [x10], #0x18; subs x9, x9, #0x18; add x8, x11, x8; b.ne 1005cdc
```
(ported from `Q789.SealErr2.sum_loop_aux`.)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2

theorem pc_backX : (0x1005cdc#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff4#64 : BitVec 64)
    = 0x1005cdc#64 := by decide

/-- The loop, by induction on the number `m` of entries left. -/
theorem sumX_aux {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64)
    (hra : ∀ b (x : BitVec 64), 0x1005a84 ≤ x.toNat → x.toNat < 0x1006200 → x ≠ (s₀ b).regs.read 30) :
    ∀ (m d : Nat) (S : Bool → State), d + m = lens.length → 0 < m → Good S →
    (∀ b, (S b).pc = 0x1005cdc#64) →
    (∀ b, (S b).regs.read 8#5 = BitVec.ofNat 64 (lens.take d).sum) →
    (∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * m)) →
    (∀ b, (S b).regs.read 10#5 = at_ + BitVec.ofNat 64 (24 * d + 16)) →
    (∀ b j (h : j < lens.length), (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h)) →
    (∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1005cec#64 }) Q) →
    Reach k s₀ S Q := by
  intro m
  induction m with
  | zero => intro d S _ h; omega
  | succ m ih =>
  intro d S hdm _ hg hpc hx8 hx9 hx10 hmem hcont
  have hd : d < lens.length := by omega
  -- ldr x11, [x10], #24
  refine step 0x1005cdc#64 0x4cdc (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 10#5) 0x18#64))
    [.memRead (at_ + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (lens[d]'hd)),
      pc := 0x1005cdc#64 + 4#64 })
    (by rfl) rfl (by decide) (by decide) (by simp) hg hpc (fun b => hra b _ (by decide) (by decide))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hx10 b]; exact (hmem b d hd).1), hx10 b,
      (hmem b d hd).2, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hg b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hx10 b]) (hmem b d hd).1
  -- subs x9, x9, #0x18
  refine stepA_q806x 0x1005ce0#64 0x4ce0 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl) (fun b => hra b _ (by decide) (by decide))
    (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x8, x11, x8
  refine stepA_q806x 0x1005ce4#64 0x4ce4 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 11#5 + t.regs.read 8#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hra b _ (by decide) (by decide)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- the flags: `x9` was `24 (m + 1)`
  have e9 : ∀ b, (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 = BitVec.ofNat 64 (24 * (m + 1)) := by
    intro b; rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx9 b]
  have hz := ne_flag m (by omega)
  have e8 : ∀ b, (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 11#5 +
      (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 8#5 = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
    intro b
    rw [rd_same, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx8 b, ofNat_sum_take]
  have r89 : ∀ (r : RegFile) (v : BitVec 64), (r.write 9#5 v).read 11#5 + (r.write 9#5 v).read 8#5
      = r.read 11#5 + r.read 8#5 := fun r v => by
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]
  by_cases hm : m = 0
  · subst hm
    refine stepA_q806x 0x1005ce8#64 0x4ce8 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hra b _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_neg (by decide)]
    refine hcont _ _ (fun b i h8 h9 h10 h11 => ?_) (fun b => ?_)
    · dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]
    · dsimp only
      rw [rd_same, r89, e8 b, show d + 1 = lens.length by omega, List.take_length]
  · refine stepA_q806x 0x1005ce8#64 0x4ce8 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff4#64 })
      (by rfl) rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hra b _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_pos (decide_eq_true hm)]
    refine ih (d + 1) _ (by omega) (by omega) hg (fun b => pc_backX) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) hmem (fun R ps hR h8 => hcont R ps (fun b i h8 h9 h10 h11 => ?_) h8)
    · dsimp only
      rw [rd_same, r89, e8 b]
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_same, e9 b]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, nfk]
      congr 2
    · rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH10
/-!
# q798 `EVP_AEAD_CTX_openv`: after the method (0x1005cb0-0x1005cf8, 0x1005d34)

```
1005cb0 cbz w0, 1005d34
1005cb4 ldp x10, x8, [sp, #0x70]; ldrb w9, [sp, #0x200]; cmp x8, #0
1005cc0 csel x9, x9, x8, eq; csel x10, x27, x10, eq; mov x8, xzr; cbz x9, 1005cec
1005cd0 add x9, x9, x9, lsl #1; add x10, x10, #0x10; lsl x9, x9, #3
1005cdc ...                        ; the sum of the shortened lengths
1005cec str x8, [x19]              ; *out_total_bytes
1005cf0 mov w23, #1; mov w22, #1; b 1005d3c
1005d34 mov w23, wzr; mov w22, wzr
```
then `free_end`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u : BitVec 64} {w : Live × List (BitVec 32)}

set_option maxHeartbeats 8000000 in
/-- 0x1005cb0 on failure: `w22 = w23 = 0`, then `free_end`. -/
theorem post_fail (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hR : RB p T) (hpc : ∀ b, (T b).pc = 0x1005cb0#64)
    (hok : p.ok = false) (hret : ∀ b, retInt (T b) = boolInt p.ok)
    (hA : ∀ b, ArrSt p B u (clampOf p) (T b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have x0 : ∀ b, ((T b).regs.read 0#5).setWidth 32 = 0#32 := fun b => by
    have := hret b; rw [hok] at this; exact this
  refine jGen hH hErr H hT 0x1005cb0#64 0x4cb0 (.cbz .W32 false (.gpr 0#5) 0x84#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs) (fun b => (T b).pstate) 0x1005d34#64
    (fun b => by rw [exec_cbz32X _ _ _ rfl, if_pos (x0 b), hpc b]; rfl)
    (hT.x30 H) (fun b => rfl) ?_
  intro U1 hU1 vU1 pU1 rU1 fU1 mU1
  -- mov w23, wzr
  refine jR hH hErr H hU1 0x1005d34#64 0x4d34 (.logicalShift .W32 .ORR (.gpr 23#5) .xzr .xzr .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU1
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U1 b).regs.write 23#5 0#64) (fun b => exec_movwzr _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 23#5 by decide)]; exact hU1.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  -- mov w22, wzr
  refine jR hH hErr H hU2 0x1005d38#64 0x4d38 (.logicalShift .W32 .ORR (.gpr 22#5) .xzr .xzr .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU2 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U2 b).regs.write 22#5 0#64) (fun b => exec_movwzr _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hU2.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U3 hU3 vU3 fU3 pU3 rU3 mU3
  have m3 : ∀ b, (U3 b).mem = (T b).mem := fun b => by rw [mU3 b, mU2 b, mU1 b]
  have r3 : ∀ b (i : BitVec 5), i ≠ 22#5 → i ≠ 23#5 → (U3 b).regs.read i = (T b).regs.read i :=
    fun b i n22 n23 => by rw [rU3 b, rd_ne _ _ _ _ n22, rU2 b, rd_ne _ _ _ _ n23, rU1 b]
  exact free_end hH hErr hM hOs H hU3 (fun b => by rw [pU3 b]; rfl)
    (fun b => by rw [m3 b]; exact (hA b).h70) (fun hn b => by rw [m3 b]; exact hpfx hn b)
    (fun b => (r3 b _ (by decide) (by decide)).trans (hR.r20 b))
    (fun b => (r3 b _ (by decide) (by decide)).trans (hR.r21 b))
    (fun b => (r3 b _ (by decide) (by decide)).trans (hR.r24 b))
    (fun b => (r3 b _ (by decide) (by decide)).trans (hR.r19 b))
    (fun b => by rw [rU3 b, rd_same]) (fun b => by rw [rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_same])
    (Or.inl ⟨rfl, hok⟩)

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH11
/-!
# q798 `EVP_AEAD_CTX_openv`: after the method on success, to the sum loop (0x1005cb0-0x1005cd8)

`post_pre`: `cbz w0` not taken, then `x8 = 0`, `x9 = 24 n`, `x10 = &arr[0].len`, at 0x1005cdc.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u : BitVec 64} {w : Live × List (BitVec 32)}
  {Q : (Bool → State) → Prop}

set_option maxHeartbeats 16000000 in
theorem post_pre (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) (hn0 : 0 < p.iov.length) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hpc : ∀ b, (T b).pc = 0x1005cb0#64)
    (h27 : ∀ b, (T b).regs.read 27#5 = B + 0x80#64)
    (hok : p.ok = true) (hret : ∀ b, retInt (T b) = boolInt p.ok)
    (hA : ∀ b, ArrSt p B u (clampOf p) (T b).mem)
    (hcont : ∀ U : Bool → State, J HInv EInv env p s B w (arrLx p u) U →
      (∀ b, (U b).pc = 0x1005cdc#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, (U b).regs.read 8#5 = 0#64) →
      (∀ b, (U b).regs.read 9#5 = BitVec.ofNat 64 (24 * p.iov.length)) →
      (∀ b, (U b).regs.read 10#5 = arrAt p B u + BitVec.ofNat 64 16) →
      (∀ b, (U b).mem = (T b).mem) → Reach k s U Q) :
    Reach k s T Q := by
  have hal := H.al
  have h48 := H.h48
  have x0 : ∀ b, ((T b).regs.read 0#5).setWidth 32 = 1#32 := fun b => by
    have := hret b; rw [hok] at this; exact this
  refine jGen hH hErr H hT 0x1005cb0#64 0x4cb0 (.cbz .W32 false (.gpr 0#5) 0x84#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hpc
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (T b).regs) (fun b => (T b).pstate) 0x1005cb4#64
    (fun b => by rw [exec_cbz32X _ _ _ rfl, if_neg (by rw [x0 b]; decide), hpc b]; rfl)
    (hT.x30 H) (fun b => rfl) ?_
  intro U1 hU1 vU1 pU1 rU1 fU1 mU1
  -- ldp x10, x8, [sp, #0x70]
  have e78 : B + 0x70#64 + 8#64 = B + 0x78#64 := by rw [BitVec.add_assoc]; rfl
  refine jLdp hH hErr H hU1 0x1005cb4#64 0x4cb4 10#5 8#5 (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun _ => if 16 < p.iov.length then u else 0#64)
    (fun _ => if 16 < p.iov.length then len64 p.iov.length else 0#64)
    (by rfl) rfl (by omega) (by omega) rfl rfl (by decide) (by decide) pU1
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hU1.sp b) hal 0x70#64)
    (fun b => ea_sp (hU1.sp b) 0x70#64) (fun b => J.rwF H hU1 b 0x70 8 (by omega))
    (fun b => by rw [e78]; exact J.rwF H hU1 b 0x78 8 (by omega))
    (fun b => by rw [mU1 b]; exact (hA b).h70)
    (fun b => by rw [e78, mU1 b]; exact (hA b).h78) ?_
  intro U2 hU2 vU2 fU2 pU2 rU2 mU2
  -- ldrb w9, [sp, #0x200]
  refine jLdr hH hErr H hU2 0x1005cb8#64 0x4cb8 .W32 .B8 9#5 (.Offset .sp 0x200#64) (B + 0x200#64)
    (fun _ => if 16 < p.iov.length then 0#64 else BitVec.ofNat 64 p.iov.length)
    (by rfl) rfl (by omega) (by omega) rfl (by decide) (fun b => by rw [pU2 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hU2.sp b) hal 0x200#64)
    (fun b => ea_sp (hU2.sp b) 0x200#64) (fun b => J.rwF H hU2 b 0x200 1 (by omega)) (fun b => ?_) ?_
  · rw [mU2 b, mU1 b]
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn]; exact ldrb_valX _ _ 0 (by rw [(hA b).h200, if_pos hn]; rfl)
    · rw [if_neg hn]
      exact ldrb_valX _ _ _ (by
        rw [(hA b).h200, if_neg hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  intro U3 hU3 vU3 fU3 pU3 rU3 mU3
  -- cmp x8, #0
  refine jGen hH hErr H hU3 0x1005cbc#64 0x4cbc (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x000#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU3 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U3 b).regs)
    (fun b => (AddWithCarry64 ((U3 b).regs.read 8#5) (~~~((0x000#12).zeroExtend 64)) true).snd)
    0x1005cc0#64 (fun b => by rw [exec_cmpi _ _ _ rfl, pU3 b]; rfl) (hU3.x30 H) (fun b => rfl) ?_
  intro U4 hU4 vU4 pU4 rU4 fU4 mU4
  have hlen0 : 16 < p.iov.length → len64 p.iov.length ≠ 0#64 := fun hn h => by
    have := congrArg BitVec.toNat h
    have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
    simp [len64] at this; omega
  have eqf : ∀ b, ConditionHolds .EQ (U4 b).pstate = decide (¬ 16 < p.iov.length) := fun b => by
    rw [fU4 b, cond_eqX, rU3 b, rd_ne _ _ _ _ (by decide), rU2 b, rd_same,
      show (0x000#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl]
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn, decide_eq_false (hlen0 hn), decide_eq_false (not_not.2 hn)]
    · rw [if_neg hn, decide_eq_true rfl, decide_eq_true hn]
  -- csel x9, x9, x8, eq
  refine jR hH hErr H hU4 0x1005cc0#64 0x4cc0 (.condSelect .W64 .CSEL (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .EQ)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU4
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U4 b).regs.write 9#5 (if ConditionHolds .EQ (U4 b).pstate then (U4 b).regs.read 9#5
        else (U4 b).regs.read 8#5)) (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 9#5 by decide)]; exact hU4.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U5 hU5 vU5 fU5 pU5 rU5 mU5
  -- csel x10, x27, x10, eq
  refine jR hH hErr H hU5 0x1005cc4#64 0x4cc4 (.condSelect .W64 .CSEL (.gpr 10#5) (.gpr 27#5) (.gpr 10#5) .EQ)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU5 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U5 b).regs.write 10#5 (if ConditionHolds .EQ (U5 b).pstate then (U5 b).regs.read 27#5
        else (U5 b).regs.read 10#5)) (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 10#5 by decide)]; exact hU5.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U6 hU6 vU6 fU6 pU6 rU6 mU6
  -- mov x8, xzr
  refine jR hH hErr H hU6 0x1005cc8#64 0x4cc8 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU6 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U6 b).regs.write 8#5 0#64) (fun b => exec_movx0 _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]; exact hU6.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U7 hU7 vU7 fU7 pU7 rU7 mU7
  have x9 : ∀ b, (U7 b).regs.read 9#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    simp (config := { decide := true }) only [rU7 b, rU6 b, rU5 b, rd_write_q806x, ↓reduceIte]
    rw [eqf b]
    simp (config := { decide := true }) only [rU4 b, rU3 b, rU2 b, rd_write_q806x, ↓reduceIte]
    by_cases hn : 16 < p.iov.length
    · simp [hn]; rfl
    · simp [hn]
  have x10 : ∀ b, (U7 b).regs.read 10#5 = arrAt p B u := fun b => by
    simp (config := { decide := true }) only [rU7 b, rU6 b, fU6 b, rd_write_q806x, ↓reduceIte]
    rw [fU5 b, eqf b]
    simp (config := { decide := true }) only [rU5 b, rU4 b, rU3 b, rU2 b, rU1 b, rd_write_q806x,
      ↓reduceIte]
    rw [h27 b]
    unfold arrAt
    by_cases hn : 16 < p.iov.length
    · simp [hn]
    · simp [hn]
  have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
  -- cbz x9 (not taken)
  refine jGen hH hErr H hU7 0x1005ccc#64 0x4ccc (.cbz .W64 false (.gpr 9#5) 0x20#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => by rw [pU7 b]; rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U7 b).regs) (fun b => (U7 b).pstate) 0x1005cd0#64
    (fun b => by
      rw [exec_cbz_nz _ _ _ rfl (by
        rw [x9 b]; intro e; have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p.iov.length < 2 ^ 64 by omega)] at this
        simp only [BitVec.toNat_zero] at this; omega), pU7 b]
      rfl)
    (hU7.x30 H) (fun b => rfl) ?_
  intro U8 hU8 vU8 pU8 rU8 fU8 mU8
  -- add x9, x9, x9, lsl #1
  refine jR hH hErr H hU8 0x1005cd0#64 0x4cd0 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSL 1)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) pU8
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U8 b).regs.write 9#5 ((U8 b).regs.read 9#5 + (U8 b).regs.read 9#5 <<< 1))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 9#5 by decide)]; exact hU8.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U9 hU9 vU9 fU9 pU9 rU9 mU9
  -- add x10, x10, #0x10
  refine jR hH hErr H hU9 0x1005cd4#64 0x4cd4 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x010#12 false)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU9 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U9 b).regs.write 10#5 ((U9 b).regs.read 10#5 + (0x010#12).zeroExtend 64))
    (fun b => exec_addi _ _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 10#5 by decide)]; exact hU9.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U10 hU10 vU10 fU10 pU10 rU10 mU10
  -- lsl x9, x9, #3
  refine jR hH hErr H hU10 0x1005cd8#64 0x4cd8 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pU10 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (U10 b).regs.write 9#5 ((U10 b).regs.read 9#5 <<< 3))
    (fun b => exec_lsl3 _ _ _ rfl rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 9#5 by decide)]; exact hU10.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro U11 hU11 vU11 fU11 pU11 rU11 mU11
  refine hcont U11 hU11 (fun b => by rw [pU11 b]; rfl) (fun b i hi => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_)
    (fun b => by rw [mU11 b, mU10 b, mU9 b, mU8 b, mU7 b, mU6 b, mU5 b, mU4 b, mU3 b, mU2 b, mU1 b])
  · have n : ∀ j : BitVec 5, j.toNat < 19 → i ≠ j := fun j hj e => by subst e; omega
    rw [rU11 b, rd_ne _ _ _ _ (n 9#5 (by decide)), rU10 b, rd_ne _ _ _ _ (n 10#5 (by decide)),
      rU9 b, rd_ne _ _ _ _ (n 9#5 (by decide)), rU8 b, rU7 b, rd_ne _ _ _ _ (n 8#5 (by decide)),
      rU6 b, rd_ne _ _ _ _ (n 10#5 (by decide)), rU5 b, rd_ne _ _ _ _ (n 9#5 (by decide)), rU4 b,
      rU3 b, rd_ne _ _ _ _ (n 9#5 (by decide)), rU2 b, rd_ne _ _ _ _ (n 8#5 (by decide)),
      rd_ne _ _ _ _ (n 10#5 (by decide)), rU1 b]
  · rw [rU11 b, rd_ne _ _ _ _ (by decide), rU10 b, rd_ne _ _ _ _ (by decide), rU9 b,
      rd_ne _ _ _ _ (by decide), rU8 b, rU7 b, rd_same]
  · rw [rU11 b, rd_same, rU10 b, rd_ne _ _ _ _ (by decide), rU9 b, rd_same, rU8 b, x9 b]
    exact times24 _ (by omega)
  · rw [rU11 b, rd_ne _ _ _ _ (by decide), rU10 b, rd_same, rU9 b, rd_ne _ _ _ _ (by decide),
      rU8 b, x10 b]
    rfl

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXH12
/-!
# q798 `EVP_AEAD_CTX_openv`: success: the sum, `*out_total_bytes`, then `free_end`

```
1005cdc ...                        ; x8 = Σ shortened lengths
1005cec str x8, [x19]
1005cf0 mov w23, #1; mov w22, #1; b 1005d3c
```
`post_good`: from 0x1005cb0 after the method, to `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg read8_write64_cong)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {u : BitVec 64} {w : Live × List (BitVec 32)}

set_option maxHeartbeats 16000000 in
theorem post_ok (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hn0 : 0 < p.iov.length) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hR : RB p T) (hpc : ∀ b, (T b).pc = 0x1005cb0#64)
    (h27 : ∀ b, (T b).regs.read 27#5 = B + 0x80#64)
    (hok : p.ok = true) (hret : ∀ b, retInt (T b) = boolInt p.ok)
    (hA : ∀ b, ArrSt p B u (clampOf p) (T b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length) :
    Reach k s T (FinQ HInv EInv env p s) := by
  have h48 := H.h48
  have hlo := H.lo
  have hloB : p.stackLo.toNat ≤ B.toNat := by omega
  refine post_pre hH hErr H hn0 hT hpc h27 hok hret hA fun U hU pU rk x8 x9 x10 mU => ?_
  have hf := arr_fit H hU
  have hcl : (clampOf p).length = p.iov.length := clampOf_length p
  refine sumX_aux (arrAt p B u) (clampOf p) (by rw [hcl]; omega)
    (fun b x h1 h2 => H.hra b x h1 h2) p.iov.length 0 U (by rw [hcl, Nat.zero_add]) hn0 hU.good pU
    (fun b => by rw [x8 b]; rfl) x9 (fun b => by rw [x10 b]) (fun b j hj => ⟨?_, ?_⟩)
    (fun R ps hRk h8 => ?_)
  · rw [hcl] at hj
    exact canRead_rw (hU.arrRw H hloB (Nat.le_refl _) b (x := 24 * j + 16) (n := 8) (by omega))
  · have hj' : j < p.iov.length := by rw [← hcl]; exact hj
    rw [mU b, (hA b).len j hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  refine reach_named fun W hWd => ?_
  have wR : ∀ b, (W b).regs = R b := fun b => by rw [hWd]
  have wM : ∀ b, (W b).mem = (T b).mem := fun b => by rw [hWd]; exact mU b
  have hW : J HInv EInv env p s B w (arrLx p u) W :=
    hU.regs hH hErr H (fun b => by rw [hWd]; exact hU.good b) (fun b => by rw [hWd])
      (fun b => by rw [hWd]) (fun b => by rw [hWd]) (fun b => by rw [hWd]) (fun b => by rw [hWd])
      (fun b => by rw [hWd]) (fun b => by rw [hWd])
      (by rw [wR, wR, hRk false _ (by decide) (by decide) (by decide) (by decide),
        hRk true _ (by decide) (by decide) (by decide) (by decide)]; exact hU.x30 H)
      (fun b => by rw [wR, hRk b _ (by decide) (by decide) (by decide) (by decide)])
      (by rw [hWd])
  have wK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → (W b).regs.read i = (T b).regs.read i :=
    fun b i hi => by
      rw [wR b, hRk b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
        (by rintro rfl; simp at hi) (by rintro rfl; simp at hi), rk b i hi]
  -- str x8, [x19]
  have hcell := H.lt48 (mem_all_cell (p := p))
  simp only [cellBuf] at hcell
  have hcin : ∀ a, InRange p.cell 8 a → InBuf (cellBuf p.cell) a := fun a h => h
  have hcrw : ∀ b, RwN (W b).mem p.cell 8 := fun b i hi =>
    hW.rwOut hH H b (x := cellBuf p.cell) (by simp [openvShape]) (by
      unfold InBuf InRange cellBuf; dsimp only
      rw [toNat_add_of_q806x _ _ (by omega)]; omega)
  refine stepStr_q806x 0x1005cec#64 0x4cec .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0#64) p.cell
    (fun _ => BitVec.ofNat 64 (clampOf p).sum) (by rfl) rfl (by omega) (by omega) hW.good
    (fun b => by rw [hWd]) (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_reg _)
    (fun b => by
      rw [ea_reg (by rfl), wK b _ (by decide), hR.r19 b, BitVec.add_zero])
    hcrw (fun b => by simp only [CpuState.readReg64]; rw [wR b, h8 b]; rfl) ?_
  refine reach_named fun X hXd => ?_
  have xM : ∀ b, (X b).mem = (W b).mem.write64 p.cell (BitVec.ofNat 64 (clampOf p).sum) :=
    fun b => by rw [hXd]; rfl
  have hAc : ∀ b a, InRange p.cell 8 a → ¬ stackBelow p.stackLo (s b).sp a ∧ ¬ InImage a ∧
      (∃ x ∈ (openvShapeL p).outs ++ (openvShapeL p).cells.map cellBuf, InBuf x a) := by
    intro b a ha
    have hb := H.bufs b (mem_all_cell (p := p)) (hcin a ha)
    exact ⟨hb.2.1, (callerMem_facts hH H hb.1).1,
      ⟨cellBuf p.cell, by simp [openvShapeL, openvShape], ha⟩⟩
  have hwr : ∀ b, Wrote (InRange p.cell 8) (W b).mem (X b).mem := fun b => by
    rw [xM b]
    exact (Wrote.refl_q806x _ _).then64_q806x _ (fun i hi => by
      unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega) (hcrw b)
  have hX : J HInv EInv env p s B w (arrLx p u) X := by
    refine hW.step hH hErr H (A := InRange p.cell 8)
      (fun b => ⟨code_wrote_q806x (hW.good b).1 (hwr b) (fun a h => (hAc b a h).2.1),
        by rw [hXd]; exact (hW.good b).2.1, by rw [hXd]; exact (hW.good b).2.2⟩)
      hwr (fun b a h => Or.inl (Or.inr (hAc b a h).2.2))
      (fun a h hf => (hAc false a h).1 (by
        rw [H.sp false]; unfold InRange at hf; unfold stackBelow
        rw [toNat_add_of_q806x _ _ (by omega)] at hf ⊢; omega))
      (fun a h => (hAc false a h).2.1)
      (fun a h _ => by
        rw [xM false, xM true]
        exact read8_write64_cong _ _ _ _ _ (fun hn => absurd h (by
          unfold InRange; intro ⟨h1, h2⟩
          have hx := hn (a.toNat - p.cell.toNat) (by omega)
          apply hx
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_of_q806x _ _ (by omega)]; omega)))
      (fun b => by rw [hXd]) (fun b => by rw [hXd]) (fun b => by rw [hXd]) (fun b => by rw [hXd])
      (fun b => by rw [hXd]) (fun b => by rw [hXd]) (by rw [hXd]; exact hW.x30 H)
      (fun b => by rw [hXd]) (by rw [hXd])
  have xR : ∀ b, (X b).regs = (W b).regs := fun b => by rw [hXd]
  -- memory kept off the cell
  have kC : ∀ b a, ¬ InRange p.cell 8 a → (X b).mem.read8 a = (T b).mem.read8 a := by
    intro b a ha
    rw [xM b, w64_notin _ _ _ _ (by omega) ha, wM b]
  have frameNC : ∀ a, B.toNat ≤ a.toNat → a.toNat < B.toNat + 0x270 → ¬ InRange p.cell 8 a :=
    fun a h1 h2 hc => (orig_facts hH H (mem_all_cell (p := p)) (hcin a hc)).2.1
      (H.frame (by unfold InRange; omega))
  -- mov w23, #1
  refine jR hH hErr H hX 0x1005cf0#64 0x4cf0 (.moveWide .W32 .MOVZ (.gpr 23#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [hXd]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (X b).regs.write 23#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 23#5 by decide)]; exact hX.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro Y1 hY1 vY1 fY1 pY1 rY1 mY1
  -- mov w22, #1
  refine jR hH hErr H hY1 0x1005cf4#64 0x4cf4 (.moveWide .W32 .MOVZ (.gpr 22#5) 0x0001#16 0)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pY1 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (Y1 b).regs.write 22#5 ((0x0001#16).zeroExtend 64)) (fun b => exec_movz32_q806x _ _ _ rfl)
    (by simp only [rd_ne _ _ _ _ (show (30#5 : BitVec 5) ≠ 22#5 by decide)]; exact hY1.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) ?_
  intro Y2 hY2 vY2 fY2 pY2 rY2 mY2
  -- b 1005d3c
  refine jGen hH hErr H hY2 0x1005cf8#64 0x4cf8 (.b 0x44#64)
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => by rw [pY2 b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => (Y2 b).regs) (fun b => (Y2 b).pstate) 0x1005d3c#64
    (fun b => by rw [exec_b, pY2 b]; rfl) (hY2.x30 H) (fun b => rfl) ?_
  intro Z hZ vZ pZ rZ fZ mZ
  have zM : ∀ b, (Z b).mem = (X b).mem := fun b => by rw [mZ b, mY2 b, mY1 b]
  have zR : ∀ b (i : BitVec 5), i ≠ 22#5 → i ≠ 23#5 → (Z b).regs.read i = (W b).regs.read i :=
    fun b i n22 n23 => by
      rw [rZ b, rY2 b, rd_ne _ _ _ _ n22, rY1 b, rd_ne _ _ _ _ n23, xR b]
  have zK : ∀ b (i : BitVec 5), 24 ≤ i.toNat ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 21) →
      (Z b).regs.read i = (T b).regs.read i := fun b i hi =>
    (zR b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)).trans
      (wK b i (by omega))
  refine free_end hH hErr hM hOs H hZ pZ (fun b => ?_) (fun hn b => ?_)
    (fun b => (zK b _ (by decide)).trans (hR.r20 b))
    (fun b => (zK b _ (by decide)).trans (hR.r21 b))
    (fun b => (zK b _ (by decide)).trans (hR.r24 b))
    (fun b => (zK b _ (by decide)).trans (hR.r19 b))
    (fun b => by rw [rZ b, rY2 b, rd_same]; rfl)
    (fun b => by rw [rZ b, rY2 b, rd_ne _ _ _ _ (by decide), rY1 b, rd_same]; rfl)
    (Or.inr ⟨rfl, hok⟩)
  · rw [zM b, read64_congr (P := fun a => ¬ InRange p.cell 8 a) (kC b) _ (fun i hi =>
      frameNC _ (by rw [toNat_add_of_q806x _ _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega),
        toNat_add_of_q806x _ _ (by omega)]; omega)
        (by rw [toNat_add_of_q806x _ _ (by rw [toNat_add_of_q806x _ _ (by omega)]; omega),
          toNat_add_of_q806x _ _ (by omega)]; omega))]
    exact (hA b).h70
  · obtain ⟨hb1, hb2, -⟩ := blk_nat (hU.fresh hn b)
    obtain ⟨-, -, -, -, hall⟩ := hU.fresh hn b
    rw [zM b, readLe_congr' 8 (u - 8#64) (fun i hi => kC b _ (fun hc => ?_))]
    · exact hpfx hn b
    · have hin : InRange (u - 8#64) (24 * p.iov.length + 8) (u - 8#64 + BitVec.ofNat 64 i) := by
        unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
      obtain ⟨-, hnl, hno, -⟩ := hall _ hin
      rcases (orig_facts hH H (mem_all_cell (p := p)) (hcin _ hc)).2.2.2 with h | h
      · exact hno h
      · exact hnl h

/-- From 0x1005cb0 after the method, to `FinQ`. -/
theorem post_good (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hn0 : 0 < p.iov.length) {T : Bool → State}
    (hT : J HInv EInv env p s B w (arrLx p u) T) (hR : RB p T) (hpc : ∀ b, (T b).pc = 0x1005cb0#64)
    (h27 : ∀ b, (T b).regs.read 27#5 = B + 0x80#64) (hret : ∀ b, retInt (T b) = boolInt p.ok)
    (hA : ∀ b, ArrSt p B u (clampOf p) (T b).mem)
    (hpfx : 16 < p.iov.length → ∀ b, readLe (T b).mem (u - 8#64) 8 = 24 * p.iov.length) :
    Reach k s T (FinQ HInv EInv env p s) := by
  cases hok : p.ok
  · exact post_fail hH hErr hM hOs H hT hR hpc hok hret hA hpfx
  · exact post_ok hH hErr hM hOs H hn0 hT hR hpc h27 hok hret hA hpfx

end

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXGood
/-!
# q798 `EVP_AEAD_CTX_openv`: the tag cut off: the method call and the end (0x1005c74-0x1005cf8)

```
1005c74 ldrb w8, [sp, #0x28]; tbz w8, #0, 1005d18   ; has = 1
1005c7c ...                        ; the arguments: ctx, the copied iovecs, nonce, the tag, the AD
1005cac blr x8                     ; aead->openv_detached (GlueOpenOk)
1005cb0 cbz w0, 1005d34
1005cb4 ...                        ; the sum of the shortened lengths into *out_total_bytes
1005cf0 mov w23, #1; mov w22, #1; b 1005d3c
```
then `free_end`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec

theorem after_good {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {u tp : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) (hle : p.tagLen ≤ (lensOf p).sum) {V : Bool → State}
    (hV : J HInv EInv env p s B ([], p.Q) (arrLx p u) V) (hR : RB p V)
    (hpc : ∀ b, (V b).pc = 0x1005c74#64) (h27 : ∀ b, (V b).regs.read 27#5 = B + 0x80#64)
    (h28 : ∀ b, (V b).mem.read8 (B + 0x28#64) = 1#8)
    (hA : ∀ b, ArrSt p B u (clampOf p) (V b).mem)
    (h18 : ∀ b, (V b).mem.read64 (B + 0x18#64) = tp)
    (h20 : ∀ b, (V b).mem.read64 (B + 0x20#64) = BitVec.ofNat 64 p.tagLen) (htl : TagLoc p B tp)
    (htag : ∀ b, readBytes (V b).mem tp p.tagLen = (dataOf p (s b).mem).drop (cutOf p))
    (hpfx : 16 < p.iov.length → ∀ b, readLe (V b).mem (u - 8#64) 8 = 24 * p.iov.length)
    (hik : IK p s V)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    Reach k s V (FinQ HInv EInv env p s) := by
  have hn0 : 0 < p.iov.length := by
    rcases Nat.eq_zero_or_pos p.iov.length with h | h
    · have := H.tl1
      have e : p.iov = [] := List.eq_nil_of_length_eq_zero h
      simp [lensOf, e] at hle; omega
    · exact h
  exact meth_good hH hErr hO H hle hV hR hpc h27 h28 hA h18 h20 htl htag hpfx hik hs1 hs2
    fun T w hT hRT pT t27 tret tA tpfx => post_good hH hErr hM hOs H hn0 hT hRT pT t27 tret tA tpfx

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXPreG
/-!
# q798 `EVP_AEAD_CTX_openv`: from `CopyFrom` to `GetAndRemoveSuffix` (0x1005c3c-0x1005c70)

```
1005c3c tbz w0, #0, 1005d34        ; never: CopyFrom succeeds
1005c40 ldrb w1, [x28, #0x238]     ; ctx->tag_len
1005c44 cmp x1, #0x41; b.cs abort  ; never: tagLen ≤ 16
1005c4c ldp x10, x8, [sp, #0x70]   ; heap pointer, size
1005c50 add x9, sp, #0x70; ldrb w11, [sp, #0x200]; add x27, x9, #0x10
1005c5c add x0, sp, #0x30          ; the tag buffer
1005c60 cmp x8, #0; csel x2, x27, x10, eq; csel x3, x11, x8, eq
1005c6c add x8, sp, #0x18          ; the result
1005c70 bl GetAndRemoveSuffix
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.OpenvSpec
open Q798.Sealv (chk_sp ea_sp ea_reg chk_reg exec_bcond_f')

set_option maxHeartbeats 8000000 in
theorem to_gars {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop} {u : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : Hyp HInv EInv env p s B) {V : Bool → State}
    (hV : J HInv EInv env p s B ([], p.Q) (arrLx p u) V) (hR : RB p V)
    (hpc : ∀ b, (V b).pc = 0x1005c3c#64) (h0 : ∀ b, (V b).regs.read 0#5 = 1#64)
    (hA : ∀ b, ArrSt p B u (lensOf p) (V b).mem)
    (hcont : ∀ W : Bool → State, J HInv EInv env p s B ([], p.Q) (arrLx p u) W → RB p W →
      (∀ b, (W b).pc = 0x1005e88#64) → (∀ b, (W b).regs.read 30#5 = 0x1005c74#64) →
      (∀ b, (W b).regs.read 0#5 = B + 0x30#64) →
      (∀ b, (W b).regs.read 1#5 = BitVec.ofNat 64 p.tagLen) →
      (∀ b, (W b).regs.read 2#5 = arrAt p B u) →
      (∀ b, (W b).regs.read 3#5 = len64 p.iov.length) →
      (∀ b, (W b).regs.read 8#5 = B + 0x18#64) →
      (∀ b, (W b).regs.read 27#5 = B + 0x80#64) →
      (∀ b, (W b).mem = (V b).mem) → Reach k s W Q) :
    Reach k s V Q := by
  have hal := H.al
  have h48 := H.h48
  have htl := H.tl16
  -- tbz w0, #0 (not taken)
  refine stepA_q806x 0x1005c3c#64 0x4c3c (.tbz .W32 false (.gpr 0#5) 0 0xf8#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hV.good hpc
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_tbz_1 _ _ _ rfl (h0 b)) ?_
  -- ldrb w1, [x28, #0x238]
  refine stepLdr 0x1005c40#64 0x4c40 .W32 .B8 1#5 (.Offset (.gpr 28#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 p.tagLen) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hV.good b) (fun b => by show (V b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_reg _) (fun b => by rw [ea_reg (by rfl)]; show ((V b).regs.read 28#5 + _, none) = _; rw [hR.r28 b])
    (fun b => hV.ctxRw hH H b (o := 568) (n := 1) (by unfold ctxSize; omega))
    (fun b => ldrb_valX _ _ _ (hV.tagByte H b)) ?_
  -- cmp x1, #0x41
  refine stepA_q806x 0x1005c44#64 0x4c44 (.addSubImm .W64 .SUBS .xzr (.gpr 1#5) 0x041#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 1#5) (~~~((0x041#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.cs abort (not taken)
  refine stepA_q806x 0x1005c48#64 0x4c48 (.bCond .CS 0x108#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_bcond_f' _ _ _ (by
      dsimp only; rw [rd_same, cond_csX]
      apply decide_eq_false
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show ¬ 65 ≤ p.tagLen; omega)) ?_
  -- ldp x10, x8, [sp, #0x70]
  have e78 : B + 0x70#64 + 8#64 = B + 0x78#64 := by rw [BitVec.add_assoc]; rfl
  refine stepLdp 0x1005c4c#64 0x4c4c 10#5 8#5 (.Offset .sp 0x70#64) (B + 0x70#64)
    (fun b => (V b).mem.read64 (B + 0x70#64)) (fun b => (V b).mem.read64 (B + 0x78#64))
    (by rfl) rfl (by omega) (by omega) rfl rfl (fun b => hV.good b) (fun b => rfl)
    (fun b => H.hra b _ (by decide) (by decide)) (fun b => chk_sp (hV.sp b) hal 0x70#64)
    (fun b => ea_sp (hV.sp b) 0x70#64) (fun b => hV.rwF H b 0x70 8 (by omega))
    (fun b => by rw [e78]; exact hV.rwF H b 0x78 8 (by omega)) (fun b => rfl)
    (fun b => by rw [e78]) ?_
  -- add x9, sp, #0x70
  refine stepA_q806x 0x1005c50#64 0x4c50 (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x070#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.sp + (0x070#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- ldrb w11, [sp, #0x200]
  refine stepLdr 0x1005c54#64 0x4c54 .W32 .B8 11#5 (.Offset .sp 0x200#64) (B + 0x200#64)
    (fun _ => if 16 < p.iov.length then 0#64 else BitVec.ofNat 64 p.iov.length)
    (by rfl) rfl (by omega) (by omega) rfl
    (fun b => hV.good b) (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => chk_sp (hV.sp b) hal 0x200#64) (fun b => ea_sp (hV.sp b) 0x200#64)
    (fun b => hV.rwF H b 0x200 1 (by omega)) (fun b => ?_) ?_
  · show ldVal .W32 ((V b).mem.readSized .B8 false (B + 0x200#64)) = _
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn]; exact ldrb_valX _ _ 0 (by rw [(hA b).h200, if_pos hn]; rfl)
    · rw [if_neg hn]
      exact ldrb_valX _ _ _ (by
        rw [(hA b).h200, if_neg hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  -- add x27, x9, #0x10
  refine stepA_q806x 0x1005c58#64 0x4c58 (.addSubImm .W64 .ADD (.gpr 27#5) (.gpr 9#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 27#5 (t.regs.read 9#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- add x0, sp, #0x30
  refine stepA_q806x 0x1005c5c#64 0x4c5c (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x030#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.sp + (0x030#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- cmp x8, #0
  refine stepA_q806x 0x1005c60#64 0x4c60 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x000#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x000#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- csel x2, x27, x10, eq
  refine stepA_q806x 0x1005c64#64 0x4c64 (.condSelect .W64 .CSEL (.gpr 2#5) (.gpr 27#5) (.gpr 10#5) .EQ)
    (fun _ t => { t with
      regs := t.regs.write 2#5 (if ConditionHolds .EQ t.pstate then t.regs.read 27#5
        else t.regs.read 10#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl) ?_
  -- csel x3, x11, x8, eq
  refine stepA_q806x 0x1005c68#64 0x4c68 (.condSelect .W64 .CSEL (.gpr 3#5) (.gpr 11#5) (.gpr 8#5) .EQ)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (if ConditionHolds .EQ t.pstate then t.regs.read 11#5
        else t.regs.read 8#5),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_cselX _ _ _ _ _ rfl rfl rfl) ?_
  -- add x8, sp, #0x18
  refine stepA_q806x 0x1005c6c#64 0x4c6c (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.sp + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- bl GetAndRemoveSuffix
  refine stepA_q806x 0x1005c70#64 0x4c70 (.bl 0x218#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x218#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hV.good b)
    (fun b => rfl) (fun b => H.hra b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun W hW => ?_
  have rK : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 8#5 → i ≠ 9#5 →
      i ≠ 10#5 → i ≠ 11#5 → i ≠ 27#5 → i ≠ 30#5 → (W b).regs.read i = (V b).regs.read i := by
    intro b i n0 n1 n2 n3 n8 n9 n10 n11 n27 n30
    subst hW; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n8, n9, n10, n11, n27, n30, ↓reduceIte]
  have hsp : ∀ b, (V b).sp = B := hV.sp
  have e0 : ∀ b, (W b).regs.read 0#5 = B + 0x30#64 := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp]; rfl
  have e1 : ∀ b, (W b).regs.read 1#5 = BitVec.ofNat 64 p.tagLen := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have e8 : ∀ b, (W b).regs.read 8#5 = B + 0x18#64 := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp]; rfl
  have e27 : ∀ b, (W b).regs.read 27#5 = B + 0x80#64 := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp]
    rw [BitVec.add_assoc]; rfl
  have e30 : ∀ b, (W b).regs.read 30#5 = 0x1005c74#64 := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have hlen0 : 16 < p.iov.length → len64 p.iov.length ≠ 0#64 := fun hn h => by
    have := congrArg BitVec.toNat h
    have hl : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := H.lt48 (mem_all_of_arrays mem_arr_iov)
    simp [len64] at this; omega
  have eq8 : ∀ b, ConditionHolds .EQ (AddWithCarry64 ((V b).mem.read64 (B + 0x78#64))
      (~~~((0x000#12).zeroExtend 64)) true).snd = decide (¬ 16 < p.iov.length) := fun b => by
    rw [cond_eqX, (hA b).h78, show (0x000#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl]
    by_cases hn : 16 < p.iov.length
    · rw [if_pos hn, decide_eq_false (hlen0 hn), decide_eq_false (not_not.2 hn)]
    · rw [if_neg hn, decide_eq_true rfl, decide_eq_true hn]
  have e2 : ∀ b, (W b).regs.read 2#5 = arrAt p B u := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp]
    rw [eq8 b, (hA b).h70]; unfold arrAt
    by_cases hn : 16 < p.iov.length
    · simp [hn]
    · simp [hn]; rw [BitVec.add_assoc]; rfl
  have e3 : ∀ b, (W b).regs.read 3#5 = len64 p.iov.length := fun b => by
    subst hW; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp]
    rw [eq8 b, (hA b).h78]
    by_cases hn : 16 < p.iov.length
    · simp [hn]
    · simp [hn]; rfl
  refine hcont W ?_ ⟨fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r19 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r20 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r21 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r22 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r23 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r24 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r25 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r26 b), fun b => (rK b _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hR.r28 b)⟩
    (fun b => by subst hW; rfl) e30 e0 e1 e2 e3 e8 e27 (fun b => by subst hW; rfl)
  subst hW
  exact hV.regs hH hErr H (fun b => hV.good b) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    rfl

end Q798.OpenvX
end

section
-- module Solutions.Q806X.Q798.OpenvXSetup
/-!
# q798 `EVP_AEAD_CTX_openv`: from the setup (0x1005bd8) to the end

`from_setup`: from `GX` at 0x1005bd8 (both size checks passed, `x7` the AD count) the runs
reach `FinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvX

open Q789 Q789.SealErr Q791.Ctx Q798.OpenvSpec

/-- From the setup to the end. -/
theorem from_setup_q806x_oai {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (hOs : OsslOk (kernelProgram k) HInv)
    (H : Hyp HInv EInv env p s B) {X : Bool → State} (hG : GX HInv EInv env p s B X)
    (hpc : ∀ b, (X b).pc = 0x1005bd8#64) (h7 : ∀ b, (X b).regs.read 7#5 = len64 p.adv.length)
    (hs1 : sizesValid (p.iov.map fun v => v.2.2) = true)
    (hs2 : sizesValid (p.adv.map Prod.snd) = true) :
    Reach k s X (FinQ HInv EInv env p s) := by
  refine setup hH hErr H hG hpc h7 fun U hU hR pU r30 r0 r1 r2 m70 m78 m200 hw => ?_
  have hik : IK p s U := fun b a ha => (hw b).rd a fun hF => by
    obtain ⟨x, hx, hin⟩ := ha
    exact (H.bufs b (mem_all_of_ins hx) hin).2.1 (by rw [H.sp b]; exact H.frame hF)
  refine cpy_run hH hErr hOs H hU hR pU r30 r0 r1 r2 m70 m78 m200 hik
    fun V u hV hRV pV v0 hAV hpV hikV => ?_
  refine to_gars hH hErr H hV hRV pV v0 hAV fun W hW hRW pW w30 w0 w1 w2 w3 w8 w27 wm => ?_
  refine gars_run hH hErr hM H hW hRW pW w30 w0 w1 w2 w3 w8 w27
    (fun b => by rw [wm b]; exact hAV b) (fun hn b => by rw [wm b]; exact hpV hn b)
    (fun b a ha => by rw [wm b]; exact hikV b a ha) ?_ ?_
  · intro hlt Y hY hRY pY y27 y28 y70 ypf
    exact after_bad hH hErr hM hOs H hlt hY hRY pY y28 y70 ypf
  · intro hle Y tp hY hRY pY y27 y28 yA y18 y20 htl htag ypf yik
    exact after_good hH hErr hO hM hOs H hle hY hRY pY y27 y28 yA y18 y20 htl htag ypf yik hs1 hs2

end Q798.OpenvX
end

theorem solution : type_of% @Q798.OpenvX.from_setup_q806x_oai := @Q798.OpenvX.from_setup_q806x_oai
