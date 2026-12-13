-- Prove2me | solution 1 for Q798.SealW.ctx_seal__q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:42.087886+00:00
-- url     : https://prove2.me/submissions/305717d0-f658-45f1-8441-8eab8de74a60

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_99.hex_f3.Thm_Q789_SealErr_Wrote_refl_q806x
import Theorems.hex_53.hex_17.Thm_Q789_SealErr_Wrote_rwN_q806x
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
import Theorems.hex_53.hex_f3.Thm_Q789_stepStp_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x
import Theorems.hex_c7.hex_0f.Thm_Q798_SealW_callS_q806x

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

theorem heapFrame_of_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {L : Live} (hLL : ∀ a, InLive p.L a → InLive L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : HeapFrame env L s s' := by
  obtain ⟨hmf, hpk, hos, htp⟩ := hq
  refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
  · intro a hL ho _
    by_cases hg : GW p sh s₀ a
    · rcases (gw_facts hH hpre hg).1 with h | h
      · exact absurd h ho
      · exact absurd (hLL a h) hL
    · exact (hmf a hg).2.2
  · show s'.os.physMemAvail = s.os.physMemAvail; rw [hos]

theorem errFrame_of_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) {N : Live}
    (hN : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ErrFrame (p.O ++ N) s s' := by
  obtain ⟨hmf, hpk, _, htp'⟩ := hq
  refine ⟨fun a ha => ?_, htp'⟩
  have hng : ¬ GW p sh s₀ a := by
    intro hg
    obtain ⟨hoL, hnO, hni⟩ := gw_facts hH hpre hg
    rcases ha with hs | hl
    · exact hni (errStatic_image hs)
    · rcases inLive_append.1 hl with h | h
      · exact hnO h
      · exact hoL.elim (hN a h).1 (hN a h).2
  exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- `EnvKept` across a quiet segment. -/
theorem envKept_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gw_facts hH hpre hg).2.2 (frozen_image ha))).2.2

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

theorem objKept_quiet (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ObjKept p.q s s' :=
  fun a ha => (hq.1 a (not_gw_ctx hH hpre hobj ha)).2.2

/-- `ERR_put_error`'s precondition at the call, from `ApiPre` at the method's entry. -/
theorem errCallPre_of (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hallocs : sh.allocs = []) {s₁ : State}
    (hq : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hneed : p.stackLo.toNat + errStackNeed ≤ s₁.sp.toNat) {sec' : Secrets}
    (hsec : ∀ a, sec'.mem a → p.sec.mem a ∨ GW p sh s₀ a) (h30 : ¬ sec'.regs 30) (lib reason : Nat) :
    ErrCallPre HInv EInv env (putArgs p sec' lib reason) s₁ := by
  have hpre' := hpre
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, _, _, _, _, _, _, _, _, _, _, _, _,
    hsecm, _, _, _, _, hstkok, hstk⟩ := hpre'
  refine ⟨?_, ?_, hOL, ?_, hR, ?_, h30, ⟨hneed, ?_, ?_⟩, ?_⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
  · simpa [putArgs] using hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
  · intro hO
    have hO' : p.O = [] := hO
    simp only [apiPhys, apiCount, apiBytes, apiFirst, hO', hallocs, if_true, List.map_nil,
      List.sum_nil, Nat.one_mul, Nat.add_zero] at hphys hcount hbytes
    exact ⟨hphys, hcount, hbytes⟩
  · intro a ha
    rcases hsec a ha with hs | hg
    · exact hsecm a hs
    · obtain ⟨hoL, hnO, _⟩ := gw_facts hH hpre hg
      rcases hoL with ho | hL
      · exact Or.inr ho
      · exact Or.inl ⟨hL, hnO⟩
  · have := hstkok.2.1; omega
  · intro a ha
    have ha0 : stackBelow p.stackLo s₀.sp a := ⟨ha.1, by have := ha.2; omega⟩
    obtain ⟨hrw, hni⟩ := hstkok.2.2 a ha0
    exact ⟨isRw_of_kept (hq.2.1 a trivial).1 (hq.2.1 a trivial).2 hrw, hni⟩
  · intro a ha
    exact hstk a ⟨ha.1, by have := ha.2; omega⟩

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

theorem step_det (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  cases h1 with
  | exec _ f1 n1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2; rfl
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2; exact absurd rfl n1
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | exec_svc _ f1 v1 =>
    cases h2 with
    | exec _ f2 n2 => rw [f1] at f2; cases f2; exact absurd rfl n2
    | exec_svc _ _ v2 =>
      obtain ⟨r1, a1, e1⟩ := v1
      obtain ⟨r2, a2, e2⟩ := v2
      have a1' : r1 = k s := a1
      have a2' : r2 = k s := a2
      rw [e1, e2, a1', a2']
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | halt_unmapped _ f1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2
    | halt_unmapped _ _ => rfl

theorem runTo_det (k : State → State) {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h1 : RunTo (kernelProgram k) stop s t a) (h2 : RunTo (kernelProgram k) stop s u b) :
    t = u ∧ a = b := by
  induction h1 generalizing u b with
  | here h =>
    cases h2 with
    | here _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd h hc
  | step hc hs _ ih =>
    cases h2 with
    | here h => exact absurd h hc
    | step _ hs' hr' =>
      cases step_det k hs hs'
      obtain ⟨e1, e2⟩ := ih hr'
      exact ⟨e1, by rw [e2]⟩

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem reaches_of_runTo (k : State → State) {stop : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr := by
  induction h generalizing tr with
  | here h => exact .here h
  | step _ hs _ ih =>
    refine .step (step_running hs) ⟨_, hs⟩ (fun s' hs' => ?_)
    cases step_det k hs hs'
    exact ih _

theorem ctRun_of_runs (k : State → State) {entry : BitVec 64} {stop : State → State → Prop}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ stop s₁ s₁ → ¬ stop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (stop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (stop s₂) s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry stop Pre secIn secOut Post := by
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, ht, i1, i2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨reaches_of_runTo k r1 [], ?_⟩
  intro t₁ t₂ a₁ a₂ q1 q2
  obtain ⟨e1, e2⟩ := runTo_det k r1 q1
  obtain ⟨e3, e4⟩ := runTo_det k r2 q2
  subst e1; subst e2; subst e3; subst e4
  exact ⟨ht, i1, i2, rest⟩

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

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

/-- `vmlock` lies in the image. -/
theorem inImage_of_inVmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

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

/-- A run to `NStop` that ends at the call's return is a run to `CallStop`. -/
theorem runTo_callStop_of_nstop {prog : Program} {t u v : State} {tr : List Effect}
    (h : RunTo prog (NStop t) u v tr) (hv : CallStop t v) : RunTo prog (CallStop t) u v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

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

theorem ctCallOut_of_nruns (k : State → State) {entry : BitVec 64} {P W : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (EnvOk s₁ ∧ s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        Pre p s₁) →
      (EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        Pre p s₂) →
      LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (NStop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧
          (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post p w s₁ s₁') ∧
          (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post p w s₂ s₂')) :
    CtCallOut (kernelProgram k) entry Pre secIn secOut Post := by
  refine ⟨ctRun_of_runs k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h5 h7 => ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, c1, c2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, runTo_callStop_of_nstop r1 c1, runTo_callStop_of_nstop r2 c2, rest⟩
  · obtain ⟨s', -, tr', -, r1, -, c1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    intro v tr hv
    obtain ⟨e1, e2⟩ := runTo_det k (runTo_callStop_of_nstop r1 c1) hv
    subst e1; subst e2
    exact r1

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

/-- `EnvOk` transfers along writes off the image that keep the thread pointer. -/
theorem Wrote.envOk {A : BitVec 64 → Prop} {s s' : State} (w : Wrote A s.mem s'.mem)
    (hA : ∀ x, A x → ¬ InImage x) (tp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' :=
  envOk_of h tp (fun _ _ hx => w.isRw hx)
    (fun a ha => w.rd a (fun h' => hA a h' (inImage_of_inVmlock ha)))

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

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub]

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

theorem rd_ne (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i ≠ d) :
    (r.write d v).read i = r.read i := by
  rw [rd_write_q806x, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write_q806x, if_pos rfl]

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

/-- As `Q791.Assemble.nruns_of_reach`. -/
theorem nruns_of_reach {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq SO (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq SO s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  obtain ⟨tr, S', hr, hc, he, hil, w, hlow, hp⟩ := h (fun _ => Nat.le_refl _)
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, hc false, hc true, he,
    hil false, hil true, w, hlow, hp false, hp true⟩

/-- As `Q791.Assemble.pair_facts`. -/
theorem pair_facts {entry : BitVec 64} {S : Secrets} {Pre : State → Prop} {s₁ s₂ : State}
    (h1 : s₁.pc = entry) (h2 : s₁.status = .Running) (h3 : ImageLoaded s₁)
    (h4 : ImageLoaded s₂) (h5 : ¬ CallStop s₁ s₁) (h6 : ¬ CallStop s₂ s₂) (h7 : Pre s₁)
    (h8 : Pre s₂) (h9 : LowEq S s₁ s₂) :
    (∀ b, (pair s₁ s₂ b).pc = entry) ∧ (∀ b, (pair s₁ s₂ b).status = .Running) ∧
      (∀ b, ImageLoaded (pair s₁ s₂ b)) ∧ (∀ b, ¬ CallStop (pair s₁ s₂ b) (pair s₁ s₂ b)) ∧
      (∀ b, Pre (pair s₁ s₂ b)) ∧ LowEq S (pair s₁ s₂ false) (pair s₁ s₂ true) := by
  have hpc : s₂.pc = entry := h9.2.2.2.2.2.2.2.2.1 ▸ h1
  have hst : s₂.status = .Running := h9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, h9⟩ <;> intro b <;> cases b <;> assumption

theorem imageLoaded_of_mem {s s' : State} (h : ImageLoaded s) (e : s'.mem = s.mem) :
    ImageLoaded s' := by
  unfold ImageLoaded at h ⊢; rw [e]; exact h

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

theorem exec_cbz_nz' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem exec_cbz_z' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q806x _ h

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

/-- Own steps and leaf calls after `Acc`. -/
theorem acc_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s₁ s₂ : State}
    (h : Acc HInv EInv env p sh w s₀ s₁) (hq : Quiet (GW p sh s₀) s₁ s₂) :
    Acc HInv EInv env p sh w s₀ s₂ := by
  obtain ⟨⟨hmf, hpk, o1, o2, o3, o4, o5, o6, o7⟩, hON, hfresh, hHI, hEI, hok, hek⟩ := h
  have hq' := hq
  obtain ⟨qmf, qpk, qos, qtp⟩ := hq'
  have hNfacts : ∀ a, InLive w.1 a → ¬ env.others a ∧ ¬ InLive p.L a := by
    rintro a ⟨e, he, hin⟩
    obtain ⟨_, _, _, _, hall⟩ := hfresh e (by simpa using he)
    exact ⟨(hall a hin).2.2.1, (hall a hin).2.1⟩
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, by rw [qos]; exact o1, by rw [qos]; exact o2,
    by rw [qos]; exact o3, by rw [qos]; exact o4, by rw [qos]; exact o5, by rw [qos]; exact o6,
    by rw [qos]; exact o7⟩, hON, fun e he => ?_, ?_, ?_,
    objKept_trans hok (objKept_quiet hH hpre hobj hq), envKept_trans hek (envKept_quiet hH hpre hq)⟩
  · have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    exact ⟨by rw [(qmf a hg).1, (hmf a ha).1], by rw [(qmf a hg).2.1, (hmf a ha).2.1],
      by rw [(qmf a hg).2.2, (hmf a ha).2.2]⟩
  · exact ⟨by rw [(qpk a trivial).1, (hpk a ha).1], by rw [(qpk a trivial).2, (hpk a ha).2]⟩
  · obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (qpk a trivial).1 (qpk a trivial).2 hrw, hnl, hno, hni⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre
      (fun a h => inLive_append.2 (Or.inl (inLive_append.2 (Or.inl h)))) hq)
  · exact hErr.frame _ _ _ _ _ hEI (errFrame_of_quiet hH hpre hNfacts hq)

/-- A quiet segment, then one `ERR_put_error`. -/
theorem acc_put (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂) :
    Acc HInv EInv env p sh (N, Q') s₀ s₂ := by
  have hHI0 := hpre.1
  have hq1' := hq1
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨_, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  have hfp : ∀ a, HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a) a →
      HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
    intro a h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  refine ⟨⟨?_, ?_, by rw [hbsP, hos1], by rw [hfsP, hos1], by rw [htrP, hos1],
    by rw [hsaP, hos1], by rw [hssP, hos1], by rw [hsmP, hos1], by rw [hspP, hos1]⟩,
    hON, fun e he => hfresh e (by simpa using he), ?_, hEI2, ?_,
    envKept_trans (envKept_quiet hH hpre hq1) henv⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    exact ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [h2.1, (hpk1 a trivial).1], by rw [h2.2, (hpk1 a trivial).2]⟩
  · by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using hHI2
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using hHI2
  · intro a ha
    have hng := not_gw_ctx hH hpre hobj ha
    obtain ⟨_, e, he, heO, hine⟩ := hobj
    have hlive := hH.live _ _ _ _ _ _ _ hHI0
    have hae := (hlive.2 e he).2 a (hine a ha)
    have hnput : ¬ HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a) a := by
      rintro (h | h | h | h | h)
      · exact h.1 ⟨e, he, hine a ha⟩
      · exact hae.2.2 (heapStatic_image h)
      · exact hng (Or.inl ⟨h.1, by have := h.2; omega⟩)
      · exact hae.2.2 (errno_image h)
      · rcases h with h | ⟨f, hf, hinf⟩
        · exact hae.2.2 (errStatic_image h)
        · have hne : e ≠ f := fun h => heO (h ▸ hf)
          rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
          · exact h a (hine a ha) hinf
          · exact h a hinf (hine a ha)
    rw [(hmfP a hnput).2.2, (hmf1 a hng).2.2]

end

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
-- module Solutions.Q806X.Q798.SealvSum1
/-!
# q798 `EVP_AEAD_CTX_sealv`: the iovec length sum (0x100550c-0x100552c)

```
100550c cbz x2, 1005530           ; num_iovec == 0
1005510 add x8, x23, #0x10        ; &iovec[0].len
1005514 mov x9, #-1               ; SIZE_MAX
1005518 mov x10, x24              ; 24 num_iovec
100551c ldr x11, [x8], #0x18
1005520 subs x9, x9, x11
1005524 b.lo 10055b8              ; the lengths overflow: TOO_LARGE
1005528 subs x10, x10, #0x18
100552c b.ne 100551c
```
`s1_entry`: from `G` states at 0x100550c either to 0x10055b8 or to 0x1005530 with
`sizesValid` of the iovec lengths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Sealv

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx

theorem exec_subsr' (s : State) (d x y : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (x == 31#5) = false) (hm : (y == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr d) (.gpr x) (.gpr y) .LSL 0) s
      = { s with
          regs := s.regs.write d (s.regs.read x - s.regs.read y),
          pstate := (AddWithCarry64 (s.regs.read x) (~~~(s.regs.read y)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, hm,
    addWC_sub]

theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

end Q798.Sealv
end

section
-- module Solutions.Q806X.Q798.SealWBase
/-!
# q798 `EVP_AEAD_CTX_seal` and `_seal_scatter` (M16 `CtxOk.seal_`, `.sealScatter`): the
common frame

Both wrappers build `CRYPTO_IOVEC`/`CRYPTO_IVEC` arrays in their own frame and call
`EVP_AEAD_CTX_sealv` (`Q798.Sealv.ctx_sealvL`); on failure they clear their outputs (`memset`)
and `*cell = 0`; on success they add a length to `*cell`.

Generic over the wrapper's shape `sh`, its frame size `F` (frame `[B, B+F)`, `sp = B + F` at
the entry) and its entry `ent`:
- `WHyp`: the entry facts;
- `WG`: the states before any call (only the frame written);
- `WHc`: the states after an inner call (`Acc` from the entry, the running secret bound `WCS`,
  the frame's bytes those of a snapshot `M`, the callee-saved registers `R`);
- `WFinQ`: what the runs must reach (the field's postcondition, with the cell bound `lim`);
- `acc_methW`: `Acc` after a call of an `ApiPost` callee whose outputs lie in the wrapper's.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}

theorem WHyp.spn (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) :
    (s b).sp.toNat = B.toNat + F := by
  rw [H.sp b]; exact toNat_add_of_q806x _ F (by have := H.h48; omega)

theorem WHyp.x30 (H : WHyp HInv EInv env p sh ent F s B) : ¬ p.sec.regs 30 :=
  (apiPre_parts (H.A false)).2.2.2

theorem WHyp.stkOk (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) :
    StackOk p.stackLo sh.need (s b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h

theorem WHyp.stkO (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + BitVec.ofNat 64 F) a) : env.others a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := H.A b
  exact h a (by rw [H.sp b]; exact ha)

theorem WHyp.stkRw (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (a : BitVec 64)
    (ha : stackBelow p.stackLo (B + BitVec.ofNat 64 F) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  (H.stkOk b).2.2 a (by rw [H.sp b]; exact ha)

theorem WHyp.topN (H : WHyp HInv EInv env p sh ent F s B) :
    (B + BitVec.ofNat 64 F).toNat = B.toNat + F :=
  toNat_add_of_q806x _ F (by have := H.h48; omega)

/-- A byte of the frame. -/
theorem WHyp.frame (H : WHyp HInv EInv env p sh ent F s B) {a : BitVec 64} (ha : InRange B F a) :
    stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
  have := H.lo; have := H.hF
  unfold InRange at ha; unfold stackBelow
  rw [H.topN]; omega

theorem WHyp.frameB (H : WHyp HInv EInv env p sh ent F s B) (o : Nat) (ho : o < F) :
    InRange B F (B + BitVec.ofNat 64 o) := by
  have := H.h48
  unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega

theorem WHyp.rwF (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) (o n : Nat) (h : o + n ≤ F) :
    RwN (s b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (H.stkRw b _ (H.frame (H.frameB (o + i) (by omega)))).1

theorem WHyp.inF (H : WHyp HInv EInv env p sh ent F s B) (o n : Nat) (h : o + n ≤ F) :
    InSet (InRange B F) (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact H.frameB (o + i) (by omega)

theorem WHyp.frameImg (H : WHyp HInv EInv env p sh ent F s B) (a : BitVec 64)
    (ha : InRange B F a) : ¬ InImage a := (H.stkRw false a (H.frame ha)).2

theorem WHyp.lt48 (H : WHyp HInv EInv env p sh ent F s B) {x : Buf} (hx : x ∈ sh.all) :
    x.1.toNat + x.2 ≤ 2 ^ 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A false
  exact h x hx

theorem WHyp.bufs (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.all) {a : BitVec 64} (ha : InBuf x a) :
    CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo (s b).sp a ∧
      ¬ StackArgBytes (s b) (sh.args.length - 8) a ∧ ¬ CtxObj p.q a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem WHyp.rwOut (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.outs ++ sh.cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (s b).mem a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := H.A b
  exact h x hx a ha

theorem mem_allW_outs {x : Buf} (hx : x ∈ sh.outs) : x ∈ sh.all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_allW_ins {x : Buf} (hx : x ∈ sh.ins) : x ∈ sh.all := by
  unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))

theorem WHyp.cellAll (H : WHyp HInv EInv env p sh ent F s B) : cellBuf p.cell ∈ sh.all := by
  unfold Shape.all; rw [H.cells]; simp

theorem WHyp.cellMem (H : WHyp HInv EInv env p sh ent F s B) :
    cellBuf p.cell ∈ sh.outs ++ sh.cells.map cellBuf := by
  rw [H.cells]; simp

theorem WHyp.cellInSet (H : WHyp HInv EInv env p sh ent F s B) :
    InSet (InBuf (cellBuf p.cell)) p.cell 8 := by
  have hcb : p.cell.toNat + 8 ≤ 2 ^ 48 := H.lt48 H.cellAll
  intro i hi
  unfold InBuf cellBuf InRange
  dsimp only
  rw [toNat_add_of_q806x _ _ (by omega)]; omega

/-- Caller memory: off the image, off the queue's blocks. -/
theorem WHyp.callerMem (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (h : CallerMem env p.L p.O a) :
    ¬ InImage a ∧ ¬ InLive p.O a ∧ (env.others a ∨ InLive p.L a) := by
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rcases h with ⟨⟨e, he, hin⟩, hnO⟩ | ho
  · exact ⟨((hlive e he).2 a hin).2.2, hnO, Or.inr ⟨e, he, hin⟩⟩
  · refine ⟨env.others_offImage a ho, ?_, Or.inl ho⟩
    rintro ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho

/-- The object is not on the stack below the entry `sp`. -/
theorem WHyp.objNS (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
  intro hF
  obtain ⟨-, e, he, _, hine⟩ := H.obj
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  exact ((hlive e he).2 a (hine a ha)).2.1 (H.stkO false a hF)

theorem WHyp.objNF (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ InRange B F a :=
  fun hF => H.objNS hH ha (H.frame hF)

/-- A buffer of the shape is off the frame. -/
theorem WHyp.bufNF (H : WHyp HInv EInv env p sh ent F s B) (b : Bool) {x : Buf}
    (hx : x ∈ sh.all) {a : BitVec 64} (ha : InBuf x a) : ¬ InRange B F a :=
  fun hF => (H.bufs b hx ha).2.1 (by rw [H.sp b]; exact H.frame hF)

end

/-! ## Before any call -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}

/-- `WG` across own steps. -/
theorem WG.step {X X' : Bool → State} (h : WG s B F X) (hg : Good X')
    (hm : ∀ b, Wrote (InRange B F) (X b).mem (X' b).mem) (hsp : ∀ b, (X' b).sp = (X b).sp)
    (hos : ∀ b, (X' b).os = (X b).os) (htp : ∀ b, (X' b).tpidrEl0 = (X b).tpidrEl0)
    (hv : ∀ b, (X' b).vregs = (X b).vregs) (hf : ∀ b, (X' b).fpsr = (X b).fpsr)
    (he : ∀ b, (X' b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (X' b).regs.read 31#5 = (X b).regs.read 31#5) : WG s B F X' :=
  ⟨hg, fun b => (hsp b).trans (h.sp b), fun b => (h.mem b).trans (hm b),
    fun b => (hos b).trans (h.os b), fun b => (htp b).trans (h.tp b),
    fun b => (hv b).trans (h.vregs b), fun b => (hf b).trans (h.fpsr b),
    fun b => (he b).trans (h.excl b), fun b => (h31 b).trans (h.r31 b)⟩

/-- `LowEq` from `WG` states (registers and `pc` given). -/
theorem WG.low (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    {S : Secrets}
    (hr : ∀ i, ¬ S.regs i → (X false).regs.read i = (X true).regs.read i)
    (hvl : ∀ i, p.sec.vlo i → S.vlo i) (hvh : ∀ i, p.sec.vhi i → S.vhi i) (hfl : S.flags)
    (hsm : ∀ a, ¬ InRange B F a → p.sec.mem a → S.mem a)
    (hmF : ∀ a, ¬ S.mem a → InRange B F a → (X false).mem.read8 a = (X true).mem.read8 a)
    (hpc : (X false).pc = (X true).pc) : LowEq S (X false) (X true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine ⟨hr, fun i hi => ?_, fun i hi => ?_, fun h => absurd hfl h, fun a => ?_, fun a => ?_,
    fun a ha => ?_, by rw [hG.sp, hG.sp], hpc,
    by rw [hG.tp, hG.tp]; exact ltp, by rw [hG.fpsr, hG.fpsr]; exact lfpsr,
    by rw [(hG.good false).2.2, (hG.good true).2.2], by rw [hG.excl, hG.excl]; exact lexcl,
    by rw [(hG.good false).2.1, (hG.good true).2.1], by rw [hG.os, hG.os]; exact los⟩
  · rw [hG.vregs, hG.vregs]; exact lvlo i (fun h => hi (hvl i h))
  · rw [hG.vregs, hG.vregs]; exact lvhi i (fun h => hi (hvh i h))
  · rw [(hG.mem false).perm, (hG.mem true).perm]; exact lperm a
  · rw [(hG.mem false).vm, (hG.mem true).vm]; exact lvm a
  · by_cases hF : InRange B F a
    · exact hmF a ha hF
    · rw [(hG.mem false).rd a hF, (hG.mem true).rd a hF]
      exact lmem a (fun h => ha (hsm a hF h))

/-- Own steps from the entry to a `WG` state are quiet. -/
theorem WG.quiet (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : Quiet (GW p sh (s b)) (s b) (X b) :=
  ⟨fun a ha => ⟨(hG.mem b).perm a, (hG.mem b).vm a, (hG.mem b).rd a (fun hF =>
      ha (Or.inl (by rw [H.sp b]; exact H.frame hF)))⟩,
    fun a _ => ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩, hG.os b, hG.tp b⟩

theorem WG.il (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : ImageLoaded (X b) :=
  imageLoaded_wrote (H.il b) (hG.mem b) (fun x hx => H.frameImg x hx)

theorem WG.envOk (H : WHyp HInv EInv env p sh ent F s B) {X : Bool → State} (hG : WG s B F X)
    (b : Bool) : EnvOk (X b) :=
  Wrote.envOk (hG.mem b) (fun x hx => H.frameImg x hx) (hG.tp b) (H.env b)

/-- Frame bytes are outside an inner call's footprint at `sp = B`. -/
theorem notFp_frameW (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B) {U : State}
    (hU : U.sp = B) {extra : BitVec 64 → Prop}
    (hx : ∀ a, extra a → ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a)
    {a : BitVec 64} (ha : InRange B F a) : ¬ HeapCallFp env p.L p.stackLo U extra a := by
  have hoth := H.stkO false a (H.frame ha)
  have himg := H.frameImg a ha
  have hlive := (hH.live _ _ _ _ _ _ _ (H.A false).1).2
  have hOL := (H.A false).2.2.1
  rintro (⟨-, h, -⟩ | h | h | h | h)
  · exact h hoth
  · exact himg (Q789.heapStatic_image h)
  · unfold stackBelow at h; rw [hU] at h; unfold InRange at ha; omega
  · exact himg (Q789.errno_image h)
  · rcases hx a h with h | ⟨e, he, hin⟩ | h | ⟨x, hx, hin⟩
    · exact himg (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
    · exact H.objNF hH h ha
    · have hall : x ∈ sh.all := by
        rcases List.mem_append.1 hx with h' | h'
        · exact mem_allW_outs h'
        · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h')
      exact H.bufNF false hall hin ha

end

/-! ## After an inner call -/

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWStep
/-!
# q798 seal wrappers: `WHc` across own steps, a store to the cell, and `memset` calls

`WHc.step`: own steps writing scratch registers. `WHc.st`: a store of a public value to the
result cell. `reach_setW`: a `memset(dst, 0, n)` of an output buffer (`MemOk.memset`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
  {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}

theorem wcs_pub {top : BitVec 64} {i : BitVec 5} (h : ¬ (WCS p sh top).regs i) :
    i = 30#5 ∨ i = 31#5 := by
  have : ¬ i.toNat ≤ 29 := fun h' => h (Or.inr h')
  have := i.isLt
  rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
  · left; bv_omega
  · right; bv_omega

theorem WHc.envOk (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) : EnvOk (T b) :=
  envOk_kept (H.env b) (hT.acc b).2.2.2.2.2.2

theorem WHc.x30 (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) :
    (T false).regs.read 30#5 = (T true).regs.read 30#5 :=
  hT.low.1 30#5 (fun h => h.elim H.x30 (by decide))

theorem WHc.permC (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {T : Bool → State} (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) {a : BitVec 64}
    (h : CallerMem env p.L p.O a) :
    (T b).mem.perm a = (s b).mem.perm a ∧ (T b).mem.vmMeta a = (s b).mem.vmMeta a :=
  (hT.acc b).1.2.1 a (by
    rcases (H.callerMem hH h).2.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, id⟩)

theorem WHc.rwOut (hH : HeapOk prog HInv) (H : WHyp HInv EInv env p sh ent F s B)
    {T : Bool → State} (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) {x : Buf}
    (hx : x ∈ sh.outs ++ sh.cells.map cellBuf) {a : BitVec 64}
    (ha : InBuf x a) : IsRw (T b).mem a := by
  have hall : x ∈ sh.all := by
    rcases List.mem_append.1 hx with h | h
    · exact mem_allW_outs h
    · unfold Shape.all; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hk := hT.permC hH H b (H.bufs b hall ha).1
  exact isRw_of_kept hk.1 hk.2 (H.rwOut b hx ha)

/-- The frame stays read-write after inner calls. -/
theorem WHc.rwF (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) (o n : Nat) (h : o + n ≤ F) :
    RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf := H.frame (H.frameB (o + i) (by omega))
  have hk := (hT.acc b).1.2.1 _ (Or.inl (H.stkO b _ hf))
  exact isRw_of_kept hk.1 hk.2 (H.stkRw b _ hf).1

/-- `WHc` across own steps that write registers other than `x19`–`x29` and `x31`. -/
theorem WHc.step (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T T' : Bool → State}
    (h : WHc HInv EInv env p sh s B F M R w T)
    (hg : Good T') (hm : ∀ b, (T' b).mem = (T b).mem) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : WHc HInv EInv env p sh s B F M R w T' := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨hg, fun b => imageLoaded_of_mem (h.il b) (hm b), fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a _ => by rw [hm b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hm b]; exact ⟨rfl, rfl⟩,
        hos b, htp b⟩,
    fun b a ha => by rw [hm b]; exact h.fr b a ha,
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi, fun a => by rw [hm, hm]; exact lperm a,
      fun a => by rw [hm, hm]; exact lvm a, fun a ha => by rw [hm, hm]; exact lmem a ha,
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [(hg false).2.2, (hg true).2.2], by rw [he, he]; exact lexcl,
      by rw [(hg false).2.1, (hg true).2.1], by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i h1 h2).trans (h.keep b i h1 h2)⟩
  rcases wcs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

/-- `WHc` across a store of `v` (the same in both runs) to the cell. -/
theorem WHc.st (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T T' : Bool → State}
    (h : WHc HInv EInv env p sh s B F M R w T) {v : Bool → BitVec 64} (hvv : v false = v true)
    (hm : ∀ b, (T' b).mem = (T b).mem.write64 p.cell (v b)) (hsp : ∀ b, (T' b).sp = (T b).sp)
    (hos : ∀ b, (T' b).os = (T b).os) (htp : ∀ b, (T' b).tpidrEl0 = (T b).tpidrEl0)
    (hv : ∀ b, (T' b).vregs = (T b).vregs) (hf : ∀ b, (T' b).fpsr = (T b).fpsr)
    (he : ∀ b, (T' b).exclFails = (T b).exclFails)
    (hst : ∀ b, (T' b).status = (T b).status) (hdit : ∀ b, (T' b).dit = (T b).dit)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T' b).regs.read i = (T b).regs.read i)
    (h30 : (T' false).regs.read 30#5 = (T' true).regs.read 30#5)
    (h31 : ∀ b, (T' b).regs.read 31#5 = (T b).regs.read 31#5)
    (hpc : (T' false).pc = (T' true).pc) : WHc HInv EInv env p sh s B F M R w T' := by
  have hcI := H.cellInSet
  have hcm := H.cellMem
  have hrw : ∀ b, RwN (T b).mem p.cell 8 := fun b i hi =>
    h.rwOut hH H b hcm (hcI i hi)
  have wr : ∀ b, Wrote (InBuf (cellBuf p.cell)) (T b).mem (T' b).mem := fun b => by
    rw [hm b]; exact Wrote.w64 _ hcI (hrw b)
  have notImg : ∀ x, InBuf (cellBuf p.cell) x → ¬ InImage x := fun x hx =>
    (H.callerMem hH (H.bufs false H.cellAll hx).1).1
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    h.low
  refine ⟨fun b => ⟨code_wrote_q806x (h.good b).1 (wr b) notImg, by rw [hst]; exact (h.good b).2.1,
      by rw [hdit]; exact (h.good b).2.2⟩,
    fun b => imageLoaded_wrote (h.il b) (wr b) notImg, fun b => (hsp b).trans (h.sp b),
    fun b => acc_quiet hH hErr (H.A b) H.obj (h.acc b)
      ⟨fun a ha => ⟨(wr b).perm a, (wr b).vm a, (wr b).rd a (fun hc =>
        ha (Or.inr ⟨_, hcm, hc⟩))⟩, fun a _ => ⟨(wr b).perm a, (wr b).vm a⟩, hos b, htp b⟩,
    fun b a ha => ((wr b).rd a (fun hc => H.bufNF b H.cellAll hc ha)).trans (h.fr b a ha),
    ⟨fun i hi => ?_, fun i hi => by rw [hv, hv]; exact lvlo i hi,
      fun i hi => absurd trivial hi, fun hi => absurd trivial hi,
      fun a => by rw [(wr false).perm, (wr true).perm]; exact lperm a,
      fun a => by rw [(wr false).vm, (wr true).vm]; exact lvm a,
      fun a ha => by
        rw [hm, hm, hvv]; exact read8_write64_cong _ _ _ _ _ (fun _ => lmem a ha),
      by rw [hsp, hsp]; exact lsp, hpc, by rw [htp, htp]; exact ltp, by rw [hf, hf]; exact lfpsr,
      by rw [hdit, hdit]; exact ldit, by rw [he, he]; exact lexcl,
      by rw [hst, hst]; exact lst, by rw [hos, hos]; exact los⟩,
    fun b i h1 h2 => by rw [hv b]; exact h.vlo b i h1 h2,
    fun b i h1 h2 => (hr b i h1 h2).trans (h.keep b i h1 h2)⟩
  rcases wcs_pub hi with rfl | rfl
  · exact h30
  · rw [h31, h31]; exact lreg _ hi

end

set_option maxHeartbeats 2000000 in
/-- A `memset(dst, 0, n)` of an output buffer from `WHc` states. -/
theorem reach_setW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64}
    {w : Live × List (BitVec 32)} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k)) (H : WHyp HInv EInv env p sh ent F s B) {U : Bool → State}
    (hU : WHc HInv EInv env p sh s B F M R w U) (hpc : ∀ b, (U b).pc = memsetAddr)
    {ret : BitVec 64}
    (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites memsetAddr)
    (hne : memsetAddr ≠ ret) {dst : BitVec 64} {n : Nat} (hdst : (dst, n) ∈ sh.outs)
    (hx0 : ∀ b, (U b).regs.read 0#5 = dst) (hx1 : ∀ b, (U b).regs.read 1#5 = 0#64)
    (hx2 : ∀ b, (U b).regs.read 2#5 = len64 n)
    (hcont : ∀ T : Bool → State, WHc HInv EInv env p sh s B F M R w T →
      (∀ b, (T b).pc = ret) → Reach k s T Q) : Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hF := H.hF
  have hF0 := H.hF0
  have hall := mem_allW_outs hdst
  have hlt : dst.toNat + n ≤ 2 ^ 48 := H.lt48 hall
  have htop := H.topN
  have hsb : ∀ a, stackBelow p.stackLo B a → stackBelow p.stackLo (B + BitVec.ofNat 64 F) a := by
    intro a ha; unfold stackBelow at ha ⊢; rw [htop]; omega
  have hsbs : ∀ b a, stackBelow p.stackLo B a → stackBelow p.stackLo (s b).sp a := by
    intro b a ha; rw [H.sp b]; exact hsb a ha
  have hframeNS : ∀ a, InRange B F a → ¬ stackBelow p.stackLo B a := by
    intro a ha h; unfold InRange at ha; unfold stackBelow at h; omega
  refine reach_call hM.memset (setArgsW p sh (B + BitVec.ofNat 64 F) dst n) hpc
    (fun b => (hU.good b).2.1) hU.il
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
      · have : i = 0 := by simp [setShape, setArgsW] at hi; omega
        subst this
        exact hx0 b
      · have : i.toNat < 3 := by simpa [setShape] using hi
        exact absurd h.1 (by omega)
      · rcases h.2 with h | h
        · exact absurd h (by decide)
        · exact H.x30 h
      · intro x hx
        simp [setShape, setArgsW] at hx
        subst hx
        exact ⟨by show n < 2 ^ 64; have := hlt; omega, by show dst.toNat + n ≤ 2 ^ 64; omega⟩
      · intro x hx; simp [setShape] at hx
      · intro x hx a ha
        simp [setShape, setArgsW] at hx; subst hx
        exact hU.rwOut hH H b (List.mem_append_left _ hdst) ha
      · intro x hx a ha hs
        simp [setShape, setArgsW] at hx
        subst hx
        rw [hU.sp b] at hs
        exact (H.bufs b hall ha).2.1 (hsbs b a hs)
      · intro x hx a ha hf
        simp [setShape, setArgsW] at hx; subst hx
        exact (H.callerMem hH (H.bufs b hall ha).1).1 (frozen_image hf)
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
    have hfr : ∀ b a, InRange B F a → (T b).mem.read8 a = (U b).mem.read8 a := by
      intro b a ha
      refine ((pp b).2.1 a ?_).2.2
      rintro (⟨x, hx, hin⟩ | hs)
      · simp [setShape, setArgsW] at hx; subst hx
        exact H.bufNF b hall hin ha
      · rw [hU.sp b] at hs; exact hframeNS a ha hs
    have hc : WHc HInv EInv env p sh s B F M R w T := by
      refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (pp b).1.1, (hpT b).2.1.trans (hU.good b).2.2⟩,
        hilT, fun b => (pp b).1.2.2.1.trans (hU.sp b), fun b => ?_,
        fun b a ha => (hfr b a ha).trans (hU.fr b a ha), lowEq_mono ?_ hlT,
        fun b i h1 h2 => ((pp b).1.2.2.2.2 i h1 h2).trans (hU.vlo b i h1 h2),
        fun b i h1 h2 => ((pp b).1.2.2.2.1 i h1 h2).trans (hU.keep b i h1 h2)⟩
      · refine acc_quiet hH hErr (H.A b) H.obj (hU.acc b) (quiet_of_plainPost (pp b) ?_)
        rintro a (⟨x, hx, hin⟩ | hs)
        · simp [setShape, setArgsW] at hx; subst hx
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

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWPut
/-!
# q798 seal wrappers: the `ERR_put_error` call from `WG` states

`reach_putW`: at `ERR_put_error` (`x0 = 30`, `x2 = reason`, `x0`-`x4` public, `x30 = ret`), from
a `WG` state, the call meets `ErrOk.put` and the runs continue from `WHc` states at `ret` (frame
snapshot and callee-saved registers those at the call).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

set_option maxHeartbeats 4000000 in
theorem reach_putW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {U : Bool → State} (hG : WG s B F U)
    (hpc : ∀ b, (U b).pc = errPutAddr) {ret : BitVec 64}
    (h30 : ∀ b, (U b).regs.read 30#5 = ret) (hret : ret ∈ returnSites errPutAddr)
    (hne : errPutAddr ≠ ret) {reason : Nat} (hrs : reason < 2 ^ 32)
    (hx0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = BitVec.ofNat 32 30)
    (hx2 : ∀ b, ((U b).regs.read 2#5).setWidth 32 = BitVec.ofNat 32 reason)
    (hpub : ∀ i : BitVec 5, i.toNat < 5 → (U false).regs.read i = (U true).regs.read i)
    (hhi : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 → 29 < i.toNat →
      (U b).regs.read i = (s b).regs.read i)
    (hcont : ∀ (T : Bool → State) (w : Live × List (BitVec 32)),
      WHc HInv EInv env p sh s B F (fun b => (U b).mem) (fun b i => (U b).regs.read i) w T →
      (∀ b, (T b).pc = ret) → Reach k s T Q) :
    Reach k s U Q := by
  have hal := H.al
  have hlo := H.lo
  have h48 := H.h48
  have hF := H.hF
  have hF0 := H.hF0
  have htop := H.topN
  have uS := hG.sp
  have hgU := hG.good
  have hq1 := fun b => WG.quiet H hG b
  have hspU : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [uS b, H.spn b]; omega
  have h30s := H.x30
  have h30' : ¬ (secG p (B + BitVec.ofNat 64 F)).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  have hpub' : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + BitVec.ofNat 64 F)).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have hsec' : ∀ b a, (secG p (B + BitVec.ofNat 64 F)).mem a →
      p.sec.mem a ∨ GW p sh (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [H.sp b]; exact h))
  refine reach_call (hErr.put env) (putArgs p (secG p (B + BitVec.ofNat 64 F)) 30 reason)
    hpc (fun b => (hgU b).2.1) (fun b => hG.il H b) ?_
    (fun b => ?_) ?_ (fun b => by rw [uS b, H.spn b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, h30 b] at h
      exact hne h
    · rw [(hgU b).2.1] at h; cases h
    · rw [(hgU b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hgU b).2.2, by rw [uS b]; exact hal, by
        show (U b).regs.read 30#5 ∈ _
        rw [h30 b]; exact hret,
      errCallPre_of hH hErr (H.A b) H.allocs (hq1 b) (hspU b)
        (by rw [uS b]; unfold errStackNeed; omega) (hsec' b) h30' 30 reason, hx0 b, hx2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), hrs,
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub'⟩
  · refine WG.low H hG (fun i hi => ?_)
      (fun i h => h) (fun i h => h) trivial (fun a _ h => Or.inl h)
      (fun a ha hF => absurd (Or.inr (H.frame hF)) ha) (by rw [hpc, hpc])
    have hlt := i.isLt
    rcases Nat.lt_or_ge i.toNat 5 with h | h
    · exact hpub i h
    · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
      have h29 : 29 < i.toNat := by
        rcases Nat.lt_or_ge 29 i.toNat with h' | h'
        · exact h'
        · exact absurd ⟨h, Or.inl h'⟩ hi
      rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
      · have : i = 30#5 := by bv_omega
        subst this; rw [h30, h30]
      · have e31 : i = 31#5 := by bv_omega
        have n30 : i ≠ 30#5 := by rw [e31]; decide
        rw [hhi false i h n30 h29, hhi true i h n30 h29]
        exact H.low.1 i hs
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = ret := fun b => ((habi b).2.1).trans (h30 b)
  have tF : ∀ b a, InRange B F a → (T b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    ((hpost b).1.2.1 a (notFp_frameW hH H (uS b) (fun a h => by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)) ha)).2.2
  refine hcont T (N, errPush p.Q (errPack 30 reason)) ?_ tP
  refine ⟨fun b => ⟨code_of_loaded_q806x (hilT b), (habi b).1, (hpT b).2.1.trans (hgU b).2.2⟩, hilT,
    tS, fun b => acc_put hH hErr (H.A b) H.obj (hq1 b) (hspU b) (hpost b) (hpT b).1,
    tF, lowEq_mono ?_ hlT,
    fun b i h1 h2 => ((habi b).2.2.2.2 i h1 h2).trans (by rw [hG.vregs b]),
    fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2⟩
  refine ⟨fun i h => ?_, fun i h => ?_, fun i h => trivial, fun h => trivial, fun a h => ?_⟩
  · rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact Or.inr (by omega)
  · exact h
  · rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [uS false] at h
      refine Or.inr (Or.inr (Or.inl ?_))
      unfold stackBelow at h ⊢
      rw [htop]
      exact ⟨h.1, by omega⟩

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWFin
/-!
# q798 seal wrappers: the return

`fin_closeW`: the states after the epilogue's `ret` (memory of a `WHc` state, the entry `sp`,
the callee-saved registers and `x30` restored, `x0 = v`) satisfy `WFinQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

set_option maxHeartbeats 4000000 in
theorem fin_closeW {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
    {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}
    {lim : Nat}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) {S' : Bool → State}
    (sM : ∀ b, (S' b).mem = (T b).mem) (sS : ∀ b, (S' b).sp = (s b).sp)
    (sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).fpsr = (T b).fpsr ∧ (S' b).exclFails = (T b).exclFails)
    (sP : ∀ b, (S' b).pc = (s b).regs.read 30#5)
    (sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i)
    (sK : ∀ b (i : BitVec 5), i.toNat ≤ 18 ∨ i = 31#5 → (S' b).regs.read i = (T b).regs.read i)
    {v : BitVec 64} (h0 : ∀ b, (S' b).regs.read 0#5 = v)
    (hv : v.setWidth 32 ≠ 0#32 → ∀ b, readLe (T b).mem p.cell 8 ≤ lim) :
    Reach k s S' (WFinQ HInv EInv env p sh lim s) := by
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sR b i h1 (by omega),
      fun i h1 h2 => by rw [(sF b).2.2.2.2.1]; exact hT.vlo b i h1 h2⟩
  have hacc := fun b => acc_final (acc_quiet hH hErr (H.A b) H.obj (hT.acc b)
    ⟨fun a _ => by rw [sM b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [sM b]; exact ⟨rfl, rfl⟩,
      (sF b).2.2.1, (sF b).2.2.2.1⟩) (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hT.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩) ⟨fun b => imageLoaded_of_mem
    (hT.il b) (sM b), w, ?_, fun b => ⟨(hacc b).2.2, by rw [(sF b).2.1, H.dit b], (hacc b).1,
      fun c h => cinv_of_read8 h (hacc b).2.1, (hacc b).2.1, fun hr => ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [sS, sS]; exact lsp,
      by rw [sP, sP]; exact lreg 30 H.x30, by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1],
      by rw [(sF false).2.2.2.2.2.2, (sF true).2.2.2.2.2.2]; exact texcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0' : i = 0#5
      · subst h0'; rw [h0, h0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31) with
        h | h | h
      · exact absurd (Or.inr ⟨h, h0'⟩) hi
      · rw [sR false i h.1 h.2, sR true i h.1 h.2]; exact lreg i hs
      · have e : i = 31#5 := by bv_omega
        rw [sK false i (Or.inr e), sK true i (Or.inr e)]
        exact treg i (by rintro (h' | h'); exact hs h'; omega)
    · rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tvlo i hi
    · rw [sM, sM]; exact tperm a
    · rw [sM, sM]; exact tvm a
    · rw [sM, sM]
      refine tmem a ?_
      intro h
      apply ha
      show p.sec.mem a ∨ ((∃ x ∈ sh.outs, InBuf x a) ∨
        stackBelow p.stackLo (s false).sp a ∨ CtxObj p.q a ∨ False)
      rw [H.sp false]; exact h
  · rw [sM b]
    have e : retInt (S' b) = v.setWidth 32 := by
      unfold retInt
      rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, h0 b]
    rw [e] at hr
    exact hv hr b

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSBase
/-!
# q798 `EVP_AEAD_CTX_seal` (0x1005408-0x10054d7): frame, entry facts, invariants

Frame `B = sp - 0x70`: `[B]` `&aadvec`, `[B+8]` 1 (sealv's stack arguments), `[B+0x18]` the
`CRYPTO_IVEC` `{ad, ad_len}`, `[B+0x28]` the `CRYPTO_IOVEC` `{out, in, in_len}`, `[B+0x40]` x29,
`[B+0x48]` x30, `[B+0x50]` x22, `[B+0x58]` x21, `[B+0x60]` x20, `[B+0x68]` x19. Callee-saved copies:
`x19 = out_len`, `x20 = max_out_len`, `x21 = out`, `x22 = in_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem returnSites_seal : returnSites ctxSealAddr = [0x1002d50#64] := by decide +kernel
theorem site_putS : (0x1005454#64 : BitVec 64) ∈ returnSites errPutAddr := by decide +kernel
theorem site_setS : (0x10054bc#64 : BitVec 64) ∈ returnSites memsetAddr := by decide +kernel

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

theorem WHyp.hraS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) (b : Bool)
    (x : BitVec 64) (h1 : 0x1005408 ≤ x.toNat) (h2 : x.toNat < 0x10054d8) :
    x ≠ (s b).regs.read 30 := by
  intro e
  have hm := H.ra b
  rw [returnSites_seal, ← e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm; simp at h1

/-- The argument registers. -/
theorem WHyp.argsS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) (b : Bool) :
    (s b).regs.read 0#5 = p.q ∧ (s b).regs.read 1#5 = p.out.1 ∧
    (s b).regs.read 2#5 = p.cell ∧ (s b).regs.read 3#5 = len64 p.out.2 ∧
    (s b).regs.read 4#5 = p.nonce.1 ∧ (s b).regs.read 5#5 = len64 p.nonce.2 ∧
    (s b).regs.read 6#5 = p.inp.1 ∧ (s b).regs.read 7#5 = len64 p.inp.2 := by
  obtain ⟨_, ⟨ha, _⟩, _, _⟩ := apiPre_parts (H.A b)
  refine ⟨ha 0 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 1 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 2 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 3 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 4 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 5 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 6 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape]),
    ha 7 (by simp [sealOpenShape]) (by omega) (by simp [sealOpenShape])⟩

end

/-! ## Reading the frame after inner calls -/

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {ent : BitVec 64} {F : Nat} {s : Bool → State} {B : BitVec 64}
  {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64} {w : Live × List (BitVec 32)}

theorem WHc.rd64 (H : WHyp HInv EInv env p sh ent F s B) {T : Bool → State}
    (hT : WHc HInv EInv env p sh s B F M R w T) (b : Bool) (o : Nat) (ho : o + 8 ≤ F) :
    (T b).mem.read64 (B + BitVec.ofNat 64 o) = (M b).read64 (B + BitVec.ofNat 64 o) :=
  read64_congr (P := InRange B F) (fun a ha => hT.fr b a ha) _ (H.inF o 8 ho)

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSTail
/-!
# q798 `EVP_AEAD_CTX_seal`: after the inner calls (0x1005490-0x10054d4)

```
1005490 cbz w0, 10054a8           ; sealv failed
1005494 ldr x8, [x19]
1005498 mov w0, #1
100549c add x8, x8, x22           ; *out_len += in_len
10054a0 str x8, [x19]
10054a4 b 10054c4
10054a8 cbz x20, 10054bc          ; the cleanup: max_out_len == 0
10054ac mov x0, x21
10054b0 mov w1, wzr
10054b4 mov x2, x20
10054b8 bl memset                 ; memset(out, 0, max_out_len)
10054bc mov w0, wzr
10054c0 str xzr, [x19]            ; *out_len = 0
10054c4 ldp x20, x19, [sp, #0x60]
10054c8 ldp x22, x21, [sp, #0x50]
10054cc ldp x29, x30, [sp, #0x40]
10054d0 add sp, sp, #0x70
10054d4 ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {M : Bool → Memory} {R : Bool → BitVec 5 → BitVec 64}
  {w : Live × List (BitVec 32)}

set_option maxHeartbeats 8000000 in
/-- The epilogue. -/
theorem epiS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (sealOpenShape p) s B 112 M R w T)
    (hM : ∀ b, SlotsS (s b) B (M b))
    (hR : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → R b i = (s b).regs.read i)
    (hpc : ∀ b, (T b).pc = 0x10054c4#64) {v : BitVec 64} (h0 : ∀ b, (T b).regs.read 0#5 = v)
    (hv : v.setWidth 32 ≠ 0#32 → ∀ b, readLe (T b).mem p.cell 8 ≤ p.out.2) :
    Reach k s T (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have hal := H.al
  have h48 := H.h48
  have e104 : B + 0x60#64 + 8#64 = B + 104#64 := by rw [BitVec.add_assoc]; rfl
  have e88 : B + 0x50#64 + 8#64 = B + 88#64 := by rw [BitVec.add_assoc]; rfl
  have e72 : B + 0x40#64 + 8#64 = B + 72#64 := by rw [BitVec.add_assoc]; rfl
  have rw8 := fun b o (h : o + 8 ≤ 112) => WHc.rwF H hT b o 8 h
  have rd := fun b o (h : o + 8 ≤ 112) => WHc.rd64 H hT b o h
  -- ldp x20, x19, [sp, #0x60]
  refine stepLdp 0x10054c4#64 0x44c4 20#5 19#5 (.Offset .sp 0x60#64) (B + 0x60#64)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl hT.good hpc (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x60#64) (fun b => ea_sp (hT.sp b) 0x60#64)
    (fun b => rw8 b 96 (by omega))
    (fun b => by rw [e104]; exact rw8 b 104 (by omega))
    (fun b => (rd b 96 (by omega)).trans (hM b).2.2.2.2.1)
    (fun b => by rw [e104]; exact (rd b 104 (by omega)).trans (hM b).2.2.2.2.2) ?_
  -- ldp x22, x21, [sp, #0x50]
  refine stepLdp 0x10054c8#64 0x44c8 22#5 21#5 (.Offset .sp 0x50#64) (B + 0x50#64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x50#64) (fun b => ea_sp (hT.sp b) 0x50#64)
    (fun b => rw8 b 80 (by omega))
    (fun b => by rw [e88]; exact rw8 b 88 (by omega))
    (fun b => (rd b 80 (by omega)).trans (hM b).2.2.1)
    (fun b => by rw [e88]; exact (rd b 88 (by omega)).trans (hM b).2.2.2.1) ?_
  -- ldp x29, x30, [sp, #0x40]
  refine stepLdp 0x10054cc#64 0x44cc 29#5 30#5 (.Offset .sp 0x40#64) (B + 0x40#64)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5) (by rfl) rfl (by omega)
    (by omega) rfl rfl (fun b => hT.good b) (fun b => rfl)
    (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => chk_sp (hT.sp b) hal 0x40#64) (fun b => ea_sp (hT.sp b) 0x40#64)
    (fun b => rw8 b 64 (by omega))
    (fun b => by rw [e72]; exact rw8 b 72 (by omega))
    (fun b => (rd b 64 (by omega)).trans (hM b).1)
    (fun b => by rw [e72]; exact (rd b 72 (by omega)).trans (hM b).2.1) ?_
  -- add sp, sp, #0x70
  have hspA : ∀ b, ((T b).sp + (0x070#12 : BitVec 12).zeroExtend 64).toNat ≤ (s b).sp.toNat := by
    intro b
    rw [hT.sp b, H.spn b,
      show (0x070#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 112 from rfl,
      toNat_add_of_q806x _ _ (by omega)]
    exact Nat.le_refl _
  refine stepA_q806x 0x10054d0#64 0x44d0 (.addSubImm .W64 .ADD .sp .sp 0x070#12 false)
    (fun _ t => { t with sp := t.sp + (0x070#12 : BitVec 12).zeroExtend 64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_addsp _ _) ?_ (hspf := fun b _ => hspA b)
  -- ret
  refine stepA_q806x 0x10054d4#64 0x44d4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hT.good b) (fun b => rfl) (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sR : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (s b).regs.read i := by
    intro b i h1 h2
    by_cases hc : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 29#5 ∨ i = 30#5
    · subst hS'
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    · have n : ∀ j : BitVec 5, (j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 29#5 ∨
          j = 30#5) → i ≠ j := fun j hj e => hc (e ▸ hj)
      have h28 : i.toNat ≤ 28 := by
        have a1 : i ≠ 29#5 := n _ (by decide)
        have a2 : i ≠ 30#5 := n _ (by decide)
        bv_omega
      have h23 : 23 ≤ i.toNat := by
        have a1 : i ≠ 19#5 := n _ (by decide)
        have a2 : i ≠ 20#5 := n _ (by decide)
        have a3 : i ≠ 21#5 := n _ (by decide)
        have a4 : i ≠ 22#5 := n _ (by decide)
        bv_omega
      subst hS'
      simp only [rd_write_q806x, n 19#5 (by decide), n 20#5 (by decide), n 21#5 (by decide),
        n 22#5 (by decide), n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
      rw [hT.keep b i h1 (by omega), hR b i h23 h28]
  have sK : ∀ b (i : BitVec 5), i.toNat ≤ 18 ∨ i = 31#5 →
      (S' b).regs.read i = (T b).regs.read i := by
    intro b i hi
    have n : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → i ≠ j := by
      rintro j h1 h2 rfl
      rcases hi with h | h
      · omega
      · subst h; simp at h2
    subst hS'
    simp only [rd_write_q806x, n 19#5 (by decide) (by decide), n 20#5 (by decide) (by decide),
      n 21#5 (by decide) (by decide), n 22#5 (by decide) (by decide),
      n 29#5 (by decide) (by decide), n 30#5 (by decide) (by decide), ↓reduceIte]
  refine fin_closeW hH hErr H hT (fun b => by subst hS'; rfl)
    (fun b => by subst hS'; show (T b).sp + _ = _; rw [hT.sp b, H.sp b]; rfl)
    (fun b => by subst hS'; exact ⟨(hT.good b).2.1, (hT.good b).2.2, rfl, rfl, rfl, rfl, rfl⟩)
    (fun b => by subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    sR sK (fun b => by rw [sK b 0#5 (Or.inl (by decide)), h0 b]) hv

set_option maxHeartbeats 4000000 in
/-- 0x10054bc: `mov w0, wzr; str xzr, [x19]`, then the epilogue. -/
theorem fin0S (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (sealOpenShape p) s B 112 M R w T)
    (hM : ∀ b, SlotsS (s b) B (M b)) (hR : RS p s R)
    (hpc : ∀ b, (T b).pc = 0x10054bc#64) :
    Reach k s T (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have hcI := H.cellInSet
  -- mov w0, wzr
  refine stepA_q806x 0x10054bc#64 0x44bc (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- str xzr, [x19]
  refine stepStr_q806x 0x10054c0#64 0x44c0 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.cell (fun _ => 0#64)
    (by rfl) rfl (by omega) (by omega) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b i hi => hT.rwOut hH H b H.cellMem (hcI i hi)) (fun _ => rfl) ?_
  · rw [ea_reg (by rfl) 0#64]
    show (((T b).regs.write 0#5 0#64).read 19#5 + 0#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hT.keep b _ (by decide) (by decide), hR.r19 b,
      BitVec.add_zero]
  refine epiS hH hErr H (WHc.st hH hErr H hT (v := fun _ => 0#64) rfl (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b => rfl) (fun b => rfl)
    (fun b i h1 h2 => rd_ne _ _ _ _ (lo_ne h1 (by decide)))
    (by show ((T false).regs.write 0#5 0#64).read 30#5 = ((T true).regs.write 0#5 0#64).read 30#5
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hT.x30 H)
    (fun b => rd_ne _ _ _ _ (by decide)) rfl) hM hR.keep
    (fun b => rfl) (v := 0#64) (fun b => rd_same _ _ _) (fun h => absurd (by decide) h)

set_option maxHeartbeats 4000000 in
/-- 0x10054a8: the output `memset` (unless `max_out_len` is zero), then `fin0S`. -/
theorem failS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {T : Bool → State}
    (hT : WHc HInv EInv env p (sealOpenShape p) s B 112 M R w T)
    (hMs : ∀ b, SlotsS (s b) B (M b)) (hR : RS p s R)
    (hpc : ∀ b, (T b).pc = 0x10054a8#64) :
    Reach k s T (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have hob : p.out.1.toNat + p.out.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [sealOpenShape]))
  have r20 : ∀ b, (T b).regs.read 20#5 = len64 p.out.2 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r20 b)
  have r21 : ∀ b, (T b).regs.read 21#5 = p.out.1 := fun b =>
    (hT.keep b _ (by decide) (by decide)).trans (hR.r21 b)
  by_cases hz : p.out.2 = 0
  · refine stepA_q806x 0x10054a8#64 0x44a8 (.cbz .W64 false (.gpr 20#5) 0x14#64)
      (fun _ t => { t with pc := t.pc + 0x14#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
      (fun b => H.hraS b _ (by decide) (by decide)) (fun b => Q791.Ctx.exec_cbz_z' _ _ _ rfl (by
        rw [r20 b, hz]; rfl)) ?_
    exact fin0S hH hErr H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
      (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl)
      (by show (T false).pc + 0x14#64 = (T true).pc + 0x14#64; rw [hpc, hpc])) hMs hR
      (fun b => by show (T b).pc + 0x14#64 = _; rw [hpc b]; rfl)
  have hnz : len64 p.out.2 ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact hz (by simpa using this)
  refine stepA_q806x 0x10054a8#64 0x44a8 (.cbz .W64 false (.gpr 20#5) 0x14#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpc
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      rw [r20 b]; exact hnz)) ?_
  -- mov x0, x21
  refine stepA_q806x 0x10054ac#64 0x44ac (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x10054b0#64 0x44b0 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov x2, x20
  refine stepA_q806x 0x10054b4#64 0x44b4 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- bl memset
  refine stepA_q806x 0x10054b8#64 0x44b8 (.bl 0x8348#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x8348#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hT.good b)
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  have e30 : ∀ b, (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = 0x10054bc#64 := fun b => by
    rw [hpc b]; rfl
  refine reach_setW hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i h1 h2 => by
      simp only [rd_write_q806x, lo_ne h1 (d := 0#5) (by decide), lo_ne h1 (d := 1#5) (by decide),
        lo_ne h1 (d := 2#5) (by decide), (show i ≠ 30#5 by rintro rfl; simp at h2), if_false])
    (by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (by simp only [hpc]))
    (fun b => by show (T b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 0x8348#64 = _; rw [hpc b]; rfl)
    (ret := 0x10054bc#64)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e30])
    site_setS (by decide) (dst := p.out.1) (n := p.out.2) (by simp [sealOpenShape])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r21 b])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, r20 b])
    (fun T' hT' hpc' => fin0S hH hErr H hT' hMs hR hpc')

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSPro
/-!
# q798 `EVP_AEAD_CTX_seal`: the prologue (0x1005408-0x1005430) and the `BUFFER_TOO_SMALL` error

```
1005408 sub sp, sp, #0x70
100540c stp x22, x21, [sp, #0x50]
1005410 mov x22, x7               ; in_len
1005414 mov x7, x5                ; nonce_len
1005418 stp x20, x19, [sp, #0x60]
100541c mov x20, x3               ; max_out_len
1005420 mov x19, x2               ; out_len
1005424 mov x21, x1               ; out
1005428 subs x5, x3, x22          ; max_out_len - in_len
100542c stp x29, x30, [sp, #0x40]
1005430 add x29, sp, #0x40
1005434 b.hs 1005458              ; max_out_len >= in_len: the call
1005438 adrp x3, 0x1000000
100543c add x3, x3, #0x280
1005440 mov w0, #0x1e
1005444 mov w1, wzr
1005448 mov w2, #0x67
100544c mov w4, #0x8e
1005450 bl ERR_put_error          ; ErrOk.put, lib 30, reason 103
1005454 b 10054a8                 ; the cleanup
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem cond_csB (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).snd = decide (y.toNat ≤ x.toNat) := by
  show (AddWithCarry64 x (~~~y) true).2.c = _
  rw [addWC_c]

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- The prologue: from the entry to `GS` at 0x1005434. -/
theorem prologueS (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B)
    (hpc : ∀ b, (s b).pc = 0x1005408#64)
    (hcont : ∀ X, GS p s B X → (∀ b, (X b).pc = 0x1005434#64) →
      (∀ b, (X b).regs.read 5#5 = len64 p.out.2 - len64 p.inp.2) →
      (∀ b, (X b).pstate = (AddWithCarry64 (len64 p.out.2) (~~~(len64 p.inp.2)) true).snd) →
      Reach k s X Q) :
    Reach k s s Q := by
  have h48 := H.h48
  have hlo := H.lo
  have hg : Good s := fun b => ⟨code_of_loaded_q806x (H.il b), H.run b, H.dit b⟩
  have hA : ∀ x, InRange B 112 x → ¬ InImage x := H.frameImg
  have g1 : ∀ b (W : Memory), Wrote (InRange B 112) (s b).mem W → Code W :=
    fun b W w => code_wrote_q806x (hg b).1 w hA
  have al : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ H.al
  have w0 : ∀ b, Wrote (InRange B 112) (s b).mem (s b).mem := fun b => Wrote.refl_q806x _ _
  have ins := H.inF
  have rw' := H.rwF
  -- sub sp, sp, #0x70
  refine stepA_q806x 0x1005408#64 0x4408 (.addSubImm .W64 .SUB .sp .sp 0x070#12 false)
    (fun _ t => { t with sp := B, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hg hpc
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show B.toNat ≤ (s b).sp.toNat; rw [H.spn b]; omega)
  · rw [exec_subsp, H.sp b, show (0x070#12).zeroExtend 64 = BitVec.ofNat 64 112 from rfl,
      BitVec.add_sub_cancel]
  -- stp x22, x21, [sp, #0x50]
  refine stepStp_q806x 0x100540c#64 0x440c (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x50#64)
    (B + BitVec.ofNat 64 80) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    (by rfl) rfl (by omega) (by omega) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 88 8 (by omega))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64_q806x ((s b).regs.read 22#5) (ins 80 8 (by omega))
    (rw' b 80 8 (by omega))).then64_q806x ((s b).regs.read 21#5) (ins 88 8 (by omega))
    (rw' b 88 8 (by omega))
  -- mov x22, x7
  refine stepA_q806x 0x1005410#64 0x4410 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 7#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 7#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100540c#64 + 4#64 : BitVec 64) = 0x1005410#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x7, x5
  refine stepA_q806x 0x1005414#64 0x4414 (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 7#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100540c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005414#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- stp x20, x19, [sp, #0x60]
  refine stepStp_q806x 0x1005418#64 0x4418 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x60#64)
    (B + BitVec.ofNat 64 96) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100540c#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005418#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w1 b).rwN_q806x (rw' b 96 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN_q806x (rw' b 104 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64_q806x ((s b).regs.read 20#5) (ins 96 8 (by omega))
    (rw' b 96 8 (by omega))).then64_q806x ((s b).regs.read 19#5) (ins 104 8 (by omega))
    (rw' b 104 8 (by omega))
  -- mov x20, x3
  refine stepA_q806x 0x100541c#64 0x441c (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005418#64 + 4#64 : BitVec 64) = 0x100541c#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x19, x2
  refine stepA_q806x 0x1005420#64 0x4420 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005418#64 + 4#64 + 4#64 : BitVec 64) = 0x1005420#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x21, x1
  refine stepA_q806x 0x1005424#64 0x4424 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005418#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005424#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- subs x5, x3, x22
  refine stepA_q806x 0x1005428#64 0x4428 (.addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 22#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 5#5 (t.regs.read 3#5 - t.regs.read 22#5),
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~(t.regs.read 22#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x1005418#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x1005428#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_subsr' _ _ _ _ rfl rfl rfl) ?_
  -- stp x29, x30, [sp, #0x40]
  refine stepStp_q806x 0x100542c#64 0x442c (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x40#64)
    (B + BitVec.ofNat 64 64) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by
      show (0x1005418#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) = 0x100542c#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => al) (fun b => rfl)
    (fun b => (w2 b).rwN_q806x (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN_q806x (rw' b 72 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64_q806x ((s b).regs.read 29#5) (ins 64 8 (by omega))
    (rw' b 64 8 (by omega))).then64_q806x ((s b).regs.read 30#5) (ins 72 8 (by omega))
    (rw' b 72 8 (by omega))
  -- add x29, sp, #0x40
  refine stepA_q806x 0x1005430#64 0x4430 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x040#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (B + 64#64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun b => by show (0x100542c#64 + 4#64 : BitVec 64) = 0x1005430#64; decide)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => by
      rw [exec_addfromsp_q806x _ _ _ rfl]; rfl) ?_
  have ra := H.argsS
  refine hcont _ ⟨⟨fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩, fun b => rfl, w3,
      fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => ?_⟩,
    fun b => ?_, ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b i h1 h2 => ?_⟩,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
    (fun b => by show (0x100542c#64 + 4#64 + 4#64 : BitVec 64) = 0x1005434#64; decide)
    (fun b => ?_) (fun b => ?_)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.2.2
  · have n : ∀ d : BitVec 5, (d.toNat < 23 ∨ d.toNat = 29) → i ≠ d := by
      rintro d hd rfl; omega
    simp only [rd_write_q806x, n 29#5 (by decide), n 5#5 (by decide), n 21#5 (by decide),
      n 19#5 (by decide), n 20#5 (by decide), n 7#5 (by decide), n 22#5 (by decide), ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; exact (ra b).2.2.2.2.2.1
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(ra b).2.2.2.1, (ra b).2.2.2.2.2.2.2]
  · show (AddWithCarry64 _ _ true).snd = _
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [(ra b).2.2.2.1, (ra b).2.2.2.2.2.2.2]

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWSErr
/-!
# q798 `EVP_AEAD_CTX_seal`: the length check (0x1005434) and the `BUFFER_TOO_SMALL` error

`errS`: 0x1005438-0x1005454, `ERR_put_error(30, 0, 103, file, 142)` then the cleanup.
`branchS`: `b.hs` on `max_out_len - in_len`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

theorem RS.congr {p : ApiArgs} {s : Bool → State} {R R' : Bool → BitVec 5 → BitVec 64}
    (h : RS p s R) (e : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → R' b i = R b i) :
    RS p s R' :=
  ⟨fun b => (e b _ (by decide) (by decide)).trans (h.r19 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r20 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r21 b),
    fun b => (e b _ (by decide) (by decide)).trans (h.r22 b),
    fun b i h1 h2 => (e b i (by omega) h2).trans (h.keep b i h1 h2)⟩

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {B : BitVec 64}

set_option maxHeartbeats 4000000 in
/-- 0x1005438: `ERR_put_error(30, 0, 103, ...)`, then the cleanup. -/
theorem errS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
    (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005438#64) :
    Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have hG := hX.g
  refine stepA_q806x 0x1005438#64 0x4438 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => H.hraS b _ (by decide) (by decide))
    (fun b => exec_adrp _ _ _ 0x1005438#64 _ rfl (hpc b) (by decide)) ?_
  refine stepA_q806x 0x100543c#64 0x443c (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x1005440#64 0x4440 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005444#64 0x4444 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA_q806x 0x1005448#64 0x4448 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0067#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0067#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x100544c#64 0x444c (.moveWide .W32 .MOVZ (.gpr 4#5) 0x008e#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x008e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  refine stepA_q806x 0x1005450#64 0x4450 (.bl 0xfffffffffffffae8#64)
    (fun _ t => { t with
      regs := t.regs.write 30#5 (t.pc + 4#64),
      pc := t.pc + 0xfffffffffffffae8#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) (fun b => hG.good b)
    (fun b => by show (X b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U hU => ?_
  have uM : ∀ b, (U b).mem = (X b).mem := fun b => by subst hU; rfl
  have uG : WG s B 112 U := hG.step (fun b => by subst hU; exact hG.good b)
    (fun b => by rw [uM b]; exact Wrote.refl_q806x _ _) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; rfl) (fun b => by subst hU; rfl)
    (fun b => by subst hU; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
  have uLo : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 →
      (U b).regs.read i = (X b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU; dsimp only
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  refine reach_putW hH hErr H uG (fun b => by subst hU; dsimp only; rw [hpc b]; rfl)
    (ret := 0x1005454#64) (fun b => by subst hU; dsimp only; rw [rd_same, hpc b]; rfl)
    site_putS (by decide) (reason := 103) (by decide)
    (fun b => by subst hU; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => by subst hU; dsimp only; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun i hi => ?_) (fun b i h5 h30 h29 => ?_) (fun T w hT hpcT => ?_)
  · subst hU; dsimp only
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by
      rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4) with
        h | h | h | h | h
      · left; bv_omega
      · right; left; bv_omega
      · right; right; left; bv_omega
      · right; right; right; left; bv_omega
      · right; right; right; right; bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · have e31 : i = 31#5 := by
      have := i.isLt
      have : i.toNat ≠ 30 := fun e => h30 (by bv_omega)
      bv_omega
    rw [uLo b i h5 h30, e31, hG.r31 b]
  -- after the put: b 0x10054a8
  refine stepA_q806x 0x1005454#64 0x4454 (.b 0x54#64) (fun _ t => { t with pc := t.pc + 0x54#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hT.good hpcT
    (fun b => H.hraS b _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  refine failS hH hErr hM H (WHc.step hH hErr H hT (fun b => hT.good b) (fun b => rfl)
    (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl)
    (fun b i _ _ => rfl) (hT.x30 H) (fun b => rfl)
    (by show (T false).pc + 0x54#64 = (T true).pc + 0x54#64; rw [hpcT, hpcT]))
    (fun b => by rw [uM b]; exact hX.slot b) (hX.rs.congr fun b i h1 h2 => ?_)
    (fun b => by show (T b).pc + 0x54#64 = _; rw [hpcT b]; rfl)
  exact uLo b i (by omega) (by rintro rfl; simp at h2)

set_option maxHeartbeats 4000000 in
/-- 0x1005434: `b.hs` on `max_out_len - in_len`. -/
theorem branchS (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B) {X : Bool → State}
    (hX : GS p s B X) (hpc : ∀ b, (X b).pc = 0x1005434#64)
    (h5 : ∀ b, (X b).regs.read 5#5 = len64 p.out.2 - len64 p.inp.2)
    (hfl : ∀ b, (X b).pstate = (AddWithCarry64 (len64 p.out.2) (~~~(len64 p.inp.2)) true).snd)
    (hcall : ∀ Y : Bool → State, GS p s B Y → (∀ b, (Y b).pc = 0x1005458#64) →
      (∀ b, (Y b).regs.read 5#5 = len64 (p.out.2 - p.inp.2)) → p.inp.2 ≤ p.out.2 →
      Reach k s Y (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s)) :
    Reach k s X (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) := by
  have hob : p.out.1.toNat + p.out.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_outs (by simp [sealOpenShape]))
  have hib : p.inp.1.toNat + p.inp.2 ≤ 2 ^ 48 := H.lt48 (mem_allW_ins (by simp [sealOpenShape]))
  have eo : (len64 p.out.2).toNat = p.out.2 := by
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ei : (len64 p.inp.2).toNat = p.inp.2 := by
    rw [len64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hG := hX.g
  by_cases hle : p.inp.2 ≤ p.out.2
  · refine stepA_q806x 0x1005434#64 0x4434 (.bCond .CS 0x24#64) (fun _ t => { t with pc := t.pc + 0x24#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hraS b _ (by decide) (by decide))
      (fun b => exec_bcond_t' _ _ _ (by rw [hfl b, cond_csB, eo, ei]; simp [hle])) ?_
    refine hcall _ ⟨hG.step (fun b => hG.good b) (fun b => Wrote.refl_q806x _ _) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl),
      hX.slot, hX.rs, hX.r0, hX.r4, hX.r6, hX.r7, hX.r29, hX.r30⟩
      (fun b => by show (X b).pc + 0x24#64 = _; rw [hpc b]; rfl) (fun b => ?_) hle
    show (X b).regs.read 5#5 = _
    rw [h5 b]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, eo, ei]; exact hle), eo, ei, len64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · refine stepA_q806x 0x1005434#64 0x4434 (.bCond .CS 0x24#64) (fun _ t => { t with pc := t.pc + 4#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) hG.good hpc
      (fun b => H.hraS b _ (by decide) (by decide))
      (fun b => exec_bcond_f' _ _ _ (by rw [hfl b, cond_csB, eo, ei]; simp [hle])) ?_
    exact errS hH hErr hM H ⟨hG.step (fun b => hG.good b) (fun b => Wrote.refl_q806x _ _) (fun b => rfl)
      (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl) (fun b => rfl),
      hX.slot, hX.rs, hX.r0, hX.r4, hX.r6, hX.r7, hX.r29, hX.r30⟩
      (fun b => by show (X b).pc + 4#64 = _; rw [hpc b]; rfl)

end

end Q798.SealW
end

section
-- module Solutions.Q806X.Q798.SealWS
/-!
# q798 `EVP_AEAD_CTX_seal` (M16 `CtxOk.seal_`)

`ctx_seal_`: the statement of the stub `Q791.Ctx.ctx_seal_` (`Solutions/Q791/CtxBP.lean`),
verbatim. The run: the prologue (`SealWSPro`), the `max_out_len < in_len` error (`SealWSErr`), the
call of `EVP_AEAD_CTX_sealv` (`SealWSCall`, `SealWSAt`, through `Q798.Sealv.ctx_sealvL`), its
status, the success and failure paths and the epilogue (`SealWSAfter`, `SealWSTail`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.SealW

open Q789 Q789.SealErr Q789.SealErr2 Q791.Ctx Q798.Sealv

/-- The whole function, from the entry. -/
theorem seal_run {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {B : BitVec 64}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k))
    (H : WHyp HInv EInv env p (sealOpenShape p) ctxSealAddr 112 s B)
    (hpc : ∀ b, (s b).pc = 0x1005408#64) :
    Reach k s s (WFinQ HInv EInv env p (sealOpenShape p) p.out.2 s) :=
  prologueS H hpc fun _ hX hpcX h5 hfl =>
    branchS hH hErr hM H hX hpcX h5 hfl fun _ hY hpcY h5Y hle =>
      callS_q806x hk hH hErr hS hM H hY hpcY h5Y hle

/-- `CtxOk.seal_`. -/
theorem ctx_seal__q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hS : GlueSealOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
    ∀ env, CtCallOut (kernelProgram k) ctxSealAddr
    (fun p s => ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (sealOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (sealOpenShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      (retInt s ≠ 0#32 → readLe s.mem p.cell 8 ≤ p.out.2))
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxSealAddr ∧
    (ApiPre HInv EInv env p (sealOpenShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hstk : StackOk p.stackLo ctxStackNeed s₁ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      (hpre false).2.2.2.2.1
    exact h
  have hs1 := hstk.1
  have hs2 := hstk.2.1
  unfold ctxStackNeed at hs1
  have hB : (s₁.sp - 112#64).toNat = s₁.sp.toNat - 112 := sub_toNat (by
    show 112 ≤ s₁.sp.toNat; omega)
  have hal : s₁.sp.toNat % 16 = 0 := (hpre false).2.2.1
  refine seal_run (B := s₁.sp - 112#64) hk hH hErr hS hM ⟨fun b => (hpre b).2.2.2.2.1,
    (hpre false).2.2.2.2.2.1, (hpre false).2.2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2.2,
    fun b => (hpre b).1, fun b => (hpre b).2.1, hrun, hil, fun b => ?_, by rw [hB]; omega,
    by omega, by omega, by rw [hB]; omega, by rw [hB]; omega, fun b => (hpre b).2.2.2.1, hlow,
    rfl, rfl⟩ hpc
  rw [show (BitVec.ofNat 64 112 : BitVec 64) = 112#64 from rfl, BitVec.sub_add_cancel]
  cases b
  · rfl
  · exact hlow.2.2.2.2.2.2.2.1.symm

end Q798.SealW
end

theorem solution : type_of% @Q798.SealW.ctx_seal__q806x_oai := @Q798.SealW.ctx_seal__q806x_oai
