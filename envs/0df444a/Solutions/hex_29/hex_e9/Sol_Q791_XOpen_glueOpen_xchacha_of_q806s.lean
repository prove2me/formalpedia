-- Prove2me | solution 1 for Q791.XOpen.glueOpen_xchacha_of_q806s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:31.734087+00:00
-- url     : https://prove2.me/submissions/3663cf70-fbce-4a6f-8299-b5d575547451

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000
import Theorems.hex_34.hex_d8.Thm_ChachaPolyCt_hchachaOk
import Theorems.hex_07.hex_35.Thm_Q789_ctCallOut_of_nruns_q806s
import Theorems.hex_e8.hex_20.Thm_Q791_Assemble_nruns_of_reach_q806s
import Theorems.hex_f3.hex_75.Thm_Q791_Assemble_pair_facts_q806s

section
-- module Solutions.Q806S.Q789.Compose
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

/-- Error path: own steps and leaf calls, one `ERR_put_error` (its `ErrCallPost` and its
`CtCallOut`'s `EnvKept`), own steps to the return: `ApiPost`, `ObjKept` and `EnvKept` follow, with
no extra hypothesis. -/
theorem apiPost_put (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀)
    {s₁ s₂ s₃ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GW p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂)
    (hq2 : Quiet (GW p sh s₀) s₂ s₃) (hret : AbiReturn s₀ s₃) :
    ApiPost HInv EInv env p sh [] (N, Q') s₀ s₃ ∧ (ObjOk p → ObjKept p.q s₀ s₃) ∧
      EnvKept s₀ s₃ := by
  have hHI0 := hpre.1
  have hq1' := hq1
  have hq2' := hq2
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hmf2, hpk2, hos2, htp2⟩ := hq2'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨hretP, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  -- the put's footprint lies in the method's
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
  have hNfacts : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a := by
    rintro a ⟨e, he, hin⟩
    obtain ⟨_, _, _, _, hall⟩ := hfresh e he
    exact ⟨(hall a hin).2.2.1, (hall a hin).2.1⟩
  refine ⟨⟨⟨hret, ?_, ?_, by rw [hos2, hbsP, hos1], by rw [hos2, hfsP, hos1],
    by rw [hos2, htrP, hos1], by rw [hos2, hsaP, hos1], by rw [hos2, hssP, hos1],
    by rw [hos2, hsmP, hos1], by rw [hos2, hspP, hos1]⟩, hON, ?_, ?_, ?_⟩, ?_,
    envKept_trans (envKept_trans (envKept_quiet hH hpre hq1) henv) (envKept_quiet hH hpre hq2)⟩
  · intro a ha
    have hg : ¬ GW p sh s₀ a := fun hg => ha (heapCallFp_of_gw hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    have h3 := hmf2 a hg
    exact ⟨by rw [h3.1, h2.1, h1.1], by rw [h3.2.1, h2.2.1, h1.2.1], by rw [h3.2.2, h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [(hpk2 a trivial).1, h2.1, (hpk1 a trivial).1],
      by rw [(hpk2 a trivial).2, h2.2, (hpk1 a trivial).2]⟩
  · intro e he
    rw [List.append_nil] at he
    obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (hpk2 a trivial).1 (hpk2 a trivial).2 hrw, hnl, hno, hni⟩
  · have hHF := heapFrame_of_quiet (L := p.L ++ N) hH hpre
      (fun a h => inLive_append.2 (Or.inl h)) hq2
    have := hH.frame _ _ _ _ _ _ _ _ hHI2 hHF
    by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using this
  · exact hErr.frame _ _ _ _ _ hEI2 (errFrame_of_quiet hH hpre hNfacts hq2)
  · intro hobj a ha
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
    rw [(hmf2 a hng).2.2, (hmfP a hnput).2.2, (hmf1 a hng).2.2]

end
end Q789
end

section
-- module Solutions.Q806S.Q789.Fw.Common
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

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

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
-- module Solutions.Q806S.Q789.Fw.Compose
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
-- module Solutions.Q806S.Q789.Fw.Mem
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

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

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

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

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
-- module Solutions.Q806S.Q789.Fw.Exec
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

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hm hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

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

theorem stepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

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

/-- `stp` of two doublewords, without write-back. -/
theorem stepStp (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, execStp, hal b, hea b, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp x29, x30, [sp, #off]!`. -/
theorem stepStpPre (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hno : (sp + off).toNat ≤ sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
    (fun b hb => by show (sp + off).toNat ≤ _; rw [hsp b] at hb; omega)
  · have e : evalAddrMode (S b) (.PreIndex .sp off) = (sp + off, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, CpuState.writeReg64,
      hpc b]
  · have e : (evalAddrMode (S b) (.PreIndex .sp off)).1 = sp + off := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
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
-- module Solutions.Q806S.Q789.Fw.Nest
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
-- module Solutions.Q806S.Q789.Fw.Call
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
-- module Solutions.Q806S.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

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

/-- A further 8-byte write inside `A` at writable bytes. -/
theorem Wrote.then64 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 64)
    (w : Wrote A m m') (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m'.write64 a v) :=
  w.trans (Wrote.w64 v ha (w.rwN h))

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
    rw [toNat_add_of s i (by omega)]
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
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
    omega

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [toNat_add_of _ i (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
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

/-- `ldp x_d1, x_d2` of two doublewords, without write-back, from readable memory. -/
theorem stepLdpR (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 8 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, hr1 b,
      hr2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, hr1 b, hr2 b,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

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

/-- `add xd, sp, #imm` (`mov x29, sp` with `imm = 0`). -/
theorem exec_addfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hd]

theorem exec_subfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub, hd]

/-- `mov sp, xn`. -/
theorem exec_movsp (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD .sp (.gpr n) 0#12 false) s
      = { s with sp := s.regs.read n, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hn]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `and sp, xn, #mask`. -/
theorem exec_andsp (s : State) (n : BitVec 5) (mask : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND .sp (.gpr n) mask) s
      = { s with sp := s.regs.read n &&& mask, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn]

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

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_nop (s : State) : execInstPure .nop s = { s with pc := s.pc + 4#64 } := rfl

theorem exec_adr (s : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d (s.pc + off), pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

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

/-- The bytes `[base + o, base + o + n)` lie in the stack below `sp0 = base + top`. -/
theorem inSet_frame (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64) :
    InSet (stackBelow lo (base + BitVec.ofNat 64 top)) (base + BitVec.ofNat 64 o) n := by
  intro i hi
  unfold stackBelow
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of _ _ (by omega),
    toNat_add_of _ _ (by omega)]
  omega

theorem rwN_frame {m : Memory} (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64)
    (h : ∀ a, stackBelow lo (base + BitVec.ofNat 64 top) a → IsRw m a) :
    RwN m (base + BitVec.ofNat 64 o) n :=
  fun i hi => h _ (inSet_frame lo base top o n hon hb ht i hi)

theorem aligned_of (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem and64_facts (x : BitVec 64) :
    (x &&& 0xffffffffffffffc0#64).toNat % 64 = 0 ∧ (x &&& 0xffffffffffffffc0#64).toNat ≤ x.toNat ∧
      x.toNat < (x &&& 0xffffffffffffffc0#64).toNat + 64 := by
  have e : x &&& 0xffffffffffffffc0#64 = (x >>> 6) <<< 6 := by
    have hm : ∀ i, i < 64 → (0xffffffffffffffc0#64 : BitVec 64).getLsbD i = decide (6 ≤ i) := by
      decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 6
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, Bool.and_true, hi, decide_true, Bool.true_and]
      rw [show 6 + (i - 6) = i by omega]
      have : 6 ≤ i := by omega
      simp [this]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [Nat.reducePow]
  omega

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErrPre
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

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 300000 in
theorem branches {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl tg nl : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : Mid0 s lo b2 tl V)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 tg)
    (hx7 : ∀ b, (s b).regs.read 7#5 = BitVec.ofNat 64 nl)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64) (hnl : nl < 2 ^ 64) (hbad : tg < tl ∨ nl ≠ 12)
    (hcont : ∀ (U : Bool → State) (reason line : Nat), AtPut s lo b2 tl reason line U →
      Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd, pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.x4 b, hx4 b, hm.fr.x25 b, hm.pc b]
    try rfl
  have hc : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd
      = decide (tl ≤ tg) := by
    simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htg, Nat.mod_eq_of_lt htl]
  by_cases hlt : tl ≤ tg
  · -- b.cs taken
    have hc' := hc
    simp only [hlt, decide_true] at hc'
    refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
      (fun _ t => { t with pc := t.pc + 0x20#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_pos hc']
    have hnl12 : nl ≠ 12 := by omega
    refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
      (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_cmpi _ _ _ rfl, hm.x7 b, hx7 b]
    have hz : ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x00c#12).zeroExtend 64)) true).snd = true := by
      simp only [ConditionHolds, addWC_z]
      rw [show (0x00c#12).zeroExtend 64 = BitVec.ofNat 64 12 from rfl]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this
      omega
    refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
      (fun _ t => { t with pc := t.pc + 0x54#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_pos hz]
    refine stepA 0x1003c08#64 11272 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1003c0c#64 11276 (.adr false (.gpr 3#5) 0xffffffffffffc6ba#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc6ba#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x1003c10#64 11280 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c14#64 11284 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1003c18#64 11288 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x79#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x79#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c1c#64 11292 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x80#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x80#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003c20#64 11296 (.bl 0x1318#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1318#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 121 128 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · exact hm.fr.x25 b
    · exact hm.fr.x29 b
    · exact hm.fr.x31 b
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]
  · -- b.cs not taken
    have hc' := hc
    simp only [hlt, decide_false] at hc'
    refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [if_neg (by simp [hc'])]
    refine stepA 0x1003b94#64 11156 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1003b98#64 11160 (.adr false (.gpr 3#5) 0xffffffffffffc72e#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc72e#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x1003b9c#64 11164 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003ba0#64 11168 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1003ba4#64 11172 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x67#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x67#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003ba8#64 11176 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x7c#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x7c#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1003bac#64 11180 (.b 0x74#64)
      (fun _ t => { t with pc := t.pc + 0x74#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
    refine stepA 0x1003c20#64 11296 (.bl 0x1318#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1318#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 103 124 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · exact hm.fr.x25 b
    · exact hm.fr.x29 b
    · exact hm.fr.x31 b
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErrPost
/-!
# q789 seal error path: from `ERR_put_error`'s return to the wrapper's return
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1003c24#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30#5 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [show (s b).regs.read 30 = (s b).regs.read 30#5 from rfl, hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x1003c24#64 11300 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b28#64 11048 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b2c#64 11052 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b30#64 11056 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q789.SealErr
end

section
-- module Solutions.Q806S.Q789.SealErr2Loop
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
  rw [rd_write, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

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
-- module Solutions.Q806S.Q789.SealErr2Pre
/-!
# q789 seal method: the prologue again, remembering `x1`, `x2` and the frame bytes at `b2 + 96`

A copy of `Q789.SealErr.prologue` whose continuation also receives the iovec arguments `x1`, `x2`
(untouched by the prologue) and the writability of the frame (`Mid02`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue2 {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid02 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q789.SealErr2Path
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

theorem cc_false (x : Nat) (hx : x < 2 ^ 64) (hb : callLimit ≤ x) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 x) (~~~0x3fffffffc0#64) true).snd
      = false := by
  have e : (0x3fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 := rfl
  have hle : 274877906880 ≤ x := by unfold callLimit at hb; omega
  simp only [ConditionHolds, e, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [Nat.mod_eq_of_lt (show 274877906880 < 2 ^ 64 by decide), decide_eq_true hle]
  rfl

theorem ne12_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z]
  decide

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
/-- From 0x1003be0 (after the loop, `x8` the sum, at least `2^38 - 64`) to `bl ERR_put_error`. -/
theorem tail2 {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop) (T : Bool → State) (lens : List Nat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hpcT : ∀ b, (T b).pc = 0x1003be0#64)
    (h8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 lens.sum)
    (fr : Fr2 s lo b2 tl T)
    (hcont : ∀ U : Bool → State, AtPut2 s lo b2 tl U → Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- mov x9, #0x3fffffffc0
  refine stepA 0x1003be0#64 11232 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
    (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1003be4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) hpcT (hne _ (by decide))
    (fun b => by rw [exec_movimm _ _ _ rfl, hpcT b]; rfl) ?_
  -- cmp x8, x9
  refine stepA 0x1003be4#64 11236 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.cc not taken
  refine stepA 0x1003be8#64 11240 (.bCond .CC 0x78#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    dsimp only
    rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
      cc_false _ hsum hbig, if_neg (by decide)]
  refine stepA 0x1003bec#64 11244 (.nop)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
  refine stepA 0x1003bf0#64 11248 (.adr false (.gpr 3#5) 0xffffffffffffc6d6#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc6d6#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1003bf4#64 11252 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1003bf8#64 11256 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x1003bfc#64 11260 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x75#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x75#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1003c00#64 11264 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x8c#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x8c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1003c04#64 11268 (.b 0x1c#64)
    (fun _ t => { t with pc := t.pc + 0x1c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
  refine stepA 0x1003c20#64 11296 (.bl 0x1318#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1318#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
    fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
    fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_, ?_,
    fun b => fr.mem b, fun b => fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
      n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), n 9#5 (by decide), ↓reduceIte]
    exact fr.keep b i h1 h2 h3
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x25 b
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x29 b
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x31 b
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]


end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q789.SealErr2
/-!
# q789: `seal_err2_chacha`, the "input too large" error path of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue2`), pass both checks, load
`x19`, `x20`, sum the iovec lengths (`sum_loop`) and, the sum being at least `2^38 - 64`, call
`ERR_put_error(30, 0, 117, file, 140)` (`branches2`, `tail2`); from there the proof is that of
`seal_err_chacha` (the put via `reach_call`, the epilogue), with `x19`, `x20` among the secrets
at the call (`secP2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

end Q789.SealErr2
end

section
-- module Solutions.Q806S.Q791.OpenErrBase
/-!
# q791 open error paths: from the wrapper's entry to the static's `cmp x4, #12`

Both runs execute the wrapper `aead_chacha20_poly1305_openv_detached` (0x1003b34: frame, the tag
length byte, the two stack arguments, the call) and the static
`chacha20_poly1305_openv_detached`'s prologue (0x100429c: frame, the callee-saved registers,
`sp` aligned to 64). A copy of `Q789.SealErr.prologue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem ne_ra {pc x : BitVec 64} (h : RA x) (h1 : pc ≠ 0x1005a50#64) (h2 : pc ≠ 0x1005cb0#64) :
    pc ≠ x := by
  rcases h with rfl | rfl
  · exact h1
  · exact h2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b34#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0 s lo b2 tl V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b34#64 11060 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b38#64 11064 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b3c#64 11068 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b40#64 11072 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b44#64 11076 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b48#64 11080 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b4c#64 11084 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b50#64 11088 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b54#64 11092 (.bl 0x748#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b58#64, pc := 0x100429c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x100429c#64 12956 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b58#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x10042a0#64 12960 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x10042a4#64 12964 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x10042a8#64 12968 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x10042ac#64 12972 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x10042b0#64 12976 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x10042b4#64 12980 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x10042b8#64 12984 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x10042bc#64 12988 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrLoop
/-!
# q791 open method: the loop summing the iovec lengths (0x10042ec-0x10042fc)

```
0x10042ec  ldr  x11, [x1, x10]
0x10042f0  subs x9, x9, #0x18
0x10042f4  add  x10, x10, #0x18
0x10042f8  add  x8, x11, x8
0x10042fc  b.ne 0x10042ec
```

`sum_loop`: from the loop head with `x8 = 0`, `x9 = 24 n`, `x10 = 16`, `x1 = at`, the two runs
reach 0x1004300 with `x8` the (wrapping) sum of the `n` length words at `at + 24 j + 16`,
everything else unchanged except `x9`, `x10`, `x11` and the flags.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem pc_back : (0x10042ec#64 + 4#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff0#64 : BitVec 64)
    = 0x10042ec#64 := by decide

theorem ea_regoff (s : State) (at_ : BitVec 64) (d : Nat) (h1 : s.regs.read 1#5 = at_)
    (h10 : s.regs.read 10#5 = BitVec.ofNat 64 (24 * d + 16)) :
    evalAddrMode s (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 0)
      = (at_ + BitVec.ofNat 64 (24 * d + 16), none) := by
  simp only [evalAddrMode, extendVal, CpuState.readReg64, h1, h10, BitVec.shiftLeft_zero]
  rfl

/-- The loop, by induction on the number `m` of entries left. -/
theorem sum_loop_aux {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉
      [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64]) :
    ∀ (m d : Nat) (S : Bool → State), d + m = lens.length → 0 < m → Good S →
    (∀ b, (S b).pc = 0x10042ec#64) →
    (∀ b, (S b).regs.read 1#5 = at_) →
    (∀ b, (S b).regs.read 8#5 = BitVec.ofNat 64 (lens.take d).sum) →
    (∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * m)) →
    (∀ b, (S b).regs.read 10#5 = BitVec.ofNat 64 (24 * d + 16)) →
    (∀ b j (h : j < lens.length), (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h)) →
    (∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1004300#64 }) Q) →
    Reach k s₀ S Q := by
  intro m
  induction m with
  | zero => intro d S _ h; omega
  | succ m ih =>
  intro d S hdm _ hg hpc hx1 hx8 hx9 hx10 hmem hcont
  have hd : d < lens.length := by omega
  have hne : ∀ b (pc : BitVec 64),
      pc ∈ [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64] →
      pc ≠ (s₀ b).regs.read 30 :=
    fun b pc hm h => hra b (h ▸ hm)
  -- ldr x11, [x1, x10]
  refine step 0x10042ec#64 13036
    (.ldr .W64 .X64 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 10#5) .UXTX 0))
    [.memRead (at_ + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := t.regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd)),
      pc := 0x10042ec#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) hg hpc (fun b => hne b _ (by simp))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldr _ .W64 .X64 11#5 _ (at_ + BitVec.ofNat 64 (24 * d + 16))
      (BitVec.ofNat 64 (lens[d]'hd)) rfl rfl (ea_regoff _ _ _ (hx1 b) (hx10 b)) (hmem b d hd).1
      (by simp only [ldVal, Mem.readSized]; exact (hmem b d hd).2), hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hg b).2.2 rfl
      (by rw [ea_regoff _ _ _ (hx1 b) (hx10 b)]) (hmem b d hd).1
  -- subs x9, x9, #0x18
  refine stepA 0x10042f0#64 13040 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x10, x10, #0x18
  refine stepA 0x10042f4#64 13044 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 10#5 + (0x018#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- add x8, x11, x8
  refine stepA 0x10042f8#64 13048 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 11#5 + t.regs.read 8#5),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- the flags: `x9` was `24 (m + 1)`
  have e9 : ∀ b, ((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5
      = BitVec.ofNat 64 (24 * (m + 1)) := by
    intro b; rw [rd_ne _ _ _ _ (by decide), hx9 b]
  have hz := ne_flag m (by omega)
  have e8 : ∀ (r : RegFile), r.read 11#5 = BitVec.ofNat 64 (lens[d]'hd) →
      r.read 8#5 = BitVec.ofNat 64 (lens.take d).sum →
      r.read 11#5 + r.read 8#5 = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
    intro r h11 h8
    rw [h11, h8, ofNat_sum_take]
  have r11 : ∀ b (v w : BitVec 64), ((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write
      9#5 v).write 10#5 w).read 11#5 = BitVec.ofNat 64 (lens[d]'hd) := by
    intro b v w
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_same]
  have r8 : ∀ b, ((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write 9#5
      (((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 - (0x018#12).zeroExtend 64)).write
      10#5 (((((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).write 9#5
      (((S b).regs.write 11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 - (0x018#12).zeroExtend 64)).read 10#5
        + (0x018#12).zeroExtend 64))).read 8#5 = BitVec.ofNat 64 (lens.take d).sum := by
    intro b
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx8 b]
  by_cases hm : m = 0
  · subst hm
    refine stepA 0x10042fc#64 13052 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_neg (by decide)]
    refine hcont _ _ (fun b i h8 h9 h10 h11 => ?_) (fun b => ?_)
    · dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]
    · dsimp only
      rw [rd_same, e8 _ (r11 b _ _) (r8 b), show d + 1 = lens.length by omega, List.take_length]
  · refine stepA 0x10042fc#64 13052 (.bCond .NE 0xfffffffffffffff0#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff0#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_pos (decide_eq_true hm)]
    refine ih (d + 1) _ (by omega) (by omega) hg (fun b => pc_back) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) hmem (fun R ps hR h8 => hcont R ps (fun b i h8 h9 h10 h11 => ?_) h8)
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), hx1 b]
    · dsimp only
      rw [rd_same, e8 _ (r11 b _ _) (r8 b)]
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_same, e9 b]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_same, rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide), hx10 b,
        show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
        show 24 * d + 16 + 24 = 24 * (d + 1) + 16 by omega]
    · rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]

/-- The loop summing the iovec lengths: from 0x10042ec with `x8 = 0`, `x9 = 24 n`, `x10 = 16`,
`x1 = at` (n ≥ 1 entries whose length words, at `at + 24 j + 16`, are readable and hold `lens`),
both runs reach 0x1004300 with `x8` the sum, memory and all other state unchanged except `x9`,
`x10`, `x11` and the flags. -/
theorem sum_loop {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉
      [0x10042ec#64, 0x10042f0#64, 0x10042f4#64, 0x10042f8#64, 0x10042fc#64])
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x10042ec#64)
    (hx1 : ∀ b, (S b).regs.read 1#5 = at_)
    (hx8 : ∀ b, (S b).regs.read 8#5 = 0#64)
    (hx9 : ∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * lens.length))
    (hx10 : ∀ b, (S b).regs.read 10#5 = BitVec.ofNat 64 16)
    (hmem : ∀ b j (h : j < lens.length),
      (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hcont : ∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1004300#64 }) Q) :
    Reach k s₀ S Q :=
  sum_loop_aux at_ lens hlen hra lens.length 0 S (by omega) hpos hg hpc hx1
    (fun b => by rw [hx8 b]; rfl) hx9 (fun b => by rw [hx10 b]) hmem hcont

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrPath
/-!
# q791 open method: from the static's checks to `bl ERR_put_error` (0x1004838)

From `cmp x4, #12` (0x10042c0), the three error paths:
* `nonce_len ≠ 12`: `b.ne 0x1004328`, `ERR_put_error(30, 0, 121, file, 265)`;
* `in_tag_len ≠ tag_len` (`x24` loaded from the stack argument, the context's tag length byte):
  `b.ne 0x1004344`, `ERR_put_error(30, 0, 101, file, 270)`;
* the iovec lengths sum to at least `2^38 - 64`: `x19`, `x20` loaded, the loop `sum_loop`, `b.cc`
  not taken, `ERR_put_error(30, 0, 117, file, 282)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

theorem ne_of_lt64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = true := by
  simp only [ConditionHolds, addWC_z]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem eq_of_lt64 (x : Nat) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 x)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z, decide_true]
  rfl

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
/-- From 0x1004300 (after the loop, `x8` the sum, at least `2^38 - 64`) to `bl ERR_put_error`. -/
theorem tail3 {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop) (T : Bool → State) (lens : List Nat)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hpcT : ∀ b, (T b).pc = 0x1004300#64)
    (h8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 lens.sum)
    (fr : Fr s lo b2 tl T)
    (hcont : ∀ U : Bool → State, AtPut s lo b2 tl 117 282 U → Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  -- mov x9, #0x3fffffffc0
  refine stepA 0x1004300#64 13056 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
    (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1004304#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) hpcT (hne _ (by decide) (by decide))
    (fun b => by rw [exec_movimm _ _ _ rfl, hpcT b]; rfl) ?_
  -- cmp x8, x9
  refine stepA 0x1004304#64 13060 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.cc not taken
  refine stepA 0x1004308#64 13064 (.bCond .CC 0x9c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    dsimp only
    rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
      cc_false _ hsum hbig, if_neg (by decide)]
  refine stepA 0x100430c#64 13068 (.nop)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_nop _) ?_
  refine stepA 0x1004310#64 13072 (.adr false (.gpr 3#5) 0xffffffffffffbfb6#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbfb6#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1004314#64 13076 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004318#64 13080 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x100431c#64 13084 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x75#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x75#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004320#64 13088 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x11a#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x11a#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004324#64 13092 (.b 0x514#64)
    (fun _ t => { t with pc := t.pc + 0x514#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  refine stepA 0x1004838#64 14392 (.bl 0x700#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
    fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
    fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_,
    fun b => fr.mem b, fun b => fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
      n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), n 9#5 (by decide), ↓reduceIte]
    exact fr.keep b i h1 h2 h3
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x29 b
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x31 b
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 2000000 in
/-- `nonce_len = 12`, and the tag length differs or the total is too large. -/
theorem path_tag_big {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl tg : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : Mid0 s lo b2 tl V)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 12)
    (hx6 : ∀ b, (s b).regs.read 6#5 = BitVec.ofNat 64 tg)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (at_ : BitVec 64) (lens : List Nat)
    (hx1 : ∀ b, (s b).regs.read 1#5 = at_)
    (hx2 : ∀ b, (s b).regs.read 2#5 = BitVec.ofNat 64 lens.length)
    (hlen : 24 * lens.length < 2 ^ 64)
    (hmem : ∀ b j (h : j < lens.length),
      (V b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hsum : lens.sum < 2 ^ 64) (hbad : tg ≠ tl ∨ callLimit ≤ lens.sum)
    (hcont : ∀ (U : Bool → State) (reason line : Nat), AtPut s lo b2 tl reason line U →
      Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN (rwN_frame lo b2 144 o n h hlo h48 (hstk b))
  -- cmp x4, #12
  refine stepA 0x10042c0#64 12992 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x00c#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := 0x10042c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.x4 b, hx4 b, hm.pc b]
    rfl
  -- b.ne not taken
  refine stepA 0x10042c4#64 12996 (.bCond .NE 0x64#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldr x24, [x29, #112]
  refine stepLdr 0x10042c8#64 13000 .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => hm.fr.good b) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rw' b 112 8 (by omega))
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show ((V b).regs.read 29#5 + 0x70#64, none) = _
    rw [hm.fr.x29 b, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, nfk]
  · simp only [ldVal, Mem.readSized]
    exact (hm.fr.slot b).o112
  -- cmp x6, x24
  refine stepA 0x10042cc#64 13004 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl]
    dsimp only
    rw [rd_ne _ _ _ _ (by decide), rd_same, hm.x6 b, hx6 b]
  -- the registers after the checks, against `V`
  have hR24 : ∀ b (i : BitVec 5), i ≠ 24#5 →
      ((V b).regs.write 24#5 (BitVec.ofNat 64 tl)).read i = (V b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  by_cases htt : tg = tl
  · -- equal tags: b.ne not taken, the sum
    have hbig : callLimit ≤ lens.sum := hbad.resolve_left (fun h => h htt)
    subst htt
    refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [eq_of_lt64, if_neg (by decide)]
    -- ldp x19, x20, [x29, #96]
    refine stepLdp 0x10042d4#64 13012 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
      (b2 + BitVec.ofNat 64 96) (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96))
      (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96 + 8#64))
      rfl rfl (by decide) (by decide) rfl rfl
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
      (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
      (fun b => rfl) (fun b => rfl) ?_
    · simp only [evalAddrMode, CpuState.readReg64]
      show (((V b).regs.write 24#5 _).read 29#5 + 0x60#64, none) = _
      rw [hR24 b _ (by decide), hm.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
    -- cbz x2 (not taken)
    have hpos : 0 < lens.length := by
      rcases h : lens with _ | ⟨x, l⟩
      · rw [h] at hbig; simp [callLimit] at hbig
      · simp
    have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 lens.length := fun b => by
      rw [hm.x2 b, hx2 b]
    have hn0 : BitVec.ofNat 64 lens.length ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (show lens.length < 2 ^ 64 by omega)] at this
      change lens.length = 0 at this
      omega
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_nz _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
      exact hn0
    -- add x9, x2, x2, lsl #1
    refine stepA 0x10042dc#64 13020 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
      (fun _ t => { t with
        regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x10042e0#64 13024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- mov w10, #0x10
    refine stepA 0x10042e4#64 13028 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0010#16 0)
      (fun _ t => { t with regs := t.regs.write 10#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movz32 _ _ _ rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x10042e8#64 13032 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine sum_loop at_ lens hlen hpos (fun b => by rcases hra b with h | h <;> rw [h] <;> decide)
      (fun b => hm.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      hmem (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hm.x1 b, hx1 b]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b, times24 _ hlen]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    -- registers after the loop, against `V`
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → i ≠ 24#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20 h24
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h24]
    have fr := hm.fr
    refine tail3 s lo b2 tg Q _ lens hra hsum hbig (fun b => rfl) (fun b => h8 b)
      ⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
      fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
      fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_,
      fun b => fr.mem b, fun b => fr.slot b, ?_⟩ (fun U hU => hcont U _ _ hU)
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      show (R b).read i = _
      rw [hRV b i (n 8#5 (by decide)) (n 9#5 (by decide)) (n 10#5 (by decide)) (n 11#5 (by decide))
        (n 19#5 (by decide)) (n 20#5 (by decide)) h3]
      exact fr.keep b i h1 h2 h3
    · intro b
      show (R b).read 29#5 = _
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fr.x29 b
    · intro b
      show (R b).read 31#5 = _
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fr.x31 b
  · -- different tags: b.ne taken
    refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
      (fun _ t => { t with pc := t.pc + 0x74#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [ne_of_lt64 _ _ htg htl htt, if_pos rfl]
    refine stepA 0x1004344#64 13124 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1004348#64 13128 (.adr false (.gpr 3#5) 0xffffffffffffbf7e#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbf7e#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x100434c#64 13132 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1004350#64 13136 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1004354#64 13140 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x65#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x65#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1004358#64 13144 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x10e#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x10e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x100435c#64 13148 (.b 0x4dc#64)
      (fun _ t => { t with pc := t.pc + 0x4dc#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
    refine stepA 0x1004838#64 14392 (.bl 0x700#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 101 270 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      dsimp only
      simp only [rd_write, h3, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hm.fr.x29 b
    · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hm.fr.x31 b
    all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.OpenErrFacts
/-!
# q791 open error paths: what the proof uses of the precondition

`api_facts` (registers, bounds, stack, context byte, public registers), the iovec facts (as for
seal, on `glueOpenShape`), and `ok_false`: on each error path the verdict `glueOpenOk` is false,
so the precondition's `glueOpenOk p s.mem = p.ok` forces `p.ok = false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr Q789.SealErr2

/-- What the proof uses of `ApiPre`/`GluePre` for the open method, in one state. -/
theorem api_facts {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueOpenShape p) s)
    (hG : GluePre p s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 4#5 = BitVec.ofNat 64 p.nonce.2 ∧
    s.regs.read 6#5 = BitVec.ofNat 64 p.tag.2 ∧ p.tag.2 ≤ 2 ^ 48 ∧ p.nonce.2 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 24576 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
    (∀ a, stackBelow p.stackLo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) ∧
    (∀ i, i < 16 → IsReadable s.mem (s.sp + BitVec.ofNat 64 i)) ∧
    IsRw s.mem (p.q + 0x238#64) ∧ ¬ env.others (p.q + 0x238#64) ∧
    (s.mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
    (∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i) ∧ ¬ p.sec.regs 30 := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, hargs, hbnd, -, -, -, -, -, -, -, -, -, -, hstkarg, hsecreg,
    h30, hstkok, hstkoth⟩ := hA
  obtain ⟨hobj, htl, htl16, -⟩ := hG
  have a0 := hargs.1 0 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a4 := hargs.1 4 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a6 := hargs.1 6 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have btag := hbnd p.tag (by simp [glueOpenShape, Shape.all])
  have bnon := hbnd p.nonce (by simp [glueOpenShape, Shape.all])
  obtain ⟨hq0, e, he, -, hine⟩ := hobj
  have hlive := ((hH.live _ _ _ _ _ _ _ hHI).2 e he)
  have hqq : p.q.toNat < 2 ^ 48 := by
    have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
    unfold InRange at this; omega
  have hin : CtxObj p.q (p.q + 0x238#64) := by
    refine ⟨hq0, ?_⟩
    unfold InRange ctxSize
    rw [show (0x238#64 : BitVec 64) = BitVec.ofNat 64 568 from rfl, toNat_add_of _ _ (by omega)]
    omega
  have hr := hlive.2 _ (hine _ hin)
  refine ⟨by simpa [glueOpenShape] using a0, by simpa [glueOpenShape, len64] using a4,
    by simpa [glueOpenShape, len64] using a6, by simp at btag; omega, by simp at bnon; omega,
    hstkok.1, hstkok.2.1, fun a ha => ⟨(hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstkoth a ha⟩,
    fun i hi => (hstkarg _ ?_).2, hr.1, hr.2.1, ?_, htl16, fun i hi => hsecreg i (by
      simp [glueOpenShape]; omega) (by simp [glueOpenShape]; omega), h30⟩
  · show InRange s.sp (8 * ((glueOpenShape p).args.length - 8)) _
    simp only [glueOpenShape, List.length_cons, List.length_nil]
    have := hstkok.2.1
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  · simpa [ctxTagLenOff] using htl

variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}

theorem readLe_read64' (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem iov_args {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    s.regs.read 1#5 = p.iovAt ∧
      s.regs.read 2#5 = BitVec.ofNat 64 (p.iov.map fun v => v.2.2).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a1 := hargs.1 1 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a2 := hargs.1 2 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  refine ⟨by simpa [glueOpenShape] using a1, ?_⟩
  simpa [glueOpenShape, len64] using a2

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueOpenShape, Shape.all, vecArrays])
  simpa using this

theorem iov_len {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by
  have := iov_bound hA
  simp only [List.length_map]
  omega

theorem iov_sum {s : State} (hG : GluePre p s) : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by
  have h := hG.2.2.2.2.2.1
  unfold sizesValid sizeMax at h
  have := of_decide_eq_true h
  omega

theorem len_readBytes (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem len_ct (m : Memory) (vs : List Iovec) :
    ((vs.map fun v => bufBytes m v.inBuf).flatten).length = (vs.map fun v => v.2.2).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    rw [ih]
    simp [bufBytes, len_readBytes, Iovec.inBuf]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.GOpenErrPre
/-!
# q791 generic open: the static's prologue (0x100429c to `cmp x4, #12` at 0x10042c0)

```
0x100429c  stp  x29, x30, [sp, #-96]!
0x10042a0  sub  x9, sp, #0x360
0x10042a4  stp  x28, x27, [sp, #16]
0x10042a8  mov  x29, sp
0x10042ac  stp  x26, x25, [sp, #32]
0x10042b0  stp  x24, x23, [sp, #48]
0x10042b4  stp  x22, x21, [sp, #64]
0x10042b8  stp  x20, x19, [sp, #80]
0x10042bc  and  sp, x9, #0xffffffffffffffc0
```

The static half of `Q791.OpenErr.prologue`, from the static's entry pair `T` (`sp = b2 + 96`),
the frame slots holding `T`'s registers (`GSlots`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

theorem gslots_congr {t : State} {b2 : BitVec 64} {tl : Nat} {m m' : Memory}
    (h : GSlots t b2 tl m) (hb : b2.toNat + 120 < 2 ^ 64)
    (hm : ∀ a, InRange b2 120 a → m'.read8 a = m.read8 a) : GSlots t b2 tl m' := by
  have r : ∀ o : Nat, o + 8 ≤ 120 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 120) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h112⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88,
    (r 112 (by omega)).trans h112⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's prologue, from its entry pair `T`. -/
theorem gprologue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good T) (hil : ∀ b, ImageLoaded (T b))
    (hpc : ∀ b, (T b).pc = 0x100429c#64) (hsp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 120 < 2 ^ 64)
    (hspS : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → ¬ InImage a)
    (htl : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl)
    (hcont : ∀ V : Bool → State, GMid0 T lo b2 tl V → Reach k s V Q) :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 96 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 96)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 96 o 8 h hlo (by omega)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 120 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (T b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x100429c#64 12956 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide) (by decide)) hsp (fun b => by
      show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hsp b]; exact al 96 rfl (by omega))
    (fun b => by rw [e0]; exact rw' b 0 8 (by omega))
    (fun b => by rw [e0, nf8]; exact rw' b 8 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w0 b).then64 ((T b).regs.read 29#5) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 ((T b).regs.read 30#5) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x10042a0#64 12960 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x10042a4#64 12964 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((T b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((T b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x10042a8#64 12968 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x10042ac#64 12972 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((T b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((T b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x10042b0#64 12976 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((T b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((T b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x10042b4#64 12980 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((T b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((T b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x10042b8#64 12984 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((T b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((T b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x10042bc#64 12988 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      have := hspS b; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same, htl b]
  all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GOpen
end

section
-- module Solutions.Q806S.Q791.GOpenErrPath
/-!
# q791 generic open: from the static's checks to `bl ERR_put_error` (0x1004838)

`Q791.OpenErr.path_tag_big`/`tail3` relative to the static's entry pair `T`: with `nonce_len = 12`,
`in_tag_len ≠ tag_len` (`ERR_put_error(30, 0, 101, file, 270)`) or the iovec lengths summing to at
least `2^38 - 64` (`ERR_put_error(30, 0, 117, file, 282)`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
/-- From 0x1004300 (after the loop, `x8` the sum, at least `2^38 - 64`) to `bl ERR_put_error`. -/
theorem gtail3 {k : State → State} (s T0 : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop) (T : Bool → State) (lens : List Nat)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hpcT : ∀ b, (T b).pc = 0x1004300#64)
    (h8 : ∀ b, (T b).regs.read 8#5 = BitVec.ofNat 64 lens.sum)
    (fr : GFr T0 lo b2 tl T)
    (hcont : ∀ U : Bool → State, GAtPut T0 lo b2 tl 117 282 U → Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  -- mov x9, #0x3fffffffc0
  refine stepA 0x1004300#64 13056 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
    (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1004304#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) hpcT (hne _ (by decide) (by decide))
    (fun b => by rw [exec_movimm _ _ _ rfl, hpcT b]; rfl) ?_
  -- cmp x8, x9
  refine stepA 0x1004304#64 13060 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.cc not taken
  refine stepA 0x1004308#64 13064 (.bCond .CC 0x9c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    dsimp only
    rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
      cc_false _ hsum hbig, if_neg (by decide)]
  refine stepA 0x100430c#64 13068 (.nop)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_nop _) ?_
  refine stepA 0x1004310#64 13072 (.adr false (.gpr 3#5) 0xffffffffffffbfb6#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbfb6#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1004314#64 13076 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004318#64 13080 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x100431c#64 13084 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x75#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x75#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004320#64 13088 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x11a#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x11a#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004324#64 13092 (.b 0x514#64)
    (fun _ t => { t with pc := t.pc + 0x514#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  refine stepA 0x1004838#64 14392 (.bl 0x700#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
    fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
    fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_,
    fun b => fr.mem b, fun b => fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
      n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), n 9#5 (by decide), ↓reduceIte]
    exact fr.keep b i h1 h2 h3
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x29 b
  · intro b
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact fr.x31 b
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 2000000 in
/-- `nonce_len = 12`, and the tag length differs or the total is too large. -/
theorem gpath_tag_big {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl tg : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : GMid0 T lo b2 tl V)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hx4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 12)
    (hx6 : ∀ b, (T b).regs.read 6#5 = BitVec.ofNat 64 tg)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 120) a → IsRw (T b).mem a)
    (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 120 < 2 ^ 64)
    (at_ : BitVec 64) (lens : List Nat)
    (hx1 : ∀ b, (T b).regs.read 1#5 = at_)
    (hx2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 lens.length)
    (hlen : 24 * lens.length < 2 ^ 64)
    (hmem : ∀ b j (h : j < lens.length),
      (V b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hsum : lens.sum < 2 ^ 64) (hbad : tg ≠ tl ∨ callLimit ≤ lens.sum)
    (hcont : ∀ (U : Bool → State) (reason line : Nat), GAtPut T lo b2 tl reason line U →
      Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have rw' : ∀ b (o n : Nat), o + n ≤ 120 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN (rwN_frame lo b2 120 o n h hlo h48 (hstk b))
  -- cmp x4, #12
  refine stepA 0x10042c0#64 12992 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x00c#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := 0x10042c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.x4 b, hx4 b, hm.pc b]
    rfl
  -- b.ne not taken
  refine stepA 0x10042c4#64 12996 (.bCond .NE 0x64#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldr x24, [x29, #112]
  refine stepLdr 0x10042c8#64 13000 .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => hm.fr.good b) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rw' b 112 8 (by omega))
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show ((V b).regs.read 29#5 + 0x70#64, none) = _
    rw [hm.fr.x29 b, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, nfk]
  · simp only [ldVal, Mem.readSized]
    exact (hm.fr.slot b).o112
  -- cmp x6, x24
  refine stepA 0x10042cc#64 13004 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl]
    dsimp only
    rw [rd_ne _ _ _ _ (by decide), rd_same, hm.x6 b, hx6 b]
  -- the registers after the checks, against `V`
  have hR24 : ∀ b (i : BitVec 5), i ≠ 24#5 →
      ((V b).regs.write 24#5 (BitVec.ofNat 64 tl)).read i = (V b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  by_cases htt : tg = tl
  · -- equal tags: b.ne not taken, the sum
    have hbig : callLimit ≤ lens.sum := hbad.resolve_left (fun h => h htt)
    subst htt
    refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [eq_of_lt64, if_neg (by decide)]
    -- ldp x19, x20, [x29, #96]
    refine stepLdp 0x10042d4#64 13012 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
      (b2 + BitVec.ofNat 64 96) (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96))
      (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96 + 8#64))
      rfl rfl (by decide) (by decide) rfl rfl
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
      (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
      (fun b => rfl) (fun b => rfl) ?_
    · simp only [evalAddrMode, CpuState.readReg64]
      show (((V b).regs.write 24#5 _).read 29#5 + 0x60#64, none) = _
      rw [hR24 b _ (by decide), hm.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
    -- cbz x2 (not taken)
    have hpos : 0 < lens.length := by
      rcases h : lens with _ | ⟨x, l⟩
      · rw [h] at hbig; simp [callLimit] at hbig
      · simp
    have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 lens.length := fun b => by
      rw [hm.x2 b, hx2 b]
    have hn0 : BitVec.ofNat 64 lens.length ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (show lens.length < 2 ^ 64 by omega)] at this
      change lens.length = 0 at this
      omega
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_nz _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
      exact hn0
    -- add x9, x2, x2, lsl #1
    refine stepA 0x10042dc#64 13020 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
      (fun _ t => { t with
        regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x10042e0#64 13024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- mov w10, #0x10
    refine stepA 0x10042e4#64 13028 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0010#16 0)
      (fun _ t => { t with regs := t.regs.write 10#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movz32 _ _ _ rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x10042e8#64 13032 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine sum_loop at_ lens hlen hpos (fun b => by rcases hra b with h | h <;> rw [h] <;> decide)
      (fun b => hm.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      hmem (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hm.x1 b, hx1 b]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b, times24 _ hlen]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    -- registers after the loop, against `V`
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → i ≠ 24#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20 h24
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h24]
    have fr := hm.fr
    refine gtail3 s T lo b2 tg Q _ lens hra hsum hbig (fun b => rfl) (fun b => h8 b)
      ⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
      fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
      fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_,
      fun b => fr.mem b, fun b => fr.slot b, ?_⟩ (fun U hU => hcont U _ _ hU)
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      show (R b).read i = _
      rw [hRV b i (n 8#5 (by decide)) (n 9#5 (by decide)) (n 10#5 (by decide)) (n 11#5 (by decide))
        (n 19#5 (by decide)) (n 20#5 (by decide)) h3]
      exact fr.keep b i h1 h2 h3
    · intro b
      show (R b).read 29#5 = _
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fr.x29 b
    · intro b
      show (R b).read 31#5 = _
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact fr.x31 b
  · -- different tags: b.ne taken
    refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
      (fun _ t => { t with pc := t.pc + 0x74#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [ne_of_lt64 _ _ htg htl htt, if_pos rfl]
    refine stepA 0x1004344#64 13124 (.nop)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_nop _) ?_
    refine stepA 0x1004348#64 13128 (.adr false (.gpr 3#5) 0xffffffffffffbf7e#64)
      (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbf7e#64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
    refine stepA 0x100434c#64 13132 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
      (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1004350#64 13136 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
    refine stepA 0x1004354#64 13140 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x65#16 0)
      (fun _ t => { t with regs := t.regs.write 2#5 ((0x65#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x1004358#64 13144 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x10e#16 0)
      (fun _ t => { t with regs := t.regs.write 4#5 ((0x10e#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
    refine stepA 0x100435c#64 13148 (.b 0x4dc#64)
      (fun _ t => { t with pc := t.pc + 0x4dc#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
    refine stepA 0x1004838#64 14392 (.bl 0x700#64)
      (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
    refine hcont _ 101 270 ⟨⟨fun b => hm.fr.good b, fun b => hm.fr.il b, fun b => hm.fr.sp b,
      fun b => hm.fr.st b, fun b => hm.fr.dit b, fun b => hm.fr.tp b, fun b => hm.fr.fpsr b,
      fun b => hm.fr.excl b, fun b => hm.fr.os b, fun b => hm.fr.vregs b, ?_, ?_,
      fun b => hm.fr.mem b, fun b => hm.fr.slot b, ?_⟩, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b i h1 h2 h3
      have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      dsimp only
      simp only [rd_write, h3, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hm.fr.x29 b
    · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hm.fr.x31 b
    all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

end Q791.GOpen
end

section
-- module Solutions.Q806S.Q791.GOpenErrPost
/-!
# q791 generic open: from `ERR_put_error`'s return (0x100483c) to the static's return

```
0x100483c  mov  w0, wzr
0x1004840  mov  sp, x29
0x1004844  ldp  x20, x19, [sp, #80]
0x1004848  ldp  x22, x21, [sp, #64]
0x100484c  ldp  x24, x23, [sp, #48]
0x1004850  ldp  x26, x25, [sp, #32]
0x1004854  ldp  x28, x27, [sp, #16]
0x1004858  ldp  x29, x30, [sp], #96
0x100485c  ret
```
The static half of `Q791.OpenErr.epilogue`, from the put's return pair `T` to the static's return
(at the static's entry `x30`), the frame slots holding the static's entry pair `T0`'s registers.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q791.OpenErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gepilogue {k : State → State} (s T0 T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x100483c#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T0 b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hspS : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 120 < 2 ^ 64)
    (hQ : ∀ U, GFin T0 T b2 U → Reach k s U Q) :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 96 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; have := hspS b; rw [toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x100483c#64 14396 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T0 b).regs.read 20#5) (fun b => (T0 b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1004848#64 14408 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (T0 b).regs.read 22#5) (fun b => (T0 b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x100484c#64 14412 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (T0 b).regs.read 24#5) (fun b => (T0 b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1004850#64 14416 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (T0 b).regs.read 26#5) (fun b => (T0 b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1004854#64 14420 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (T0 b).regs.read 28#5) (fun b => (T0 b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1004858#64 14424 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun b => (T0 b).regs.read 29#5) (fun b => (T0 b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x100485c#64 14428 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  refine hQ _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => by rw [nfk], ?_, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GOpen
end

section
-- module Solutions.Q806S.Q791.GOpenErr
/-!
# q791 generic open: the static's error paths with a 12-byte nonce (a `StaticSlice`)

From the static's entry pair `T` (`StaticPre`): the static's prologue (`gprologue`), the checks
with `nonce_len = 12` and `in_tag_len ≠ tag_len` or the iovec lengths summing to at least
`2^38 - 64` (`gpath_tag_big`), `ERR_put_error` (`reach_call` with `ErrOk.put`), and the static's
epilogue (`gepilogue`) to its return at `R` with `w0 = 0`, where `StaticOut` holds. The verdict is
false on these paths (`StaticPre.ok`), so `0 = boolInt p.ok`. A generic copy of the static part of
`Q791.OpenErr.open_err_chacha`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

theorem wrote_mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

theorem stackBelow_mono {lo x y a : BitVec 64} (h : x.toNat ≤ y.toNat) (ha : stackBelow lo x a) :
    stackBelow lo y a := ⟨ha.1, by have := ha.2; omega⟩

/-- The iovec length words, read from a state that wrote only the stack below the method's
entry `sp`. -/
theorem giov_facts {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s0 : State} {m : Memory} (hA : ApiPre HInv EInv env p (glueOpenShape p) s0)
    (hG : GluePre p s0) (w : Wrote (stackBelow p.stackLo s0.sp) s0.mem m) :
    ∀ j (h : j < (p.iov.map fun v => v.2.2).length),
      m.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      m.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro j hj
  have hb := iov_bound hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).all := by
    simp [glueOpenShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).ins ++ (glueOpenShape p).arrays := by
    simp [glueOpenShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo s0.sp x)
      (fun x hx => w.rd x hx) _ (fun i hi => (hall _ hmemb _ (inb i hi)).2.1)]
    have e := (hG.2.2.2.1 j hjl).2.2
    rw [← readLe_read64'] at e
    have hlt := (s0.mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

theorem returnSites_put_g : (0x100483c#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The static's error paths with a 12-byte nonce: the tag length differs, or the total is too
large. -/
theorem static_err {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (K N R : BitVec 64)
    (hbad : p.tag.2 ≠ p.tagLen ∨ callLimit ≤ (p.iov.map fun v => v.2.2).sum) :
    StaticSlice k HInv EInv env p s T b2 fs K N R := by
  intro C Q hcont
  have hF := fun b => api_facts hH (C.api b) (C.glue b)
  have hok : p.ok = false := by
    cases h : p.ok
    · rfl
    · obtain ⟨h1, h2, -⟩ := (C.ok false).1 h
      rcases hbad with h' | h'
      · exact absurd h1 h'
      · exact absurd h2 (by omega)
  have fs120 := C.fs120
  have fsle := C.fsle
  have hlo := C.lo
  have h48 := C.h48
  unfold glueStackNeed at hlo
  have hlo2 : p.stackLo.toNat + 24064 ≤ b2.toNat := by omega
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 fs := C.spS
  have hspn : ∀ b, (s b).sp.toNat = b2.toNat + fs := fun b => by
    rw [hsp b, toNat_add_of _ _ (by omega)]
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha
    obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := hF b
    exact h7 a ha
  have hstkT : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → IsRw (T b).mem a :=
    fun b a ha => (C.mem b).isRw (hstk b a ha).1
  have e96 : ∀ (o : Nat), o ≤ fs → (b2 + BitVec.ofNat 64 o).toNat = b2.toNat + o := fun o h =>
    toNat_add_of _ _ (by omega)
  have sub : ∀ (o : Nat) a, o ≤ fs → stackBelow p.stackLo (b2 + BitVec.ofNat 64 o) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun o a h ha =>
    stackBelow_mono (by rw [e96 o h, e96 fs (Nat.le_refl _)]; omega) ha
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    C.lowT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hreg7, h30⟩ := hF false
  -- the call to `ERR_put_error` and the static's return, common to the two paths
  have key : ∀ (U : Bool → State) (reason line : Nat),
      GAtPut T p.stackLo b2 p.tagLen reason line U → Reach k s U Q := by
    intro U reason line hU
    have f3 := and64_facts (b2 - 864#64)
    have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [e864] at f3
    have sp3n : (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
        b2.toNat - 864 < (sp3 b2).toNat + 64 := f3
    have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
      rw [hU.fr.sp b, hspn b]; omega
    have wSU : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs)) (s b).mem (U b).mem :=
      fun b => (C.mem b).trans (wrote_mono (hU.fr.mem b) (fun a ha => sub 96 a (by omega) ha))
    have hq1 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (s b) (U b) := fun b =>
      ⟨fun a ha => ⟨(wSU b).perm a, (wSU b).vm a,
        (wSU b).rd a (fun h => ha (Or.inl (by rw [hsp b]; exact h)))⟩,
       fun a _ => ⟨(wSU b).perm a, (wSU b).vm a⟩, (hU.fr.os b).trans (C.os b),
       (hU.fr.tp b).trans (C.tp b)⟩
    have hsec' : ∀ b a, (secG p (b2 + BitVec.ofNat 64 fs)).mem a →
        p.sec.mem a ∨ GW p (glueOpenShape p) (s b) a := by
      rintro b a (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
    have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (b2 + BitVec.ofNat 64 fs)).regs i := by
      rintro i hi (h | h | h)
      · exact hreg7 i (by omega) h
      · omega
      · subst h; exact absurd hi (by decide)
    have h30' : ¬ (secG p (b2 + BitVec.ofNat 64 fs)).regs 30 := by
      rintro (h | h | h)
      · exact h30 h
      · exact absurd h.2 (by decide)
      · exact absurd h (by decide)
    have hEU : ∀ b, EnvOk (U b) := fun b =>
      (wSU b).envOk (fun a h => (hstk b a h).2.1) ((hU.fr.tp b).trans (C.tp b)) (C.envOk b)
    have hrunU : ∀ b, (U b).status = .Running := fun b => (hU.fr.good b).2.1
    refine reach_call (hErr.put env)
      (putArgs p (secG p (b2 + BitVec.ofNat 64 fs)) 30 (reason % 2 ^ 32))
      hU.pc hrunU hU.fr.il ?_ (fun b => ?_) ?_ ?_
      (fun b w s' h => h.1.1.1) (fun T' Nb hcs hilT hlT hpT => ?_)
    · intro b
      rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
      · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
        exact absurd h (by decide)
      · rw [hrunU b] at h; cases h
      · rw [hrunU b] at h; cases h
    · refine ⟨hEU b, (hU.fr.good b).2.2, ?_, ?_, errCallPre_of hH hErr (C.api b) rfl (hq1 b)
        (hspU' b) ?_ (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide),
        Nat.mod_lt _ (by decide),
        fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
      · rw [hU.fr.sp b]; omega
      · show (U b).regs.read 30#5 ∈ _
        rw [hU.x30 b]; exact returnSites_put_g
      · rw [hU.fr.sp b]; unfold errStackNeed; omega
      · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hU.x0 b]; rfl
      · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hU.x2 b]
        apply BitVec.eq_of_toNat_eq
        simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        try rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
        fun h => absurd trivial h,
        fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hU.fr.sp, hU.fr.sp], by rw [hU.pc, hU.pc],
        by rw [hU.fr.tp, hU.fr.tp]; exact ltp, by rw [hU.fr.fpsr, hU.fr.fpsr]; exact lfpsr,
        by rw [hU.fr.dit, hU.fr.dit]; exact ldit, by rw [hU.fr.excl, hU.fr.excl]; exact lexcl,
        by rw [hU.fr.st, hU.fr.st]; exact lst, by rw [hU.fr.os, hU.fr.os]; exact los⟩
      · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
        have hlt := i.isLt
        rcases (by omega : i.toNat ≤ 4 ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 20) ∨
            (21 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i.toNat = 29 ∨ i.toNat = 30 ∨
            i.toNat = 31) with h | h | h | h | h | h
        · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · rw [hU.x0, hU.x0]
          · rw [hU.x1, hU.x1]
          · rw [hU.x2, hU.x2]
          · rw [hU.x3, hU.x3]
          · rw [hU.x4, hU.x4]
        · exact absurd (Or.inr (Or.inl h)) hi
        · by_cases h24 : i = 24#5
          · exact absurd (Or.inr (Or.inr h24)) hi
          · rw [hU.fr.keep false i h.1 h.2 h24, hU.fr.keep true i h.1 h.2 h24]
            exact lreg i (by rintro (h' | h'); exact hs h'; omega)
        · have : i = 29#5 := by bv_omega
          subst this; rw [hU.fr.x29, hU.fr.x29]
        · have : i = 30#5 := by bv_omega
          subst this; rw [hU.x30, hU.x30]
        · have : i = 31#5 := by bv_omega
          subst this; rw [hU.fr.x31, hU.fr.x31]
          exact lreg _ (by rintro (h' | h'); exact hs h'; exact absurd h'.1 (by decide))
      · rw [hU.fr.vregs, hU.fr.vregs]; exact lvlo i hi
      · rw [(hU.fr.mem false).perm, (hU.fr.mem true).perm]; exact lperm a
      · rw [(hU.fr.mem false).vm, (hU.fr.mem true).vm]; exact lvm a
      · have hn : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a :=
          fun h => ha (Or.inr (sub 96 a (by omega) h))
        rw [(hU.fr.mem false).rd a hn, (hU.fr.mem true).rd a hn]
        exact lmem a (by rintro (h | h); exact ha (Or.inl h); exact ha (Or.inr h))
    · intro b
      rw [hU.fr.sp b, hspn b]; omega
    -- after the put: the static's epilogue
    have hpost := fun b => (hpT b).2.2
    have habi := fun b => (hpost b).1.1
    have hOL := (C.api false).2.2.1
    have hlive := (hH.live _ _ _ _ _ _ _ (C.api false).1).2
    have notfp : ∀ b a, InRange b2 fs a → ¬ HeapCallFp env p.L p.stackLo (U b)
        (fun a => ErrStatic a ∨ InLive p.O a) a := by
      intro b a ha
      have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
        unfold InRange at ha; unfold stackBelow; rw [e96 fs (Nat.le_refl _)]; omega
      obtain ⟨-, hni, hoth⟩ := hstk b a hst
      rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
      · exact h hoth
      · exact hni (Q789.heapStatic_image h)
      · unfold stackBelow at h; unfold InRange at ha; rw [hU.fr.sp b] at h; omega
      · exact hni (Q789.errno_image h)
      · exact hni (Q789.errStatic_image h)
      · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
    have permT' : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a →
        (T' b).mem.perm a = (U b).mem.perm a ∧ (T' b).mem.vmMeta a = (U b).mem.vmMeta a :=
      fun b a ha => (hpost b).1.2.2.1 a (Or.inl (hstk b a ha).2.2)
    have hrwT' : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a → IsRw (T' b).mem a :=
      fun b a ha => isRw_congr (permT' b a (sub 96 a (by omega) ha))
        ((hU.fr.mem b).isRw (hstkT b a (sub 96 a (by omega) ha)))
    refine gepilogue s T T' p.stackLo b2 p.tagLen Q
      (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1]; exact (hU.fr.good b).2.2⟩)
      (fun b => by rw [(habi b).2.1]; exact hU.x30 b)
      (fun b => by rw [(habi b).2.2.1]; exact hU.fr.sp b)
      (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hU.fr.x29 b)
      (fun b => gslots_congr (hU.fr.slot b) (by omega)
        (fun a ha => ((hpost b).1.2.1 a (notfp b a (by unfold InRange at ha ⊢; omega))).2.2))
      hrwT' (fun b => by rw [hspn b]; omega) C.ra C.al (by omega) (by omega) (fun U' hFin => ?_)
    -- the static's return
    obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
      hlT
    have hq2 : ∀ b (V : State), V.mem = (U' b).mem → V.os = (U' b).os →
        V.tpidrEl0 = (U' b).tpidrEl0 → Quiet (GW p (glueOpenShape p) (s b)) (T' b) V :=
      fun b V hm hos htp =>
        ⟨fun a _ => by rw [hm, hFin.mem b]; exact ⟨rfl, rfl, rfl⟩,
         fun a _ => by rw [hm, hFin.mem b]; exact ⟨rfl, rfl⟩,
         by rw [hos, hFin.os b], by rw [htp, hFin.tp b]⟩
    refine hcont U' ⟨fun b => ⟨by rw [hFin.mem b]; exact code_of_loaded (hilT b),
        by rw [hFin.st b]; exact (habi b).1,
        by rw [hFin.dit b, (hpT b).2.1]; exact (hU.fr.good b).2.2⟩,
      fun b => by unfold ImageLoaded; rw [hFin.mem b]; exact hilT b,
      fun b => by rw [hFin.pc b]; exact C.x30 b,
      fun b => by rw [hFin.sp b, C.sp b],
      fun b i h1 h2 => hFin.hi b i h1 h2,
      fun b i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2, hU.fr.vregs b],
      fun b => ?_, fun b a ha => ?_, ?_, ⟨(Nb, errPush p.Q (errPack 30 (reason % 2 ^ 32))),
        fun b V hm hos htp hret => ?_⟩⟩
    · rw [hok]
      unfold retInt boolInt
      rw [show (U' b).regs.read 0 = (U' b).regs.read 0#5 from rfl, hFin.x0 b]
      rfl
    · have hsa : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
        unfold InRange at ha; unfold stackBelow
        rw [e96 96 (by omega)] at ha; rw [e96 fs (Nat.le_refl _)]; omega
      have hn96 : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
        unfold InRange at ha; unfold stackBelow
        rw [e96 96 (by omega)] at ha ⊢; omega
      have hnf := notfp b a (by unfold InRange at ha ⊢; rw [e96 96 (by omega)] at ha; omega)
      rw [hFin.mem b]
      refine ⟨((hpost b).1.2.1 a hnf).2.2.trans ((hU.fr.mem b).rd a hn96),
        (permT' b a hsa).1.trans ((hU.fr.mem b).perm a),
        (permT' b a hsa).2.trans ((hU.fr.mem b).vm a)⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
        fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
        by rw [hFin.sp, hFin.sp], by rw [hFin.pc, hFin.pc, C.x30, C.x30],
        by rw [hFin.tp, hFin.tp]; exact ttp,
        by rw [hFin.fpsr, hFin.fpsr]; exact tfpsr, by rw [hFin.dit, hFin.dit]; exact tdit,
        by rw [hFin.excl, hFin.excl]; exact texcl, by rw [hFin.st, hFin.st]; exact tst,
        by rw [hFin.os, hFin.os]; exact tos⟩
      · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
        have hlt := i.isLt
        by_cases h0 : i = 0#5
        · subst h0; rw [hFin.x0, hFin.x0]
        rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
          with h | h | h
        · exact absurd (Or.inr ⟨h, h0⟩) hi
        · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]
          exact lreg i (by rintro (h' | h'); exact hs h'; omega)
        · have : i = 31#5 := by bv_omega
          subst this
          rw [hFin.x31, hFin.x31]
          exact treg _ (by
            rintro ((h | h | h) | h)
            · exact hs h
            · exact absurd h.2 (by decide)
            · exact absurd h (by decide)
            · exact absurd h.1 (by decide))
      · rw [hFin.vregs, hFin.vregs]
        exact tvlo i (by
          rintro ((h | h) | h)
          · exact hi (Or.inl h)
          · exact hi (Or.inr h)
          · exact hi (Or.inr h))
      · rw [hFin.mem, hFin.mem]; exact tperm a
      · rw [hFin.mem, hFin.mem]; exact tvm a
      · rw [hFin.mem, hFin.mem]
        refine tmem a ?_
        rintro (((h | h) | h))
        · exact ha (Or.inl h)
        · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp false]; exact h))))
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          have h' : stackBelow p.stackLo (U false).sp a := h
          unfold stackBelow at h' ⊢
          have := hspU' false
          omega
    · obtain ⟨hAP, hOK, hEK⟩ := apiPost_put hH hErr (C.api b) (hq1 b) (hspU' b) (hpost b)
        (hpT b).1 (hq2 b V hm hos htp) hret
      exact ⟨hEK, hAP, hOK (C.glue b).1⟩
  -- the prologue and the two branches
  have hstk120 : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 120) a → IsRw (T b).mem a :=
    fun b a ha => hstkT b a (sub 120 a fs120 ha)
  refine gprologue s T p.stackLo b2 p.tagLen Q C.good C.il C.pc C.sp C.ra C.al (by omega)
    (by omega) (fun b => by rw [hspn b]; omega)
    (fun b a ha => hstkT b a (sub 96 a (by omega) ha))
    (fun a ha => (hstk false a (sub 96 a (by omega) ha)).2.1) C.a16 (fun V hm => ?_)
  have hmemV : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := fun b =>
    giov_facts (C.api b) (C.glue b) (by
      rw [hsp b]
      exact (C.mem b).trans (wrote_mono (hm.fr.mem b) (fun a ha => sub 96 a (by omega) ha)))
  obtain ⟨-, -, -, htg, -⟩ := hF false
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htl16, -⟩ := hF false
  exact gpath_tag_big s T p.stackLo b2 p.tagLen p.tag.2 Q V hm C.ra C.x4 C.x6 (by omega)
    (by omega) hstk120 (by omega) (by omega) p.iovAt (p.iov.map fun v => v.2.2) C.x1
    (fun b => by rw [C.x2 b, List.length_map]) (iov_len (C.api false)) hmemV
    (iov_sum (C.glue false)) hbad key

end Q791.GOpen
end

section
-- module Solutions.Q806S.Q791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-! ## Execution -/

theorem exec_movr (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldr x_d` of a doubleword from readable memory, without write-back. -/
theorem stepLdrR (pcv : BitVec 64) (o : Nat) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea 8 = true)
    (hv : ∀ b, (S b).mem.read64 ea = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) .W64 .X64 d addr ea (v b) hd (hal b) (hea b) (hr b)
      (by simp only [ldVal, Mem.readSized, hv b]), hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-! ## Memory -/

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  have e0 : a + 0#64 = a + BitVec.ofNat 64 0 := rfl
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 2#64 = a + BitVec.ofNat 64 2 := rfl
  have e3 : a + 3#64 = a + BitVec.ofNat 64 3 := rfl
  simp only [e0, e1, e2, e3]
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.then32 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 32)
    (w : Wrote A m m') (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m'.write32 a v) :=
  w.trans (Wrote.w32 v ha (w.rwN h))

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

theorem read8_write32_in (m : Memory) (a : BitVec 64) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write32
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

/-- A byte at offset `o` from `base` is apart from an 8-byte write at offset `o'`. -/
theorem r8w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o < o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o)
      = m.read8 (base + BitVec.ofNat 64 o) := by
  have := apart_nat base o 1 o' 8 (by omega) (by omega) (by omega) 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact read8_write64_off _ _ _ _ this

theorem r8w32 (m : Memory) (base : BitVec 64) (v : BitVec 32) (o o' : Nat) (h : o < o' ∨ o' + 4 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write32 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o)
      = m.read8 (base + BitVec.ofNat 64 o) := by
  have := apart_nat base o 1 o' 4 (by omega) (by omega) (by omega) 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact read8_write32_off _ _ _ _ this

theorem r64w32 (m : Memory) (base : BitVec 64) (v : BitVec 32) (o o' : Nat)
    (h : o + 8 ≤ o' ∨ o' + 4 ≤ o) (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write32 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write32_apart _ _ _ _ (apart_nat base o 8 o' 4 h (by omega) (by omega))

/-! ## Conditions -/

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Pre
/-!
# q791 `seal_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q789.SealErr2.prologue2` whose continuation also receives `x0` (the key's address
`q + 8`), `x5` (`out_tag_len`), `x6` (the nonce) and the two stack-passed words the wrapper copied
to `b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid03`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue3 {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b04#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid03 s lo b2 tl q V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b04#64 11012 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b08#64 11016 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b0c#64 11020 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b10#64 11024 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b14#64 11028 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b18#64 11032 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b1c#64 11036 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b20#64 11040 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b24#64 11044 (.bl 0x40#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b28#64, pc := 0x1003b64#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b28#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (rw' b 112 8 (by omega)))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64, read64_write64_same]
  refine hcont _ ⟨⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rw [hq0 b]; rfl
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Tail
/-!
# q791 `seal_asm1_chacha`: the tag copy, `*out_tag_len`, and the epilogue (0x10041d4 → return)

`ldp x8, x0, [sp, #0x60]` (the cell and the tag pointer), `cmp x25, #0x11; b.cs` (not taken: the
tag length is at most 16), `cbz x25` (no copy for an empty tag), `memmove(out_tag, sp + 0x270,
tag_len)`, `mov w0, #1; str x25, [x8]`, `b 0x1003c28`, and the static's and the wrapper's
epilogues (`epilogue1`: q789's `epilogue` from 0x1003c28, keeping `x0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue1 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1003c28#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, (s b).regs.read 30#5 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin1 s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [show (s b).regs.read 30 = (s b).regs.read 30#5 from rfl, hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b28#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b28#64 11048 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b2c#64 11052 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b30#64 11056 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h2
    have n : ∀ j : BitVec 5, 18 < j.toNat → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]


end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Facts
/-!
# q791 `seal_asm1_chacha`: facts from the method's precondition

The argument registers and stack slots, the context's key bytes, the argument arrays and their
contents, and the buffers the leaf calls receive.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hlt := (m.read64 a).isLt
  rw [readLe_read64, h] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

end

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Pre
/-!
# q791 `open_asm1_chacha`: the two prologues, remembering what the success path needs

A copy of `Q791.OpenErr.prologue` whose continuation also receives `x0` (the key's address
`q + 8`), `x3` (the nonce), `x5` (the tag) and the two stack-passed words the wrapper copied to
`b2 + 96`, `b2 + 104` (the AD array and its length) (`Mid0x`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologueO {k : State → State} (s : Bool → State) (lo b2 q : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1003b34#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (144 + i)))
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hqrw : ∀ b, IsRw (s b).mem (q + 0x238#64))
    (hqA : ¬ stackBelow lo (b2 + BitVec.ofNat 64 144) (q + 0x238#64))
    (htl : ∀ b, ((s b).mem.read8 (q + 0x238#64)).toNat = tl)
    (hcont : ∀ V : Bool → State, Mid0x s lo b2 tl q V → Reach k s V Q) :
    Reach k s s Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 144 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 144)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 144 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  -- sub sp, sp, #0x30
  refine stepA 0x1003b34#64 11060 (.addSubImm .W64 .SUB .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl]
    congr 1; bv_omega
  -- stp x29, x30, [sp, #32]
  refine stepStp 0x1003b38#64 11064 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x20#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b) (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 128 (by omega)) (rw' b 128 8 (by omega))).then64
    ((s b).regs.read 30#5) (ins 136 (by omega)) (rw' b 136 8 (by omega))
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- add x29, sp, #0x20
  refine stepA 0x1003b3c#64 11068 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 128), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl, nfk]
  -- ldrb w10, [x0, #568]
  refine stepLdr 0x1003b40#64 11072 .W32 .B8 10#5 (.Offset (.gpr 0#5) 0x238#64) (q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hq0 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using (w1 b).isRw (hqrw b)
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    rw [(w1 b).rd _ hqA]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((s b).mem.read8 (q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- ldp x8, x9, [x29, #16]
  have rd1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 144)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (144 + o)) 8 = true := by
    intro b W w o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨w.perm _, w.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1003b44#64 11076 8#5 9#5 (.Offset (.gpr 29#5) 0x10#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b _ (w1 b) 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b _ (w1 b) 8 (by omega)) (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 16, none) = _
    rw [nfk]
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- add x0, x0, #8
  refine stepA 0x1003b48#64 11080 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 0#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- stp x9, x10, [sp, #8]
  refine stepStp 0x1003b4c#64 11084 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 152))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 152)) (ins 104 (by omega))
    (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl) (ins 112 (by omega))
    (rw' b 112 8 (by omega))
  -- str x8, [sp]
  refine stepStr 0x1003b50#64 11088 .X64 (.gpr 8#5) (.Offset .sp 0x0#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 144))
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  dsimp only [Mem.writeSized]
  have w3 := fun b => (w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 144)) (ins 96 (by omega))
    (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1003b54#64 11092 (.bl 0x748#64)
    (fun _ t => { t with regs := t.regs.write 30#5 0x1003b58#64, pc := 0x100429c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => by rw [exec_bl]; rfl) ?_
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x100429c#64 12956 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => al 96 rfl (by omega))
    (fun b => by rw [e0]; exact (w3 b).rwN (rw' b 0 8 (by omega)))
    (fun b => by rw [e0, nf8]; exact (w3 b).rwN (rw' b 8 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 (b2 + BitVec.ofNat 64 128) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 (0x1003b58#64) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x10042a0#64 12960 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x10042a4#64 12964 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((s b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x10042a8#64 12968 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x10042ac#64 12972 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x10042b0#64 12976 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((s b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x10042b4#64 12980 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((s b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x10042b8#64 12984 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((s b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x10042bc#64 12988 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      rw [hsp b, toNat_add_of _ _ (by omega)]; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  refine hcont _ ⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), n 30#5 (by decide),
      n 0#5 (by decide), n 8#5 (by decide), n 10#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rw [hq0 b]; rfl
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (disch := omega) only [r64w64, read64_write64_same]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Mem
/-!
# q791 `open_asm1_chacha`: byte-level memory facts

Bytes of 64- and 128-bit loads and stores (the key copy `ldp q0, q1` / `stp q0, q1`), and
`readBytes` by bytes.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Mem.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem readBytes_ext {m m' : Memory} {a c : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (c + BitVec.ofNat 64 j)) :
    readBytes m a n = readBytes m' c n := by
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m a n = readBytes m' a n := readBytes_ext h

theorem readBytes_take (m : Memory) (a : BitVec 64) {n k : Nat} (h : k ≤ n) :
    (readBytes m a n).take k = readBytes m a k := by
  unfold readBytes
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Epi
/-!
# q791 `open_asm1_chacha`: the success return, from 0x1004840 to the wrapper's return

A copy of `Q791.OpenErr.epilogue` without its first instruction (`mov w0, wzr`): `w0` keeps the
value set before the jump to 0x1004840.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epi1 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1004840#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, OpenErr.Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin1 s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1004848#64 14408 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x100484c#64 14412 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1004850#64 14416 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1004854#64 14420 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1004858#64 14424 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x100485c#64 14428 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b58#64 11096 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide) (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b5c#64 11100 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b60#64 11104 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Facts
/-!
# q791 `open_asm1_chacha`: facts from the method's precondition, and the verdict

Open versions (on `glueOpenShape`) of the seal facts: buffers, arrays, argument registers, stack
arguments, the context's key bytes, the iovec's in-place pair; the given tag is disjoint from the
iovec's output (it is an input with no in-place partner). `verdict`: when the checks pass, with at
most one iovec and one AD chunk, `glueOpenOk` holds exactly when the first `tag_len` bytes of
RFC 8439's tag (key from the context, the nonce, the AD chunk, the ciphertext) equal the given tag.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem oall_of_ins {x : Buf} (hx : x ∈ (glueOpenShape p).ins) : x ∈ (glueOpenShape p).all := by
  unfold Shape.all; simp [hx]

theorem obuf_bound (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).all) : x.1.toNat + x.2 ≤ 2 ^ 48 :=
  hA.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem obuf_ns (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    ¬ stackBelow p.stackLo s0.sp a :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx a ha).2.1

theorem obuf_rd (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).ins) {a : BitVec 64} (ha : InBuf x a) : IsReadable s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem oargs_regs (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) :
    s0.regs.read 3#5 = p.nonce.1 ∧ s0.regs.read 5#5 = p.tag.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a3 := hargs.1 3 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  have a5 := hargs.1 5 (by simp [glueOpenShape]) (by omega) (by simp [glueOpenShape])
  exact ⟨by simpa [glueOpenShape] using a3, by simpa [glueOpenShape] using a5⟩

theorem ostack_args (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) :
    s0.mem.read64 (s0.sp + BitVec.ofNat 64 0) = p.advAt ∧
      s0.mem.read64 (s0.sp + BitVec.ofNat 64 8) = BitVec.ofNat 64 p.adv.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a0 := hargs.2 0 (by simp [glueOpenShape])
  have a1 := hargs.2 1 (by simp [glueOpenShape])
  simp only [glueOpenShape, len64] at a0 a1
  refine ⟨?_, ?_⟩
  · rw [read64_of_readLe a0]; simp
  · rw [read64_of_readLe a1]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp

theorem ononce_in : p.nonce ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape]

end

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenErrPost
/-!
# q791 open error paths: from `ERR_put_error`'s return (0x100483c) to the wrapper's return

A copy of `Q789.SealErr.epilogue` at the open method's addresses.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.OpenErr

open Q789 Q789.SealErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x100483c#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, Slots (s b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 24432 ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (hQ : ∀ S', Fin s T S' → Q S') :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 144 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 144 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 144 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x100483c#64 14396 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1004848#64 14408 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x100484c#64 14412 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1004850#64 14416 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1004854#64 14420 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (s b).regs.read 28#5) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1004858#64 14424 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun _ => b2 + BitVec.ofNat 64 128) (fun _ => 0x1003b58#64)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x100485c#64 14428 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  -- ldp x29, x30, [sp, #32]
  refine stepLdp 0x1003b58#64 11096 29#5 30#5 (.Offset .sp 0x20#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (hne _ (by decide) (by decide))
    (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 (0 + 96) + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 136 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  -- add sp, sp, #0x30
  refine stepA 0x1003b5c#64 11100 (.addSubImm .W64 .ADD .sp .sp 0x030#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 144, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 144 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [show (0x030#12).zeroExtend 64 = BitVec.ofNat 64 48 from rfl, nfk]
  -- ret
  refine stepA 0x1003b60#64 11104 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  have hpc' : ∀ b, (s b).regs.read 30#5 = (s b).regs.read 30#5 := fun _ => rfl
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 27#5 (by decide), n 28#5 (by decide),
      n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.OpenErr
end

section
-- module Solutions.Q806S.Q791.XOpenErrPre
/-!
# q791 XChaCha20 open, nonce-length error path: from the entry to `bl ERR_put_error`

```
0x1004950  sub  sp, sp, #0xa0
0x1004954  cmp  x4, #0x18
0x1004958  stp  x29, x30, [sp, #0x50]
0x100495c  add  x29, sp, #0x50
0x1004960  stp  x26, x25, [sp, #0x60]
0x1004964  stp  x24, x23, [sp, #0x70]
0x1004968  stp  x22, x21, [sp, #0x80]
0x100496c  stp  x20, x19, [sp, #0x90]
0x1004970  b.ne 0x10049dc
0x10049dc  nop; adr x3, 0x10002c6; mov w0, #30; mov w1, wzr; mov w2, #121; mov w4, #354
0x10049f4  bl   ERR_put_error
```

`b2` is the method's `sp` after `sub sp, sp, #0xa0` (the entry `sp` is `b2 + 160`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpenErr

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

theorem xslots_congr {s : State} {b2 : BitVec 64} {m m' : Memory}
    (h : XSlots s b2 m) (hb : b2.toNat + 160 < 2 ^ 64)
    (hm : ∀ a, InRange b2 160 a → m'.read8 a = m.read8 a) : XSlots s b2 m' := by
  have r : ∀ o : Nat, o + 8 ≤ 160 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 160) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h80, h88, h96, h104, h112, h120, h128, h136, h144, h152⟩ := h
  exact ⟨(r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88, (r 96 (by omega)).trans h96,
    (r 104 (by omega)).trans h104, (r 112 (by omega)).trans h112,
    (r 120 (by omega)).trans h120, (r 128 (by omega)).trans h128,
    (r 136 (by omega)).trans h136, (r 144 (by omega)).trans h144,
    (r 152 (by omega)).trans h152⟩

theorem ne24_true (nl : Nat) (hnl : nl < 2 ^ 64) (h : nl ≠ 24) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x018#12).zeroExtend 64)) true).snd
      = true := by
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
  exact ne_of_lt64 _ _ hnl (by decide) h

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem prologue {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (nl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1004950#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 160)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 160 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 160) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 160) a → ¬ InImage a)
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 nl) (hnl : nl < 2 ^ 64) (hbad : nl ≠ 24)
    (hcont : ∀ U : Bool → State, XPut s lo b2 U → Reach k s U Q) :
    Reach k s s Q := by
  have hlo := hlo2
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 160 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 160 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 160 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 160)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 160 o 8 h hlo h48
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 160 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 160 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 160)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 160)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- sub sp, sp, #0xa0
  refine stepA 0x1004950#64 14672 (.addSubImm .W64 .SUB .sp .sp 0x0a0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_subsp, hsp b, show (0x0a0#12).zeroExtend 64 = BitVec.ofNat 64 160 from rfl]
    congr 1; bv_omega
  -- cmp x4, #0x18
  refine stepA 0x1004954#64 14676 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x018#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 nl)
      (~~~((0x018#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl]; dsimp only; rw [hx4 b]
  -- stp x29, x30, [sp, #0x50]
  refine stepStp 0x1004958#64 14680 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x50#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b)
    (fun b => by show (s b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 88 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((s b).regs.read 30#5) (ins 88 (by omega))
    (rw' b 88 8 (by omega))
  -- add x29, sp, #0x50
  refine stepA 0x100495c#64 14684 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x050#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 80), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x050#12).zeroExtend 64 = BitVec.ofNat 64 80 from rfl, nfk]
  refine stepStp 0x1004960#64 14688 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 96, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b (96 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).regs.read 26#5) (ins 96 (by omega))
    (rw' b 96 8 (by omega))).then64 ((s b).regs.read 25#5) (ins (96 + 8) (by omega))
    (rw' b (96 + 8) 8 (by omega))
  refine stepStp 0x1004964#64 14692 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b (112 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).regs.read 24#5) (ins 112 (by omega))
    (rw' b 112 8 (by omega))).then64 ((s b).regs.read 23#5) (ins (112 + 8) (by omega))
    (rw' b (112 + 8) 8 (by omega))
  refine stepStp 0x1004968#64 14696 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x80#64)
    (b2 + BitVec.ofNat 64 128) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 128, none) = _; rw [nfk])
    (fun b => (w3 b).rwN (rw' b 128 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN (rw' b (128 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((s b).regs.read 22#5) (ins 128 (by omega))
    (rw' b 128 8 (by omega))).then64 ((s b).regs.read 21#5) (ins (128 + 8) (by omega))
    (rw' b (128 + 8) 8 (by omega))
  refine stepStp 0x100496c#64 14700 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x90#64)
    (b2 + BitVec.ofNat 64 144) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 144, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 144 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (144 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 20#5) (ins 144 (by omega))
    (rw' b 144 8 (by omega))).then64 ((s b).regs.read 19#5) (ins (144 + 8) (by omega))
    (rw' b (144 + 8) 8 (by omega))
  -- b.ne 0x10049dc
  refine stepA 0x1004970#64 14704 (.bCond .NE 0x6c#64)
    (fun _ t => { t with pc := t.pc + 0x6c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [if_pos (ne24_true nl hnl hbad)]
  refine stepA 0x10049dc#64 14812 (.nop)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_nop _) ?_
  refine stepA 0x10049e0#64 14816 (.adr false (.gpr 3#5) 0xffffffffffffb8e6#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffb8e6#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x10049e4#64 14820 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x10049e8#64 14824 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x10049ec#64 14828 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x79#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x79#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x10049f0#64 14832 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x162#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x162#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x10049f4#64 14836 (.bl 0x544#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x544#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩, fun b => imageLoaded_wrote (hil b) (w5 b) hA, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    w5, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat < 5 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
      n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), n 29#5 (by decide), ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first | rfl | decide

end Q791.XOpenErr
end

section
-- module Solutions.Q806S.Q791.XOpenErrPost
/-!
# q791 XChaCha20 open, nonce-length error path: from `ERR_put_error`'s return to the method's

```
0x10049f8  mov  w0, wzr
0x10049fc  ldp  x20, x19, [sp, #0x90]
0x1004a00  ldp  x22, x21, [sp, #0x80]
0x1004a04  ldp  x24, x23, [sp, #0x70]
0x1004a08  ldp  x26, x25, [sp, #0x60]
0x1004a0c  ldp  x29, x30, [sp, #0x50]
0x1004a10  add  sp, sp, #0xa0
0x1004a14  ret
```
The stop state is described by `Q791.OpenErr.Fin` (as for ChaCha20).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpenErr

open Q789 Q789.SealErr Q791.OpenErr

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem epilogue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x10049f8#64) (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 0)
    (h27 : ∀ b, (T b).regs.read 27#5 = (s b).regs.read 27#5)
    (h28 : ∀ b, (T b).regs.read 28#5 = (s b).regs.read 28#5)
    (hsl : ∀ b, XSlots (s b) b2 (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 160) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 160)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 160 < 2 ^ 64)
    (hQ : ∀ S', OpenErr.Fin s T S' → Q S') :
    Reach k s T Q := by
  have rw' : ∀ b (o n : Nat), o + n ≤ 160 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 160 o n h hlo h48 (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 160 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 160 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- mov w0, wzr
  refine stepA 0x10049f8#64 14840 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepLdp 0x10049fc#64 14844 20#5 19#5 (.Offset .sp 0x90#64) (b2 + BitVec.ofNat 64 144)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
    (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hspT b]; exact al 0 rfl (by omega))
    (fun b => by
      show ((T b).sp + BitVec.ofNat 64 144, none) = _; rw [hspT b, nfk])
    (fun b => rw' b 144 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (144 + 8) 8 (by omega))
    (fun b => (hsl b).o144) (fun b => by rw [nf8]; exact (hsl b).o152) ?_
  refine stepLdp 0x1004a00#64 14848 22#5 21#5 (.Offset .sp 0x80#64) (b2 + BitVec.ofNat 64 128)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hspT b]; exact al 0 rfl (by omega))
    (fun b => by
      show ((T b).sp + BitVec.ofNat 64 128, none) = _; rw [hspT b, nfk])
    (fun b => rw' b 128 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (128 + 8) 8 (by omega))
    (fun b => (hsl b).o128) (fun b => by rw [nf8]; exact (hsl b).o136) ?_
  refine stepLdp 0x1004a04#64 14852 24#5 23#5 (.Offset .sp 0x70#64) (b2 + BitVec.ofNat 64 112)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hspT b]; exact al 0 rfl (by omega))
    (fun b => by
      show ((T b).sp + BitVec.ofNat 64 112, none) = _; rw [hspT b, nfk])
    (fun b => rw' b 112 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (112 + 8) 8 (by omega))
    (fun b => (hsl b).o112) (fun b => by rw [nf8]; exact (hsl b).o120) ?_
  refine stepLdp 0x1004a08#64 14856 26#5 25#5 (.Offset .sp 0x60#64) (b2 + BitVec.ofNat 64 96)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hspT b]; exact al 0 rfl (by omega))
    (fun b => by
      show ((T b).sp + BitVec.ofNat 64 96, none) = _; rw [hspT b, nfk])
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (96 + 8) 8 (by omega))
    (fun b => (hsl b).o96) (fun b => by rw [nf8]; exact (hsl b).o104) ?_
  refine stepLdp 0x1004a0c#64 14860 29#5 30#5 (.Offset .sp 0x50#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT (fun _ => rfl) (hne _ (by decide) (by decide))
    (fun b => by show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hspT b]; exact al 0 rfl (by omega))
    (fun b => by
      show ((T b).sp + BitVec.ofNat 64 80, none) = _; rw [hspT b, nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  -- add sp, sp, #0xa0
  refine stepA 0x1004a10#64 14864 (.addSubImm .W64 .ADD .sp .sp 0x0a0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 160, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 160 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [hspT b, show (0x0a0#12).zeroExtend 64 = BitVec.ofNat 64 160 from rfl, nfk]
  -- ret
  refine stepA 0x1004a14#64 14868 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  refine Reach.done (fun b => Or.inl ⟨(hgT b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat = 0 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 0#5 (by decide), n 19#5 (by decide), n 20#5 (by decide),
      n 21#5 (by decide), n 22#5 (by decide), n 23#5 (by decide), n 24#5 (by decide),
      n 25#5 (by decide), n 26#5 (by decide), n 29#5 (by decide), n 30#5 (by decide), ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte, h27, h28]

end Q791.XOpenErr
end

section
-- module Solutions.Q806S.Q791.XOpenErr
/-!
# q791: `xopen_err_nonce`, the nonce-length error path of the XChaCha20 open method

The two runs execute the method's prologue and take the same branch on the public
`nonce_len ≠ 24` (`prologue`), call `ERR_put_error` (`reach_call` with `ErrOk.put`), and return
through the epilogue (`epilogue`) with `w0 = 0`. The verdict `glueOpenOk` is false for a nonce
that is not 24 bytes long (`xglueOpenOk_false`), so `p.ok = false` and the return value is
`boolInt p.ok`. A copy of `Q791.OpenErr.open_err_chacha` without the static function.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpenErr

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

theorem returnSites_put_x : (0x10049f8#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

theorem returnSites_xopen :
    returnSites (glueOpenAddr .xchacha) = [0x1005a50#64, 0x1005cb0#64] := by
  decide +kernel

theorem ra_of_mem_x {x : BitVec 64} (h : x ∈ returnSites (glueOpenAddr .xchacha)) : RA x := by
  rw [returnSites_xopen] at h
  simpa [RA] using h

/-- A nonce that is not 24 bytes long: the XChaCha20 verdict is false. -/
theorem xglueOpenOk_false {p : ApiArgs} {m : Memory} (hae : p.ae = .xchacha)
    (hbad : p.nonce.2 ≠ 24) : glueOpenOk p m = false := by
  unfold glueOpenOk detachedOk ctxOfBytes
  simp only [bufBytes, len_readBytes, hae, nonceLen]
  simp [hbad]

set_option maxHeartbeats 1000000 in
theorem xopen_err_nonce {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XOpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hbad : p.nonce.2 ≠ 24) :
    Q789.Reach k s s (Q791.OpenQ HInv EInv env p s) := by
  have hE : ∀ b, EnvOk (s b) := fun b => (hpre b).1
  have hdit : ∀ b, (s b).dit = true := fun b => (hpre b).2.1
  have hra : ∀ b, RA ((s b).regs.read 30) := fun b => ra_of_mem_x (hpre b).2.2.2.1
  have hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b) := fun b => (hpre b).2.2.2.2.1
  have hae : p.ae = .xchacha := (hpre false).2.2.2.2.2.1
  have hGP : ∀ b, GluePre p (s b) := fun b => (hpre b).2.2.2.2.2.2.1
  have hF := fun b => api_facts hH (hA b) (hGP b)
  have hok : p.ok = false := by
    rw [← (hpre false).2.2.2.2.2.2.2]
    exact xglueOpenOk_false hae hbad
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 160#64 := ⟨_, rfl⟩
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 160 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 160 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact lsp.symm.trans e
  have hb2n : b2.toNat + 160 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  have hal : b2.toNat % 16 = 0 := by
    have := (hpre false).2.2.1; omega
  have hlo2 : p.stackLo.toNat + 24416 ≤ b2.toNat := by omega
  have h48 : b2.toNat + 160 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, hdit b⟩
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 160) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha
  refine prologue s p.stackLo b2 p.nonce.2 _ hg hil (fun b => hpc b) hsp hra hal (by omega) h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1) (fun b => (hF b).2.1)
    (by have := (hF false).2.2.2.2.1; omega) hbad (fun U hU => ?_)
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.sp b, hsp b, toNat_add_of _ _ h48, toNat_add_of _ _ (by omega)]; omega
  have hq1 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hU.mem b).perm a, (hU.mem b).vm a,
      (hU.mem b).rd a (fun h => ha (Or.inl (by rw [hsp b]; exact h)))⟩,
     fun a _ => ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩, hU.os b, hU.tp b⟩
  have hreg7 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsec' : ∀ b a, (secX p (b2 + BitVec.ofNat 64 160)).mem a →
      p.sec.mem a ∨ GW p (glueOpenShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secX p (b2 + BitVec.ofNat 64 160)).regs i :=
    fun i hi h => hreg7 i (by omega) h
  have h30' : ¬ (secX p (b2 + BitVec.ofNat 64 160)).regs 30 := h30
  refine reach_call (hErr.put env)
    (putArgs p (secX p (b2 + BitVec.ofNat 64 160)) 30 (121 % 2 ^ 32))
    hU.pc (fun b => (hU.st b).trans (hrun b)) hU.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.st b, hrun b] at h; cases h
    · rw [hU.st b, hrun b] at h; cases h
  · refine ⟨(hU.mem b).envOk (fun a h => (hstk b a h).2.1) (hU.tp b) (hE b),
      (hU.dit b).trans (hdit b), ?_, ?_, errCallPre_of hH hErr (hA b) rfl (hq1 b) (hspU' b) ?_
      (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide), Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_put_x
    · rw [hU.sp b, toNat_add_of _ _ (by omega)]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hU.x0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hU.x2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hU.sp, hU.sp], by rw [hU.pc, hU.pc],
      by rw [hU.tp, hU.tp]; exact ltp, by rw [hU.fpsr, hU.fpsr]; exact lfpsr,
      by rw [hU.dit, hU.dit]; exact ldit, by rw [hU.excl, hU.excl]; exact lexcl,
      by rw [hU.st, hU.st]; exact lst, by rw [hU.os, hU.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := hi
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 4 ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i.toNat = 29 ∨
          i.toNat = 30 ∨ i.toNat = 31) with h | h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hU.x0, hU.x0]
        · rw [hU.x1, hU.x1]
        · rw [hU.x2, hU.x2]
        · rw [hU.x3, hU.x3]
        · rw [hU.x4, hU.x4]
      · rw [hU.keep false i h.1 h.2, hU.keep true i h.1 h.2]
        exact lreg i hs
      · have : i = 29#5 := by bv_omega
        subst this; rw [hU.x29, hU.x29]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hU.x30, hU.x30]
      · have : i = 31#5 := by bv_omega
        subst this; rw [hU.x31, hU.x31]; exact lreg _ hs
    · rw [hU.vregs, hU.vregs]; exact lvlo i hi
    · rw [hU.vregs, hU.vregs]; exact lvhi i hi
    · rw [(hU.mem false).perm, (hU.mem true).perm]; exact lperm a
    · rw [(hU.mem false).vm, (hU.mem true).vm]; exact lvm a
    · rw [(hU.mem false).rd a (fun h => ha (Or.inr h)),
        (hU.mem true).rd a (fun h => ha (Or.inr h))]
      exact lmem a (fun h => ha (Or.inl h))
  · intro b
    rw [hU.sp b, hsp b, toNat_add_of _ _ h48, toNat_add_of _ _ (by omega)]; omega
  -- after the put: the epilogue
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (hA false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (hA false).1).2
  have notfp : ∀ b a, InRange b2 160 a → ¬ HeapCallFp env p.L p.stackLo (U b)
      (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 160) a := by
      unfold InRange at ha; unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    obtain ⟨-, hni, hoth⟩ := hstk b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; rw [hU.sp b, toNat_add_of _ _ (by omega)] at h
      omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  refine epilogue s T p.stackLo b2 _
    (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1, hU.dit b, hdit b]⟩)
    (fun b => by rw [(habi b).2.1]; exact hU.x30 b) (fun b => by rw [(habi b).2.2.1]; exact hU.sp b)
    (fun b => by rw [(habi b).2.2.2.1 27#5 (by decide) (by decide)]; exact hU.keep b _ (by decide) (by decide))
    (fun b => by rw [(habi b).2.2.2.1 28#5 (by decide) (by decide)]; exact hU.keep b _ (by decide) (by decide))
    (fun b => xslots_congr (hU.slot b) h48 (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2))
    (fun b a ha => isRw_congr ((hpost b).1.2.2.1 a (Or.inl (hstk b a ha).2.2))
      ((hU.mem b).isRw (hstk b a ha).1)) hsp (fun b => hra b) hal (by omega) h48 (fun S' hFin => ?_)
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hilT b
  have hq2 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (T b) (S' b) := fun b =>
    ⟨fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl⟩,
      hFin.os b, hFin.tp b⟩
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hFin.st b).trans (habi b).1, hFin.pc b, by rw [hFin.sp b],
      fun i h1 h2 => hFin.hi b i h1 (by omega),
      fun i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2, hU.vregs b]⟩
  have hAP := fun b => apiPost_put hH hErr (hA b) (hq1 b) (hspU' b) (hpost b) (hpT b).1 (hq2 b)
    (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine ⟨hilS, (N, errPush p.Q (errPack 30 (121 % 2 ^ 32))), ?_, fun b => ⟨(hAP b).2.2,
    by rw [hFin.dit b, (hpT b).2.1, hU.dit b], (hAP b).1, (hAP b).2.1 (hGP b).1, ?_⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact lsp,
      by rw [hFin.pc, hFin.pc]; exact lreg 30 h30, by rw [hFin.tp, hFin.tp]; exact ttp,
      by rw [hFin.fpsr, hFin.fpsr]; exact tfpsr, by rw [hFin.dit, hFin.dit]; exact tdit,
      by rw [hFin.excl, hFin.excl]; exact texcl, by rw [hFin.st, hFin.st]; exact tst,
      by rw [hFin.os, hFin.os]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [hFin.x0, hFin.x0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
        with h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]; exact lreg i hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hFin.x31, hFin.x31]
        exact treg _ (by
          rintro (h | h)
          · exact hs h
          · exact absurd h.1 (by decide))
    · rw [hFin.vregs, hFin.vregs]; exact tvlo i hi
    · rw [hFin.mem, hFin.mem]; exact tperm a
    · rw [hFin.mem, hFin.mem]; exact tvm a
    · rw [hFin.mem, hFin.mem]
      refine tmem a ?_
      rintro (((h | h) | h))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp false]; exact h))))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U false).sp a := h
        unfold stackBelow at h' ⊢
        have := hspU' false
        omega
  · rw [hok]
    unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, hFin.x0 b]
    rfl

end Q791.XOpenErr
end

section
-- module Solutions.Q806S.Q791.XOpenPro1
/-!
# q791 XChaCha20 open, nonce length 24: from the method's entry to `bl CRYPTO_hchacha20`

```
0x1004950  sub  sp, sp, #0xa0
0x1004954  cmp  x4, #0x18
0x1004958  stp  x29, x30, [sp, #0x50]
0x100495c  add  x29, sp, #0x50
0x1004960  stp  x26, x25, [sp, #0x60]
0x1004964  stp  x24, x23, [sp, #0x70]
0x1004968  stp  x22, x21, [sp, #0x80]
0x100496c  stp  x20, x19, [sp, #0x90]
0x1004970  b.ne 0x10049dc                  (not taken: nonce_len = 24)
0x1004974  mov  x19, x0
0x1004978  ldp  x25, x24, [x29, #80]       (the AD span, stack arguments)
0x100497c  sub  x0, x29, #0x20
0x1004980  mov  x20, x1
0x1004984  add  x1, x19, #0x8
0x1004988  mov  x21, x2
0x100498c  mov  x2, x3
0x1004990  mov  x22, x6
0x1004994  mov  x23, x5
0x1004998  mov  x26, x3
0x100499c  bl   CRYPTO_hchacha20
```

All addresses relative to the static's frame base `b2`: the method's entry `sp` is `b2 + 256`,
its frame `[b2 + 96, b2 + 256)`, the saved registers at `b2 + 176 … b2 + 255` (`WSlots`), the
subkey buffer `[b2 + 144, b2 + 176)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen

theorem wslots_congr {s : State} {b2 : BitVec 64} {m m' : Memory}
    (h : WSlots s b2 m) (hb : b2.toNat + 256 < 2 ^ 64)
    (hm : ∀ a, InRange (b2 + BitVec.ofNat 64 176) 80 a → m'.read8 a = m.read8 a) :
    WSlots s b2 m' := by
  have r : ∀ o : Nat, 176 ≤ o → o + 8 ≤ 256 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o h1 ho
    refine read64_congr (P := InRange (b2 + BitVec.ofNat 64 176) 80) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨(r 176 (by omega) (by omega)).trans h0, (r 184 (by omega) (by omega)).trans h1,
    (r 192 (by omega) (by omega)).trans h2, (r 200 (by omega) (by omega)).trans h3,
    (r 208 (by omega) (by omega)).trans h4, (r 216 (by omega) (by omega)).trans h5,
    (r 224 (by omega) (by omega)).trans h6, (r 232 (by omega) (by omega)).trans h7,
    (r 240 (by omega) (by omega)).trans h8, (r 248 (by omega) (by omega)).trans h9⟩

theorem ne24_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 24) (~~~((0x018#12).zeroExtend 64)) true).snd
      = false := by
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
  exact eq_of_lt64 24

theorem exec_subi' (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- From the method's entry (nonce length 24) to the call of `CRYPTO_hchacha20`. -/
theorem xpro1 {k : State → State} (s : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1004950#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 256)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 256) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 256) a → ¬ InImage a)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (256 + i)))
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 24)
    (hcont : ∀ U : Bool → State, AtH s lo b2 U → Reach k s U Q) :
    Reach k s s Q := by
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 256 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 256 o n h hlo (by omega) (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 256 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 256)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 256 o 8 h hlo (by omega)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 256 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b (o : Nat), o ≤ 256 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 256)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 256)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- sub sp, sp, #0xa0
  refine stepA 0x1004950#64 14672 (.addSubImm .W64 .SUB .sp .sp 0x0a0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x0a0#12).zeroExtend 64 = BitVec.ofNat 64 160 from rfl]
    congr 1; bv_omega
  -- cmp x4, #0x18
  refine stepA 0x1004954#64 14676 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x018#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 24)
      (~~~((0x018#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl]; dsimp only; rw [hx4 b]
  -- stp x29, x30, [sp, #0x50]
  refine stepStp 0x1004958#64 14680 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x50#64)
    (b2 + BitVec.ofNat 64 176) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b)
    (fun b => by show (s b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 176 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 184 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 176 (by omega))
    (rw' b 176 8 (by omega))).then64 ((s b).regs.read 30#5) (ins 184 (by omega))
    (rw' b 184 8 (by omega))
  -- add x29, sp, #0x50
  refine stepA 0x100495c#64 14684 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x050#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 176), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x050#12).zeroExtend 64 = BitVec.ofNat 64 80 from rfl, nfk]
  refine stepStp 0x1004960#64 14688 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 0x60#64)
    (b2 + BitVec.ofNat 64 192) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 96, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 192 8 (by omega)))
    (fun b => by rw [nf8]; exact (w1 b).rwN (rw' b 200 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w2 := fun b => ((w1 b).then64 ((s b).regs.read 26#5) (ins 192 (by omega))
    (rw' b 192 8 (by omega))).then64 ((s b).regs.read 25#5) (ins 200 (by omega))
    (rw' b 200 8 (by omega))
  refine stepStp 0x1004964#64 14692 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x70#64)
    (b2 + BitVec.ofNat 64 208) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 112, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 208 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 216 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).regs.read 24#5) (ins 208 (by omega))
    (rw' b 208 8 (by omega))).then64 ((s b).regs.read 23#5) (ins 216 (by omega))
    (rw' b 216 8 (by omega))
  refine stepStp 0x1004968#64 14696 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x80#64)
    (b2 + BitVec.ofNat 64 224) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 128, none) = _; rw [nfk])
    (fun b => (w3 b).rwN (rw' b 224 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN (rw' b 232 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((s b).regs.read 22#5) (ins 224 (by omega))
    (rw' b 224 8 (by omega))).then64 ((s b).regs.read 21#5) (ins 232 (by omega))
    (rw' b 232 8 (by omega))
  refine stepStp 0x100496c#64 14700 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x90#64)
    (b2 + BitVec.ofNat 64 240) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => al 96 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 144, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 240 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b 248 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 20#5) (ins 240 (by omega))
    (rw' b 240 8 (by omega))).then64 ((s b).regs.read 19#5) (ins 248 (by omega))
    (rw' b 248 8 (by omega))
  have g5 : ∀ b, Code _ ∧ _ ∧ _ := fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩
  -- b.ne (not taken)
  refine stepA 0x1004970#64 14704 (.bCond .NE 0x6c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne24_false, if_neg (by decide)]
  -- mov x19, x0
  refine stepA 0x1004974#64 14708 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- ldp x25, x24, [x29, #80]
  have rd1 : ∀ b W, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 256)) (s b).mem W →
      ∀ (o : Nat), o + 8 ≤ 16 → W.canRead (b2 + BitVec.ofNat 64 (256 + o)) 8 = true := by
    intro b W hW o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨hW.perm _, hW.vm _⟩ (hargs b _ (by omega))
  refine stepLdpR 0x1004978#64 14712 25#5 24#5 (.Offset (.gpr 29#5) 0x50#64)
    (b2 + BitVec.ofNat 64 256) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 256))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 264))
    rfl rfl (by decide) (by decide) rfl rfl g5 (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 176 + BitVec.ofNat 64 80, none) = _
    rw [nfk]
  · exact rd1 b _ (w5 b) 0 (by omega)
  · rw [nf8]; exact rd1 b _ (w5 b) 8 (by omega)
  · simp (disch := omega) only [r64w64]
  · rw [nf8]; simp (disch := omega) only [r64w64]
  -- sub x0, x29, #0x20
  refine stepA 0x100497c#64 14716 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := 0x1004980#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
    all_goals rfl
  -- mov x20, x1
  refine stepA 0x1004980#64 14720 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 1#5), pc := 0x1004984#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- add x1, x19, #8
  refine stepA 0x1004984#64 14724 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 19#5 + (0x008#12).zeroExtend 64), pc := 0x1004988#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov x21, x2
  refine stepA 0x1004988#64 14728 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 2#5), pc := 0x100498c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x2, x3
  refine stepA 0x100498c#64 14732 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 3#5), pc := 0x1004990#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x22, x6
  refine stepA 0x1004990#64 14736 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 6#5), pc := 0x1004994#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x23, x5
  refine stepA 0x1004994#64 14740 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 5#5), pc := 0x1004998#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x26, x3
  refine stepA 0x1004998#64 14744 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 26#5 (t.regs.read 3#5), pc := 0x100499c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl CRYPTO_hchacha20
  refine stepA 0x100499c#64 14748 (.bl 0x7c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x7c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    g5 (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨g5, fun b => imageLoaded_wrote (hil b) (w5 b) hA, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, w5,
    fun b => by constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]⟩
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat < 3 ∨ 18 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 26#5 (by decide), n 23#5 (by decide),
      n 22#5 (by decide), n 2#5 (by decide), n 21#5 (by decide), n 1#5 (by decide),
      n 20#5 (by decide), n 0#5 (by decide), n 25#5 (by decide), n 24#5 (by decide),
      n 19#5 (by decide), n 29#5 (by decide), ↓reduceIte]
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals rfl

end Q791.XOpen
end

section
-- module Solutions.Q806S.Q791.XOpenPro2
/-!
# q791 XChaCha20 open, nonce length 24: the call `CRYPTO_hchacha20(b2 + 144, ctx + 8, nonce)`

`xhcall`: from `AtH` (both runs at the entry of `CRYPTO_hchacha20`, 0x1004a18, return 0x10049a0)
over the whole call in lockstep (`reach_call` with an `HChachaOk` contract, M10), to `AtV` at the
return: the subkey `hchacha20 key nonce[0..16)` in `[b2 + 144, b2 + 176)`, the wrapper's
callee-saved registers pinned to the method's public arguments, memory changed only in the stack
below the method's entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen Q791.XOpenErr Q791.OpenAsm1

theorem lowEq_sub {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  obtain ⟨a, b, c, d, e, f, g, rest⟩ := h
  exact ⟨fun i hi => a i (fun x => hi (m.1 i x)), fun i hi => b i (fun x => hi (m.2.1 i x)),
    fun i hi => c i (fun x => hi (m.2.2.1 i x)), fun hi => d (fun x => hi (m.2.2.2.1 x)), e, f,
    fun x hx => g x (fun y => hx (m.2.2.2.2 x y)), rest⟩

theorem inb {x : BitVec 64} {n i : Nat} (h : x.toNat + n ≤ 2 ^ 48) (hi : i < n) :
    InBuf (x, n) (x + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  dsimp only
  omega

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

/-- The key in the context object: inside `2^48`, read-write, off the stack. -/
theorem okey (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueOpenShape p) s0)
    (hG : GluePre p s0) :
    (p.q + 8#64).toNat + 32 ≤ 2 ^ 48 ∧
      ∀ a, InBuf (p.q + 8#64, 32) a → IsRw s0.mem a ∧ ¬ stackBelow p.stackLo s0.sp a := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkoth⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2 e he
  have hqq : p.q.toNat < 2 ^ 48 := by
    have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
    have := hlive.1
    unfold InRange at *
    omega
  have hq575 : p.q.toNat + 576 ≤ 2 ^ 48 := by
    have h1 := hine (p.q + BitVec.ofNat 64 575) ⟨hq0, by
      unfold InRange ctxSize; rw [toNat_add_of _ _ (by omega)]; omega⟩
    have h2 := hlive.1
    unfold InRange at h1
    rw [toNat_add_of _ _ (by omega)] at h1
    omega
  have e8 : (p.q + 8#64).toNat = p.q.toNat + 8 := toNat_add_of p.q 8 (by omega)
  refine ⟨by rw [e8]; omega, fun a ha => ?_⟩
  have hin : CtxObj p.q a := by
    refine ⟨hq0, ?_⟩
    unfold InBuf InRange at ha
    rw [e8] at ha
    unfold InRange ctxSize
    dsimp only at ha
    omega
  have hl := hlive.2 a (hine a hin)
  exact ⟨hl.1, fun hs => hl.2.1 (hstkoth a hs)⟩

/-- The nonce: inside `2^48`, readable, off the stack. -/
theorem ononce (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) :
    p.nonce.1.toNat + p.nonce.2 ≤ 2 ^ 48 ∧
      ∀ a, InBuf p.nonce a → IsReadable s0.mem a ∧ ¬ stackBelow p.stackLo s0.sp a :=
  ⟨OpenAsm1.obuf_bound hA (OpenAsm1.oall_of_ins OpenAsm1.ononce_in),
    fun _ ha => ⟨OpenAsm1.obuf_rd hA OpenAsm1.ononce_in ha,
      OpenAsm1.obuf_ns hA (OpenAsm1.oall_of_ins OpenAsm1.ononce_in) ha⟩⟩

end

theorem returnSites_h : (0x10049a0#64 : BitVec 64) ∈ returnSites hchachaAddr := by
  decide +kernel

theorem rd_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

set_option maxHeartbeats 4000000 in
/-- The call `CRYPTO_hchacha20(b2 + 144, ctx + 8, nonce)` in lockstep. -/
theorem xhcall {k : State → State} (hHC : HChachaOk (kernelProgram k))
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (b2 : BitVec 64) (Q : (Bool → State) → Prop)
    (hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b)) (hGP : ∀ b, GluePre p (s b))
    (hE : ∀ b, EnvOk (s b)) (hdit : ∀ b, (s b).dit = true)
    (hrun : ∀ b, (s b).status = .Running) (hlow : LowEq p.sec (s false) (s true))
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 256) (hal : b2.toNat % 16 = 0)
    (hlo : p.stackLo.toNat + 24576 ≤ b2.toNat + 256) (h48 : b2.toNat + 256 ≤ 2 ^ 48)
    (hn24 : p.nonce.2 = 24)
    (U : Bool → State) (hU : AtH s p.stackLo b2 U)
    (hcont : ∀ V, AtV p s b2 V → Reach k s V Q) : Reach k s U Q := by
  have hF := fun b => api_facts hH (hA b) (hGP b)
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow
  have hstk : ∀ b c, stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) c →
      IsRw (s b).mem c ∧ ¬ InImage c ∧ env.others c := by
    intro b c hc; rw [← hsp b] at hc; exact (hF b).2.2.2.2.2.2.2.1 c hc
  have hreg7 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hK := fun b => okey hH (hA b) (hGP b)
  have hN := fun b => ononce (p := p) (hA b)
  have hx0 : ∀ b, (s b).regs.read 0#5 = p.q := fun b => (hF b).1
  have hx3 : ∀ b, (s b).regs.read 3#5 = p.nonce.1 := fun b => (OpenAsm1.oargs_regs (hA b)).1
  have hx5 : ∀ b, (s b).regs.read 5#5 = p.tag.1 := fun b => (OpenAsm1.oargs_regs (hA b)).2
  have hx6 : ∀ b, (s b).regs.read 6#5 = BitVec.ofNat 64 p.tag.2 := fun b => (hF b).2.2.1
  have hx1 : ∀ b, (s b).regs.read 1#5 = p.iovAt := fun b => (iov_args (hA b)).1
  have hx2 : ∀ b, (s b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [(iov_args (hA b)).2, List.length_map]
  have hsa : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 256) = p.advAt ∧
      (s b).mem.read64 (b2 + BitVec.ofNat 64 264) = BitVec.ofNat 64 p.adv.length := by
    intro b
    have h := OpenAsm1.ostack_args (hA b)
    rw [hsp b] at h
    rw [show b2 + BitVec.ofNat 64 264 = b2 + BitVec.ofNat 64 256 + BitVec.ofNat 64 8 by
      rw [BitVec.add_assoc]; rfl]
    refine ⟨?_, h.2⟩
    have e := h.1
    rwa [show b2 + BitVec.ofNat 64 256 + BitVec.ofNat 64 0 = b2 + BitVec.ofNat 64 256 by
      bv_omega] at e
  have hspU : ∀ b, (U b).sp.toNat = b2.toNat + 96 := fun b => by
    rw [hU.sp b, toNat_add_of _ _ (by omega)]
  have hspS : ∀ b, (s b).sp.toNat = b2.toNat + 256 := fun b => by
    rw [hsp b, toNat_add_of _ _ (by omega)]
  have below : ∀ b c, stackBelow p.stackLo (U b).sp c →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) c := by
    intro b c hc
    unfold stackBelow at hc ⊢
    rw [hspU b] at hc
    rw [toNat_add_of _ _ (by omega)]
    omega
  have outS : ∀ c, InBuf (b2 + BitVec.ofNat 64 144, 32) c →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) c ∧
        ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) c ∧
        ¬ InRange (b2 + BitVec.ofNat 64 176) 80 c := by
    intro c hc
    unfold InBuf InRange at hc
    unfold stackBelow InRange
    dsimp only at hc
    rw [toNat_add_of _ _ (by omega)] at hc
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  have nin : ∀ c, InBuf (p.nonce.1, 16) c → InBuf p.nonce c := by
    intro c hc
    unfold InBuf InRange at hc ⊢
    dsimp only at hc
    omega
  refine reach_call hHC
    (⟨secX p (b2 + BitVec.ofNat 64 256), p.stackLo,
      ⟨b2 + BitVec.ofNat 64 144, p.q + 8#64, p.nonce.1⟩⟩ : PlainArgs HArgs)
    hU.pc (fun b => (hU.st b).trans (hrun b))
    hU.il ?_ (fun b => ?_) ?_ ?_ (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.st b, hrun b] at h; cases h
    · rw [hU.st b, hrun b] at h; cases h
  · refine ⟨(hU.mem b).envOk (fun c h => (hstk b c h).2.1) (hU.tp b) (hE b),
      (hU.dit b).trans (hdit b), by rw [hspU b]; omega, ?_, ?_, ?_⟩
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_h
    · refine ⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [hShape]; omega)⟩,
        by simp [hShape], by simp [hShape], by simp [hShape], fun i hi h => ?_, h30, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [hShape] at hi; omega
        rcases this with rfl | rfl | rfl
        · exact hU.x0 b
        · show (U b).regs.read 1#5 = p.q + 8#64
          rw [hU.x1 b, hx0 b]
        · show (U b).regs.read 2#5 = p.nonce.1
          rw [hU.x2 b, hx3 b]
      · simp only [hShape] at hi
        exact hreg7 i (by omega) h
      · simp only [hShape, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, List.singleton_append]
        rintro x (rfl | rfl | rfl)
        · exact ⟨by dsimp only; decide, by dsimp only; have := (hK b).1; omega⟩
        · exact ⟨by dsimp only; decide, by have := (hN b).1; dsimp only; omega⟩
        · exact ⟨by dsimp only; decide, by dsimp only; rw [toNat_add_of _ _ (by omega)]; omega⟩
      · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl) c hc
        · exact rd_of_rw ((hU.mem b).isRw ((hK b).2 c hc).1)
        · exact isReadable_congr ⟨(hU.mem b).perm c, (hU.mem b).vm c⟩ ((hN b).2 c (nin c hc)).1
      · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false]
        rintro x rfl c hc
        exact (hU.mem b).isRw (hstk b c (outS c hc).1).1
      · simp only [hShape, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, List.singleton_append]
        rintro x (rfl | rfl | rfl) c hc h
        · exact ((hK b).2 c hc).2 (by rw [hsp b]; exact below b c h)
        · exact ((hN b).2 c (nin c hc)).2 (by rw [hsp b]; exact below b c h)
        · exact (outS c hc).2.1 (by rw [← hU.sp b]; exact h)
      · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false]
        rintro x rfl c hc hf
        exact (hstk b c (outS c hc).1).2.1 (frozen_image hf)
      · refine ⟨by show p.stackLo.toNat + 256 ≤ (U b).sp.toNat; rw [hspU b]; omega,
          by show (U b).sp.toNat ≤ _; rw [hspU b]; omega, fun c hc => ?_⟩
        have h := hstk b c (below b c hc)
        exact ⟨(hU.mem b).isRw h.1, h.2.1⟩
    · refine ⟨fun c h1 h2 => ((hK b).2 c h2).2 (by rw [hsp b]; exact (outS c h1).1),
        fun c h1 h2 => ((hN b).2 c (nin c h2)).2 (by rw [hsp b]; exact (outS c h1).1)⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun c => ?_, fun c => ?_, fun c hc => ?_, by rw [hU.sp, hU.sp], by rw [hU.pc, hU.pc],
      by rw [hU.tp, hU.tp]; exact ltp, by rw [hU.fpsr, hU.fpsr]; exact lfpsr,
      by rw [hU.dit, hU.dit]; exact ldit, by rw [hU.excl, hU.excl]; exact lexcl,
      by rw [hU.st, hU.st]; exact lst, by rw [hU.os, hU.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := hi
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 2 ∨ (3 ≤ i.toNat ∧ i.toNat ≤ 18) ∨
          (19 ≤ i.toNat ∧ i.toNat ≤ 26) ∨ i.toNat = 27 ∨ i.toNat = 28 ∨ i.toNat = 29 ∨
          i.toNat = 30 ∨ i.toNat = 31) with h | h | h | h | h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
        rcases this with rfl | rfl | rfl
        · rw [hU.x0, hU.x0]
        · rw [hU.x1, hU.x1, hx0, hx0]
        · rw [hU.x2, hU.x2, hx3, hx3]
      · rw [hU.keep false i h.1 h.2, hU.keep true i h.1 h.2]
        exact lreg i hs
      · have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
            i = 26#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hU.x19, hU.x19, hx0, hx0]
        · rw [hU.x20, hU.x20, hx1, hx1]
        · rw [hU.x21, hU.x21, hx2, hx2]
        · rw [hU.x22, hU.x22, hx6, hx6]
        · rw [hU.x23, hU.x23, hx5, hx5]
        · rw [hU.x24, hU.x24, (hsa false).2, (hsa true).2]
        · rw [hU.x25, hU.x25, (hsa false).1, (hsa true).1]
        · rw [hU.x26, hU.x26, hx3, hx3]
      · have : i = 27#5 := by bv_omega
        subst this; rw [hU.x27, hU.x27]; exact lreg _ hs
      · have : i = 28#5 := by bv_omega
        subst this; rw [hU.x28, hU.x28]; exact lreg _ hs
      · have : i = 29#5 := by bv_omega
        subst this; rw [hU.x29, hU.x29]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hU.x30, hU.x30]
      · have : i = 31#5 := by bv_omega
        subst this; rw [hU.x31, hU.x31]; exact lreg _ hs
    · rw [hU.vregs, hU.vregs]; exact lvlo i hi
    · rw [hU.vregs, hU.vregs]; exact lvhi i hi
    · rw [(hU.mem false).perm, (hU.mem true).perm]; exact lperm c
    · rw [(hU.mem false).vm, (hU.mem true).vm]; exact lvm c
    · rw [(hU.mem false).rd c (fun h => hc (Or.inr h)),
        (hU.mem true).rd c (fun h => hc (Or.inr h))]
      exact lmem c (fun h => hc (Or.inl h))
  · intro b
    rw [hspU b, hspS b]; omega
  -- after the call
  have habi := fun b => (hpT b).2.2.1.1
  have hfr := fun b => (hpT b).2.2.1.2.1
  have hpk := fun b => (hpT b).2.2.1.2.2.1
  have nfp : ∀ b c, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) c →
      ¬ (PlainOut (hShape (⟨secX p (b2 + BitVec.ofNat 64 256), p.stackLo,
        ⟨b2 + BitVec.ofNat 64 144, p.q + 8#64, p.nonce.1⟩⟩ : PlainArgs HArgs)) c ∨
        stackBelow p.stackLo (U b).sp c) := by
    rintro b c hc (⟨x, hx, hin⟩ | h)
    · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact hc (outS c hin).1
    · exact hc (below b c h)
  have hW : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)) (s b).mem (T b).mem :=
    fun b => ⟨fun c => ((hpk b) c trivial).1.trans ((hU.mem b).perm c),
      fun c => ((hpk b) c trivial).2.trans ((hU.mem b).vm c),
      fun c hc => ((hfr b) c (nfp b c hc)).2.2.trans ((hU.mem b).rd c hc)⟩
  have hkeep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U b).regs.read i := fun b => (habi b).2.2.2.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (habi b).1,
      by rw [(hpT b).2.1, hU.dit b, hdit b]⟩, hilT,
    fun b => by rw [(habi b).2.1]; exact hU.x30 b, fun b => (habi b).2.2.1.trans (hU.sp b),
    fun b => ((hpT b).2.2.1.2.2.2.2.1).trans (hU.tp b),
    fun b => ((hpT b).2.2.1.2.2.2.1).trans (hU.os b),
    fun b => by rw [hkeep b 19#5 (by decide) (by decide), hU.x19, hx0],
    fun b => by rw [hkeep b 20#5 (by decide) (by decide), hU.x20, hx1],
    fun b => by rw [hkeep b 21#5 (by decide) (by decide), hU.x21, hx2],
    fun b => by rw [hkeep b 22#5 (by decide) (by decide), hU.x22, hx6],
    fun b => by rw [hkeep b 23#5 (by decide) (by decide), hU.x23, hx5],
    fun b => by rw [hkeep b 24#5 (by decide) (by decide), hU.x24, (hsa b).2],
    fun b => by rw [hkeep b 25#5 (by decide) (by decide), hU.x25, (hsa b).1],
    fun b => by rw [hkeep b 26#5 (by decide) (by decide), hU.x26, hx3],
    fun b => by rw [hkeep b 27#5 (by decide) (by decide), hU.x27],
    fun b => by rw [hkeep b 28#5 (by decide) (by decide), hU.x28],
    fun b => by rw [hkeep b 29#5 (by decide) (by decide), hU.x29],
    fun b i h1 h2 => by rw [(habi b).2.2.2.2 i h1 h2, hU.vregs], hW,
    fun b => wslots_congr (hU.slot b) (by omega) (fun c hc => ((hfr b) c ?_).2.2),
    fun b => ?_, ?_⟩
  · rintro (⟨x, hx, hin⟩ | h)
    · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact (outS c hin).2.2 hc
    · unfold stackBelow at h; unfold InRange at hc
      rw [hspU b] at h; rw [toNat_add_of _ _ (by omega)] at hc
      omega
  · have hk2 : readBytes (T b).mem (b2 + BitVec.ofNat 64 144) 32 =
        ChachaPolyBoringssl.hchacha20 (readBytes (U b).mem (p.q + 8#64) 32)
          (readBytes (U b).mem p.nonce.1 16) := (hpT b).2.2.2
    have e1 : readBytes (U b).mem (p.q + 8#64) 32 = readBytes (s b).mem (p.q + 8#64) 32 :=
      readBytes_congr fun j hj => (hU.mem b).rd _ fun h =>
        ((hK b).2 _ (inb (hK b).1 hj)).2 (by rw [hsp b]; exact h)
    have e2 : readBytes (U b).mem p.nonce.1 16 = readBytes (s b).mem p.nonce.1 16 :=
      readBytes_congr fun j hj => (hU.mem b).rd _ fun h =>
        ((hN b).2 _ (inb (x := p.nonce.1) (n := p.nonce.2) (i := j) (hN b).1 (by rw [hn24]; omega))).2
          (by rw [hsp b]; exact h)
    rw [hk2, e1, e2]
  · refine lowEq_sub hlT ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h, fun c h => ?_⟩
    rcases h with (h | h) | (⟨x, hx, hin⟩ | h)
    · exact Or.inl h
    · exact Or.inr h
    · simp only [hShape, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact Or.inr (outS c hin).1
    · exact Or.inr (below false c h)

end Q791.XOpen
end

section
-- module Solutions.Q806S.Q791.XOpenPro3
/-!
# q791 XChaCha20 open, nonce length 24: from `CRYPTO_hchacha20`'s return to the static's entry

```
0x10049a0  ldr  x8, [x26, #0x10]          ; nonce[16..24)
0x10049a4  ldrb w9, [x19, #0x238]         ; the context's tag length
0x10049a8  sub  x0, x29, #0x20            ; the subkey (b2 + 144)
0x10049ac  add  x3, sp, #0x24             ; the 12-byte nonce (b2 + 132)
0x10049b0  mov  x1, x20;  mov x2, x21;  mov w4, #0xc;  mov x5, x23;  mov x6, x22
0x10049c4  str  wzr, [sp, #0x24]
0x10049c8  stur x8, [sp, #0x28]
0x10049cc  stp  x24, x9, [sp, #0x8]
0x10049d0  str  x25, [sp]
0x10049d4  bl   chacha20_poly1305_openv_detached   ; return 0x10049d8
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xoargs {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}
    {Q : (Bool → State) → Prop} {V : Bool → State} (hV : AtV p s b2 V)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 256 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) a → ¬ InImage a)
    (hnr : ∀ b, (V b).mem.canRead (p.nonce.1 + 0x10#64) 8 = true)
    (hnS : ∀ j, j < 8 →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) (p.nonce.1 + 0x10#64 + BitVec.ofNat 64 j))
    (hqrw : ∀ b, IsRw (V b).mem (p.q + 0x238#64))
    (htl : ∀ b, ((V b).mem.read8 (p.q + 0x238#64)).toNat = p.tagLen)
    (hcont : ∀ T : Bool → State, AtT p s b2 T → Reach k s T Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have hg := hV.good
  have rw' : ∀ b (o n : Nat), o + n ≤ 256 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hV.mem b).rwN (rwN_frame p.stackLo b2 256 o n h hlo h48 (hstk b))
  have ins : ∀ (o n : Nat), o + n ≤ 256 →
      InSet (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)) (b2 + BitVec.ofNat 64 o) n :=
    fun o n h => inSet_frame p.stackLo b2 256 o n h hlo h48
  have al : ∀ b, ((V b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hV.sp b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  -- ldr x8, [x26, #0x10]
  refine stepLdrR 0x10049a0#64 14752 8#5 (.Offset (.gpr 26#5) 0x10#64) (p.nonce.1 + 0x10#64)
    (fun b => (V b).mem.read64 (p.nonce.1 + 0x10#64)) rfl rfl (by decide) (by decide) rfl hg hV.pc
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) hnr (fun _ => rfl) ?_
  · show ((V b).regs.read 26#5 + 0x10#64, none) = _
    rw [hV.x26 b]
  -- ldrb w9, [x19, #0x238]
  refine stepLdr 0x10049a4#64 14756 .W32 .B8 9#5 (.Offset (.gpr 19#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 p.tagLen) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hV.x19 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using hqrw b
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((V b).mem.read8 (p.q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- sub x0, x29, #0x20
  refine stepA 0x10049a8#64 14760 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hV.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  -- add x3, sp, #0x24
  refine stepA 0x10049ac#64 14764 (.addSubImm .W64 .ADD (.gpr 3#5) .sp 0x024#12 false)
    (fun _ t => { t with regs := t.regs.write 3#5 (b2 + BitVec.ofNat 64 132), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [hV.sp b, show (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 from rfl, nfk]
  refine stepA 0x10049b0#64 14768 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 20#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10049b4#64 14772 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10049b8#64 14776 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x10049bc#64 14780 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 5#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10049c0#64 14784 (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 6#5 (t.regs.read 22#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- str wzr, [sp, #0x24]
  refine stepStr 0x10049c4#64 14788 .W32 .xzr (.Offset .sp 0x24#64)
    (b2 + BitVec.ofNat 64 132) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hg (fun _ => rfl) (hne _ (by decide) (by decide)) al
    (fun b => ?_) (fun b => rw' b 132 4 (by omega)) (fun _ => rfl) ?_
  · show ((V b).sp + 0x24#64, none) = _
    rw [hV.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 36, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w1 := fun b => Q791.SealAsm1.Wrote.then32 ((0#64 : BitVec 64).truncate 32)
    (Wrote.refl (stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)) (V b).mem)
    (ins 132 4 (by omega)) (rw' b 132 4 (by omega))
  -- stur x8, [sp, #0x28]
  refine stepStr 0x10049c8#64 14792 .X64 (.gpr 8#5) (.UnscaledOffset .sp 0x28#64)
    (b2 + BitVec.ofNat 64 136) (fun b => (V b).mem.read64 (p.nonce.1 + 0x10#64))
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w1 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) al (fun b => ?_) (fun b => (w1 b).rwN (rw' b 136 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  · show ((V b).sp + 0x28#64, none) = _
    rw [hV.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 40, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((V b).mem.read64 (p.nonce.1 + 0x10#64)) (ins 136 8 (by omega))
    (rw' b 136 8 (by omega))
  -- stp x24, x9, [sp, #0x8]
  refine stepStp 0x10049cc#64 14796 (.gpr 24#5) (.gpr 9#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun _ => BitVec.ofNat 64 p.adv.length)
    (fun _ => BitVec.ofNat 64 p.tagLen)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w2 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) al (fun b => ?_) (fun b => (w2 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hV.x24 b)
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  · show ((V b).sp + 0x8#64, none) = _
    rw [hV.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk]
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 (BitVec.ofNat 64 p.adv.length)
    (ins 104 8 (by omega)) (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 p.tagLen)
    (ins 112 8 (by omega)) (rw' b 112 8 (by omega))
  -- str x25, [sp]
  refine stepStr 0x10049d0#64 14800 .X64 (.gpr 25#5) (.Offset .sp 0x0#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w3 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) al (fun b => ?_) (fun b => (w3 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hV.x25 b)
    ?_
  · show ((V b).sp + 0x0#64, none) = _
    rw [hV.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w4 := fun b => (w3 b).then64 p.advAt (ins 96 8 (by omega)) (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_openv_detached
  refine stepA 0x10049d4#64 14804 (.bl 0xfffffffffffff8c8#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffff8c8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hV.il b) (w4 b) hstkI,
    fun _ => show (0x10049d0#64 : BitVec 64) + 4#64 + 0xfffffffffffff8c8#64 = 0x100429c#64 by
      decide, hV.sp, hV.tp, hV.os,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun b i h1 h2 => hV.v8 b i h1 h2, ?_, ?_, ?_,
    fun b => (hV.mem b).trans (w4 b), fun b => ?slot, fun b => ?key, fun b => ?non, ?low⟩
  case slot =>
    have hs := hV.slot b
    constructor <;> simp (disch := omega) only [r64w64, r64w32]
    all_goals first | exact hs.o176 | exact hs.o184 | exact hs.o192 | exact hs.o200 | exact hs.o208 | exact hs.o216 | exact hs.o224 | exact hs.o232 | exact hs.o240 | exact hs.o248
  case key =>
    rw [← hV.key b]
    refine readBytes_congr (fun j hj => ?_)
    simp (disch := omega) only [nfk, r8w64, r8w32]
  case non =>
    apply List.ext_getElem (by simp [OpenErr.len_readBytes])
    intro j h1 h2
    rw [OpenErr.len_readBytes] at h1
    simp only [readBytes, List.getElem_map, List.getElem_range, nfk]
    by_cases hj : j < 4
    · simp (disch := omega) only [r8w64]
      rw [← nfk, read8_write32_in _ _ _ _ hj]
      simp only [List.getElem_append, List.length_replicate, hj, dite_true,
        List.getElem_replicate]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
    · simp (disch := omega) only [r8w64 _ _ _ (132 + j) 96, r8w64 _ _ _ (132 + j) 104,
        r8w64 _ _ _ (132 + j) 112]
      rw [show 132 + j = 136 + (j - 4) by omega, ← nfk, read8_write64_in _ _ _ _ (by omega),
        read64_byte _ _ _ (by omega), (hV.mem b).rd _ (hnS _ (by omega))]
      simp only [List.getElem_append, List.length_replicate, hj, dite_false, List.getElem_map,
        List.getElem_range]
      rw [nfk]
  case low =>
    obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hV.low
    refine ⟨fun i hi => ?_, fun i hi => lvlo i hi, fun i hi => absurd trivial hi,
      fun h => absurd trivial h,
      fun c => ((w4 false).perm c).trans ((lperm c).trans ((w4 true).perm c).symm),
      fun c => ((w4 false).vm c).trans ((lvm c).trans ((w4 true).vm c).symm),
      fun c hc => ((w4 false).rd c (fun h => hc (Or.inr h))).trans
        ((lmem c hc).trans ((w4 true).rd c (fun h => hc (Or.inr h))).symm),
      (hV.sp false).trans (hV.sp true).symm, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩
    have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
    have hlt := i.isLt
    by_cases h6 : i.toNat ≤ 6
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 := by bv_omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hV.x20, hV.x20]
      · rw [hV.x21, hV.x21]
      · rw [hV.x23, hV.x23]
      · rw [hV.x22, hV.x22]
    · have h19 : 19 ≤ i.toNat := by
        rcases Nat.lt_or_ge i.toNat 19 with h | h
        · exact absurd (Or.inr ⟨by omega, h6⟩) hi
        · exact h
      by_cases h30 : i = 30#5
      · subst h30; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · have n : ∀ j : BitVec 5, j.toNat ≤ 9 → i ≠ j := by rintro j hj rfl; omega
        dsimp only
        simp only [rd_write, n 8#5 (by decide), n 9#5 (by decide), n 0#5 (by decide),
          n 3#5 (by decide), n 1#5 (by decide), n 2#5 (by decide), n 4#5 (by decide),
          n 5#5 (by decide), n 6#5 (by decide), h30, ↓reduceIte]
        exact lreg i (fun h => h.elim hs (fun h' => by omega))
  all_goals intro b
  all_goals first
    | (simp (disch := omega) only [r64w64, read64_write64_same])
    | (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first
    | rfl
    | exact hV.x19 b | exact hV.x20 b | exact hV.x21 b | exact hV.x22 b | exact hV.x23 b
    | exact hV.x24 b | exact hV.x25 b | exact hV.x26 b | exact hV.x27 b | exact hV.x28 b
    | exact hV.x29 b

end Q791.XOpen
end

section
-- module Solutions.Q806S.Q791.XOpenEpi
/-!
# q791 XChaCha20 open: from the static's return (0x10049d8) to the method's return

```
0x10049d8  b    0x10049fc
0x10049fc  ldp  x20, x19, [sp, #0x90]
0x1004a00  ldp  x22, x21, [sp, #0x80]
0x1004a04  ldp  x24, x23, [sp, #0x70]
0x1004a08  ldp  x26, x25, [sp, #0x60]
0x1004a0c  ldp  x29, x30, [sp, #0x50]
0x1004a10  add  sp, sp, #0xa0
0x1004a14  ret
```

`xepi`: from any `StaticOut` (the static's return, with the wrapper's frame untouched) to the stop
obligations `Q791.OpenQ` of M14.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q791.OpenErr Q791.GOpen Q791.OpenAsm1

theorem stop_of_apiAt {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s0 U V : State} {w : Live × List (BitVec 32)} (h : ApiAt HInv EInv env p s0 U w)
    (hm : V.mem = U.mem) (ho : V.os = U.os) (ht : V.tpidrEl0 = U.tpidrEl0)
    (hab : AbiReturn s0 V) (hd : V.dit = s0.dit) (hr : retInt V = boolInt p.ok) :
    EnvKept s0 V ∧ V.dit = s0.dit ∧ (ApiPost HInv EInv env p (glueOpenShape p) [] w s0 V ∧
      ObjKept p.q s0 V ∧ retInt V = boolInt p.ok) := by
  obtain ⟨he, hap, hob⟩ := h V hm ho ht hab
  exact ⟨he, hd, hap, hob, hr⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem xepi {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    (s T U : Bool → State) (b2 : BitVec 64)
    (hO : StaticOut HInv EInv env p s T b2 256 0x10049d8#64 U)
    (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hsl : ∀ b, WSlots (s b) b2 (T b).mem)
    (h27 : ∀ b, (T b).regs.read 27#5 = (s b).regs.read 27#5)
    (h28 : ∀ b, (T b).regs.read 28#5 = (s b).regs.read 28#5)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((T b).vregs.read i).extractLsb' 0 64 = ((s b).vregs.read i).extractLsb' 0 64)
    (hrwT : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) a → IsRw (T b).mem a)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 256)
    (hra : ∀ b, RA ((s b).regs.read 30#5)) (hdit : ∀ b, (s b).dit = true)
    (hlowS : LowEq p.sec (s false) (s true)) (h30 : ¬ p.sec.regs 30)
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 256 < 2 ^ 64) :
    Reach k s U (OpenQ HInv EInv env p s) := by
  have hgU := hO.good
  have inR : ∀ (o i : Nat), 176 ≤ o → o + 8 ≤ 256 → i < 8 →
      InRange (b2 + BitVec.ofNat 64 96) (256 - 96) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        stackBelow p.stackLo (b2 + BitVec.ofNat 64 256)
          (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o i h1 h2 hi
    rw [nfk]
    unfold InRange stackBelow
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  have rw' : ∀ b (o : Nat), 176 ≤ o → o + 8 ≤ 256 → RwN (U b).mem (b2 + BitVec.ofNat 64 o) 8 := by
    intro b o h1 h2 i hi
    have h := inR o i h1 h2 hi
    have hf := hO.frame b _ h.1
    exact isRw_congr ⟨hf.2.1, hf.2.2⟩ (hrwT b _ h.2)
  have hslU : ∀ b, WSlots (s b) b2 (U b).mem := fun b =>
    wslots_congr (hsl b) h48 (fun a ha => (hO.frame b a (by
      unfold InRange at ha ⊢
      rw [toNat_add_of _ _ (by omega)] at ha ⊢
      omega)).1)
  have al : ∀ b, ((U b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hO.sp b, hspT b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (hra b) h1 h2
  have spo : ∀ b, (b2 + BitVec.ofNat 64 256).toNat ≤ (s b).sp.toNat := fun b => by
    rw [hsp b]; exact Nat.le_refl _
  have hspU : ∀ b, (U b).sp = b2 + BitVec.ofNat 64 96 := fun b => (hO.sp b).trans (hspT b)
  -- b 0x10049fc
  refine stepA 0x10049d8#64 14808 (.b 0x24#64) (fun _ t => { t with pc := 0x10049fc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgU hO.pc (hne _ (by decide) (by decide)) (fun b => by rw [exec_b, hO.pc b]; rfl) ?_
  refine stepLdp 0x10049fc#64 14844 20#5 19#5 (.Offset .sp 0x90#64) (b2 + BitVec.ofNat 64 240)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgU (fun _ => rfl) (hne _ (by decide) (by decide))
    al (fun b => by show ((U b).sp + BitVec.ofNat 64 144, none) = _; rw [hspU b, nfk])
    (fun b => rw' b 240 (by omega) (by omega)) (fun b => by rw [nf8]; exact rw' b 248 (by omega) (by omega))
    (fun b => (hslU b).o240) (fun b => by rw [nf8]; exact (hslU b).o248) ?_
  refine stepLdp 0x1004a00#64 14848 22#5 21#5 (.Offset .sp 0x80#64) (b2 + BitVec.ofNat 64 224)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgU (fun _ => rfl) (hne _ (by decide) (by decide))
    al (fun b => by show ((U b).sp + BitVec.ofNat 64 128, none) = _; rw [hspU b, nfk])
    (fun b => rw' b 224 (by omega) (by omega)) (fun b => by rw [nf8]; exact rw' b 232 (by omega) (by omega))
    (fun b => (hslU b).o224) (fun b => by rw [nf8]; exact (hslU b).o232) ?_
  refine stepLdp 0x1004a04#64 14852 24#5 23#5 (.Offset .sp 0x70#64) (b2 + BitVec.ofNat 64 208)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgU (fun _ => rfl) (hne _ (by decide) (by decide))
    al (fun b => by show ((U b).sp + BitVec.ofNat 64 112, none) = _; rw [hspU b, nfk])
    (fun b => rw' b 208 (by omega) (by omega)) (fun b => by rw [nf8]; exact rw' b 216 (by omega) (by omega))
    (fun b => (hslU b).o208) (fun b => by rw [nf8]; exact (hslU b).o216) ?_
  refine stepLdp 0x1004a08#64 14856 26#5 25#5 (.Offset .sp 0x60#64) (b2 + BitVec.ofNat 64 192)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgU (fun _ => rfl) (hne _ (by decide) (by decide))
    al (fun b => by show ((U b).sp + BitVec.ofNat 64 96, none) = _; rw [hspU b, nfk])
    (fun b => rw' b 192 (by omega) (by omega)) (fun b => by rw [nf8]; exact rw' b 200 (by omega) (by omega))
    (fun b => (hslU b).o192) (fun b => by rw [nf8]; exact (hslU b).o200) ?_
  refine stepLdp 0x1004a0c#64 14860 29#5 30#5 (.Offset .sp 0x50#64) (b2 + BitVec.ofNat 64 176)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgU (fun _ => rfl) (hne _ (by decide) (by decide))
    al (fun b => by show ((U b).sp + BitVec.ofNat 64 80, none) = _; rw [hspU b, nfk])
    (fun b => rw' b 176 (by omega) (by omega)) (fun b => by rw [nf8]; exact rw' b 184 (by omega) (by omega))
    (fun b => (hslU b).o176) (fun b => by rw [nf8]; exact (hslU b).o184) ?_
  -- add sp, sp, #0xa0
  refine stepA 0x1004a10#64 14864 (.addSubImm .W64 .ADD .sp .sp 0x0a0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 256, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgU (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b)
  · rw [exec_addsp]
    dsimp only
    rw [hspU b, show (0x0a0#12).zeroExtend 64 = BitVec.ofNat 64 160 from rfl, nfk]
  -- ret
  refine stepA 0x1004a14#64 14868 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgU (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_ret _) ?_
  -- the stop
  obtain ⟨w, hw⟩ := hO.api
  have hreg : ∀ b (i : BitVec 5), (i.toNat < 19 ∨ i.toNat = 31) →
      (epiRegs (U b).regs (s b)).read i = (U b).regs.read i := by
    intro b i hi
    have n : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 30 → i ≠ j := by
      rintro j h1 h2 rfl; omega
    unfold epiRegs
    simp only [rd_write, n 19#5 (by decide) (by decide), n 20#5 (by decide) (by decide),
      n 21#5 (by decide) (by decide), n 22#5 (by decide) (by decide),
      n 23#5 (by decide) (by decide), n 24#5 (by decide) (by decide),
      n 25#5 (by decide) (by decide), n 26#5 (by decide) (by decide),
      n 29#5 (by decide) (by decide), n 30#5 (by decide) (by decide), ↓reduceIte]
  have hhi : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (epiRegs (U b).regs (s b)).read i = (s b).regs.read i := by
    intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    unfold epiRegs
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · rw [hO.hi b 27#5 (by decide) (by decide), h27]
    · rw [hO.hi b 28#5 (by decide) (by decide), h28]
  refine Reach.done (fun b => Or.inl ⟨(hgU b).2.1, hhi b 30#5 (by decide) (by decide),
    (hsp b).symm⟩) ⟨fun b => hO.il b, w, ?_, fun b => ?_⟩
  · obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
      hO.low
    refine ⟨fun i hi => ?_, fun i hi => lvlo i hi, fun i hi => lvhi i hi, fun h => lfl h,
      lperm, lvm, lmem, rfl, ?_, ltp, lfpsr, ldit, lexcl, lst, los⟩
    · show (epiRegs (U false).regs (s false)).read i = (epiRegs (U true).regs (s true)).read i
      have hlt := i.isLt
      by_cases h : 19 ≤ i.toNat ∧ i.toNat ≤ 30
      · rw [hhi false i h.1 h.2, hhi true i h.1 h.2]
        exact hlowS.1 i (fun h' => hi (Or.inl h'))
      · rw [hreg false i (by omega), hreg true i (by omega)]
        exact lreg i hi
    · show (epiRegs (U false).regs (s false)).read 30#5 = (epiRegs (U true).regs (s true)).read 30#5
      rw [hhi false 30#5 (by decide) (by decide), hhi true 30#5 (by decide) (by decide)]
      exact hlowS.1 30 h30
  · refine stop_of_apiAt (hw b) rfl rfl rfl ⟨(hgU b).2.1, hhi b 30#5 (by decide) (by decide),
      (hsp b).symm, fun i h1 h2 => hhi b i h1 (by omega),
      fun i h1 h2 => (hO.v8 b i h1 h2).trans (hv8 b i h1 h2)⟩
      (by show (U b).dit = (s b).dit; rw [(hgU b).2.2, hdit b]) ?_
    rw [← hO.ret b]
    unfold retInt
    exact congrArg (BitVec.setWidth 32) (hreg b 0 (by decide))

end Q791.XOpen
end

section
-- module Solutions.Q806S.Q791.XOpenAsm
/-!
# q791 XChaCha20 open, nonce length 24: the method from any static slice

`xopen_of_static`: the XChaCha20 open method with a 24-byte nonce reaches M14's stop obligations
`Q791.OpenQ` from any proof that the static `chacha20_poly1305_openv_detached`, entered from this
method (`StaticPre … s T b2 256 (b2 + 144) (b2 + 132) 0x10049d8`), reaches its return
(`StaticOut`): the prologue (`xpro1`), `CRYPTO_hchacha20` (`xhcall`), the derived nonce and the
stack arguments (`xoargs`), the verdict `StaticPre.ok` (`xverdict`: the subkey and the 12-byte
nonce of XChaCha20), and the epilogue (`xepi`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XOpen

open Q789 Q789.SealErr Q791.OpenErr Q791.SealAsm1 Q791.GOpen Q791.XOpenErr Q791.OpenAsm1

theorem rb_drop (m : Memory) (a : BitVec 64) :
    ((readBytes m a 24).drop 16).take 8 = readBytes m (a + 0x10#64) 8 := by
  apply List.ext_getElem (by simp [OpenErr.len_readBytes])
  intro j h1 h2
  simp only [List.length_take, List.length_drop, OpenErr.len_readBytes] at h1
  simp only [readBytes, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

/-- The XChaCha20 verdict, with the subkey and the derived nonce read at `K`, `N` from `mT`. -/
theorem xverdict {p : ApiArgs} {m mT : Memory} {K N : BitVec 64} (hae : p.ae = .xchacha)
    (htlm : (m.read8 (p.q + ctxTagLenOff)).toNat = p.tagLen) (hn : p.nonce.2 = 24)
    (hk : readBytes mT K 32 =
      ChachaPolyBoringssl.xSubkey (readBytes m (p.q + 8#64) 32) (bufBytes m p.nonce))
    (hnn : readBytes mT N 12 = ChachaPolyBoringssl.xNonce (bufBytes m p.nonce)) :
    glueOpenOk p m = true ↔ VerdictT p m mT K N := by
  unfold glueOpenOk detachedOk VerdictT
  rw [OpenErr.len_ct]
  simp only [ctxOfBytes, bufBytes, OpenErr.len_readBytes, hae, htlm, nonceLen, hn, coreKeyNonce,
    ctxKeyOff, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    at hk hnn ⊢
  rw [hk, hnn]

theorem glueOpenAddr_x : glueOpenAddr .xchacha = 0x1004950#64 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The XChaCha20 open method with a 24-byte nonce, from any static slice. -/
theorem xopen_of_static {k : State → State} (hHC : HChachaOk (kernelProgram k))
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, Q791.XOpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hn24 : p.nonce.2 = 24)
    (hS : ∀ (T : Bool → State) (b2 : BitVec 64),
      StaticSlice k HInv EInv env p s T b2 256 (b2 + BitVec.ofNat 64 144)
        (b2 + BitVec.ofNat 64 132) 0x10049d8#64) :
    Q789.Reach k s s (Q791.OpenQ HInv EInv env p s) := by
  have hE : ∀ b, EnvOk (s b) := fun b => (hpre b).1
  have hdit : ∀ b, (s b).dit = true := fun b => (hpre b).2.1
  have hra : ∀ b, RA ((s b).regs.read 30) := fun b => ra_of_mem_x (hpre b).2.2.2.1
  have hA : ∀ b, ApiPre HInv EInv env p (glueOpenShape p) (s b) := fun b => (hpre b).2.2.2.2.1
  have hae : p.ae = .xchacha := (hpre false).2.2.2.2.2.1
  have hGP : ∀ b, GluePre p (s b) := fun b => (hpre b).2.2.2.2.2.2.1
  have hF := fun b => api_facts hH (hA b) (hGP b)
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 256#64 := ⟨_, rfl⟩
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 256 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 256 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact lsp.symm.trans e
  have hb2n : b2.toNat + 256 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  have hal : b2.toNat % 16 = 0 := by
    have := (hpre false).2.2.1; omega
  have hlo2 : p.stackLo.toNat + 24320 ≤ b2.toNat := by omega
  have h48 : b2.toNat + 256 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, hdit b⟩
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha
  have hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 24 := fun b => by
    rw [(hF b).2.1, hn24]
  have hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (256 + i)) := by
    intro b i hi
    have h := (hF b).2.2.2.2.2.2.2.2.1 i hi
    rwa [hsp b, nfk] at h
  have hN := fun b => ononce (p := p) (hA b)
  have hq := (hF false).2.2.2.2.2.2.2.2.2.1
  have hqo := (hF false).2.2.2.2.2.2.2.2.2.2.1
  -- the prologue, `CRYPTO_hchacha20`, the arguments
  refine xpro1 s p.stackLo b2 _ hg hil (fun b => (hpc b).trans glueOpenAddr_x) hsp hra hal
    (by omega) (by omega) (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    hargs hx4 (fun U hU => ?_)
  refine xhcall hHC hH env p s b2 _ hA hGP hE hdit hrun hlow hsp hal (by omega) (by omega) hn24 U hU
    (fun V hV => ?_)
  have hqS : ∀ _b : Bool, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) (p.q + 0x238#64) :=
    fun _ h => hqo (hstk false _ h).2.2
  refine xoargs hV (fun b => hra b) hal (by omega) h48 (fun b a ha => (hstk b a ha).1)
    (fun a ha => (hstk false a ha).2.1) (fun b => ?_) (fun j hj => ?_)
    (fun b => (hV.mem b).isRw ((hF b).2.2.2.2.2.2.2.2.2.1))
    (fun b => by rw [(hV.mem b).rd _ (hqS b)]; exact (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun T hT => ?_)
  · refine canRead_r fun i hi => ?_
    have e : p.nonce.1 + 0x10#64 + BitVec.ofNat 64 i = p.nonce.1 + BitVec.ofNat 64 (16 + i) := by
      rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        BitVec.ofNat_add]
    rw [e]
    exact isReadable_congr ⟨(hV.mem b).perm _, (hV.mem b).vm _⟩
      ((hN b).2 _ (inb (x := p.nonce.1) (n := p.nonce.2) (i := 16 + i) (hN b).1
        (by rw [hn24]; omega))).1
  · have e : p.nonce.1 + 0x10#64 + BitVec.ofNat 64 j = p.nonce.1 + BitVec.ofNat 64 (16 + j) := by
      rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        BitVec.ofNat_add]
    rw [e, ← hsp false]
    exact ((hN false).2 _ (inb (x := p.nonce.1) (n := p.nonce.2) (i := 16 + j) (hN false).1
      (by rw [hn24]; omega))).2
  -- the static's entry
  have hK : ∀ (_b : Bool) (c : BitVec 64), InBuf (b2 + BitVec.ofNat 64 144, 32) c ∨ InBuf (b2 + BitVec.ofNat 64 132, 12) c →
      InRange (b2 + BitVec.ofNat 64 96) (256 - 96) c ∧
        stackBelow p.stackLo (b2 + BitVec.ofNat 64 256) c := by
    intro b c hc
    unfold InBuf InRange stackBelow at *
    dsimp only at hc
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)] at hc
    omega
  have htlm : ∀ b, ((s b).mem.read8 (p.q + ctxTagLenOff)).toNat = p.tagLen :=
    fun b => (hF b).2.2.2.2.2.2.2.2.2.2.2.1
  have hC : StaticPre HInv EInv env p s T b2 256 (b2 + BitVec.ofNat 64 144)
      (b2 + BitVec.ofNat 64 132) 0x10049d8#64 :=
    { api := hA, glue := hGP, envOk := hE, dit := hdit, ra := hra, lowS := hlow, spS := hsp,
      fs120 := by decide, fsle := by decide, al := hal,
      lo := by unfold glueStackNeed; omega, h48 := by omega,
      good := hT.good, il := hT.il, pc := hT.pc, sp := hT.sp, x0 := hT.x0, x1 := hT.x1,
      x2 := hT.x2, x3 := hT.x3, x4 := hT.x4, x5 := hT.x5, x6 := hT.x6, x30 := hT.x30,
      a0 := hT.a0, a8 := hT.a8, a16 := hT.a16, mem := hT.mem, os := hT.os, tp := hT.tp,
      lowT := hT.low,
      kn := fun b c hc => ⟨Or.inl (hK b c hc).1,
        rd_of_rw ((hT.mem b).isRw (hstk b c (hK b c hc).2).1)⟩,
      kb := by
        rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
        omega
      ok := fun b => by
        rw [← (hpre b).2.2.2.2.2.2.2]
        refine xverdict hae (htlm b) hn24 ?_ ?_
        · rw [hT.key b]
          unfold ChachaPolyBoringssl.xSubkey bufBytes
          rw [hn24, readBytes_take _ _ (by omega)]
        · rw [hT.non b]
          unfold ChachaPolyBoringssl.xNonce bufBytes
          rw [hn24, rb_drop] }
  refine hS T b2 hC _ (fun U' hO => ?_)
  exact xepi s T U' b2 hO hT.sp hT.slot hT.x27 hT.x28 hT.v8
    (fun b a ha => (hT.mem b).isRw (hstk b a ha).1) hsp (fun b => hra b) hdit hlow
    (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hal (by omega) h48

end Q791.XOpen
end

section
-- module Solutions.Q806S.Q791.XOpenErrStatic
/-!
# q791 XChaCha20 open: the static's error paths with a 24-byte nonce, and the method's assembly

* `xopen_err_tag`, `xopen_err_big`: the tag-length and call-limit errors of the XChaCha20 open
  method (24-byte nonce), end to end: `xopen_of_static` with the generic error slice
  `Q791.GOpen.static_err`.
* `glueOpen_xchacha_of`: M14 at `ae = .xchacha` (`CtCallOut` at `glueOpenAddr .xchacha`) from the
  two remaining generic static slices (the assembly path with at most one ciphertext chunk and
  one AD chunk, and the C fallback) as hypotheses; the partition is that of
  `Q791.Assemble.glueOpen_chacha`, with the wrapper's own nonce-length error first.
-/

open Arm64 ChachaPolyCt

namespace Q791.XOpen

open Q789 Q791.GOpen

/-- The tag-length error of the XChaCha20 open method (24-byte nonce). -/
theorem xopen_err_tag {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XOpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hn24 : p.nonce.2 = 24) (hbad : p.tag.2 ≠ p.tagLen) :
    Q789.Reach k s s (Q791.OpenQ HInv EInv env p s) :=
  xopen_of_static (ChachaPolyCt.hchachaOk k hk) hH env p s hpc hrun hil hpre hlow hn24
    (fun T b2 => static_err hH hErr env p s T b2 256 _ _ _ (Or.inl hbad))

/-- The call-limit error of the XChaCha20 open method (24-byte nonce). -/
theorem xopen_err_big {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueOpenAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XOpenPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hn24 : p.nonce.2 = 24) (hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum) :
    Q789.Reach k s s (Q791.OpenQ HInv EInv env p s) :=
  xopen_of_static (ChachaPolyCt.hchachaOk k hk) hH env p s hpc hrun hil hpre hlow hn24
    (fun T b2 => static_err hH hErr env p s T b2 256 _ _ _ (Or.inr hbig))

/-- M14 at `ae = .xchacha`, from the two remaining generic static slices. -/
theorem glueOpen_xchacha_of_q806s_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv)
    (hAsm1 : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
      p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
      p.iov.length ≤ 1 → p.adv.length ≤ 1 → StaticSlice k HInv EInv env p s T b2 fs K N R)
    (hC : ∀ (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat) (K N R : BitVec 64),
      p.tag.2 = p.tagLen → (p.iov.map fun v => v.2.2).sum < callLimit →
      ¬ (p.iov.length ≤ 1 ∧ p.adv.length ≤ 1) → StaticSlice k HInv EInv env p s T b2 fs K N R) :
    CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
    (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok) := by
  refine Q789.ctCallOut_of_nruns_q806s k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ :=
    Q791.Assemble.pair_facts_q806s (Pre := Q791.XOpenPre HInv EInv env p) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply Q791.Assemble.nruns_of_reach_q806s
  by_cases hn : p.nonce.2 = 24
  · by_cases htag : p.tag.2 = p.tagLen
    · by_cases hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum
      · exact xopen_err_big hk hH hErr env p _ hpc hrun hil hns hpre hlow hn hbig
      have hsmall : (p.iov.map fun v => v.2.2).sum < callLimit := Nat.lt_of_not_le hbig
      by_cases h1 : p.iov.length ≤ 1 ∧ p.adv.length ≤ 1
      · exact xopen_of_static (ChachaPolyCt.hchachaOk k hk) hH env p _ hpc hrun hil hpre hlow hn
          (fun T b2 => hAsm1 p _ T b2 256 _ _ _ htag hsmall h1.1 h1.2)
      · exact xopen_of_static (ChachaPolyCt.hchachaOk k hk) hH env p _ hpc hrun hil hpre hlow hn
          (fun T b2 => hC p _ T b2 256 _ _ _ htag hsmall h1)
    · exact xopen_err_tag hk hH hErr env p _ hpc hrun hil hns hpre hlow hn htag
  · exact Q791.XOpenErr.xopen_err_nonce hk hH hErr env p _ hpc hrun hil hns hpre hlow hn

end Q791.XOpen
end

theorem solution : type_of% @Q791.XOpen.glueOpen_xchacha_of_q806s_oai := @Q791.XOpen.glueOpen_xchacha_of_q806s_oai
