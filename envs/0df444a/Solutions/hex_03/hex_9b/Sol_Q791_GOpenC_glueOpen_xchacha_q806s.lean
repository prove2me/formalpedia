-- Prove2me | solution 1 for Q791.GOpenC.glueOpen_xchacha_q806s
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:22.66856+00:00
-- url     : https://prove2.me/submissions/4ae16e2d-3415-4576-b91c-23e54cacc029
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000
import Theorems.hex_67.hex_b0.Thm_ChachaPolyCt_chachaOk
import Theorems.hex_66.hex_15.Thm_ChachaPolyCt_exists_polyOk
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_31.hex_97.Thm_ChachaPolyCt_memcmpOk
import Theorems.hex_44.hex_3f.Thm_Q791_GOpenAsm1_static_asm1_q806s
import Theorems.hex_29.hex_e9.Thm_Q791_XOpen_glueOpen_xchacha_of_q806s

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

/-- Success path: own steps and leaf calls only. -/
theorem apiPost_quiet (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) {s : State}
    (hq : Quiet (GW p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    envKept_quiet hH hpre hq⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gw hg))
  · have := hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have := hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
    simpa using this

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

theorem ne12_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z]
  decide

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

theorem exec_cbz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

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

/-- `stp q_r1, q_r2` without write-back. -/
theorem stepStpQ (pcv : BitVec 64) (o : Nat) (r1 r2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .Q128 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea 32)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write128 ea ((S b).vregs.read r1)).write128 (ea + 16#64)
        ((S b).vregs.read r2), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  have hw1 : ∀ b, RwN (S b).mem ea 16 := fun b i hi => hw b i (by omega)
  have hw2 : ∀ b, RwN (S b).mem (ea + 16#64) 16 := fun b i hi => by
    have := hw b (16 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine step pcv o _ [.memWrite ea 16, .memWrite (ea + 16#64) 16]
    (fun b s => { s with
      mem := (s.mem.write128 ea (s.vregs.read r1)).write128 (ea + 16#64) (s.vregs.read r2),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSimdSized, CpuState.readVReg128, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Memory -/

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

theorem Wrote.then128 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 128)
    (w : Wrote A m m') (ha : InSet A a 16) (h : RwN m a 16) : Wrote A m (m'.write128 a v) := by
  unfold Mem.write128
  have h2 : RwN m (a + 8#64) 8 := fun i hi => by
    have := h (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have ha2 : InSet A (a + 8#64) 8 := fun i hi => by
    have := ha (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact (w.then64 _ (fun i hi => ha i (by omega)) (fun i hi => h i (by omega))).then64 _ ha2 h2

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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

/-! ## Conditions -/

theorem cond_cs (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y ≤ x) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem cond_cc (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (x < y) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : y ≤ x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem cond_hi (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y < x) := by
  simp only [ConditionHolds, addWC_c, addWC_z, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  have e : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    · rintro rfl; rfl
  by_cases h1 : y ≤ x <;> by_cases h2 : x = y <;> simp [h1, h2, e] <;> omega

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Call
/-!
# q791 `seal_asm1_chacha`: the invariant between the static's prologue and epilogue, leaf calls

`Gen p s b2 X`: the facts every state of the path keeps from the method's entry states `s` (frame
slots, `x25 = tag_len`, `x29`, `sp`, memory written only in the method's write set `GW`, the
mappings, the OS state and the thread pointer kept, the low halves of `v8`–`v15` kept), with the
two runs agreeing on `FPSR`, the exclusive-failure schedule and `x31`. `reach_leaf` runs a leaf
call (`PlainCall`) in lockstep from a `Gen` state and gives a `Gen` state at its return.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem sp3_facts {b2 : BitVec 64} (h : 864 ≤ b2.toNat) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := by
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  exact f3

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem lowEq_callSec (pr : BitVec 5 → Prop) (pm : BitVec 64 → Prop) {X : Bool → State}
    (hlow : LowEq p.sec (s false) (s true))
    (hperm : ∀ b a, (X b).mem.perm a = (s b).mem.perm a)
    (hvm : ∀ b a, (X b).mem.vmMeta a = (s b).mem.vmMeta a)
    (hos : ∀ b, (X b).os = (s b).os) (htp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0)
    (hfpsr : (X false).fpsr = (X true).fpsr) (hexcl : (X false).exclFails = (X true).exclFails)
    (h31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31)
    (hsp : (X false).sp = (X true).sp) (hpc : (X false).pc = (X true).pc)
    (hdit : (X false).dit = (X true).dit) (hst : (X false).status = (X true).status)
    (hr : ∀ i, pr i → (X false).regs.read i = (X true).regs.read i)
    (hm : ∀ a, pm a → (X false).mem.read8 a = (X true).mem.read8 a) :
    LowEq (callSec p pr pm) (X false) (X true) := by
  obtain ⟨_, _, _, _, lperm, lvm, _, _, _, ltp, _, _, _, _, los⟩ := hlow
  refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, fun a => by rw [hperm, hperm]; exact lperm a,
    fun a => by rw [hvm, hvm]; exact lvm a, fun a ha => hm a (Classical.not_not.mp ha), hsp, hpc,
    by rw [htp, htp]; exact ltp, hfpsr, hdit, hexcl, hst, by rw [hos, hos]; exact los⟩
  by_cases h : i = 31#5
  · subst h
    exact h31 (fun h' => hi (Or.inl ⟨rfl, h'⟩))
  · exact hr i (Classical.byContradiction fun h' => hi (Or.inr ⟨h, h'⟩))

end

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
-- module Solutions.Q806S.Q791.SealAsm1Branch
/-!
# q791 `seal_asm1_chacha`: from the checks to the key load (0x1003c7c)

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD array and its length. With no iovec, `cbz x2` goes to 0x1003c48 (`x23`, `x22`,
`stp x5, x3, [sp, #96]`, `b.cc` on one AD chunk at most); with one, the length sum loop runs, the
sum is below `2^38 - 64` (`b.cc` to 0x1003c60), and neither `b.hi` (more than two iovecs, more
than one AD chunk) is taken. Both reach 0x1003c7c (`AtKey`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem exec_bcond_f (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = false) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_bcond, h]; rfl

theorem exec_bcond_t (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = true) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + off } := by
  rw [exec_bcond, h]; rfl

theorem reach_norm {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (S' : Bool → State) (h : ∀ b, S b = S' b) (r : Reach k s₀ S' Q) : Reach k s₀ S Q := by
  rw [show S = S' from funext h]; exact r

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem vread_write_ne (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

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


theorem isReadable_of_isRw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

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

theorem inBuf_add {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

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
-- module Solutions.Q806S.Q791.SealAsm2Gen
/-!
# q791 `seal_asm2_chacha`: instructions, and the invariant without `x25`

Between 0x1003cbc and 0x1004094 the static keeps `tag_len` in `x28` and uses `x25` for
`len0 % 64`, so `SealAsm1.Gen` (which fixes `x25`) does not hold there. `GenB` is `Gen` without
its `x25` clause; `reach_leafB` runs a leaf call from a `GenB` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm2

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

/-! ## Instructions -/

theorem exec_movi0 (s : State) :
    execInstPure (.simdImmShift true true 0x0#4 0x0#3 0x1c#5 0x00#5 0x00#5) s
      = { s with vregs := s.vregs.write 0#5 0#128, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeVReg128, CpuState.advancePC]

theorem exec_ands (s : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) imm) s
      = { s with
          regs := s.regs.write d (s.regs.read n &&& imm),
          pstate := andsPS (s.regs.read n) imm,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, andsPS]

theorem cond_eq_ands (v imm : BitVec 64) :
    ConditionHolds .EQ (andsPS v imm) = decide (v &&& imm = 0#64) := by
  simp [ConditionHolds, andsPS]; rfl

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_sub]

theorem exec_subsr (s : State) (d x y : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (x == 31#5) = false) (hm : (y == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr d) (.gpr x) (.gpr y) .LSL 0) s
      = { s with
          regs := s.regs.write d (s.regs.read x - s.regs.read y),
          pstate := (AddWithCarry64 (s.regs.read x) (~~~(s.regs.read y)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn, hm,
    addWC_sub]

theorem cond_ls (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (x ≤ y) := by
  simp only [ConditionHolds, addWC_c, addWC_z, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  have e : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    · rintro rfl; rfl
  by_cases h1 : y ≤ x <;> by_cases h2 : x = y <;> simp [h1, h2, e] <;> omega

theorem cond_ne (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (x ≠ y) := by
  simp only [ConditionHolds, addWC_z]
  have e : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    · rintro rfl; rfl
  by_cases h : x = y <;> simp [h, e]

theorem eam_reg (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    evalAddrMode s (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (s.regs.read n + s.regs.read m, none) := by
  simp [evalAddrMode, extendVal, CpuState.readReg64, hn, hm]

/-! ## The invariant without `x25` -/

end Q791.SealAsm2
end

section
-- module Solutions.Q806S.Q791.CalcTagBase
/-!
# q791 `calc_tag_post` (0x1004210-0x1004298): definitions and the leaf calls inside it

`calc_tag_post(state, tag, ct_len, ad_len)` is a local function of the static that both C
fallbacks (seal and open) call:

```
0x1004210  sub  sp, sp, #0x40                ; frame fr = sp - 64
0x1004214  stp  x22, x21, [sp, #32]
0x1004218  mov  x22, x3                      ; ad_len
0x100421c  mov  x21, x2                      ; ct_len
0x1004220  stp  x20, x19, [sp, #48]
0x1004224  mov  x19, x1                      ; tag
0x1004228  ands x8, x2, #0xf
0x100422c  mov  x20, x0                      ; state
0x1004230  stp  x29, x30, [sp, #16]
0x1004234  add  x29, sp, #0x10
0x1004238  b.eq 0x1004254
0x100423c  mov  w9, #0x10                    ; ct_len % 16 ≠ 0: the padding
0x1004240  nop
0x1004244  adr  x1, 0x10003c0                ; 16 zero bytes in .rodata
0x1004248  sub  x2, x9, x8
0x100424c  mov  x0, x20
0x1004250  bl   CRYPTO_poly1305_update
0x1004254  add  x1, sp, #0x8
0x1004258  mov  x0, x20
0x100425c  mov  w2, #0x8
0x1004260  str  x22, [sp, #8]
0x1004264  bl   CRYPTO_poly1305_update       ; le64(ad_len)
0x1004268  add  x1, sp, #0x8
0x100426c  mov  x0, x20
0x1004270  mov  w2, #0x8
0x1004274  str  x21, [sp, #8]
0x1004278  bl   CRYPTO_poly1305_update       ; le64(ct_len)
0x100427c  mov  x0, x20
0x1004280  mov  x1, x19
0x1004284  bl   CRYPTO_poly1305_finish
0x1004288  ldp  x20, x19, [sp, #48]
0x100428c  ldp  x22, x21, [sp, #32]
0x1004290  ldp  x29, x30, [sp, #16]
0x1004294  add  sp, sp, #0x40
0x1004298  ret
```

This module: the message `tailMsg` the function appends, the entry and exit conditions
(`Entry`, `Exit`), the in-function invariant `MidB`, and `call_mid` (a `bl` to a leaf from a
`MidB` state, in lockstep).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

theorem Entry.fr (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) :
    (spv - 64#64).toNat = spv.toNat - 64 := by
  have := hE.lo
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- A byte of the frame `[spv - 64 + o, …)`. -/
theorem Entry.frT (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (o : Nat)
    (h : o < 64) : (spv - 64#64 + BitVec.ofNat 64 o).toNat = spv.toNat - 64 + o := by
  have := hE.lo
  have := hE.h48
  rw [toNat_add_of _ _ (by rw [hE.fr]; omega), hE.fr]

theorem Entry.frS (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (o n : Nat)
    (h : o + n ≤ 64) : InSet (stackBelow stackLo spv) (spv - 64#64 + BitVec.ofNat 64 o) n := by
  intro i hi
  have := hE.lo
  have := hE.h48
  unfold stackBelow
  rw [nfk, hE.frT _ (by omega)]
  omega

/-- No byte of the state or the tag is in the stack below `spv`. -/
theorem Entry.nsSt (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo spv a) : ¬ InBuf (stBuf st) a :=
  fun h => hE.stNs a h ha

theorem Entry.nsTag (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo spv a) : ¬ InBuf (tag, 16) a :=
  fun h => hE.tagNs a h ha

/-- The callee's stack (below the frame) lies in the stack below `spv`. -/
theorem Entry.sbFr (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {a : BitVec 64} (ha : stackBelow stackLo (spv - 64#64) a) : stackBelow stackLo spv a := by
  unfold stackBelow at *
  rw [hE.fr] at ha
  omega

end

theorem lowEq_lsec (c31 : Prop) (pr : BitVec 5 → Prop) {X : Bool → State} (hA : Agree c31 X)
    (hsp : (X false).sp = (X true).sp) (hpc : (X false).pc = (X true).pc)
    (hdit : (X false).dit = (X true).dit) (hst : (X false).status = (X true).status)
    (hr : ∀ i, pr i → (X false).regs.read i = (X true).regs.read i) :
    LowEq (lsec c31 pr) (X false) (X true) := by
  refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, hA.perm, hA.vm, fun a ha => absurd trivial ha, hsp, hpc, hA.tp,
    hA.fpsr, hdit, hA.excl, hst, hA.os⟩
  by_cases h : i = 31#5
  · subst h
    exact hA.x31 (fun h' => hi (Or.inl ⟨rfl, h'⟩))
  · exact hr i (Classical.byContradiction fun h' => hi (Or.inr ⟨h, h'⟩))

theorem Agree.call {c31 : Prop} {X : Bool → State} (h : Agree c31 X) (r e : BitVec 64) :
    Agree c31 (fun b => { X b with regs := (X b).regs.write 30#5 r, pc := e }) :=
  ⟨h.perm, h.vm, h.os, h.tp, h.fpsr, h.excl, fun hc => by
    show ((X false).regs.write 30#5 r).read 31 = ((X true).regs.write 30#5 r).read 31
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact h.x31 hc⟩

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- A `bl` from a `MidB` state at `pcv` to a leaf contract (`PlainCall`) whose footprint is in the
state and the tag; both runs continue at `pcv + 4` from a `MidB` state, with the leaf's
postcondition and its memory frame. -/
theorem call_mid {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (pr : BitVec 5 → Prop)
    (arg : α) (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = entry) (hret : pcv + 4#64 ∈ returnSites entry)
    (hne1 : entry ≠ pcv + 4#64)
    (hpre : ∀ b, PlainPre (lsec c31 pr) stackLo (sh ⟨lsec c31 pr, stackLo, arg⟩)
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry } ∧
      pre ⟨lsec c31 pr, stackLo, arg⟩
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry })
    (hpr30 : pr 30#5)
    (hargs : ∀ i, pr i → i ≠ 30#5 → (X false).regs.read i = (X true).regs.read i)
    (h31 : ¬ c31 → ¬ (secOut ⟨lsec c31 pr, stackLo, arg⟩
      { X false with regs := (X false).regs.write 30#5 (pcv + 4#64), pc := entry }).regs 31)
    (hfp : ∀ c, PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) c → InBuf (stBuf st) c ∨ InBuf (tag, 16) c)
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b, post ⟨lsec c31 pr, stackLo, arg⟩
        { X b with regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry } (T b)) →
      (∀ b a, ¬ PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) a → ¬ stackBelow stackLo (spv - 64#64) a →
        (T b).mem.read8 a = (X b).mem.read8 a) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  refine stepA pcv o (.bl off)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + off })
    hdec ha ho h4 (by intro h; cases h) rfl (fun _ _ => rfl) hM.good hM.pc
    (fun b => hE.ra b pcv hpr.1 hpr.2) (fun b => exec_bl _ _) ?_
    (by subst ha; unfold InMain; simp only [BitVec.toNat_ofNat] at hpr ⊢; omega)
  refine reach_norm (fun b => { X b with
    regs := (X b).regs.write 30#5 (pcv + 4#64), pc := entry })
    (fun b => by dsimp only; rw [hM.pc b, hent]) ?_
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine reach_call hc ⟨lsec c31 pr, stackLo, arg⟩ (fun _ => rfl) (fun b => (hM.good b).2.1)
    hM.il (fun b => ?_) (fun b => ⟨hM.env b,
      (hM.good b).2.2, by show (X b).sp.toNat % 16 = 0; rw [hM.sp b, hfr]; have := hE.al; omega,
      by show ((X b).regs.write 30#5 (pcv + 4#64)).read 30 ∈ returnSites entry
         rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same]; exact hret,
      hpre b⟩)
    (lowEq_lsec c31 pr (hM.agree.call (pcv + 4#64) entry)
      (by show (X false).sp = (X true).sp; rw [hM.sp, hM.sp]) rfl
      (by show (X false).dit = (X true).dit; rw [(hM.good false).2.2, (hM.good true).2.2])
      (by show (X false).status = (X true).status; rw [(hM.good false).2.1, (hM.good true).2.1])
      (fun i hi => ?_))
    (fun b => by show (X b).sp.toNat < _; rw [hM.sp b, hfr]; have := hE.below b; omega)
    (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · change entry = ((X b).regs.write 30#5 (pcv + 4#64)).read 30 at h
      rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same] at h
      exact hne1 h
    · have h' : (X b).status = _ := h
      rw [(hM.good b).2.1] at h'; cases h'
    · have h' : (X b).status = _ := h
      rw [(hM.good b).2.1] at h'; cases h'
  · by_cases h30 : i = 30#5
    · subst h30
      show ((X false).regs.write 30#5 _).read 30#5 = ((X true).regs.write 30#5 _).read 30#5
      rw [rd_same, rd_same]
    · show ((X false).regs.write 30#5 _).read i = ((X true).regs.write 30#5 _).read i
      rw [hreg false i h30, hreg true i h30]
      exact hargs i hi h30
  -- after the call
  have hlT' := hlT
  obtain ⟨treg, _, _, _, tperm, tvm, _, _, _, ttp, tfpsr, _, texcl, _, tos⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  have hfp' : ∀ b a, ¬ InBuf (stBuf st) a → ¬ InBuf (tag, 16) a → ¬ stackBelow stackLo spv a →
      (T b).mem.read8 a = (X b).mem.read8 a := by
    intro b a h1 h2 h3
    refine ((hpp b).2.1 a ?_).2.2
    rintro (h | h)
    · rcases hfp a h with h | h
      · exact h1 h
      · exact h2 h
    · have h' : stackBelow stackLo (X b).sp a := h
      rw [hM.sp b] at h'
      exact h3 (hE.sbFr h')
  have hkeep : ∀ b (o : Nat), 16 ≤ o → o + 8 ≤ 64 →
      (T b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o) := by
    intro b o h1 h2
    refine read64_congr (P := fun a => ¬ PlainOut (sh ⟨lsec c31 pr, stackLo, arg⟩) a ∧
      ¬ stackBelow stackLo (spv - 64#64) a) (fun a h => ((hpp b).2.1 a ?_).2.2) _
      (fun i hi => ⟨fun h => ?_, fun h => ?_⟩)
    · rintro (h' | h')
      · exact h.1 h'
      · have h'' : stackBelow stackLo (X b).sp a := h'
        rw [hM.sp b] at h''
        exact h.2 h''
    · have hs := hE.frS o 8 h2 i hi
      rcases hfp _ h with h | h
      · exact hE.nsSt hs h
      · exact hE.nsTag hs h
    · unfold stackBelow at h
      rw [nfk, hE.frT _ (by omega), hfr] at h
      omega
  have hst : ∀ b, (T b).status = .Running := fun b => (hpp b).1.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), hst b, (hpT b).2.1.trans (hM.good b).2.2⟩,
    hilT, fun b => ?_, fun b => ?_, fun b => (hpp b).1.2.2.1.trans (hM.sp b),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i h1 h2 => ((hpp b).1.2.2.2.1 i (by omega) (by omega)).trans
      ((hreg b i (by intro h; subst h; simp at h2)).trans (hM.hi b i h1 h2)),
    fun b => (hkeep b 16 (by omega) (by omega)).trans (hM.s16 b),
    fun b => (hkeep b 24 (by omega) (by omega)).trans (hM.s24 b),
    fun b => (hkeep b 32 (by omega) (by omega)).trans (hM.s32 b),
    fun b => (hkeep b 40 (by omega) (by omega)).trans (hM.s40 b),
    fun b => (hkeep b 48 (by omega) (by omega)).trans (hM.s48 b),
    fun b => (hkeep b 56 (by omega) (by omega)).trans (hM.s56 b),
    fun b a h1 h2 h3 => (hfp' b a h1 h2 h3).trans (hM.mem b a h1 h2 h3),
    fun b a => ((hpp b).2.2.1 a trivial).1.trans (hM.perm b a),
    fun b a => ((hpp b).2.2.1 a trivial).2.trans (hM.vm b a),
    fun b => (hpp b).2.2.2.1.trans (hM.os b), fun b => (hpp b).2.2.2.2.1.trans (hM.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hM.v8 b i h1 h2),
    ⟨tperm, tvm, tos, ttp, tfpsr, texcl, fun h => treg 31 (h31 h)⟩⟩
    (fun b => (hpT b).2.2.2) (fun b a h1 h2 => ((hpp b).2.1 a (by
      rintro (h | h)
      · exact h1 h
      · have h' : stackBelow stackLo (X b).sp a := h
        rw [hM.sp b] at h'
        exact h2 h')).2.2)
  · refine envOk_of (hM.env b) (hpp b).2.2.2.2.1
      (fun a _ h => isRw_of_kept ((hpp b).2.2.1 a trivial).1 ((hpp b).2.2.1 a trivial).2 h)
      (fun a ha => hfp' b a (fun h => hE.stNi a h (inImage_of_inVmlock ha))
        (fun h => hE.tagNf a h (Or.inr (Or.inr (Or.inl ha))))
        (fun h => (hE.stk b a h).2 (inImage_of_inVmlock ha)))
  · rw [(hpp b).1.2.1]
    show ((X b).regs.write 30#5 (pcv + 4#64)).read 30 = _
    rw [show (30 : BitVec 5) = 30#5 from rfl, rd_same]
  · rw [(hpp b).1.2.2.2.1 19#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x19 b
  · rw [(hpp b).1.2.2.2.1 20#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x20 b
  · rw [(hpp b).1.2.2.2.1 21#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x21 b
  · rw [(hpp b).1.2.2.2.1 22#5 (by decide) (by decide), hreg b _ (by decide)]; exact hM.x22 b

end Q791.CalcTag
end

section
-- module Solutions.Q806S.Q791.CalcTagCall
/-!
# q791 `calc_tag_post`: the Poly1305 calls inside it, and register/store updates of `MidB`

`upd_mid`: a `bl CRYPTO_poly1305_update` from a `MidB` state, tracking the message the state at
`st` holds; `fin_mid`: a `bl CRYPTO_poly1305_finish`, giving the tag. Memory facts: the bytes of an
8-byte store (`le64`), and the padding constant at 0x10003c0 (16 zero bytes in `.rodata`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

/-! ## Memory -/

theorem readBytes_write64 (m : Memory) (a v : BitVec 64) : readBytes (m.write64 a v) a 8 = le64 v := by
  unfold readBytes le64
  exact List.map_congr_left fun i hi => read8_write64_in m a v i (List.mem_range.mp hi)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem length_readBytes (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

/-- The padding constant of `calc_tag_post` in the loaded image. -/
theorem pad_bytes (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 16) :
    s.mem.read8 (0x10003c0#64 + BitVec.ofNat 64 i) = 0#8 ∧
      IsReadable s.mem (0x10003c0#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x3c0 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x3c0 + i)
      = 0x10003c0#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  have hz : ∀ j, j < 16 → scriptElfAt (0x3c0 + j) = 0#8 := by decide +kernel
  have hpr : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  exact ⟨this.2.2.trans (hz i hi), ⟨_, this.1, hpr⟩, this.2.1⟩

theorem pad_rb (s : State) (h : ImageLoaded s) (n : Nat) (hn : n ≤ 16) :
    readBytes s.mem 0x10003c0#64 n = List.replicate n 0#8 := by
  unfold readBytes
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp only [List.length_map, List.length_range] at h1
  exact (pad_bytes s h i (by omega)).1

theorem inBuf_pad {n : Nat} (hn : n ≤ 16) {a : BitVec 64} (ha : InBuf (0x10003c0#64, n) a) :
    InImage a := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  unfold InImage InRange
  simp only [BitVec.toNat_ofNat]
  omega

theorem inBuf_pad_eq {n : Nat} {a : BitVec 64} (ha : InBuf (0x10003c0#64, n) a) :
    ∃ i, i < n ∧ a = 0x10003c0#64 + BitVec.ofNat 64 i := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  refine ⟨a.toNat - 0x10003c0, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## `MidB` updates -/

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- An 8-byte store to `[spv - 64 + 8, spv - 64 + 16)` and a `pc` update. -/
theorem MidB.st8 {X : Bool → State} {pcv : BitVec 64}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (h : MidB stackLo spv st tag ret clen adlen c31 U X pcv) (v : BitVec 64) (f : BitVec 64) :
    MidB stackLo spv st tag ret clen adlen c31 U
      (fun b => { X b with mem := (X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v, pc := f }) f := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (h.perm b _) (h.vm b _) (hE.stk b _ (hS i hi)).1
  have w : ∀ b, Wrote (stackBelow stackLo spv) (X b).mem
      ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v) := fun b => Wrote.w64 v hS (hR b)
  have hk : ∀ b (o : Nat), 16 ≤ o → o + 8 ≤ 64 →
      ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) v).read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 o) := fun b o h1 h2 =>
    r64w64 _ _ _ o 8 (by omega) (by omega) (by omega)
  refine ⟨fun b => ⟨code_wrote (h.good b).1 (w b) (fun x hx => (hE.stk b x hx).2), (h.good b).2.1,
      (h.good b).2.2⟩, fun b => imageLoaded_wrote (h.il b) (w b) (fun x hx => (hE.stk b x hx).2),
    fun b => Wrote.envOk (w b) (fun x hx => (hE.stk b x hx).2) rfl (h.env b), fun _ => rfl, h.sp,
    h.x19, h.x20, h.x21, h.x22, h.hi,
    fun b => (hk b 16 (by omega) (by omega)).trans (h.s16 b),
    fun b => (hk b 24 (by omega) (by omega)).trans (h.s24 b),
    fun b => (hk b 32 (by omega) (by omega)).trans (h.s32 b),
    fun b => (hk b 40 (by omega) (by omega)).trans (h.s40 b),
    fun b => (hk b 48 (by omega) (by omega)).trans (h.s48 b),
    fun b => (hk b 56 (by omega) (by omega)).trans (h.s56 b),
    fun b a h1 h2 h3 => ((w b).rd a h3).trans (h.mem b a h1 h2 h3),
    fun b a => ((w b).perm a).trans (h.perm b a), fun b a => ((w b).vm a).trans (h.vm b a),
    h.os, h.tp, h.v8,
    ⟨fun a => by
      show ((X false).mem.write64 _ v).perm a = ((X true).mem.write64 _ v).perm a
      rw [(w false).perm, (w true).perm]; exact h.agree.perm a,
     fun a => by
      show ((X false).mem.write64 _ v).vmMeta a = ((X true).mem.write64 _ v).vmMeta a
      rw [(w false).vm, (w true).vm]; exact h.agree.vm a,
     h.agree.os, h.agree.tp, h.agree.fpsr, h.agree.excl, h.agree.x31⟩⟩

end

/-! ## The Poly1305 calls -/

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_update(st, xin, n)` from a `MidB` state: the state at `st` then holds the
message followed by the `n` input bytes `inb`. -/
theorem upd_mid {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = polyUpdateAddr) (hret : pcv + 4#64 ∈ returnSites polyUpdateAddr)
    (hne1 : polyUpdateAddr ≠ pcv + 4#64)
    (xin : BitVec 64) (n : Nat) (inb : Bytes) (mlen' : Nat) (msg : Bytes)
    (hx0 : ∀ b, (X b).regs.read 0#5 = st) (hx1 : ∀ b, (X b).regs.read 1#5 = xin)
    (hx2 : ∀ b, (X b).regs.read 2#5 = len64 n)
    (hn : n < 2 ^ 64) (hxb : xin.toNat + n ≤ 2 ^ 64)
    (hrd : ∀ b a, InBuf (xin, n) a → IsReadable (X b).mem a)
    (hns : ∀ a, InBuf (xin, n) a → ¬ stackBelow stackLo (spv - 64#64) a)
    (hdis : BufDisjoint (stBuf st) (xin, n))
    (hinb : ∀ b, readBytes (X b).mem xin n = inb)
    (hpoly : ∀ b, PolyHolds PRep st mlen' (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b, PolyHolds PRep st (mlen' + n) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ inb))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine call_mid hE hP.update pr3 ⟨st, xin, n, mlen'⟩ X pcv o off hM hdec ha ho h4 hpr hent hret
    hne1 (fun b => ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [pUpdateShape]; omega)⟩,
      by simp [pUpdateShape], by simp [pUpdateShape], by simp [pUpdateShape], fun i hi h => ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, hpoly b, hdis⟩) (Or.inr rfl) (fun i hi h30 => ?_)
    (fun h h' => ?_) ?_ (fun T hT hpost hfp => hcont T hT (fun b => ?_) (fun b key m h => ?_))
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [pUpdateShape] at hi; omega
    rcases this with rfl | rfl | rfl
    · show ((X b).regs.write 30#5 _).read 0#5 = st
      rw [hreg b _ (by decide)]; exact hx0 b
    · show ((X b).regs.write 30#5 _).read 1#5 = xin
      rw [hreg b _ (by decide)]; exact hx1 b
    · show ((X b).regs.write 30#5 _).read 2#5 = len64 n
      rw [hreg b _ (by decide)]; exact hx2 b
  · simp only [pUpdateShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl (by omega))
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ⟨hn, hxb⟩
    · exact ⟨by omega, hE.stB⟩
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha
    exact hrd b a ha
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha
    exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stRw b a ha)
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha h'
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hns a ha h''
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.stNs a ha (hE.sbFr h'')
  · simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha hf
    exact hE.stNi a ha (frozen_image hf)
  · refine ⟨by show stackLo.toNat + 1024 ≤ (X b).sp.toNat; rw [hM.sp b, hfr]; omega,
      by show (X b).sp.toNat ≤ _; rw [hM.sp b, hfr]; omega, fun a ha => ?_⟩
    have h' : stackBelow stackLo (X b).sp a := ha
    rw [hM.sp b] at h'
    have := hE.stk b a (hE.sbFr h')
    exact ⟨isRw_of_kept (hM.perm b a) (hM.vm b a) this.1, this.2⟩
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
      rcases hi with hi | rfl
      · bv_omega
      · exact absurd rfl h30
    rcases this with rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
  · simp only [plainSecOut, Secrets.afterCall, lsec] at h'
    rcases h' with (⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rintro c ⟨x, hx, hc⟩
    simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Or.inl hc
  · -- the state represents one more chunk
    obtain ⟨key, m, hl, hm⟩ := hpoly b
    refine ⟨key, m ++ inb, by rw [List.length_append, hl, ← hinb b, length_readBytes], ?_⟩
    have := hpost b key m hm
    have e : readBytes (X b).mem xin n = inb := hinb b
    exact e ▸ this
  · have := hpost b key (m ++ msg) (hrel b key m h)
    have e : readBytes (X b).mem xin n = inb := hinb b
    rw [← List.append_assoc]
    exact e ▸ this

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_finish(st, tag)` from a `MidB` state: the tag of the message. -/
theorem fin_mid {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpr : 0x1004210 ≤ pcv.toNat ∧ pcv.toNat < 0x100429c)
    (hent : pcv + off = polyFinishAddr) (hret : pcv + 4#64 ∈ returnSites polyFinishAddr)
    (hne1 : polyFinishAddr ≠ pcv + 4#64) (mlen' : Nat) (msg : Bytes)
    (hx0 : ∀ b, (X b).regs.read 0#5 = st) (hx1 : ∀ b, (X b).regs.read 1#5 = tag)
    (hpoly : ∀ b, PolyHolds PRep st mlen' (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T (pcv + 4#64) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        readBytes (T b).mem tag 16 = Poly1305Boringssl.poly1305Mac (m ++ msg) key) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((X b).regs.write 30#5 (pcv + 4#64)).read i = (X b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  refine call_mid hE hP.finish pr2 ⟨st, tag, 0, mlen'⟩ X pcv o off hM hdec ha ho h4 hpr hent hret
    hne1 (fun b => ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [pFinishShape]; omega)⟩,
      by simp [pFinishShape], by simp [pFinishShape], by simp [pFinishShape], fun i hi h => ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩, hpoly b, hE.dis⟩) (Or.inr rfl) (fun i hi h30 => ?_)
    (fun h h' => ?_) ?_ (fun T hT hpost hfp => hcont T hT (fun b key m h => ?_))
  · have : i = 0 ∨ i = 1 := by simp [pFinishShape] at hi; omega
    rcases this with rfl | rfl
    · show ((X b).regs.write 30#5 _).read 0#5 = st
      rw [hreg b _ (by decide)]; exact hx0 b
    · show ((X b).regs.write 30#5 _).read 1#5 = tag
      rw [hreg b _ (by decide)]; exact hx1 b
  · simp only [pFinishShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl (by omega))
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [pFinishShape, stBuf, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact ⟨by omega, hE.stB⟩
    · exact ⟨by omega, hE.tagB⟩
  · simp [pFinishShape]
  · simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha
    · exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stRw b a ha)
    · exact isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.tagRw b a ha)
  · simp only [pFinishShape, stBuf, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha h'
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.stNs a ha (hE.sbFr h'')
    · have h'' : stackBelow stackLo (X b).sp a := h'
      rw [hM.sp b] at h''
      exact hE.tagNs a ha (hE.sbFr h'')
  · simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) a ha hf
    · exact hE.stNi a ha (frozen_image hf)
    · exact hE.tagNf a ha hf
  · refine ⟨by show stackLo.toNat + 1024 ≤ (X b).sp.toNat; rw [hM.sp b, hfr]; omega,
      by show (X b).sp.toNat ≤ _; rw [hM.sp b, hfr]; omega, fun a ha => ?_⟩
    have h' : stackBelow stackLo (X b).sp a := ha
    rw [hM.sp b] at h'
    have := hE.stk b a (hE.sbFr h')
    exact ⟨isRw_of_kept (hM.perm b a) (hM.vm b a) this.1, this.2⟩
  · have : i = 0#5 ∨ i = 1#5 := by
      rcases hi with hi | rfl
      · bv_omega
      · exact absurd rfl h30
    rcases this with rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
  · simp only [plainSecOut, Secrets.afterCall, lsec] at h'
    rcases h' with (⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rintro c ⟨x, hx, hc⟩
    simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc
  · exact hpost b key (m ++ msg) (hrel b key m h)

end Q791.CalcTag
end

section
-- module Solutions.Q806S.Q791.CalcTagStep
/-!
# q791: stack-slot loads and stores at `base + o` (for `calc_tag_post` and the C fallback)

`stepStpO`, `stepLdpO`, `stepStrO`, `stepLdrO`: `stp`/`ldp`/`str`/`ldr` of doublewords at
`[sp, #o]`, with `sp = base`, stating the addresses as `base + BitVec.ofNat 64 o` (and
`base + BitVec.ofNat 64 (o + 8)`), and `exec_*'` forms of register moves with the value given.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

theorem exec_movr' (s : State) (d m : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) (h : s.regs.read m = v) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_movr _ _ _ hd hm, h]

theorem exec_addfromsp' (s : State) (d : BitVec 5) (imm : BitVec 12) (v : BitVec 64)
    (hd : (d == 31#5) = false) (h : s.sp + imm.zeroExtend 64 = v) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_addfromsp _ _ _ hd, h]

theorem spAligned_of {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of _ h

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepStpO (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (imm base : BitVec 64) (off : Nat)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hw1 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) 8)
    (hw2 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 (off + 8)) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (base + BitVec.ofNat 64 off) (v1 b)).write64
        (base + BitVec.ofNat 64 (off + 8)) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine stepStp pcv o r1 r2 (.Offset .sp imm) (base + BitVec.ofNat 64 off) v1 v2 hdec ha ho h4 hg
    hpc hra (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hw1 (fun b => by rw [nf8]; exact hw2 b) hv1 hv2 ?_ hm
  simp only [nf8]
  exact h

theorem stepLdpO (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (imm base : BitVec 64) (off : Nat)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hr1 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) 8)
    (hr2 : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 (off + 8)) 8)
    (hv1 : ∀ b, (S b).mem.read64 (base + BitVec.ofNat 64 off) = v1 b)
    (hv2 : ∀ b, (S b).mem.read64 (base + BitVec.ofNat 64 (off + 8)) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q :=
  stepLdp pcv o d1 d2 (.Offset .sp imm) (base + BitVec.ofNat 64 off) v1 v2 hdec ha ho h4 h1 h2 hg
    hpc hra (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hr1 (fun b => by rw [nf8]; exact hr2 b) hv1 (fun b => by rw [nf8]; exact hv2 b) h hm

theorem stepStrO (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg) (imm base : BitVec 64)
    (off : Nat) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = base) (hal : base.toNat % 16 = 0) (himm : imm = BitVec.ofNat 64 off)
    (hw : ∀ b, RwN (S b).mem (base + BitVec.ofNat 64 off) sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz (base + BitVec.ofNat 64 off) (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q :=
  stepStr pcv o sz rt (.Offset .sp imm) (base + BitVec.ofNat 64 off) v hdec ha ho h4 hg hpc hra
    (fun b => by
      unfold checkAddrSPAligned checkRegSPAligned
      exact spAligned_of (by rw [hsp b]; exact hal))
    (fun b => by
      show ((S b).sp + imm, none) = _
      rw [hsp b, himm])
    hw hv h hm

end Q791.CalcTag
end

section
-- module Solutions.Q806S.Q791.CalcTag
/-!
# q791 `calc_tag_post` (0x1004210-0x1004298), one lockstep call

`calc_tag`: from `Entry` (both runs at 0x1004210 with `x0 = st`, `x1 = tag`, `x2 = clen`,
`x3 = adlen`, `x30 = ret`, the Poly1305 state at `st` holding a message of `mlen` bytes), both
runs return to `ret` (`Exit`): `x19`–`x30`, `sp` and the low halves of `v8`–`v15` as at entry,
memory changed only in the state, the tag and the stack below `sp`, every permission kept, and the
16 tag bytes the Poly1305 tag of the state's message followed by `tailMsg clen adlen`.

The listing is in `CalcTagBase`. The proof: `pro` (0x1004210-0x1004234: the frame and the saved
registers), `br` (0x1004238: `b.eq` on `clen % 16`, the padding update 0x100423c-0x1004250),
`lens` (0x1004254-0x1004284: the two length updates and `CRYPTO_poly1305_finish`) and `epi`
(0x1004288-0x1004298: the restores and `ret`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.CalcTag

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- A `MidB` state from its frame writes and register values. -/
theorem MidB.of (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (X : Bool → State) (pcv : BitVec 64)
    (hst : ∀ b, (X b).status = .Running) (hdit : ∀ b, (X b).dit = true)
    (w : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem (X b).mem)
    (hpc : ∀ b, (X b).pc = pcv) (hsp : ∀ b, (X b).sp = spv - 64#64)
    (h19 : ∀ b, (X b).regs.read 19#5 = tag) (h20 : ∀ b, (X b).regs.read 20#5 = st)
    (h21 : ∀ b, (X b).regs.read 21#5 = clen) (h22 : ∀ b, (X b).regs.read 22#5 = adlen)
    (hi : ∀ b (i : BitVec 5), 23 ≤ i.toNat → i.toNat ≤ 28 → (X b).regs.read i = (U b).regs.read i)
    (h31 : ∀ b, (X b).regs.read 31 = (U b).regs.read 31)
    (s16 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 16) = (U b).regs.read 29#5)
    (s24 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 24) = ret)
    (s32 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 32) = (U b).regs.read 22#5)
    (s40 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 40) = (U b).regs.read 21#5)
    (s48 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 48) = (U b).regs.read 20#5)
    (s56 : ∀ b, (X b).mem.read64 (spv - 64#64 + BitVec.ofNat 64 56) = (U b).regs.read 19#5)
    (hos : ∀ b, (X b).os = (U b).os) (htp : ∀ b, (X b).tpidrEl0 = (U b).tpidrEl0)
    (hvr : ∀ b, (X b).vregs = (U b).vregs) (hfpsr : ∀ b, (X b).fpsr = (U b).fpsr)
    (hexcl : ∀ b, (X b).exclFails = (U b).exclFails) :
    MidB stackLo spv st tag ret clen adlen c31 U X pcv := by
  have hA := hE.agree
  refine ⟨fun b => ⟨code_wrote (hE.good b).1 (w b) (fun x hx => (hE.stk b x hx).2), hst b, hdit b⟩,
    fun b => imageLoaded_wrote (hE.il b) (w b) (fun x hx => (hE.stk b x hx).2),
    fun b => Wrote.envOk (w b) (fun x hx => (hE.stk b x hx).2) (htp b) (hE.env b), hpc, hsp,
    h19, h20, h21, h22, hi, s16, s24, s32, s40, s48, s56,
    fun b a _ _ h3 => (w b).rd a h3, fun b a => (w b).perm a, fun b a => (w b).vm a, hos, htp,
    fun b i _ _ => by rw [hvr b], ⟨fun a => ?_, fun a => ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩⟩
  · rw [(w false).perm, (w true).perm]; exact hA.perm a
  · rw [(w false).vm, (w true).vm]; exact hA.vm a
  · rw [hos, hos]; exact hA.os
  · rw [htp, htp]; exact hA.tp
  · rw [hfpsr, hfpsr]; exact hA.fpsr
  · rw [hexcl, hexcl]; exact hA.excl
  · rw [h31, h31]; exact hA.x31 h

theorem inBuf_add64 {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 64) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem gd (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) {S : Bool → State}
    (w : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem (S b).mem)
    (hst : ∀ b, (S b).status = (U b).status) (hd : ∀ b, (S b).dit = (U b).dit) : Good S :=
  fun b => ⟨code_wrote (hE.good b).1 (w b) (fun x hx => (hE.stk b x hx).2),
    (hst b).trans (hE.good b).2.1, (hd b).trans (hE.good b).2.2⟩

end

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004210-0x1004234: the frame, the saved registers, `ands x8, x2, #0xf`. -/
theorem pro {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (hcont : ∀ X : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U X 0x1004238#64 →
      (∀ b, (X b).pstate = andsPS clen 0xf#64) → (∀ b, (X b).regs.read 8#5 = clen &&& 0xf#64) →
      (∀ b, readBytes (X b).mem st 512 = readBytes (U b).mem st 512) → Reach k s₀ X Q) :
    Reach k s₀ U Q := by
  have hfr := hE.fr
  have hlo := hE.lo
  have h48 := hE.h48
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have rwS : ∀ b (o : Nat), o + 8 ≤ 64 → RwN (U b).mem (spv - 64#64 + BitVec.ofNat 64 o) 8 :=
    fun b o h i hi => (hE.stk b _ (hE.frS o 8 h i hi)).1
  -- sub sp, sp, #0x40
  refine stepA 0x1004210#64 12816 (.addSubImm .W64 .SUB .sp .sp 0x040#12 false)
    (fun _ t => { t with sp := spv - 64#64, pc := 0x1004214#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hE.good hE.pc (ra _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by show (spv - 64#64).toNat ≤ _; rw [hfr]; have := hE.below b; omega)
  · rw [exec_subsp, hE.sp b, hE.pc b]; rfl
  -- stp x22, x21, [sp, #32]
  refine stepStpO 0x1004214#64 12820 (.gpr 22#5) (.gpr 21#5) 0x20#64 (spv - 64#64) 32
    (fun b => (U b).regs.read 22#5) (fun b => (U b).regs.read 21#5) rfl rfl (by decide) (by decide)
    hE.good (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => rwS b 32 (by omega)) (fun b => rwS b 40 (by omega))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte]) ?_
  have w1 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)) := fun b =>
    ((Wrote.refl _ _).then64 _ (hE.frS 32 8 (by omega)) (rwS b 32 (by omega))).then64 _
      (hE.frS 40 8 (by omega)) (rwS b 40 (by omega))
  -- mov x22, x3
  refine stepA 0x1004218#64 12824 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 adlen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (hE.x3 b)) ?_
  -- mov x21, x2
  refine stepA 0x100421c#64 12828 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 clen, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show ((U b).regs.write 22#5 adlen).read 2#5 = clen
      rw [rd_ne _ _ _ _ (by decide)]; exact hE.x2 b)) ?_
  -- stp x20, x19, [sp, #48]
  refine stepStpO 0x1004220#64 12832 (.gpr 20#5) (.gpr 19#5) 0x30#64 (spv - 64#64) 48
    (fun b => (U b).regs.read 20#5) (fun b => (U b).regs.read 19#5) rfl rfl (by decide) (by decide)
    (by exact gd hE w1 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => (w1 b).rwN (rwS b 48 (by omega))) (fun b => (w1 b).rwN (rwS b 56 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]) ?_
  have w2 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 48) ((U b).regs.read 20#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (48 + 8)) ((U b).regs.read 19#5)) := fun b =>
    ((w1 b).then64 _ (hE.frS 48 8 (by omega)) (rwS b 48 (by omega))).then64 _
      (hE.frS 56 8 (by omega)) (rwS b 56 (by omega))
  -- mov x19, x1
  refine stepA 0x1004224#64 12836 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 tag, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show (((U b).regs.write 22#5 adlen).write 21#5 clen).read 1#5 = tag
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]; exact hE.x1 b)) ?_
  -- ands x8, x2, #0xf
  refine stepA 0x1004228#64 12840 (.logicalImm .W64 .ANDS (.gpr 8#5) (.gpr 2#5) 0xf#64)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (clen &&& 0xf#64), pstate := andsPS clen 0xf#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_ands _ _ _ _ rfl rfl]
      have : (((((U b).regs.write 22#5 adlen).write 21#5 clen).write 19#5 tag)).read 2#5 = clen := by
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]
        exact hE.x2 b
      simp only [this]) ?_
  -- mov x20, x0
  refine stepA 0x100422c#64 12844 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      show (((((U b).regs.write 22#5 adlen).write 21#5 clen).write 19#5 tag).write 8#5 _).read 0#5 = st
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_ne _ _ _ _ (by decide)]; exact hE.x0 b)) ?_
  -- stp x29, x30, [sp, #16]
  refine stepStpO 0x1004230#64 12848 (.gpr 29#5) (.gpr 30#5) 0x10#64 (spv - 64#64) 16
    (fun b => (U b).regs.read 29#5) (fun b => ret) rfl rfl (by decide) (by decide)
    (by exact gd hE w2 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide)) (fun _ => rfl) hal rfl
    (fun b => (w2 b).rwN (rwS b 16 (by omega))) (fun b => (w2 b).rwN (rwS b 24 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hE.x30 b) ?_
  have w3 : ∀ b, Wrote (stackBelow stackLo spv) (U b).mem
      (((((((U b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 32) ((U b).regs.read 22#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (32 + 8)) ((U b).regs.read 21#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 48) ((U b).regs.read 20#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (48 + 8)) ((U b).regs.read 19#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 16) ((U b).regs.read 29#5)).write64
        (spv - 64#64 + BitVec.ofNat 64 (16 + 8)) ret) := fun b =>
    ((w2 b).then64 _ (hE.frS 16 8 (by omega)) (rwS b 16 (by omega))).then64 _
      (hE.frS 24 8 (by omega)) (rwS b 24 (by omega))
  -- add x29, sp, #0x10
  refine stepA 0x1004234#64 12852 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (spv - 64#64 + 16#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact gd hE w3 (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_addfromsp' _ _ _ _ rfl rfl) ?_
  -- the state at 0x1004238
  have e : ∀ (m : Memory) (o o' : Nat) (v : BitVec 64), o + 8 ≤ o' ∨ o' + 8 ≤ o → o < 64 →
      o' < 64 → (m.write64 (spv - 64#64 + BitVec.ofNat 64 o') v).read64 (spv - 64#64 + BitVec.ofNat 64 o)
        = m.read64 (spv - 64#64 + BitVec.ofNat 64 o) :=
    fun m o o' v h h1 h2 => r64w64 m _ v o o' h (by omega) (by omega)
  refine hcont _ (MidB.of hE _ _ (fun b => (hE.good b).2.1) (fun b => (hE.good b).2.2) w3
    (fun _ => rfl) (fun _ => rfl)
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b i h1 h2 => by
      dsimp only
      have h8 : i ≠ 8#5 := by intro h; subst h; simp at h1
      have h19 : i ≠ 19#5 := by intro h; subst h; simp at h1
      have h20 : i ≠ 20#5 := by intro h; subst h; simp at h1
      have h21 : i ≠ 21#5 := by intro h; subst h; simp at h1
      have h22 : i ≠ 22#5 := by intro h; subst h; simp at h1
      have h29 : i ≠ 29#5 := by intro h; subst h; simp at h2
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h19, rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h21,
        rd_ne _ _ _ _ h22, rd_ne _ _ _ _ h29])
    (fun b => by
      dsimp only
      simp only [rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 8#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 19#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 20#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 21#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 22#5 by decide),
        rd_ne _ _ _ _ (show (31 : BitVec 5) ≠ 29#5 by decide)])
    (fun b => by
      dsimp only
      rw [e _ 16 (16 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      exact read64_write64_same _ _ _)
    (fun b => by
      dsimp only
      rw [e _ 32 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 32 16 _ (by omega) (by omega) (by omega),
        e _ 32 (48 + 8) _ (by omega) (by omega) (by omega),
        e _ 32 48 _ (by omega) (by omega) (by omega),
        e _ 32 (32 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      rw [e _ 40 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 40 16 _ (by omega) (by omega) (by omega),
        e _ 40 (48 + 8) _ (by omega) (by omega) (by omega),
        e _ 40 48 _ (by omega) (by omega) (by omega)]
      exact read64_write64_same _ _ _)
    (fun b => by
      dsimp only
      rw [e _ 48 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 48 16 _ (by omega) (by omega) (by omega),
        e _ 48 (48 + 8) _ (by omega) (by omega) (by omega), read64_write64_same])
    (fun b => by
      dsimp only
      rw [e _ 56 (16 + 8) _ (by omega) (by omega) (by omega),
        e _ 56 16 _ (by omega) (by omega) (by omega)]
      exact read64_write64_same _ _ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (fun _ => rfl)
    (fun b => by dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte, rd_ne])
    (fun b => ?_)
  · exact readBytes_congr fun i hi => (w3 b).rd _ (hE.stNs _ (inBuf_add64 (x := stBuf st)
      (by have := hE.stB; simp only [stBuf]; omega) (by simpa [stBuf] using hi)))


/-! ## Helpers for the rest of the function -/

theorem rdn (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i.toNat ≠ d.toNat) :
    (r.write d v).read i = r.read i :=
  rd_ne _ _ _ _ (fun e => h (congrArg BitVec.toNat e))

theorem and15 (x : BitVec 64) : (x &&& 0xf#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem padLen_zero {clen : BitVec 64} (h : clen &&& 0xf#64 = 0#64) : padLen clen = 0 := by
  have := and15 clen
  rw [h] at this
  unfold padLen
  simp at this
  omega

theorem pad_sub {clen : BitVec 64} (h : ¬ clen &&& 0xf#64 = 0#64) :
    (0x0010#16).zeroExtend 64 - (clen &&& 0xf#64) = len64 (padLen clen) := by
  have h1 := and15 clen
  have h2 : clen.toNat % 16 ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [h1, e]; rfl))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, h1]
  unfold len64 padLen
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem padLen_le (clen : BitVec 64) : padLen clen ≤ 16 := by
  unfold padLen; omega

section
variable {s₀ : Bool → State} {PRep : PolyRep} {c31 : Prop}
  {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}

/-- A `MidB` state with the same memory and environment and `x19`–`x28`, `x31`. -/
theorem MidB.congr {X Y : Bool → State} {pcv pcv' : BitVec 64}
    (h : MidB stackLo spv st tag ret clen adlen c31 U X pcv)
    (hmem : ∀ b, (Y b).mem = (X b).mem) (hv : ∀ b, (Y b).vregs = (X b).vregs)
    (hsp : ∀ b, (Y b).sp = (X b).sp) (hst : ∀ b, (Y b).status = (X b).status)
    (hd : ∀ b, (Y b).dit = (X b).dit) (hos : ∀ b, (Y b).os = (X b).os)
    (htp : ∀ b, (Y b).tpidrEl0 = (X b).tpidrEl0) (hf : ∀ b, (Y b).fpsr = (X b).fpsr)
    (hx : ∀ b, (Y b).exclFails = (X b).exclFails) (hpc : ∀ b, (Y b).pc = pcv')
    (hk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 → (Y b).regs.read i = (X b).regs.read i)
    (h31 : ∀ b, (Y b).regs.read 31 = (X b).regs.read 31) :
    MidB stackLo spv st tag ret clen adlen c31 U Y pcv' := by
  refine ⟨fun b => ⟨by rw [hmem b]; exact (h.good b).1, (hst b).trans (h.good b).2.1,
      (hd b).trans (h.good b).2.2⟩,
    fun b => by unfold ImageLoaded; rw [hmem b]; exact h.il b,
    fun b => by unfold EnvOk; rw [hmem b, htp b]; exact h.env b, hpc,
    fun b => (hsp b).trans (h.sp b),
    fun b => (hk b 19#5 (by decide) (by decide)).trans (h.x19 b),
    fun b => (hk b 20#5 (by decide) (by decide)).trans (h.x20 b),
    fun b => (hk b 21#5 (by decide) (by decide)).trans (h.x21 b),
    fun b => (hk b 22#5 (by decide) (by decide)).trans (h.x22 b),
    fun b i h1 h2 => (hk b i (by omega) h2).trans (h.hi b i h1 h2),
    fun b => by rw [hmem b]; exact h.s16 b, fun b => by rw [hmem b]; exact h.s24 b,
    fun b => by rw [hmem b]; exact h.s32 b, fun b => by rw [hmem b]; exact h.s40 b,
    fun b => by rw [hmem b]; exact h.s48 b, fun b => by rw [hmem b]; exact h.s56 b,
    fun b a h1 h2 h3 => by rw [hmem b]; exact h.mem b a h1 h2 h3,
    fun b a => by rw [hmem b]; exact h.perm b a, fun b a => by rw [hmem b]; exact h.vm b a,
    fun b => (hos b).trans (h.os b), fun b => (htp b).trans (h.tp b),
    fun b i h1 h2 => by rw [hv b]; exact h.v8 b i h1 h2,
    ⟨fun a => by rw [hmem, hmem]; exact h.agree.perm a, fun a => by rw [hmem, hmem]; exact h.agree.vm a,
      by rw [hos, hos]; exact h.agree.os, by rw [htp, htp]; exact h.agree.tp,
      by rw [hf, hf]; exact h.agree.fpsr, by rw [hx, hx]; exact h.agree.excl,
      fun c => by rw [h31, h31]; exact h.agree.x31 c⟩⟩

/-- The 8 bytes at `spv - 64 + 8`: in the stack below `spv`, not below the frame. -/
theorem Entry.slot8 (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) {a : BitVec 64}
    (ha : InBuf (spv - 64#64 + BitVec.ofNat 64 8, 8) a) :
    stackBelow stackLo spv a ∧ ¬ stackBelow stackLo (spv - 64#64) a := by
  have hlo := hE.lo
  have h48 := hE.h48
  have := hE.frT 8 (by omega)
  have hfr := hE.fr
  unfold InBuf InRange at ha
  simp only at ha
  unfold stackBelow
  omega

theorem Entry.rb8 (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (m : Memory)
    (v : BitVec 64) (hR : RwN m (spv - 64#64 + BitVec.ofNat 64 8) 8) :
    readBytes (m.write64 (spv - 64#64 + BitVec.ofNat 64 8) v) st 512 = readBytes m st 512 := by
  have hlo := hE.lo
  have h48 := hE.h48
  exact readBytes_congr fun i hi => (Wrote.w64 (A := stackBelow stackLo spv) v
    (hE.frS 8 8 (by omega)) hR).rd _ (hE.stNs _ (inBuf_add64 (x := stBuf st)
      (by have := hE.stB; simp only [stBuf]; omega) (by simpa [stBuf] using hi)))

end

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004254#64-0x1004264#64: `CRYPTO_poly1305_update(state, sp + 8, 8)` on `le64` of `x22`. -/
theorem lenA {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004254#64) (mlen1 : Nat) (msg : Bytes)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T 0x1004268#64 →
      (∀ b, PolyHolds PRep st (mlen1 + 8) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ le64 adlen))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hS i hi)).1
  -- add x1, sp, #8
  refine stepA 0x1004254#64 12884 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (spv - 64#64 + BitVec.ofNat 64 8), pc := 0x1004258#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_addfromsp' _ _ _ (spv - 64#64 + BitVec.ofNat 64 8) rfl (by rw [hM.sp b]; try rfl),
        hM.pc b]
      try rfl) ?_
  -- mov x0, x20
  refine stepA 0x1004258#64 12888 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x20 b)) ?_
  -- mov w2, #8
  refine stepA 0x100425c#64 12892 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0008#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0008#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x22, [sp, #8]
  refine stepStrO 0x1004260#64 12896 .X64 (.gpr 22#5) 8#64 (spv - 64#64) 8 (fun _ => adlen)
    rfl rfl (by decide) (by decide) (by exact fun b => hM.good b) (fun _ => rfl)
    (ra _ (by decide) (by decide)) (fun b => hM.sp b) hal rfl (fun b => hR b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hM.x22 b) ?_
  -- bl CRYPTO_poly1305_update
  refine upd_mid hP hE _ 0x1004264#64 12900 0x2038#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (spv - 64#64 + BitVec.ofNat 64 8) 8 (le64 adlen)
    mlen1 msg (fun b => ?_) (fun b => ?_) (fun b => ?_) (by decide) ?_ (fun b a ha => ?_)
    (fun a ha => (hE.slot8 ha).2) (fun a h1 h2 => hE.stNs a h1 (hE.slot8 h2).1)
    (fun b => readBytes_write64 _ _ _) (fun b => ?_) (fun b key m h => ?_)
    (fun T hT hp hr => hcont T hT hp hr)
  · exact MidB.congr (hM.st8 hE adlen 0x1004264#64) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · rw [hE.frT 8 (by omega)]; omega
  · have hsb := (hE.slot8 ha).1
    have hw := (Wrote.w64 (A := stackBelow stackLo spv) adlen hS (hR b)).isRw
      (isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stk b a hsb).1)
    exact ⟨⟨_, hw.1, rfl⟩, hw.2⟩
  · obtain ⟨key, m, hl, hr⟩ := hpoly b
    refine ⟨key, m, hl, ?_⟩
    show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) adlen) st 512) key m
    rw [hE.rb8 _ _ (hR b)]; exact hr
  · show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) adlen) st 512) key _
    rw [hE.rb8 _ _ (hR b)]; exact hrel b key m h

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004268#64-0x1004278#64: `CRYPTO_poly1305_update(state, sp + 8, 8)` on `le64` of `x21`. -/
theorem lenC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004268#64) (mlen1 : Nat) (msg : Bytes)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T : Bool → State, MidB stackLo spv st tag ret clen adlen c31 U T 0x100427c#64 →
      (∀ b, PolyHolds PRep st (mlen1 + 8) (T b)) →
      (∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
        PRep st (readBytes (T b).mem st 512) key (m ++ (msg ++ le64 clen))) →
      Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hS := hE.frS 8 8 (by omega)
  have hR : ∀ b, RwN (X b).mem (spv - 64#64 + BitVec.ofNat 64 8) 8 := fun b i hi =>
    isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hS i hi)).1
  -- add x1, sp, #8
  refine stepA 0x1004268#64 12904 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (spv - 64#64 + BitVec.ofNat 64 8), pc := 0x100426c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_addfromsp' _ _ _ (spv - 64#64 + BitVec.ofNat 64 8) rfl (by rw [hM.sp b]; try rfl),
        hM.pc b]
      try rfl) ?_
  -- mov x0, x20
  refine stepA 0x100426c#64 12908 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x20 b)) ?_
  -- mov w2, #8
  refine stepA 0x1004270#64 12912 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0008#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0008#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x21, [sp, #8]
  refine stepStrO 0x1004274#64 12916 .X64 (.gpr 21#5) 8#64 (spv - 64#64) 8 (fun _ => clen)
    rfl rfl (by decide) (by decide) (by exact fun b => hM.good b) (fun _ => rfl)
    (ra _ (by decide) (by decide)) (fun b => hM.sp b) hal rfl (fun b => hR b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte, rd_write]
      exact hM.x21 b) ?_
  -- bl CRYPTO_poly1305_update
  refine upd_mid hP hE _ 0x1004278#64 12920 0x2024#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (spv - 64#64 + BitVec.ofNat 64 8) 8 (le64 clen)
    mlen1 msg (fun b => ?_) (fun b => ?_) (fun b => ?_) (by decide) ?_ (fun b a ha => ?_)
    (fun a ha => (hE.slot8 ha).2) (fun a h1 h2 => hE.stNs a h1 (hE.slot8 h2).1)
    (fun b => readBytes_write64 _ _ _) (fun b => ?_) (fun b key m h => ?_)
    (fun T hT hp hr => hcont T hT hp hr)
  · exact MidB.congr (hM.st8 hE clen 0x1004278#64) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · rw [hE.frT 8 (by omega)]; omega
  · have hsb := (hE.slot8 ha).1
    have hw := (Wrote.w64 (A := stackBelow stackLo spv) clen hS (hR b)).isRw
      (isRw_of_kept (hM.perm b a) (hM.vm b a) (hE.stk b a hsb).1)
    exact ⟨⟨_, hw.1, rfl⟩, hw.2⟩
  · obtain ⟨key, m, hl, hr⟩ := hpoly b
    refine ⟨key, m, hl, ?_⟩
    show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) clen) st 512) key m
    rw [hE.rb8 _ _ (hR b)]; exact hr
  · show PRep st (readBytes ((X b).mem.write64 (spv - 64#64 + BitVec.ofNat 64 8) clen) st 512) key _
    rw [hE.rb8 _ _ (hR b)]; exact hrel b key m h


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x1004288-0x1004298: the restores and `ret`. -/
theorem epi {PRep : PolyRep} {c31 : Prop} {stackLo spv st tag ret clen adlen : BitVec 64}
    {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (Y : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U Y 0x1004288#64)
    (htag : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      readBytes (Y b).mem tag 16 = Poly1305Boringssl.poly1305Mac (m ++ tailMsg clen adlen) key)
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ Y Q := by
  have hlo := hE.lo
  have h48 := hE.h48
  have hfr := hE.fr
  have hal : (spv - 64#64).toNat % 16 = 0 := by rw [hfr]; have := hE.al; omega
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have rwS : ∀ b (o : Nat), o + 8 ≤ 64 → RwN (Y b).mem (spv - 64#64 + BitVec.ofNat 64 o) 8 :=
    fun b o h i hi => isRw_of_kept (hM.perm b _) (hM.vm b _) (hE.stk b _ (hE.frS o 8 h i hi)).1
  -- ldp x20, x19, [sp, #48]
  refine stepLdpO 0x1004288#64 12936 20#5 19#5 0x30#64 (spv - 64#64) 48
    (fun b => (U b).regs.read 20#5) (fun b => (U b).regs.read 19#5) rfl rfl (by decide) (by decide)
    rfl rfl hM.good hM.pc (ra _ (by decide) (by decide)) hM.sp hal rfl
    (fun b => rwS b 48 (by omega)) (fun b => rwS b 56 (by omega)) hM.s48 hM.s56 ?_
  -- ldp x22, x21, [sp, #32]
  refine stepLdpO 0x100428c#64 12940 22#5 21#5 0x20#64 (spv - 64#64) 32
    (fun b => (U b).regs.read 22#5) (fun b => (U b).regs.read 21#5) rfl rfl (by decide) (by decide)
    rfl rfl (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => hM.sp b) hal rfl
    (fun b => rwS b 32 (by omega)) (fun b => rwS b 40 (by omega)) (fun b => hM.s32 b)
    (fun b => hM.s40 b) ?_
  -- ldp x29, x30, [sp, #16]
  refine stepLdpO 0x1004290#64 12944 29#5 30#5 0x10#64 (spv - 64#64) 16
    (fun b => (U b).regs.read 29#5) (fun _ => ret) rfl rfl (by decide) (by decide)
    rfl rfl (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => hM.sp b) hal rfl
    (fun b => rwS b 16 (by omega)) (fun b => rwS b 24 (by omega)) (fun b => hM.s16 b)
    (fun b => hM.s24 b) ?_
  -- add sp, sp, #0x40
  have spfix : spv - 64#64 + (0x040#12).zeroExtend 64 = spv := by
    rw [show (0x040#12).zeroExtend 64 = 64#64 by decide, BitVec.sub_add_cancel]
  refine stepA 0x1004294#64 12948 (.addSubImm .W64 .ADD .sp .sp 0x040#12 false)
    (fun _ t => { t with sp := spv, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => by rw [exec_addsp]; dsimp only; rw [hM.sp b, spfix]) ?_
    (hspf := fun b _ => by show spv.toNat ≤ _; exact Nat.le_of_lt (hE.below b))
  -- ret
  refine stepA 0x1004298#64 12952 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_ret _) ?_
  refine hcont _ ⟨by exact fun b => hM.good b, fun b => hM.il b, fun b => hM.env b,
    fun b => by dsimp only; rw [rd_same], fun _ => rfl, fun b i h1 h2 => ?_, fun b => hM.v8 b,
    fun b => hM.mem b, fun b => hM.perm b, fun b => hM.vm b, fun b => hM.os b, fun b => hM.tp b,
    fun b => (hM.good b).2.2.trans (hE.good b).2.2.symm,
    ⟨hM.agree.perm, hM.agree.vm, hM.agree.os, hM.agree.tp, hM.agree.fpsr, hM.agree.excl,
      fun c => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
        exact hM.agree.x31 c⟩, fun b key m h => htag b key m h⟩
  dsimp only
  have e : ∀ j : BitVec 5, i.toNat = j.toNat → i = j := fun j h => BitVec.eq_of_toNat_eq h
  by_cases a30 : i.toNat = 30
  · rw [e 30#5 a30, rd_same]; exact (hE.x30 b).symm
  by_cases a29 : i.toNat = 29
  · rw [e 29#5 a29]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a21 : i.toNat = 21
  · rw [e 21#5 a21]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a22 : i.toNat = 22
  · rw [e 22#5 a22]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a19 : i.toNat = 19
  · rw [e 19#5 a19]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  by_cases a20 : i.toNat = 20
  · rw [e 20#5 a20]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn]
  exact hM.hi b i (by omega) (by omega)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- 0x100427c-0x1004298: `CRYPTO_poly1305_finish(state, tag)`, then `epi`. -/
theorem fin {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x100427c#64) (mlen1 : Nat)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ tailMsg clen adlen))
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ X Q := by
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  -- mov x0, x20
  refine stepA 0x100427c#64 12924 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := 0x1004280#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by rw [exec_movr' _ _ _ _ rfl rfl (hM.x20 b), hM.pc b]; try rfl) ?_
  -- mov x1, x19
  refine stepA 0x1004280#64 12928 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 tag, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; rw [rd_ne _ _ _ _ (by decide)]; exact hM.x19 b)) ?_
  -- bl CRYPTO_poly1305_finish
  refine fin_mid hP hE _ 0x1004284#64 12932 0x2308#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) mlen1 (tailMsg clen adlen)
    (fun b => ?_) (fun b => ?_) (fun b => hpoly b) (fun b key m h => hrel b key m h)
    (fun T hT htag => epi hE T hT htag hcont)
  · exact MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

/-- 0x1004254-0x1004298, after the padding (`msg`, the zero bytes `padLen clen`). -/
theorem tail {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} {U : Bool → State}
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U) (X : Bool → State)
    (hM : MidB stackLo spv st tag ret clen adlen c31 U X 0x1004254#64) (mlen1 : Nat) (msg : Bytes)
    (hmsg : msg = List.replicate (padLen clen) 0#8)
    (hpoly : ∀ b, PolyHolds PRep st mlen1 (X b))
    (hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ msg))
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ X Q :=
  lenA hP hE X hM mlen1 msg hpoly hrel fun T hT hp hr =>
    lenC hP hE T hT (mlen1 + 8) (msg ++ le64 adlen) hp hr fun T' hT' hp' hr' =>
      fin hP hE T' hT' (mlen1 + 8 + 8) hp' (fun b key m h => by
        have := hr' b key m h
        rw [hmsg] at this
        exact this) hcont


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- **One lockstep call of `calc_tag_post`** (0x1004210-0x1004298): from `Entry` the two runs
reach `Exit`, the tag the Poly1305 tag of the state's message followed by `tailMsg clen adlen`. -/
theorem calc_tag {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep) {c31 : Prop}
    {stackLo spv st tag ret clen adlen : BitVec 64} {mlen : Nat} (U : Bool → State)
    (hE : Entry s₀ PRep c31 stackLo spv st tag ret clen adlen mlen U)
    (hcont : ∀ T, Exit PRep c31 stackLo spv st tag ret clen adlen U T → Reach k s₀ T Q) :
    Reach k s₀ U Q := by
  refine pro hE fun X hM hps hx8 hrb => ?_
  have ra : ∀ (a : BitVec 64), 0x1004210 ≤ a.toNat → a.toNat < 0x100429c → ∀ b,
      a ≠ (s₀ b).regs.read 30 := fun a h1 h2 b => hE.ra b a h1 h2
  have hpoly : ∀ b, PolyHolds PRep st mlen (X b) := fun b => by
    obtain ⟨key, m, hl, hr⟩ := hE.poly b
    exact ⟨key, m, hl, by rw [hrb b]; exact hr⟩
  have hrel : ∀ b key m, PRep st (readBytes (U b).mem st 512) key m →
      PRep st (readBytes (X b).mem st 512) key (m ++ []) := fun b key m h => by
    rw [List.append_nil, hrb b]; exact h
  by_cases hz : clen &&& 0xf#64 = 0#64
  · -- b.eq taken: no padding
    refine stepA 0x1004238#64 12856 (.bCond .EQ 0x1c#64) (fun _ t => { t with pc := 0x1004254#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hM.good hM.pc (ra _ (by decide) (by decide))
      (fun b => by
        rw [exec_bcond_t _ _ _ (by rw [hps b, cond_eq_ands]; simp [hz]), hM.pc b]; try rfl) ?_
    exact tail hP hE _ (MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ => rfl)) mlen [] (by rw [padLen_zero hz]; rfl) hpoly hrel hcont
  -- b.eq not taken
  refine stepA 0x1004238#64 12856 (.bCond .EQ 0x1c#64) (fun _ t => { t with pc := 0x100423c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hM.good hM.pc (ra _ (by decide) (by decide))
    (fun b => by
      rw [exec_bcond_f _ _ _ (by rw [hps b, cond_eq_ands]; simp [hz]), hM.pc b]; try rfl) ?_
  -- mov w9, #0x10
  refine stepA 0x100423c#64 12860 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 9#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- nop
  refine stepA 0x1004240#64 12864 .nop (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_nop _) ?_
  -- adr x1, 0x10003c0
  refine stepA 0x1004244#64 12868 (.adr false (.gpr 1#5) 0xffffffffffffc17c#64)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.pc + 0xffffffffffffc17c#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_adr _ _ _ rfl) ?_
  -- sub x2, x9, x8
  refine stepA 0x1004248#64 12872 (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 9#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 9#5 - t.regs.read 8#5),
                         pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_subr _ _ _ _ rfl rfl rfl) ?_
  -- mov x0, x20
  refine stepA 0x100424c#64 12876 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 st, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (by exact fun b => hM.good b) (fun _ => rfl) (ra _ (by decide) (by decide))
    (fun b => exec_movr' _ _ _ _ rfl rfl (by
      dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; exact hM.x20 b)) ?_
  -- bl CRYPTO_poly1305_update(state, pad, padLen)
  have hpl := padLen_le clen
  refine upd_mid hP hE _ 0x1004250#64 12880 0x204c#64 ?_ rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) 0x10003c0#64 (padLen clen)
    (List.replicate (padLen clen) 0#8) mlen [] (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (by omega) (by simp only [BitVec.toNat_ofNat]; omega)
    (fun b a ha => ?_)
    (fun a ha hsb => (hE.stk false a (hE.sbFr hsb)).2 (inBuf_pad hpl ha))
    (fun a h1 h2 => hE.stNi a h1 (inBuf_pad hpl h2))
    (fun b => pad_rb _ (hM.il b) _ hpl) (fun b => hpoly b) (fun b key m h => hrel b key m h)
    (fun T hT hp hr => tail hP hE T hT (mlen + padLen clen) ([] ++ List.replicate (padLen clen) 0#8)
      rfl hp hr hcont)
  · exact MidB.congr hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun b i h1 h2 => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
      (fun b => by
        dsimp only
        simp (disch := first | decide | (simp only [BitVec.toNat_ofNat]; omega)) only [rdn])
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte, BitVec.reduceAdd]
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx8 b]; exact pad_sub hz
  · obtain ⟨i, hi, rfl⟩ := inBuf_pad_eq ha
    exact (pad_bytes _ (hM.il b) i (by omega)).2

end Q791.CalcTag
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

theorem eq_of_lt64 (x : Nat) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 x)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z, decide_true]
  rfl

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

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueOpenShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueOpenShape, Shape.all, vecArrays])
  simpa using this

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

end Q791.GOpen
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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `j` of a 128-bit store. -/
theorem read8_write128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  simp only [Mem.write128]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  by_cases h : j < 8
  · rw [r8w64 _ _ _ j 8 (by omega) (by omega) (by omega), read8_write64_in _ _ _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [show i < 8 from hi, show 8 * j + i < 64 by omega]
  · rw [show a + BitVec.ofNat 64 j = a + BitVec.ofNat 64 8 + BitVec.ofNat 64 (j - 8) by
      rw [add_add_ofNat, show 8 + (j - 8) = j by omega], read8_write64_in _ _ _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    rw [show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]
    simp [show i < 8 from hi, show 8 * (j - 8) + i < 64 by omega]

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
-- module Solutions.Q806S.Q791.OpenAsm1Cmp
/-!
# q791 `open_asm1_chacha`: the tag comparison (0x100480c → 0x1004820 / 0x1004860)

`ldr x1, [sp, #0x78]; add x0, sp, #0x280; mov x2, x24; bl CRYPTO_memcmp; cbz w0, 0x1004860`.
`CRYPTO_memcmp`'s result is secret, but in each run it is zero exactly when the computed tag's
first `tag_len` bytes equal the given tag, that is when the verdict `p.ok` (public) holds; so both
runs take the same branch.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

/-- `cbz wn`. -/
theorem exec_cbz32 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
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

theorem oall_of_outs {x : Buf} (hx : x ∈ (glueOpenShape p).outs) : x ∈ (glueOpenShape p).all := by
  unfold Shape.all; simp [hx]

theorem oall_of_arrays {x : Buf} (hx : x ∈ (glueOpenShape p).arrays) :
    x ∈ (glueOpenShape p).all := by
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

theorem obuf_rw (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).outs) {a : BitVec 64} (ha : InBuf x a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

/-- The bytes of an argument array: readable, outside the write set. -/
theorem oarr_ok (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {x : Buf}
    (hx : x ∈ (glueOpenShape p).arrays) {i : Nat} (hi : i < x.2) :
    IsReadable s0.mem (x.1 + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueOpenShape p) s0 (x.1 + BitVec.ofNat 64 i) := by
  have hb := obuf_bound hA (oall_of_arrays hx)
  have hin := inBuf_add hb hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hrd, -, hall, -, -, hdis, -⟩ := hA
  refine ⟨hrd x (List.mem_append_right _ hx) _ hin, ?_⟩
  rintro (hs | ⟨o, ho, hin'⟩)
  · exact (hall x (oall_of_arrays hx) _ hin).2.1 hs
  · rcases List.mem_append.mp ho with ho | ho
    · exact hdis o (List.mem_append_left _ ho) x (List.mem_append_right _ hx) _ hin' hin
    · simp [glueOpenShape] at ho

theorem oiov_arr : (p.iovAt, 24 * p.iov.length) ∈ (glueOpenShape p).arrays := by
  simp [glueOpenShape, vecArrays]

theorem oad_arr : (p.advAt, 16 * p.adv.length) ∈ (glueOpenShape p).arrays := by
  simp [glueOpenShape, vecArrays]

theorem otag_in : p.tag ∈ (glueOpenShape p).ins := by
  simp [glueOpenShape]

theorem ogw_out {x : Buf} (hx : x ∈ (glueOpenShape p).outs) {a : BitVec 64} (ha : InBuf x a) :
    GW p (glueOpenShape p) s0 a :=
  Or.inr ⟨x, List.mem_append_left _ hx, ha⟩

end

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Base
/-!
# q791 generic `static_asm1`: the invariant of the assembly-kernel path, leaf calls

The generic (wrapper-parametric) copy of `Q791.OpenAsm1.OHyp`/`OGen`/`oreach_leaf`. The data:
the method's entry pair `s`, the static's entry pair `E` (`StaticPre`'s `T`), the static's frame
base `b2`, the wrapper's frame size `fs` (`(s b).sp = b2 + fs`).

Edits against the ChaCha20 copy: the frame slots hold `E`'s registers (`GSlots (E b)`) and the
wrapper's frame `[b2 + 96, b2 + fs)` keeps `E`'s bytes (`FSl`); the `v8`–`v15` low halves are
`E`'s; the region written by the static's own stores is `GW ∧ ¬ InRange b2 fs` (`AGA`); the
static's stack writes lie below its entry `sp = b2 + 96`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen
open Q791.OpenErr (RA ne_ra)

theorem fsl_congr {t : State} {b2 : BitVec 64} {fs tl : Nat} {m m' : Memory}
    (h : FSl t b2 fs tl m) (hb : b2.toNat + fs < 2 ^ 64) (h120 : 120 ≤ fs)
    (hm : ∀ a, InRange b2 fs a → m'.read8 a = m.read8 a) : FSl t b2 fs tl m' := by
  refine ⟨gslots_congr h.sl (by omega) (fun a ha => hm a (by unfold InRange at *; omega)),
    fun a ha => (hm a ?_).trans (h.fr a ha)⟩
  unfold InRange at *
  rw [toNat_add_of _ _ (by omega)] at ha
  omega

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat}

theorem AHyp.f3 (H : AHyp p s E b2 fs) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := SealAsm1.sp3_facts (by have := H.lo; omega)

theorem AHyp.e96 (H : AHyp p s E b2 fs) : (b2 + BitVec.ofNat 64 96).toNat = b2.toNat + 96 := by
  have := H.h48; have := H.fs120
  exact toNat_add_of _ _ (by omega)

theorem AHyp.efs (H : AHyp p s E b2 fs) : (b2 + BitVec.ofNat 64 fs).toNat = b2.toNat + fs := by
  have := H.h48
  exact toNat_add_of _ _ (by omega)

/-- The static's stack is in the method's. -/
theorem AHyp.sub (H : AHyp p s E b2 fs) {a : BitVec 64}
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  have := H.e96; have := H.efs; have := H.fs120
  unfold stackBelow at *; omega

theorem AHyp.stk (H : AHyp p s E b2 fs) (b : Bool) (a : BitVec 64)
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : IsRw (s b).mem a ∧ ¬ InImage a :=
  H.stkF b a (H.sub h)

/-- Stack bytes below `sp3 + 688` are in the static's stack, away from both frames. -/
theorem AHyp.lowS (H : AHyp p s E b2 fs) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 688) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a ∧ ¬ InRange b2 fs a := by
  have := H.f3
  have := H.lo
  have := H.e96
  unfold stackBelow InRange
  omega

theorem AHyp.gw (H : AHyp p s E b2 fs) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : GW p (glueOpenShape p) (s b) a :=
  Or.inl (by rw [H.sp b]; exact H.sub h)

/-- The bytes `[sp3 + o, sp3 + o + n)`, `o + n ≤ 688`. -/
theorem AHyp.frame (H : AHyp p s E b2 fs) (o n : Nat) (h : o + n ≤ 688) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 fs (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  apply H.lowS
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

theorem AHyp.toNat (H : AHyp p s E b2 fs) (o : Nat) (h : o < 688) :
    (sp3 b2 + BitVec.ofNat 64 o).toNat = (sp3 b2).toNat + o := by
  have := H.f3
  have := H.lo
  have := H.h48
  exact toNat_add_of _ _ (by omega)

theorem AHyp.inA (H : AHyp p s E b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    InSet (AGA p s b2 fs b) (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  ⟨H.gw b (H.frame o n h i hi).1, (H.frame o n h i hi).2⟩

theorem AHyp.rwS (H : AHyp p s E b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (H.frame o n h i hi).1).1

theorem AHyp.nsb (H : AHyp p s E b2 fs) {o i : Nat} (hoi : o + i < 688) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold stackBelow
  rw [nfk, H.toNat _ hoi]
  omega

theorem AHyp.inBufFr (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 688) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) :
    ∃ i, i < n ∧ a = sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold InBuf InRange at ha
  rw [H.toNat o (by omega)] at ha
  refine ⟨a.toNat - ((sp3 b2).toNat + o), by dsimp only at ha; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [nfk, H.toNat _ (by dsimp only at ha; omega)]
  dsimp only at ha
  omega

theorem AHyp.hsb (H : AHyp p s E b2 fs) {a : BitVec 64} (h : stackBelow p.stackLo (sp3 b2) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  have := H.f3; have := H.e96
  unfold stackBelow at h ⊢; omega

/-- A buffer of the method (outside the stack below the method's `sp`) is outside the static's
stack. -/
theorem AHyp.ns96 (H : AHyp p s E b2 fs) {a : BitVec 64}
    (h : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := fun h' => h (H.sub h')

/-- `E`'s registers `x19`–`x31` and `v8`–`v15` low halves are public unless the caller's. -/
theorem AHyp.lregE (H : AHyp p s E b2 fs) (i : BitVec 5) (hi : 19 ≤ i.toNat) (hs : ¬ p.sec.regs i) :
    (E false).regs.read i = (E true).regs.read i :=
  H.lowT.1 i (by rintro (h | h); exact hs h; omega)

theorem AHyp.lvloE (H : AHyp p s E b2 fs) (i : BitVec 5) (h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15)
    (hs : ¬ p.sec.vlo i) :
    ((E false).vregs.read i).extractLsb' 0 64 = ((E true).vregs.read i).extractLsb' 0 64 :=
  H.lowT.2.1 i (by rintro (h | h); exact hs h; exact h h8)

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem AGen.envOk {U : Bool → State} (H : AHyp p s E b2 fs) (hG : AGen p s E b2 fs U) (b : Bool) :
    EnvOk (U b) :=
  (hG.mem b).envOk (H.gwI b) (hG.tp b) (H.env b)

/-- A leaf call from an `AGen` state, in lockstep. -/
theorem areach_leaf {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (a : PlainArgs α)
    (H : AHyp p s E b2 fs) {U : Bool → State} (hG : AGen p s E b2 fs U)
    (hpcU : ∀ b, (U b).pc = entry)
    (ret : BitVec 64) (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites entry)
    (hne : entry ≠ ret) (hlo : a.stackLo = p.stackLo)
    (hpre : ∀ b, PlainPre a.sec a.stackLo (sh a) (U b) ∧ pre a (U b))
    (hlow : LowEq a.sec (U false) (U true))
    (h31 : ¬ p.sec.regs 31 → ¬ (secOut a (U false)).regs 31)
    (hfp : ∀ b c, PlainOut (sh a) c → GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 fs c)
    (hcont : ∀ T : Bool → State, AGen p s E b2 fs T → (∀ b, (T b).pc = ret) →
      (∀ b, PlainPost a.stackLo (sh a) (U b) (T b) ∧ post a (U b) (T b)) → Reach k s T Q) :
    Reach k s U Q := by
  have f3 := H.f3
  have hlo2 := H.lo
  have h48 := H.h48
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hG.sp b, H.sp b, toNat_add_of _ _ (by omega)]; omega
  have hfp' : ∀ b c, (PlainOut (sh a) c ∨ stackBelow a.stackLo (U b).sp c) →
      GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 fs c := by
    intro b c h
    rcases h with h | h
    · exact hfp b c h
    · rw [hlo, hG.sp b] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨H.gw b (H.lowS h1 (by omega)).1, (H.lowS h1 (by omega)).2⟩
  refine reach_call hc a hpcU (fun b => (hG.good b).2.1) hG.il (fun b => ?_) (fun b => ?_) hlow
    hspU (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpcU b, hx30 b] at h; exact hne h
    · rw [(hG.good b).2.1] at h; cases h
    · rw [(hG.good b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hG.good b).2.2, ?_, by rw [hx30 b]; exact hret, hpre b⟩
    rw [hG.sp b]; omega
  have hlT' : LowEq (secOut a (U false)) (T false) (T true) := hlT
  obtain ⟨treg, _, _, _, _, _, _, _, _, _, tfpsr, _, texcl, _, _⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (hpp b).1.1, (hpT b).2.1.trans (hG.good b).2.2⟩,
    hilT, fun b => ((hpp b).1.2.2.1).trans (hG.sp b), fun b => ?_,
    fun b => (hpp b).2.2.2.1.trans (hG.os b), fun b => (hpp b).2.2.2.2.1.trans (hG.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hG.v8 b i h1 h2), tfpsr, texcl,
    fun h => treg 31 (h31 h), fun b => ?_,
    fun b => ((hpp b).1.2.2.2.1 29#5 (by decide) (by decide)).trans (hG.x29 b),
    fun b => ((hpp b).1.2.2.2.1 24#5 (by decide) (by decide)).trans (hG.x24 b)⟩
    (fun b => by rw [(hpp b).1.2.1, hx30 b]) (fun b => (hpT b).2.2)
  · refine ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hG.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hG.mem b).vm x), fun x hx => ?_⟩
    exact ((hpp b).2.1 x (fun h => hx (hfp' b x h).1)).2.2.trans ((hG.mem b).rd x hx)
  · exact fsl_congr (hG.slot b) (by omega) H.fs120
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp' b x h).2 hx)).2.2)

/-- Region writes: `Wrote` into `AGA` leaves the bytes outside it. -/
theorem AGen.ofWrote {U X : Bool → State} (H : AHyp p s E b2 fs) (hG : AGen p s E b2 fs X)
    (w : ∀ b, Wrote (AGA p s b2 fs b) (X b).mem (U b).mem)
    (hst : ∀ b, (U b).status = (X b).status) (hdit : ∀ b, (U b).dit = (X b).dit)
    (hsp : ∀ b, (U b).sp = (X b).sp) (hos : ∀ b, (U b).os = (X b).os)
    (htp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((X b).vregs.read i).extractLsb' 0 64)
    (hfpsr : ∀ b, (U b).fpsr = (X b).fpsr) (hexcl : ∀ b, (U b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5)
    (h24 : ∀ b, (U b).regs.read 24#5 = (X b).regs.read 24#5) : AGen p s E b2 fs U := by
  have h48 := H.h48
  refine ⟨fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1),
      (hst b).trans (hG.good b).2.1, (hdit b).trans (hG.good b).2.2⟩,
    fun b => imageLoaded_wrote (hG.il b) (w b) (fun x hx => H.gwI b x hx.1),
    fun b => (hsp b).trans (hG.sp b), fun b => (hG.mem b).trans (Wrote.mono (w b) fun a h => h.1),
    fun b => (hos b).trans (hG.os b), fun b => (htp b).trans (hG.tp b),
    fun b i h1 h2 => (hv8 b i h1 h2).trans (hG.v8 b i h1 h2),
    by rw [hfpsr, hfpsr]; exact hG.fpsr, by rw [hexcl, hexcl]; exact hG.excl,
    fun h => by rw [h31, h31]; exact hG.x31 h,
    fun b => fsl_congr (hG.slot b) (by omega) H.fs120 (fun a ha => (w b).rd a (fun h => h.2 ha)),
    fun b => (h29 b).trans (hG.x29 b), fun b => (h24 b).trans (hG.x24 b)⟩

theorem AGen.pcUpd {T : Bool → State}
    (h : AGen p s E b2 fs T) (f : Bool → BitVec 64) :
    AGen p s E b2 fs (fun b => { T b with pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.x29, h.x24⟩

theorem AGen.regUpd {T : Bool → State}
    (h : AGen p s E b2 fs T) (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5)
    (h24 : ∀ b, (R b).read 24#5 = (T b).regs.read 24#5) :
    AGen p s E b2 fs (fun b => { T b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, fun b => (h29 b).trans (h.x29 b), fun b => (h24 b).trans (h.x24 b)⟩

end

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Pre
/-!
# q791 generic `static_asm1`: the static's prologue, remembering `x0`, `x3`, `x5`

A copy of `Q791.GOpen.gprologue` whose continuation also receives `x0` (the key pointer), `x3`
(the nonce pointer) and `x5` (the tag) of the static's entry (`AMid0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GOpen

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's prologue, from its entry pair `T`. -/
theorem gprologueX {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good T) (hil : ∀ b, ImageLoaded (T b))
    (hpc : ∀ b, (T b).pc = 0x100429c#64) (hsp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hra : ∀ b, RA ((s b).regs.read 30))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 120 < 2 ^ 64)
    (hspS : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → ¬ InImage a)
    (htl : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl)
    (hcont : ∀ V : Bool → State, AMid0 T lo b2 tl V → Reach k s V Q) :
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
  refine hcont _ ⟨⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 19 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [r64w64, read64_write64_same, htl b]
  all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Chk
/-!
# q791 generic `static_asm1`: from the checks to the key load

A copy of `Q791.OpenAsm1.branchO` from `AMid0` (the static's prologue from its entry `E`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem abranch {k : State → State} (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : AHyp p s E b2 fs)
    (hm : AMid0 E p.stackLo b2 p.tagLen V)
    (hx1 : ∀ b, (E b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx4 : ∀ b, (E b).regs.read 4#5 = BitVec.ofNat 64 12)
    (hx5 : ∀ b, (E b).regs.read 5#5 = p.tag.1)
    (hx6 : ∀ b, (E b).regs.read 6#5 = BitVec.ofNat 64 p.tagLen)
    (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
    (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
    (htl : p.tagLen < 2 ^ 64)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, OpenAsm1.AtKO p b2 (OpenAsm1.pcKey p.iov.length) V W → Reach k s W Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hm0 := hm.m0
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have rw' : ∀ b (o n : Nat), o + n ≤ fs → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm0.fr.mem b).rwN ((H.tmem b).rwN (rwN_frame p.stackLo b2 fs o n h (by omega)
      (by omega) (fun a ha => (H.stkF b a ha).1)))
  have rwl : ∀ b (o n : Nat), o + n ≤ 688 → RwN (V b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h i hi => (hm0.fr.mem b).isRw ((H.tmem b).isRw (H.stk b _ (H.frame o n h i hi).1).1)
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (V b).mem
      ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    (Wrote.refl _ _).then64 p.tag.1 (fun i hi => (H.frame 120 8 (by omega) i hi).1)
      (rwl b 120 8 (by omega))
  have gS : ∀ b, Code ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    code_wrote (hm0.fr.good b).1 (wS b) (fun x hx => (H.stk b x hx).2)
  have spal : ∀ b, (V b).spAligned = true := fun b => by
    show ((V b).sp &&& 0xf#64 == 0#64) = true
    rw [hm0.fr.sp b]; exact aligned_of _ (by omega)
  -- cmp x4, #12
  refine stepA 0x10042c0#64 12992 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x00c#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := 0x10042c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) hm0.pc (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm0.x4 b, hx4 b, hm0.pc b]
    rfl
  -- b.ne not taken
  refine stepA 0x10042c4#64 12996 (.bCond .NE 0x64#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldr x24, [x29, #112]
  refine stepLdr 0x10042c8#64 13000 .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 p.tagLen) rfl rfl (by decide) (by decide) rfl
    (fun b => hm0.fr.good b) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rw' b 112 8 (by omega))
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show ((V b).regs.read 29#5 + 0x70#64, none) = _
    rw [hm0.fr.x29 b, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, nfk]
  · simp only [ldVal, Mem.readSized]
    exact (hm0.fr.slot b).o112
  -- cmp x6, x24
  refine stepA 0x10042cc#64 13004 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl]
    dsimp only
    rw [rd_ne _ _ _ _ (by decide), rd_same, hm0.x6 b, hx6 b]
  -- b.ne not taken
  refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [OpenErr.eq_of_lt64, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  refine stepLdp 0x10042d4#64 13012 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt) (fun _ => BitVec.ofNat 64 p.adv.length)
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => ha0 b) (fun b => by rw [nf8]; exact ha1 b) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((V b).regs.write 24#5 _).read 29#5 + 0x60#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hm0.fr.x29 b,
      show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  refine reach_norm (fun b => { V b with
    regs := (((V b).regs.write 24#5 (BitVec.ofNat 64 p.tagLen)).write 19#5 p.advAt).write 20#5
      (BitVec.ofNat 64 p.adv.length),
    pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd,
    pc := 0x10042d8#64 }) (fun b => rfl) ?_
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hm0.x2 b, hx2 b]
  have hx1V : ∀ b, (V b).regs.read 1#5 = p.iovAt := fun b => by rw [hm0.x1 b, hx1 b]
  have hx5V : ∀ b, (V b).regs.read 5#5 = p.tag.1 := fun b => by rw [hm.x5 b, hx5 b]
  have hadv' : p.adv.length < 2 ^ 64 := by omega
  rcases (by omega : p.iov.length = 0 ∨ p.iov.length = 1) with h0 | h1
  · -- no iovec: cbz taken
    rw [show OpenAsm1.pcKey p.iov.length = 0x100436c#64 by rw [OpenAsm1.pcKey, if_pos h0]] at hcont
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 0x88#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_z _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 = 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        hx2V b, h0]
    -- cmp x20, #1
    refine stepA 0x1004360#64 13152 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x1004364#64 13156 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx5V b
    -- b.hi not taken
    refine stepA 0x1004368#64 13160 (.bCond .HI 0x94#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_false (by omega)]
    refine hcont _ ⟨fun _ => rfl,
      fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h19, h20, h24, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · -- one iovec
    rw [show OpenAsm1.pcKey p.iov.length = 0x10043b8#64 by rw [OpenAsm1.pcKey, if_neg (by omega)]] at hcont
    have hlen : 24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by
      simp only [List.length_map]; omega
    have hpos : 0 < (p.iov.map fun v => v.2.2).length := by simp only [List.length_map]; omega
    have hn0 : BitVec.ofNat 64 p.iov.length ≠ 0#64 := by rw [h1]; decide
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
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
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x10042e0#64 13024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- mov w10, #0x10
    refine stepA 0x10042e4#64 13028 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0010#16 0)
      (fun _ t => { t with regs := t.regs.write 10#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movz32 _ _ _ rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x10042e8#64 13032 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine OpenErr.sum_loop p.iovAt (p.iov.map fun v => v.2.2) hlen hpos
      (fun b => by rcases H.ra b with h | h <;> rw [h] <;> decide)
      (fun b => hm0.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      hmem (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx1V b
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b]
      have := times24 _ (show 24 * p.iov.length < 2 ^ 64 by omega)
      simpa using this
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    -- registers after the loop, against `V`
    refine reach_norm (fun b => { V b with regs := R b, pstate := ps b, pc := 0x1004300#64 })
      (fun b => rfl) ?_
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → i ≠ 24#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20 h24
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h24]
    have hR19 : ∀ b, (R b).read 19#5 = p.advAt := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 p.adv.length := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR24 : ∀ b, (R b).read 24#5 = BitVec.ofNat 64 p.tagLen := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hsum64 : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by unfold callLimit at hsum; omega
    -- mov x9, #0x3fffffffc0
    refine stepA 0x1004300#64 13056 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
      (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1004304#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => by rw [exec_movimm _ _ _ rfl]; rfl) ?_
    -- cmp x8, x9
    refine stepA 0x1004304#64 13060 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmp _ _ _ rfl rfl) ?_
    -- b.cc taken
    refine stepA 0x1004308#64 13064 (.bCond .CC 0x9c#64)
      (fun _ t => { t with pc := t.pc + 0x9c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      dsimp only
      rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
        show (0x0000003fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 from rfl,
        cond_cc _ _ hsum64 (by decide), decide_eq_true (by unfold callLimit at hsum; omega),
        if_pos rfl]
    -- cmp x2, #1
    refine stepA 0x10043a4#64 13220 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x10043a8#64 13224 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx5V b
    -- b.ne not taken
    refine stepA 0x10043ac#64 13228 (.bCond .NE 0x50#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .NE (AddWithCarry64 ((R b).read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx2V b, h1, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, OpenErr.eq_of_lt64]
    -- cmp x20, #1
    refine stepA 0x10043b0#64 13232 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- b.hi not taken
    refine stepA 0x10043b4#64 13236 (.bCond .HI 0x48#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .HI (AddWithCarry64 ((R b).read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
      rw [hR20 b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_false (by omega)]
    refine hcont _ ⟨fun _ => rfl,
      fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h9, ↓reduceIte]
      exact hRV b i h8 h9 h10 h11 h19 h20 h24
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR19 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR20 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR24 b

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1KeyA
/-!
# q791 generic `static_asm1`: the key copy and the nonce `memmove`, no iovec (0x100436c → 0x100438c)

A copy of `Q791.OpenAsm1.keySegA` with the key at `K` and the nonce at `N` (`StaticPre`'s `x0`,
`x3`): their bytes are those of the static's entry `E`, because the static's stores so far lie
below its entry `sp` (`b2 + 96`) and `K`, `N` do not (`hkns`, `hns`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA ne_ra)

/-- The frame facts after the static's prologue. -/
theorem fsl_of_gfr {p : ApiArgs} {s E V : Bool → State} {b2 : BitVec 64} {fs : Nat}
    (H : AHyp p s E b2 fs) (fr : GFr E p.stackLo b2 p.tagLen V) (b : Bool) :
    FSl (E b) b2 fs p.tagLen (V b).mem :=
  ⟨fr.slot b, fun a ha => (fr.mem b).rd a (by
    have := H.e96; unfold InRange at ha; unfold stackBelow; omega)⟩

/-- The state at the key load, as an `AGen` state, and the static's stack writes. -/
theorem gen_key {p : ApiArgs} {s E V W : Bool → State} {b2 pcK : BitVec 64} {fs : Nat}
    (H : AHyp p s E b2 fs)
    (hm : AMid0 E p.stackLo b2 p.tagLen V) (hk : OpenAsm1.AtKO p b2 pcK V W) :
    AGen p s E b2 fs W ∧
      ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (W b).mem := by
  have fr := hm.m0.fr
  have h48 := H.h48
  have fs120 := H.fs120
  have hl := H.lowT
  obtain ⟨lreg, -, -, -, -, -, -, -, -, -, lfpsr, -, lexcl, -, -⟩ := hl
  have wVW : ∀ b, Wrote (AGA p s b2 fs b) (V b).mem (W b).mem := fun b => by
    rw [hk.mem b]
    exact (Wrote.refl _ _).then64 _ (H.inA b 120 8 (by omega))
      ((fr.mem b).rwN ((H.tmem b).rwN (H.rwS b 120 8 (by omega))))
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (W b).mem :=
    fun b => by
      rw [hk.mem b]
      exact (fr.mem b).then64 _ (fun i hi => (H.frame 120 8 (by omega) i hi).1)
        ((H.tmem b).rwN (H.rwS b 120 8 (by omega)))
  have rk : ∀ b (i : BitVec 5), i = 29#5 ∨ i = 31#5 →
      (W b).regs.read i = (V b).regs.read i := by
    intro b i h
    refine hk.regs b i ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rcases h with rfl | rfl <;> decide
  refine ⟨⟨fun b => ⟨code_wrote (code_of_loaded (fr.il b)) (wVW b) (fun x hx => H.gwI b x hx.1),
      (hk.st b).trans (fr.good b).2.1, (hk.dit b).trans (fr.good b).2.2⟩,
    fun b => imageLoaded_wrote (fr.il b) (wVW b) (fun x hx => H.gwI b x hx.1),
    fun b => (hk.sp b).trans (fr.sp b),
    fun b => ((wrote_mono (H.tmem b) fun a h => Or.inl (by rw [H.sp b]; exact h)).trans
      (wrote_mono (fr.mem b) fun a h => H.gw b h)).trans (wrote_mono (wVW b) fun a h => h.1),
    fun b => (hk.os b).trans ((fr.os b).trans (H.tos b)),
    fun b => (hk.tp b).trans ((fr.tp b).trans (H.ttp b)),
    fun b i _ _ => by rw [hk.vregs b, fr.vregs b],
    by rw [hk.fpsr, hk.fpsr, fr.fpsr, fr.fpsr]; exact lfpsr,
    by rw [hk.excl, hk.excl, fr.excl, fr.excl]; exact lexcl,
    fun h => ?_,
    fun b => fsl_congr (fsl_of_gfr H fr b) (by omega) fs120
      (fun a ha => (wVW b).rd a (fun h => h.2 ha)),
    fun b => ?_, hk.x24⟩, wS⟩
  · show (W false).regs.read 31#5 = (W true).regs.read 31#5
    rw [rk false _ (Or.inr rfl), rk true _ (Or.inr rfl), fr.x31, fr.x31]
    exact lreg 31 (by rintro (h' | h'); exact h h'; exact absurd h'.1 (by decide))
  · rw [rk b _ (Or.inl rfl)]; exact fr.x29 b

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Cmp
/-!
# q791 generic `static_asm1`: the tag comparison (0x100480c → 0x1004820 / 0x1004860)

A copy of `Q791.OpenAsm1.cmpSeg` on `AGen`; the verdict hypothesis reads the key, nonce, AD,
ciphertext and tag at the static's entry `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem acmpSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s E : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (K N : BitVec 64) (Q : (Bool → State) → Prop) (T : Bool → State) (H : AHyp p s E b2 fs)
    (inp : BitVec 64) (n : Nat) (ad : BitVec 64) (adLen : Nat)
    (hT : AAtK p s E b2 fs K N inp n ad adLen T)
    (htl : p.tagLen ≤ 16) (htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48)
    (htns : ∀ a, InBuf (p.tag.1, p.tagLen) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a)
    (htrd : ∀ b a, InBuf (p.tag.1, p.tagLen) a → IsReadable (s b).mem a)
    (hok : ∀ b, (ChachaPolyBoringssl.aeadTag (readBytes (E b).mem K 32)
        (readBytes (E b).mem N 12) (readBytes (E b).mem ad adLen)
        (readBytes (E b).mem inp n)).take p.tagLen = readBytes (E b).mem p.tag.1 p.tagLen ↔
      p.ok = true)
    (hcont : ∀ U, AGen p s E b2 fs U → (∀ b, (U b).pc = if p.ok then 0x1004860#64 else 0x1004820#64) →
      Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have hG := hT.gen
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  -- ldr x1, [sp, #0x78]
  refine stepLdr 0x100480c#64 14348 .W64 .X64 1#5 (.Offset .sp 0x78#64)
    (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1) rfl rfl (by decide) (by decide) rfl
    hG.good hT.pc (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 120 8 (by omega)) (fun b => ?_) ?_
  · show ((T b).sp + 0x78#64, none) = _
    rw [hG.sp b]
  · simp only [ldVal, Mem.readSized]
    exact hT.o120 b
  -- add x0, sp, #0x280
  refine stepA 0x1004810#64 14352 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x24
  refine stepA 0x1004814#64 14356 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl CRYPTO_memcmp
  refine stepA 0x1004818#64 14360 (.bl 0x19d4#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x19d4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) (fun b => rfl) ?_
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have hGU : AGen p s E b2 fs (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) := by
    refine AGen.ofWrote H hG (fun b => Wrote.refl _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx24 := hG.x24
  refine areach_leaf (ChachaPolyCt.memcmpOk k hk)
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 640, p.tag.1, p.tagLen⟩⟩
    H hGU (fun _ => rfl) 0x100481c#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun U hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [cmpShape]; omega)⟩,
      by simp [cmpShape], by simp [cmpShape], by simp [cmpShape], fun i hi h => ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, trivial⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cmpShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 640
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e640]
      · show _ = p.tag.1
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · show _ = len64 p.tagLen
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hx24 b]; rfl
    · simp only [cmpShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl)
      · refine ⟨by show p.tagLen < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 640).toNat + p.tagLen ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
      · exact ⟨by show p.tagLen < 2 ^ 64; omega, by show p.tag.1.toNat + p.tagLen ≤ 2 ^ 64; omega⟩
    · simp only [cmpShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        exact isReadable_of_isRw ((hGU.mem b).isRw (H.stk b _ (H.frame 640 p.tagLen (by omega) i hi).1).1)
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (htrd b a ha)
    · simp [cmpShape]
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (T b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
      · intro h'
        exact htns a ha (H.sub (H.hsb (by rw [← hG.sp b]; exact h')))
    · simp [cmpShape]
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (T b).sp.toNat; rw [hG.sp b]; omega,
        by show (T b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (H.hsb ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx24, hx24]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [plainSecOut, Secrets.afterCall, callSec] using h')
  · rintro b c ⟨x, hx, -⟩
    simp [cmpShape] at hx
  · -- the comparison's result
    have hz : ∀ b, (retInt (U b) = 0#32) ↔ p.ok = true := by
      intro b
      rw [(hpost b).2, ← hok b]
      show readBytes (T b).mem _ p.tagLen = readBytes (T b).mem p.tag.1 p.tagLen ↔ _
      rw [hT.tagk b, ← readBytes_take _ _ htl, hT.tagv b]
    -- cbz w0
    refine stepA 0x100481c#64 14364 (.cbz .W32 false (.gpr 0#5) 0x44#64)
      (fun _ t => { t with pc := if p.ok then t.pc + 0x44#64 else t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_cbz32 _ _ _ rfl]
      have := hz b
      unfold retInt at this
      change (BitVec.setWidth 32 ((U b).regs.read 0#5) = 0#32) ↔ _ at this
      by_cases ho : p.ok = true
      · rw [if_pos (this.2 ho), if_pos ho]
      · rw [if_neg (fun h => ho (this.1 h)), if_neg ho]
    refine hcont _ (hGT.pcUpd _) (fun b => ?_)
    show (if p.ok then (U b).pc + 0x44#64 else (U b).pc + 4#64) = _
    rw [hpcT b]
    split <;> rfl

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Epi
/-!
# q791 generic `static_asm1`: the static's epilogue from 0x1004840 (`w0` kept)

```
0x1004840  mov  sp, x29
0x1004844  ldp  x20, x19, [sp, #80]
...
0x1004858  ldp  x29, x30, [sp], #96
0x100485c  ret
```
A copy of `Q791.GOpen.gepilogue` without its first instruction (`mov w0, wzr`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q791.OpenErr Q791.GOpen

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gepi1 {k : State → State} (s T0 T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hgT : Good T) (hpcT : ∀ b, (T b).pc = 0x1004840#64) (hspT : ∀ b, (T b).sp = sp3 b2)
    (hx29 : ∀ b, (T b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T0 b) b2 tl (T b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hspS : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, RA ((s b).regs.read 30#5))
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 120 < 2 ^ 64)
    (hQ : ∀ U, AFin T0 T b2 U → Reach k s U Q) :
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
  -- mov sp, x29
  refine stepA 0x1004840#64 14400 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1004844#64 14404 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T0 b).regs.read 20#5) (fun b => (T0 b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgT
    (fun b => by show (T b).pc + 4#64 = _; rw [hpcT b]; rfl) (hne _ (by decide) (by decide))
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
    fun _ => rfl, fun _ => rfl, fun _ => by dsimp only, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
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

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Ok
/-!
# q791 generic `static_asm1`: the tags agree, return 1 (0x1004860 → the static's return)

`mov w0, #1; b 0x1004840` and the static's epilogue (`gepi1`), then `StaticOut`: the callee-saved
registers of the static's entry `E` restored from the frame slots, the wrapper's frame untouched,
`w0 = 1 = boolInt p.ok`, low equivalence for `apiSecOut`, and `ApiAt` (only stack and output
bytes changed: `apiPost_quiet`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA ne_ra)

/-- The wrapper's frame at the static's return, from an `AGen` state's memory. -/
theorem frame_of_gen {p : ApiArgs} {s E U : Bool → State} {b2 : BitVec 64} {fs : Nat}
    (H : AHyp p s E b2 fs) {X : Bool → State} (hG : AGen p s E b2 fs X)
    (hm : ∀ b, (U b).mem = (X b).mem) (b : Bool) (a : BitVec 64)
    (ha : InRange (b2 + BitVec.ofNat 64 96) (fs - 96) a) :
    (U b).mem.read8 a = (E b).mem.read8 a ∧ (U b).mem.perm a = (E b).mem.perm a ∧
      (U b).mem.vmMeta a = (E b).mem.vmMeta a := by
  rw [hm b]
  exact ⟨(hG.slot b).fr a ha, ((hG.mem b).perm a).trans ((H.tmem b).perm a).symm,
    ((hG.mem b).vm a).trans ((H.tmem b).vm a).symm⟩

set_option maxHeartbeats 4000000 in
theorem afinS {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (K N R : BitVec 64) (C : StaticPre HInv EInv env p s E b2 fs K N R) (H : AHyp p s E b2 fs)
    (Q : (Bool → State) → Prop)
    (hcont : ∀ U, StaticOut HInv EInv env p s E b2 fs R U → Reach k s U Q)
    (U : Bool → State) (hG : AGen p s E b2 fs U) (hpc : ∀ b, (U b).pc = 0x1004860#64)
    (hok : p.ok = true) :
    Reach k s U Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hlo2 := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have hsp := H.sp
  have hlow' := H.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- mov w0, #1
  refine stepA 0x1004860#64 14432 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := 0x1004864#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide))
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; try rfl) ?_
  -- b 0x1004840
  refine stepA 0x1004864#64 14436 (.b 0xffffffffffffffdc#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffdc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_b _ _) ?_
  have eB : (0x1004864#64 : BitVec 64) + 0xffffffffffffffdc#64 = 0x1004840#64 := by decide
  refine reach_norm (fun b => { U b with
    regs := (U b).regs.write 0#5 ((0x0001#16).zeroExtend 64), pstate := (U b).pstate,
    pc := 0x1004840#64 }) (fun b => by dsimp only; rw [eB]) ?_
  have hGE : AGen p s E b2 fs (fun b => { U b with
      regs := (U b).regs.write 0#5 ((0x0001#16).zeroExtend 64), pstate := (U b).pstate,
      pc := 0x1004840#64 }) :=
    hG.regUpd _ _ _ (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  have hspS : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat := fun b => by rw [H.sp b, H.efs]; omega
  refine gepi1 s E _ p.stackLo b2 p.tagLen _ hGE.good (fun _ => rfl) hGE.sp hGE.x29
    (fun b => (hGE.slot b).sl)
    (fun b a ha => (hGE.mem b).isRw (H.stk b a ha).1) hspS (fun b => H.ra b) H.al (by omega)
    (by omega) (fun S' hFin => ?_)
  have hx0 : ∀ b, (S' b).regs.read 0#5 = 1#64 := fun b => by
    rw [hFin.lo b 0#5 (by decide)]; dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  refine hcont S' ⟨fun b => ⟨by rw [hFin.mem b]; exact (hGE.good b).1,
      by rw [hFin.st b]; exact (hGE.good b).2.1, by rw [hFin.dit b]; exact (hGE.good b).2.2⟩,
    fun b => by unfold ImageLoaded; rw [hFin.mem b]; exact hGE.il b,
    fun b => by rw [hFin.pc b]; exact C.x30 b,
    fun b => by rw [hFin.sp b, C.sp b],
    fun b i h1 h2 => hFin.hi b i h1 h2,
    fun b i h1 h2 => by rw [hFin.vregs b]; exact hGE.v8 b i h1 h2,
    fun b => ?_, frame_of_gen H hGE hFin.mem, ?_, ⟨([], p.Q), fun b V hm hos htp hret => ?_⟩⟩
  · unfold retInt boolInt
    rw [hok, show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, hx0 b]
    rfl
  · -- low equivalence at the return
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [hFin.sp, hFin.sp], by rw [hFin.pc, hFin.pc, C.x30, C.x30],
      by rw [hFin.tp, hFin.tp, hGE.tp, hGE.tp]; exact ltp,
      by rw [hFin.fpsr, hFin.fpsr]; exact hGE.fpsr,
      by rw [hFin.dit, hFin.dit, (hGE.good false).2.2, (hGE.good true).2.2],
      by rw [hFin.excl, hFin.excl]; exact hGE.excl,
      by rw [hFin.st, hFin.st, (hGE.good false).2.1, (hGE.good true).2.1],
      by rw [hFin.os, hFin.os, hGE.os, hGE.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0
        rw [hx0, hx0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
        with h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]; exact H.lregE i h.1 hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hFin.x31, hFin.x31]
        exact hGE.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hFin.vregs, hFin.vregs, hGE.v8 false i h8.1 h8.2, hGE.v8 true i h8.1 h8.2]
      exact H.lvloE i h8 hs
    · rw [hFin.mem, hFin.mem, (hGE.mem false).perm, (hGE.mem true).perm]; exact lperm a
    · rw [hFin.mem, hFin.mem, (hGE.mem false).vm, (hGE.mem true).vm]; exact lvm a
    · have hs : ¬ p.sec.mem a := fun h => ha (Or.inl h)
      have nGW : ∀ b, ¬ GW p (glueOpenShape p) (s b) a := by
        intro b
        rintro (h | ⟨x, hx, hin⟩)
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          have h' : stackBelow p.stackLo (s b).sp a := h
          rwa [hsp b, ← hsp false] at h'
        · rcases List.mem_append.mp hx with hx | hx
          · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
          · simp [glueOpenShape] at hx
      rw [hFin.mem, hFin.mem, (hGE.mem false).rd a (nGW false), (hGE.mem true).rd a (nGW true)]
      exact lmem a hs
  · have hq : Quiet (GW p (glueOpenShape p) (s b)) (s b) V :=
      ⟨fun a ha => by
        rw [hm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a, (hGE.mem b).rd a ha⟩,
       fun a _ => by rw [hm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a⟩,
       by rw [hos, hFin.os b]; exact hGE.os b, by rw [htp, hFin.tp b]; exact hGE.tp b⟩
    have hAP := apiPost_quiet hH hErr (C.api b) hq hret
    exact ⟨hAP.2, hAP.1, objKept_quiet hH (C.api b) (C.glue b).1 hq⟩

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.OpenAsm1Bad
/-!
# q791 `open_asm1_chacha`: the tags differ, `ERR_put_error` and return 0 (0x1004820 → return)

`nop; adr x3; mov w0, #30; mov w1, wzr; mov w2, #101; mov w4, #328; bl ERR_put_error`, then the
error epilogue (`OpenErr.epilogue`, `w0 = 0`). The put is called with the secrets `secB`: the
caller's, `x5`–`x29`, the low halves of `v0`–`v7`, `v16`–`v31`, the high halves, the flags, and
the bytes the method may have written (stack below its entry `sp`, the outputs).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.OpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1
open Q791.OpenErr (RA ne_ra)

theorem returnSites_put_mem' : (0x100483c#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

end Q791.OpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenAsm1Bad
/-!
# q791 generic `static_asm1`: the tags differ, `ERR_put_error` and return 0

`nop; adr x3; mov w0, #30; mov w1, wzr; mov w2, #101; mov w4, #328; bl ERR_put_error` (a copy of
`Q791.OpenAsm1.finF` up to the put, with the secrets `secB p (b2 + fs)`), then the static's
error epilogue (`Q791.GOpen.gepilogue`, `w0 = 0`) and `StaticOut` (as in `Q791.GOpen.static_err`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenAsm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1
open Q791.OpenErr (RA ne_ra)

set_option maxHeartbeats 4000000 in
theorem afinF {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (K N R : BitVec 64) (C : StaticPre HInv EInv env p s E b2 fs K N R) (H : AHyp p s E b2 fs)
    (Q : (Bool → State) → Prop)
    (hcont : ∀ U, StaticOut HInv EInv env p s E b2 fs R U → Reach k s U Q)
    (h30 : ¬ p.sec.regs 30)
    (hreg7 : ∀ i : BitVec 5, i.toNat < 7 → ¬ p.sec.regs i)
    (hstkO : ∀ (b : Bool) a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a → env.others a)
    (U0 : Bool → State) (hG : AGen p s E b2 fs U0) (hpc : ∀ b, (U0 b).pc = 0x1004820#64)
    (hok : p.ok = false) :
    Reach k s U0 Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hlo2 := H.lo
  have h48' := H.h48
  have fs120 := H.fs120
  have h48 : b2.toNat + fs < 2 ^ 64 := by omega
  have hsp := H.sp
  have hal := H.al
  have hra := H.ra
  have hE := H.env
  have hlow' := H.low
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- nop
  refine stepA 0x1004820#64 14368 (.nop)
    (fun _ t => { t with pc := 0x1004824#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide)) (fun b => by rw [exec_nop, hpc b]; try rfl) ?_
  refine stepA 0x1004824#64 14372 (.adr false (.gpr 3#5) 0xffffffffffffbaa2#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffbaa2#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1004828#64 14376 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x100482c#64 14380 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x1004830#64 14384 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x65#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x65#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004834#64 14388 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x148#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x148#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004838#64 14392 (.bl 0x700#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x700#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { U0 b with
    regs := (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)),
    pstate := (U0 b).pstate,
    pc := 0x1004838#64 + 0x700#64 }) (fun b => rfl) ?_
  have hGU := hG.regUpd (fun b => (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)))
    (fun b => (U0 b).pstate) (fun _ => 0x1004838#64 + 0x700#64)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  generalize hUdef : (fun b => { U0 b with
    regs := (((((((U0 b).regs.write 3#5 (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64)),
    pstate := (U0 b).pstate,
    pc := 0x1004838#64 + 0x700#64 } : Bool → State) = U at hGU ⊢
  have hUpc : ∀ b, (U b).pc = errPutAddr := fun b => by rw [← hUdef]; rfl
  have hUr : ∀ b (i : BitVec 5), (U b).regs.read i = ((((((((U0 b).regs.write 3#5
      (0x1004824#64 + 0xffffffffffffbaa2#64)).write 0#5
      ((0x001e#16).zeroExtend 64)).write 1#5 0#64).write 2#5 ((0x65#16).zeroExtend 64)).write 4#5
      ((0x148#16).zeroExtend 64)).write 30#5 (0x1004838#64 + 4#64))).read i := fun b i => by
    rw [← hUdef]
  have hx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 30 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx1 : ∀ b, (U b).regs.read 1#5 = 0#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 101 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx3 : ∀ b, (U b).regs.read 3#5 = 0x10002c6#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx4 : ∀ b, (U b).regs.read 4#5 = BitVec.ofNat 64 328 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx30 : ∀ b, (U b).regs.read 30#5 = 0x100483c#64 := fun b => by
    rw [hUr]; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  -- the call to `ERR_put_error`
  have f3 := H.f3
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hGU.sp b, hsp b, toNat_add_of _ _ h48]; omega
  have hq1 : ∀ b, Quiet (GW p (glueOpenShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hGU.mem b).perm a, (hGU.mem b).vm a, (hGU.mem b).rd a ha⟩,
     fun a _ => ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩, hGU.os b, hGU.tp b⟩
  have hsec' : ∀ b a, (secB p (b2 + BitVec.ofNat 64 fs)).mem a →
      p.sec.mem a ∨ GW p (glueOpenShape p) (s b) a := by
    rintro b a (h | h | ⟨x, hx, hin⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
    · exact Or.inr (Or.inr ⟨x, List.mem_append_left _ hx, hin⟩)
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secB p (b2 + BitVec.ofNat 64 fs)).regs i := by
    rintro i hi (h | h)
    · exact hreg7 i (by omega) h
    · omega
  have h30' : ¬ (secB p (b2 + BitVec.ofNat 64 fs)).regs 30 := by
    rintro (h | h)
    · exact h30 h
    · exact absurd h.2 (by decide)
  have hgwS : ∀ b a, GW p (glueOpenShape p) (s b) a ↔ GW p (glueOpenShape p) (s false) a := by
    intro b a
    unfold GW
    rw [hsp b, hsp false]
  refine reach_call (hErr.put env)
    (putArgs p (secB p (b2 + BitVec.ofNat 64 fs)) 30 (101 % 2 ^ 32))
    hUpc (fun b => (hGU.good b).2.1) hGU.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N' hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hUpc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hx30 b] at h
      exact absurd h (by decide)
    · rw [(hGU.good b).2.1] at h; cases h
    · rw [(hGU.good b).2.1] at h; cases h
  · refine ⟨hGU.envOk H b, (hGU.good b).2.2, ?_, ?_, errCallPre_of hH hErr (C.api b) rfl (hq1 b)
      (hspU' b) ?_ (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide),
      Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hGU.sp b]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hx30 b]; exact returnSites_put_mem'
    · rw [hGU.sp b]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hx0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hx2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hGU.sp, hGU.sp], by rw [hUpc, hUpc],
      by rw [hGU.tp, hGU.tp]; exact ltp, hGU.fpsr,
      by rw [(hGU.good false).2.2, (hGU.good true).2.2], hGU.excl,
      by rw [(hGU.good false).2.1, (hGU.good true).2.1], by rw [hGU.os, hGU.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 4 ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 29) ∨ i.toNat = 30 ∨
          i.toNat = 31) with h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hx0, hx0]
        · rw [hx1, hx1]
        · rw [hx2, hx2]
        · rw [hx3, hx3]
        · rw [hx4, hx4]
      · exact absurd (Or.inr h) hi
      · have : i = 30#5 := by bv_omega
        subst this; rw [hx30, hx30]
      · have : i = 31#5 := by bv_omega
        subst this; exact hGU.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hGU.v8 false i h8.1 h8.2, hGU.v8 true i h8.1 h8.2]
      exact H.lvloE i h8 hs
    · rw [(hGU.mem false).perm, (hGU.mem true).perm]; exact lperm a
    · rw [(hGU.mem false).vm, (hGU.mem true).vm]; exact lvm a
    · have nGW : ∀ b, ¬ GW p (glueOpenShape p) (s b) a := by
        intro b
        rintro (h | ⟨x, hx, hin⟩)
        · exact ha (Or.inr (Or.inl (by rw [← hsp b]; exact h)))
        · rcases List.mem_append.mp hx with hx | hx
          · exact ha (Or.inr (Or.inr ⟨x, hx, hin⟩))
          · simp [glueOpenShape] at hx
      rw [(hGU.mem false).rd a (nGW false), (hGU.mem true).rd a (nGW true)]
      exact lmem a (fun h => ha (Or.inl h))
  · intro b
    rw [hGU.sp b, hsp b, toNat_add_of _ _ h48]; omega
  -- after the put: the static's epilogue
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (C.api false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (C.api false).1).2
  have notfp : ∀ b a, InRange b2 fs a → ¬ HeapCallFp env p.L p.stackLo (U b)
      (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
      unfold InRange at ha; unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    have hni := (H.stkF b a hst).2
    have hoth := hstkO b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; rw [hGU.sp b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  have permT : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a →
      (T b).mem.perm a = (U b).mem.perm a ∧ (T b).mem.vmMeta a = (U b).mem.vmMeta a :=
    fun b a ha => (hpost b).1.2.2.1 a (Or.inl (hstkO b a ha))
  have fslT : ∀ b, FSl (E b) b2 fs p.tagLen (T b).mem := fun b =>
    fsl_congr (hGU.slot b) h48 fs120 (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2)
  refine gepilogue s E T p.stackLo b2 p.tagLen Q
    (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1, (hGU.good b).2.2]⟩)
    (fun b => by rw [(habi b).2.1]; exact hx30 b) (fun b => by rw [(habi b).2.2.1]; exact hGU.sp b)
    (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hGU.x29 b)
    (fun b => (fslT b).sl)
    (fun b a ha => isRw_congr (permT b a (H.sub ha)) ((hGU.mem b).isRw (H.stk b a ha).1))
    (fun b => by rw [hsp b, H.efs]; omega) (fun b => hra b) hal (by omega) (by omega)
    (fun U' hFin => ?_)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  have hq2 : ∀ b (V : State), V.mem = (U' b).mem → V.os = (U' b).os →
      V.tpidrEl0 = (U' b).tpidrEl0 → Quiet (GW p (glueOpenShape p) (s b)) (T b) V :=
    fun b V hm hos htp =>
      ⟨fun a _ => by rw [hm, hFin.mem b]; exact ⟨rfl, rfl, rfl⟩,
       fun a _ => by rw [hm, hFin.mem b]; exact ⟨rfl, rfl⟩,
       by rw [hos, hFin.os b], by rw [htp, hFin.tp b]⟩
  refine hcont U' ⟨fun b => ⟨by rw [hFin.mem b]; exact code_of_loaded (hilT b),
      by rw [hFin.st b]; exact (habi b).1,
      by rw [hFin.dit b, (hpT b).2.1]; exact (hGU.good b).2.2⟩,
    fun b => by unfold ImageLoaded; rw [hFin.mem b]; exact hilT b,
    fun b => by rw [hFin.pc b]; exact C.x30 b,
    fun b => by rw [hFin.sp b, C.sp b],
    fun b i h1 h2 => hFin.hi b i h1 h2,
    fun b i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2]; exact hGU.v8 b i h1 h2,
    fun b => ?_, fun b a ha => ?_, ?_, ⟨(N', errPush p.Q (errPack 30 (101 % 2 ^ 32))),
      fun b V hm hos htp hret => ?_⟩⟩
  · rw [hok]
    unfold retInt boolInt
    rw [show (U' b).regs.read 0 = (U' b).regs.read 0#5 from rfl, hFin.x0 b]
    rfl
  · have hsa : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
      have := H.e96; have := H.efs
      unfold InRange at ha; unfold stackBelow; omega
    rw [hFin.mem b]
    exact ⟨(fslT b).fr a ha, (permT b a hsa).1.trans (((hGU.mem b).perm a).trans
      ((H.tmem b).perm a).symm), (permT b a hsa).2.trans (((hGU.mem b).vm a).trans
      ((H.tmem b).vm a).symm)⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp],
      by rw [hFin.pc, hFin.pc, C.x30, C.x30], by rw [hFin.tp, hFin.tp]; exact ttp,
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
      · rw [hFin.hi false i h.1 h.2, hFin.hi true i h.1 h.2]; exact H.lregE i h.1 hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hFin.x31, hFin.x31]
        exact treg _ (by
          rintro ((h | h) | h)
          · exact hs h
          · exact absurd h.2 (by decide)
          · exact absurd h.1 (by decide))
    · rw [hFin.vregs, hFin.vregs]
      refine tvlo i ?_
      rintro ((h | h) | h)
      · exact hi (Or.inl h)
      · exact hi (Or.inr h)
      · exact hi (Or.inr h)
    · rw [hFin.mem, hFin.mem]; exact tperm a
    · rw [hFin.mem, hFin.mem]; exact tvm a
    · rw [hFin.mem, hFin.mem]
      refine tmem a ?_
      rintro (((h | h | ⟨x, hx, hin⟩) | h))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp false]; exact h))))
      · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U false).sp a := h
        unfold stackBelow at h' ⊢
        have := hspU' false
        omega
  · obtain ⟨hAP, hOK, hEK⟩ := apiPost_put hH hErr (C.api b) (hq1 b) (hspU' b) (hpost b)
      (hpT b).1 (hq2 b V hm hos htp) hret
    exact ⟨hEK, hAP, hOK (C.glue b).1⟩

end Q791.GOpenAsm1
end

section
-- module Solutions.Q806S.Q791.GOpenCBase
/-!
# q791 generic `static_c`: the C fallback of the static, the invariant

A generic (wrapper-parametric) copy of `Q791.OpenC`'s `CG` and frame lemmas: the frame slots and
the wrapper's frame are `E`'s (`FSl`), the `v8`–`v15` low halves are `E`'s, the region of the
static's own stores is `AGA` (`GW ∧ ¬ InRange b2 fs`), the static's stack lies below `b2 + 96`.
The control-flow graph of the C path (from `Q791.OpenC`):

## The control-flow graph (0x10043fc-0x1004874)

```
10043fc  key:   v0 = 0; x8 = key; x22 = n_iov; x23 = iovAt; [sp+104] = key, [sp+112] = nonce;
                [sp+0x300..0x320) = 0; CRYPTO_chacha_20(sp+0x300, sp+0x300, 32, key, nonce, 0)
1004430         CRYPTO_poly1305_init(sp+0x80, sp+0x300)
100443c  AD:    cbz x20 -> 1004490 (x21 = 0); else for each AD chunk: update(in, len), x21 += len;
1004468         if x21 % 16: update(padding, 16 - x21 % 16)
1004488         cbnz x22 -> 1004498 else 10044c4;  1004490: x21 = 0; cbz x22 -> 10044c4
1004498  scan:  from the last iovec backwards, the last one with a nonzero length (x8 = -index);
                all lengths zero -> 10044c4
10044c4  empty: update(0, 0); CRYPTO_chacha_20(0, 0, 0, key, nonce, 1); x22 = 0; b 10047f8
10044f4  first: x22, x25 = out0, in0; [sp+96] = len0; x8 == 0 (only iovec 0 nonempty) -> 10047c0
1004504         [sp+56] = x24; x24 = 0; x9 = L; x26 = iovAt + 24; w23 = 1; b 1004530
100451c  after a 64-byte bounce: x23, x24 = [sp+64], [sp+72]; x22 = [sp+80]; x9 = x20; x26 = x19;
                cbz x20 -> 1004868
1004530  head:  x27 = [sp+96] (left in the current iovec); full blocks: update(x25, len & ~63),
                CRYPTO_chacha_20(x19, x25, len & ~63, key, nonce, w23); x28 = out + done
100458c         x27 = left % 64; cbz x27 -> 100465c (next iovec: -> 1004524)
1004598  gather: bytes of the current and following iovecs into the bounce buffer sp+0x300, the fill
                byte at [sp+832]; no more iovecs -> 1004720; the bounce filled (64) -> 100467c
100467c  bounce: update(sp+0x300, 64); CRYPTO_chacha_20(sp+0x2c0, sp+0x300, 64, ..., w23);
10046d8  scatter: memmove the 64 bytes back to the iovecs' outputs -> 100451c
1004720  last bounce (fill <= 64): update, chacha, scatter (1004770) -> 10047b8: x24 = [sp+56]
10047c0  single: x19 = 0; w23 = 1;  1004868: x19 = x24, x24 = [sp+56]
10047c8  final: update(x25, [sp+96]); CRYPTO_chacha_20(x22, x25, [sp+96], key, nonce, w23);
                x22 = total
10047f8  calc_tag_post(sp+0x80, sp+0x280, x22, x21)
100480c  CRYPTO_memcmp(sp+0x280, tag, tag_len): return 1, or ERR_put_error and return 0
1004874  abort (unreachable: the fill never exceeds 64, the scatter never runs out of iovecs)
```

`CG p s E b2 fs X`: `AGen` without `x24` (the multi-iovec loop uses it, then restores it from
`[sp+56]`), and the frame lemmas of `AHyp` for the whole 864-byte frame below the saved registers.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}

theorem _root_.Q791.GOpenAsm1.AGen.toC {X : Bool → State} (h : AGen p s E b2 fs X) : CG p s E b2 fs X :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.x29⟩

theorem CG.toA {X : Bool → State} (h : CG p s E b2 fs X)
    (h24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen) : AGen p s E b2 fs X :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.x29, h24⟩

/-- The static's stack is writable at the static's entry. -/
theorem _root_.Q791.GOpenAsm1.AHyp.stkE (H : AHyp p s E b2 fs) (b : Bool) (a : BitVec 64)
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : IsRw (E b).mem a ∧ ¬ InImage a :=
  ⟨(H.tmem b).isRw (H.stk b a h).1, (H.stk b a h).2⟩

/-! ## The frame `[sp3, sp3 + 864)` -/

theorem fr_toNat (H : AHyp p s E b2 fs) (o : Nat) (h : o < 864) :
    (sp3 b2 + BitVec.ofNat 64 o).toNat = (sp3 b2).toNat + o := by
  have := H.f3
  have := H.lo
  have := H.h48
  have := H.fs120
  exact toNat_add_of _ _ (by omega)

theorem fr_lowS (H : AHyp p s E b2 fs) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 864) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a ∧ ¬ InRange b2 fs a := by
  have := H.f3
  have := H.lo
  have := H.h48
  have := H.fs120
  unfold stackBelow InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem fr_frame (H : AHyp p s E b2 fs) (o n : Nat) (h : o + n ≤ 864) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 fs (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  have := H.fs120
  apply fr_lowS H
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

theorem fr_inA (H : AHyp p s E b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 864) :
    InSet (AGA p s b2 fs b) (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  ⟨H.gw b (fr_frame H o n h i hi).1, (fr_frame H o n h i hi).2⟩

theorem fr_rwS (H : AHyp p s E b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 864) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (fr_frame H o n h i hi).1).1

theorem fr_nin (H : AHyp p s E b2 fs) {o i o' n : Nat} (hoi : o + i < 864) (ho' : o' < 864)
    (h : o + i < o' ∨ o' + n ≤ o + i) :
    ¬ InRange (sp3 b2 + BitVec.ofNat 64 o') n (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [nfk, fr_toNat H _ hoi, fr_toNat H _ ho']
  omega

theorem fr_nsb (H : AHyp p s E b2 fs) {o i : Nat} (hoi : o + i < 864) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold stackBelow
  rw [nfk, fr_toNat H _ hoi]
  omega

theorem fr_inBuf (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 864) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) :
    ∃ i, i < n ∧ a = sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  have := H.f3
  have := H.lo
  have := H.h48
  have := H.fs120
  unfold InBuf InRange at ha
  by_cases hn : n = 0
  · subst hn; dsimp only at ha; omega
  rw [fr_toNat H o (by omega)] at ha
  refine ⟨a.toNat - ((sp3 b2).toNat + o), by dsimp only at ha; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [nfk, fr_toNat H _ (by dsimp only at ha; omega)]
  dsimp only at ha
  omega

theorem fr_inR (H : AHyp p s E b2 fs) {o' n o m : Nat} (h1 : o' ≤ o) (h2 : o + m ≤ o' + n)
    (h3 : o' + n ≤ 864) :
    InSet (InRange (sp3 b2 + BitVec.ofNat 64 o') n) (sp3 b2 + BitVec.ofNat 64 o) m := by
  intro i hi
  unfold InRange
  rw [nfk, fr_toNat H _ (by omega), fr_toNat H _ (by omega)]
  omega

/-- Stack below `sp3` lies in the stack below the method's entry `sp`. -/
theorem fr_sb (H : AHyp p s E b2 fs) {a : BitVec 64} (h : stackBelow p.stackLo (sp3 b2) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  have := H.f3
  have := H.lo
  have := H.h48
  have := H.fs120
  unfold stackBelow at h ⊢
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem fr_sbR (H : AHyp p s E b2 fs) {a : BitVec 64} (h : stackBelow p.stackLo (sp3 b2) a) :
    ¬ InRange b2 fs a := by
  have := H.f3
  unfold stackBelow at h
  unfold InRange
  omega

/-! ## `CG` -/

theorem CG.envOk {U : Bool → State} (H : AHyp p s E b2 fs) (hG : CG p s E b2 fs U) (b : Bool) :
    EnvOk (U b) :=
  (hG.mem b).envOk (H.gwI b) (hG.tp b) (H.env b)

theorem CG.ofWrote {U X : Bool → State} (H : AHyp p s E b2 fs) (hG : CG p s E b2 fs X)
    (w : ∀ b, Wrote (AGA p s b2 fs b) (X b).mem (U b).mem)
    (hst : ∀ b, (U b).status = (X b).status) (hdit : ∀ b, (U b).dit = (X b).dit)
    (hsp : ∀ b, (U b).sp = (X b).sp) (hos : ∀ b, (U b).os = (X b).os)
    (htp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((X b).vregs.read i).extractLsb' 0 64)
    (hfpsr : ∀ b, (U b).fpsr = (X b).fpsr) (hexcl : ∀ b, (U b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5) : CG p s E b2 fs U := by
  have h48 := H.h48
  have fs120 := H.fs120
  refine ⟨fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1),
      (hst b).trans (hG.good b).2.1, (hdit b).trans (hG.good b).2.2⟩,
    fun b => imageLoaded_wrote (hG.il b) (w b) (fun x hx => H.gwI b x hx.1),
    fun b => (hsp b).trans (hG.sp b), fun b => (hG.mem b).trans (Wrote.mono (w b) fun a h => h.1),
    fun b => (hos b).trans (hG.os b), fun b => (htp b).trans (hG.tp b),
    fun b i h1 h2 => (hv8 b i h1 h2).trans (hG.v8 b i h1 h2),
    by rw [hfpsr, hfpsr]; exact hG.fpsr, by rw [hexcl, hexcl]; exact hG.excl,
    fun h => by rw [h31, h31]; exact hG.x31 h,
    fun b => fsl_congr (hG.slot b) (by omega) H.fs120 (fun a ha => (w b).rd a (fun h => h.2 ha)),
    fun b => (h29 b).trans (hG.x29 b)⟩

theorem CG.pcUpd {T : Bool → State}
    (h : CG p s E b2 fs T) (f : Bool → BitVec 64) : CG p s E b2 fs (fun b => { T b with pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.x29⟩

theorem CG.regUpd {T : Bool → State}
    (h : CG p s E b2 fs T) (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5) :
    CG p s E b2 fs (fun b => { T b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, fun b => (h29 b).trans (h.x29 b)⟩

/-- Same as `CG.regUpd`, without the flags. -/
theorem CG.regUpd' {T : Bool → State}
    (h : CG p s E b2 fs T) (R : Bool → RegFile) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5) :
    CG p s E b2 fs (fun b => { T b with regs := R b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, fun b => (h29 b).trans (h.x29 b)⟩

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- A leaf call from a `CG` state, in lockstep (`oreach_leaf` without `x24`). -/
theorem creach_leaf {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (a : PlainArgs α)
    (H : AHyp p s E b2 fs) {U : Bool → State} (hG : CG p s E b2 fs U) (hpcU : ∀ b, (U b).pc = entry)
    (ret : BitVec 64) (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites entry)
    (hne : entry ≠ ret) (hlo : a.stackLo = p.stackLo)
    (hpre : ∀ b, PlainPre a.sec a.stackLo (sh a) (U b) ∧ pre a (U b))
    (hlow : LowEq a.sec (U false) (U true))
    (h31 : ¬ p.sec.regs 31 → ¬ (secOut a (U false)).regs 31)
    (hfp : ∀ b c, PlainOut (sh a) c → GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 fs c)
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = ret) →
      (∀ b, PlainPost a.stackLo (sh a) (U b) (T b) ∧ post a (U b) (T b)) → Reach k s T Q) :
    Reach k s U Q := by
  have f3 := H.f3
  have hlo2 := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hG.sp b, H.sp b, toNat_add_of _ _ (by omega)]; omega
  have hfp' : ∀ b c, (PlainOut (sh a) c ∨ stackBelow a.stackLo (U b).sp c) →
      GW p (glueOpenShape p) (s b) c ∧ ¬ InRange b2 fs c := by
    intro b c h
    rcases h with h | h
    · exact hfp b c h
    · rw [hlo, hG.sp b] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨H.gw b (H.lowS h1 (by omega)).1, (H.lowS h1 (by omega)).2⟩
  refine reach_call hc a hpcU (fun b => (hG.good b).2.1) hG.il (fun b => ?_) (fun b => ?_) hlow
    hspU (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpcU b, hx30 b] at h; exact hne h
    · rw [(hG.good b).2.1] at h; cases h
    · rw [(hG.good b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hG.good b).2.2, ?_, by rw [hx30 b]; exact hret, hpre b⟩
    rw [hG.sp b]; omega
  have hlT' : LowEq (secOut a (U false)) (T false) (T true) := hlT
  obtain ⟨treg, _, _, _, _, _, _, _, _, _, tfpsr, _, texcl, _, _⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (hpp b).1.1, (hpT b).2.1.trans (hG.good b).2.2⟩,
    hilT, fun b => ((hpp b).1.2.2.1).trans (hG.sp b), fun b => ?_,
    fun b => (hpp b).2.2.2.1.trans (hG.os b), fun b => (hpp b).2.2.2.2.1.trans (hG.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hG.v8 b i h1 h2), tfpsr, texcl,
    fun h => treg 31 (h31 h), fun b => ?_,
    fun b => ((hpp b).1.2.2.2.1 29#5 (by decide) (by decide)).trans (hG.x29 b)⟩
    (fun b => by rw [(hpp b).1.2.1, hx30 b]) (fun b => (hpT b).2.2)
  · refine ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hG.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hG.mem b).vm x), fun x hx => ?_⟩
    exact ((hpp b).2.1 x (fun h => hx (hfp' b x h).1)).2.2.trans ((hG.mem b).rd x hx)
  · exact fsl_congr (hG.slot b) (by omega) H.fs120
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp' b x h).2 hx)).2.2)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCCall
/-!
# q791 `open_c_chacha`: a `bl` to a leaf function, in lockstep

`leafC`: from a `CG` state at a `bl` (the arguments in place, the first `nregs` argument registers
equal in both runs), both runs return to the next instruction; memory changes only in the call's
outputs and the stack below `sp3`, permissions are kept, `x19`-`x29` are kept. The leaf contracts
are taken with every memory byte, every other register, the flags and the SIMD registers secret
(`callSec`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem leafC {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (nr : Nat) (arg : α)
    (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (off : BitVec 64)
    (hdec : decode (word o) = some (.bl off)) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hm : ¬ InMain pcv)
    (hent : pcv + off = entry) (hret : pcv + 4#64 ∈ returnSites entry)
    (hne0 : pcv ≠ 0x1005a50#64) (hne0' : pcv ≠ 0x1005cb0#64) (hne1 : entry ≠ pcv + 4#64)
    (hpc : ∀ b, (Y b).pc = pcv)
    (hsh : ∀ a : PlainArgs α, a.arg = arg → (sh a).nregs = nr)
    (hlen : (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).args.length ≤ nr)
    (hnr : nr ≤ 6)
    (hneed : (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).need ≤ 2048)
    (hargs : ∀ b (i : Nat) (h : i < (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).args.length),
      (Y b).regs.read (BitVec.ofNat 5 i) =
        (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).args[i]'h)
    (hpub : ∀ i : BitVec 5, i.toNat < nr → (Y false).regs.read i = (Y true).regs.read i)
    (hb : ∀ x ∈ (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).ins ++
      (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).outs,
      x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64)
    (hrd : ∀ b, ∀ x ∈ (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).ins,
      ∀ a, InBuf x a → IsReadable (Y b).mem a)
    (hrw : ∀ b, ∀ x ∈ (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).outs,
      ∀ a, InBuf x a → IsRw (Y b).mem a)
    (hns : ∀ x ∈ (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).ins ++
      (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩).outs,
      ∀ a, InBuf x a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hgw : ∀ b c, PlainOut (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩) c →
      AGA p s b2 fs b c)
    (hpre : ∀ b, pre ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩
      (blS (Y b) (pcv + 4#64) entry))
    (h31 : ¬ p.sec.regs 31 → ∀ t,
      ¬ (secOut ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩ t).regs 31)
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b, After (sh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩) p.stackLo (sp3 b2)
        (Y b) (T b)) →
      (∀ b, post ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩
        (blS (Y b) (pcv + 4#64) entry) (T b)) →
      Reach k s T Q) :
    Reach k s Y Q := by
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  refine stepA pcv o (.bl off)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + off })
    hdec ha ho h4 (by intro h; cases h) rfl (fun _ _ => rfl) hG.good hpc
    (fun b => ne_ra (H.ra b) hne0 hne0') (fun b => exec_bl _ _) ?_ hm
  refine reach_norm (fun b => blS (Y b) (pcv + 4#64) entry)
    (fun b => by unfold blS; rw [hpc b, hent]) ?_
  have hGU : CG p s E b2 fs (fun b => blS (Y b) (pcv + 4#64) entry) :=
    hG.regUpd' (fun b => (Y b).regs.write 30#5 (pcv + 4#64)) (fun _ => entry)
      (fun b => rd_ne _ _ _ _ (by decide)) (fun b => rd_ne _ _ _ _ (by decide))
  have hreg : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((Y b).regs.write 30#5 (pcv + 4#64)).read i = (Y b).regs.read i :=
    fun b i h => rd_ne _ _ _ _ h
  have hsb : ∀ b a, stackBelow p.stackLo (blS (Y b) (pcv + 4#64) entry).sp a →
      stackBelow p.stackLo (sp3 b2) a :=
    fun b a h => by rw [show (blS (Y b) (pcv + 4#64) entry).sp = (Y b).sp from rfl, hG.sp b] at h; exact h
  have hsp3 : (sp3 b2).toNat < (b2 + BitVec.ofNat 64 96).toNat := by
    rw [toNat_add_of _ _ (by omega)]; omega
  refine creach_leaf hc ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩ H hGU
    (fun _ => rfl) (pcv + 4#64) (fun b => rd_same _ _ _) hret hne1 rfl (fun b => ?_) ?_
    (fun h => h31 h _) (fun b c hc => hgw b c hc) (fun T hGT hpcT hpost => ?_)
  · have hnr' := hsh ⟨callSec p (prN nr) (fun _ => False), p.stackLo, arg⟩ rfl
    refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by omega)⟩, by omega, by omega, by omega,
      fun i hi h => ?_, ?_, hb, fun x hx a ha => hrd b x hx a ha, fun x hx a ha => hrw b x hx a ha,
      fun x hx a ha h => hns x hx a ha (hsb b a h), fun x hx a ha hf => ?_, ?_⟩, hpre b⟩
    · show ((Y b).regs.write 30#5 _).read _ = _
      rw [hreg b _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
      exact hargs b i hi
    · rw [hnr'] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi; omega
      · exact h (Or.inl hi)
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · exact H.gwI b a (hgw b a ⟨_, hx, ha⟩).1 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + _ ≤ (Y b).sp.toNat; rw [hG.sp b]; omega,
        by show (Y b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := hsb b a ha
      have hS := H.stk b a (fr_sb H ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
  · refine lowEq_callSec (prN nr) (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · show ((Y false).regs.write 30#5 _).read i = ((Y true).regs.write 30#5 _).read i
      have : i ≠ 30#5 := by rintro rfl; simp at hi; omega
      rw [hreg false _ this, hreg true _ this]
      exact hpub i hi
    · show ((Y false).regs.write 30#5 _).read 30#5 = ((Y true).regs.write 30#5 _).read 30#5
      rw [rd_same, rd_same]
  · refine hcont T hGT hpcT (fun b => ⟨fun i h1 h2 => ?_, fun a h1 h2 => ?_, fun a => ?_⟩)
      (fun b => (hpost b).2)
    · rw [(hpost b).1.1.2.2.2.1 i h1 h2]
      exact hreg b i (by rintro rfl; simp at h2)
    · refine ((hpost b).1.2.1 a ?_).2.2
      rintro (h | hs)
      · exact h1 h
      · exact h2 (hsb b a hs)
    · exact (hpost b).1.2.2.1 a trivial

end

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_chacha_20` (0x1004c0c). -/
theorem chC (hk : KernelOk k) (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o chacha20Addr) (hpc : ∀ b, (Y b).pc = pcv)
    (out inp key nonce c5 : BitVec 64) (n : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = out) (hx1 : ∀ b, (Y b).regs.read 1#5 = inp)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n) (hx3 : ∀ b, (Y b).regs.read 3#5 = key)
    (hx4 : ∀ b, (Y b).regs.read 4#5 = nonce) (hx5 : ∀ b, (Y b).regs.read 5#5 = c5)
    (hb : ∀ x ∈ [(inp, n), (key, 32), (nonce, 12), (out, n)], x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64)
    (hns : ∀ x ∈ [(inp, n), (key, 32), (nonce, 12), (out, n)], ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (sp3 b2) a)
    (hrd : ∀ b, ∀ x ∈ [(inp, n), (key, 32), (nonce, 12)], ∀ a, InBuf x a → IsReadable (Y b).mem a)
    (hrw : ∀ b a, InBuf (out, n) a → IsRw (Y b).mem a)
    (hgw : ∀ b a, InBuf (out, n) a → AGA p s b2 fs b a)
    (hsd : SameOrDisjoint (out, n) (inp, n))
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b a, ¬ InBuf (out, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (T b).mem.read8 a = (Y b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (Y b).mem.perm a ∧ (T b).mem.vmMeta a = (Y b).mem.vmMeta a) →
      (∀ b, BufDisjoint (out, n) (key, 32) → BufDisjoint (out, n) (nonce, 12) →
        readBytes (T b).mem out n = chOut ⟨out, inp, n, key, nonce, c5.setWidth 32⟩ nonce (Y b)) →
      Reach k s T Q) :
    Reach k s Y Q := by
  obtain ⟨off, hdec, hent⟩ := hbl.dec
  refine leafC (ChachaPolyCt.chachaOk k hk).chacha20 6 ⟨out, inp, n, key, nonce, c5.setWidth 32⟩
    H Y hG pcv o off hdec hbl.ha hbl.ho hbl.h4 hbl.hm hent hbl.ret hbl.ne0 hbl.ne0' hbl.ne1 hpc
    (fun _ _ => rfl) (by simp [chShape]) (by decide) (by simp [chShape])
    (fun b i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ (fun b => ⟨?_, hsd⟩) ?_
    (fun T hGT hpcT hA hp => hcont T hGT hpcT (fun b => (hA b).regs)
      (fun b a h1 h2 => (hA b).mem a (fun ⟨x, hx, hc⟩ => by
        simp only [chShape, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact h1 hc) h2) (fun b => (hA b).perm) (fun b => hp b))
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp [chShape] at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
    · exact hx3 b
    · exact hx4 b
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
    · rw [hx3, hx3]
    · rw [hx4, hx4]
    · rw [hx5, hx5]
  · simp only [chShape, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro x (rfl | rfl | rfl | rfl)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · intro b
    simp only [chShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) a ha
    · exact hrd b _ (by simp) a ha
    · exact hrd b _ (by simp) a ha
    · exact hrd b _ (by simp) a ha
  · intro b
    simp only [chShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro x rfl a ha
    exact hrw b a ha
  · simp only [chShape, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro x (rfl | rfl | rfl | rfl) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
  · rintro b c ⟨x, hx, hc⟩
    simp only [chShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hgw b c hc
  · show (((Y b).regs.write 30#5 _).read 5#5).setWidth 32 = c5.setWidth 32
    rw [rd_ne _ _ _ _ (by decide), hx5 b]
  · intro h t
    simp only [plainSecOut, Secrets.afterCall, callSec]
    simp
    exact h

end

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}
variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_init` (0x100621c). -/
theorem pinitC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep)
    (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o polyInitAddr) (hpc : ∀ b, (Y b).pc = pcv)
    (q x : BitVec 64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = q) (hx1 : ∀ b, (Y b).regs.read 1#5 = x)
    (hb : ∀ y ∈ [(x, 32), (q, 512)], y.2 < 2 ^ 64 ∧ y.1.toNat + y.2 ≤ 2 ^ 64)
    (hns : ∀ y ∈ [(x, 32), (q, 512)], ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hrd : ∀ b a, InBuf (x, 32) a → IsReadable (Y b).mem a)
    (hrw : ∀ b a, InBuf (q, 512) a → IsRw (Y b).mem a)
    (hgw : ∀ b a, InBuf (q, 512) a → AGA p s b2 fs b a)
    (hdj : BufDisjoint (stBuf q) (x, 32))
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b a, ¬ InBuf (q, 512) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (T b).mem.read8 a = (Y b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (Y b).mem.perm a ∧ (T b).mem.vmMeta a = (Y b).mem.vmMeta a) →
      (∀ b, PRep q (readBytes (T b).mem q 512) (readBytes (Y b).mem x 32) []) →
      Reach k s T Q) :
    Reach k s Y Q := by
  obtain ⟨off, hdec, hent⟩ := hbl.dec
  refine leafC hP.init 2 ⟨q, x, 0, 0⟩
    H Y hG pcv o off hdec hbl.ha hbl.ho hbl.h4 hbl.hm hent hbl.ret hbl.ne0 hbl.ne0' hbl.ne1 hpc
    (fun _ _ => rfl) (by simp [pInitShape]) (by decide) (by simp [pInitShape])
    (fun b i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ (fun b => hdj) ?_
    (fun T hGT hpcT hA hp => hcont T hGT hpcT (fun b => (hA b).regs)
      (fun b a h1 h2 => (hA b).mem a (fun ⟨y, hy, hc⟩ => by
        simp only [pInitShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact h1 hc) h2) (fun b => (hA b).perm) (fun b => hp b))
  · have : i = 0 ∨ i = 1 := by simp [pInitShape] at hi; omega
    rcases this with rfl | rfl
    · exact hx0 b
    · exact hx1 b
  · have : i = 0#5 ∨ i = 1#5 := by bv_omega
    rcases this with rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
  · simp only [pInitShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · intro b
    simp only [pInitShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrd b a ha
  · intro b
    simp only [pInitShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrw b a ha
  · simp only [pInitShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
  · rintro b c ⟨y, hy, hc⟩
    simp only [pInitShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact hgw b c hc
  · intro h t
    simp only [plainSecOut, Secrets.afterCall, callSec]
    simp
    exact h

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_update` (0x100629c). -/
theorem pupdC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep)
    (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o polyUpdateAddr) (hpc : ∀ b, (Y b).pc = pcv)
    (q x : BitVec 64) (n mlen : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = q) (hx1 : ∀ b, (Y b).regs.read 1#5 = x)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hb : ∀ y ∈ [(x, n), (q, 512)], y.2 < 2 ^ 64 ∧ y.1.toNat + y.2 ≤ 2 ^ 64)
    (hns : ∀ y ∈ [(x, n), (q, 512)], ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hrd : ∀ b a, InBuf (x, n) a → IsReadable (Y b).mem a)
    (hrw : ∀ b a, InBuf (q, 512) a → IsRw (Y b).mem a)
    (hgw : ∀ b a, InBuf (q, 512) a → AGA p s b2 fs b a)
    (hdj : BufDisjoint (stBuf q) (x, n))
    (hph : ∀ b, PolyHolds PRep q mlen (Y b))
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b a, ¬ InBuf (q, 512) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (T b).mem.read8 a = (Y b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (Y b).mem.perm a ∧ (T b).mem.vmMeta a = (Y b).mem.vmMeta a) →
      (∀ b key m, PRep q (readBytes (Y b).mem q 512) key m →
        PRep q (readBytes (T b).mem q 512) key (m ++ readBytes (Y b).mem x n)) →
      Reach k s T Q) :
    Reach k s Y Q := by
  obtain ⟨off, hdec, hent⟩ := hbl.dec
  refine leafC hP.update 3 ⟨q, x, n, mlen⟩
    H Y hG pcv o off hdec hbl.ha hbl.ho hbl.h4 hbl.hm hent hbl.ret hbl.ne0 hbl.ne0' hbl.ne1 hpc
    (fun _ _ => rfl) (by simp [pUpdateShape]) (by decide) (by simp [pUpdateShape])
    (fun b i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ (fun b => ⟨hph b, hdj⟩) ?_
    (fun T hGT hpcT hA hp => hcont T hGT hpcT (fun b => (hA b).regs)
      (fun b a h1 h2 => (hA b).mem a (fun ⟨y, hy, hc⟩ => by
        simp only [pUpdateShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact h1 hc) h2) (fun b => (hA b).perm) (fun b => hp b))
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [pUpdateShape] at hi; omega
    rcases this with rfl | rfl | rfl
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
    rcases this with rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · intro b
    simp only [pUpdateShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrd b a ha
  · intro b
    simp only [pUpdateShape, stBuf, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrw b a ha
  · simp only [pUpdateShape, stBuf, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
  · rintro b c ⟨y, hy, hc⟩
    simp only [pUpdateShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact hgw b c hc
  · intro h t
    simp only [plainSecOut, Secrets.afterCall, callSec]
    simp
    exact h

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `bl CRYPTO_poly1305_finish` (0x100658c). -/
theorem pfinC {PRep : PolyRep} (hP : PolyOk (kernelProgram k) PRep)
    (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o polyFinishAddr) (hpc : ∀ b, (Y b).pc = pcv)
    (q x : BitVec 64) (mlen : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = q) (hx1 : ∀ b, (Y b).regs.read 1#5 = x)
    (hb : ∀ y ∈ [(q, 512), (x, 16)], y.2 < 2 ^ 64 ∧ y.1.toNat + y.2 ≤ 2 ^ 64)
    (hns : ∀ y ∈ [(q, 512), (x, 16)], ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hrw : ∀ b, ∀ y ∈ [(q, 512), (x, 16)], ∀ a, InBuf y a → IsRw (Y b).mem a)
    (hgw : ∀ b, ∀ y ∈ [(q, 512), (x, 16)], ∀ a, InBuf y a → AGA p s b2 fs b a)
    (hdj : BufDisjoint (stBuf q) (x, 16))
    (hph : ∀ b, PolyHolds PRep q mlen (Y b))
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b a, ¬ InBuf (q, 512) a → ¬ InBuf (x, 16) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (T b).mem.read8 a = (Y b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (Y b).mem.perm a ∧ (T b).mem.vmMeta a = (Y b).mem.vmMeta a) →
      (∀ b key m, PRep q (readBytes (Y b).mem q 512) key m →
        readBytes (T b).mem x 16 = Poly1305Boringssl.poly1305Mac m key) →
      Reach k s T Q) :
    Reach k s Y Q := by
  obtain ⟨off, hdec, hent⟩ := hbl.dec
  refine leafC hP.finish 2 ⟨q, x, 0, mlen⟩
    H Y hG pcv o off hdec hbl.ha hbl.ho hbl.h4 hbl.hm hent hbl.ret hbl.ne0 hbl.ne0' hbl.ne1 hpc
    (fun _ _ => rfl) (by simp [pFinishShape]) (by decide) (by simp [pFinishShape])
    (fun b i hi => ?_) (fun i hi => ?_) ?_ (by simp [pFinishShape]) ?_ ?_ ?_
    (fun b => ⟨hph b, hdj⟩) ?_
    (fun T hGT hpcT hA hp => hcont T hGT hpcT (fun b => (hA b).regs)
      (fun b a h1 h1' h2 => (hA b).mem a (fun ⟨y, hy, hc⟩ => by
        simp only [pFinishShape, stBuf, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h1 hc
        · exact h1' hc) h2) (fun b => (hA b).perm) (fun b => hp b))
  · have : i = 0 ∨ i = 1 := by simp [pFinishShape] at hi; omega
    rcases this with rfl | rfl
    · exact hx0 b
    · exact hx1 b
  · have : i = 0#5 ∨ i = 1#5 := by bv_omega
    rcases this with rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
  · simp only [pFinishShape, stBuf, List.nil_append]
    exact hb
  · intro b
    simp only [pFinishShape, stBuf]
    exact hrw b
  · simp only [pFinishShape, stBuf, List.nil_append]
    exact hns
  · rintro b c ⟨y, hy, hc⟩
    simp only [pFinishShape, stBuf] at hy
    exact hgw b y hy c hc
  · intro h t
    simp only [plainSecOut, Secrets.afterCall, callSec]
    simp
    exact h

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `bl memmove` (0x100d904). -/
theorem mmC (hk : KernelOk k) (H : AHyp p s E b2 fs) (Y : Bool → State) (hG : CG p s E b2 fs Y)
    (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o memmoveAddr) (hpc : ∀ b, (Y b).pc = pcv)
    (dst src : BitVec 64) (n : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = dst) (hx1 : ∀ b, (Y b).regs.read 1#5 = src)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hn : n ≤ 2 ^ 63)
    (hb : ∀ y ∈ [(src, n), (dst, n)], y.2 < 2 ^ 64 ∧ y.1.toNat + y.2 ≤ 2 ^ 64)
    (hns : ∀ y ∈ [(src, n), (dst, n)], ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
    (hrd : ∀ b a, InBuf (src, n) a → IsReadable (Y b).mem a)
    (hrw : ∀ b a, InBuf (dst, n) a → IsRw (Y b).mem a)
    (hgw : ∀ b a, InBuf (dst, n) a → AGA p s b2 fs b a)
    (hcont : ∀ T : Bool → State, CG p s E b2 fs T → (∀ b, (T b).pc = pcv + 4#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b a, ¬ InBuf (dst, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (T b).mem.read8 a = (Y b).mem.read8 a) →
      (∀ b a, (T b).mem.perm a = (Y b).mem.perm a ∧ (T b).mem.vmMeta a = (Y b).mem.vmMeta a) →
      (∀ b, readBytes (T b).mem dst n = readBytes (Y b).mem src n) →
      Reach k s T Q) :
    Reach k s Y Q := by
  obtain ⟨off, hdec, hent⟩ := hbl.dec
  refine leafC (ChachaPolyCt.memOk k hk).memmove 3 ⟨dst, src, n⟩
    H Y hG pcv o off hdec hbl.ha hbl.ho hbl.h4 hbl.hm hent hbl.ret hbl.ne0 hbl.ne0' hbl.ne1 hpc
    (fun _ _ => rfl) (by simp [copyShape]) (by decide) (by simp [copyShape])
    (fun b i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ (fun b => hn) ?_
    (fun T hGT hpcT hA hp => hcont T hGT hpcT (fun b => (hA b).regs)
      (fun b a h1 h2 => (hA b).mem a (fun ⟨y, hy, hc⟩ => by
        simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact h1 hc) h2) (fun b => (hA b).perm) (fun b => (hp b).2))
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
    rcases this with rfl | rfl | rfl
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
  · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
    rcases this with rfl | rfl | rfl
    · rw [hx0, hx0]
    · rw [hx1, hx1]
    · rw [hx2, hx2]
  · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl)
    · exact hb _ (by simp)
    · exact hb _ (by simp)
  · intro b
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrd b a ha
  · intro b
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
    rintro y rfl a ha
    exact hrw b a ha
  · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, List.singleton_append]
    rintro y (rfl | rfl) a ha
    · exact hns _ (by simp) a ha
    · exact hns _ (by simp) a ha
  · rintro b c ⟨y, hy, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact hgw b c hc
  · intro h t
    simp only [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec]
    simp
    exact h

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCChk
/-!
# q791 generic `static_c`: from the checks to the C fallback (0x10043fc)

A copy of `Q791.OpenC.branchC` from `AMid0` (as `Q791.GOpenAsm1.abranch`).

`branchC`, the C-fallback version of `Q791.OpenAsm1.branchO`: both checks pass; with no iovec
(then more than one AD chunk) `b.hi` at 0x1004368 is taken; with iovecs, the length sum is below
`2^38 - 64` and either `b.ne` at 0x10043ac (not exactly one iovec) or `b.hi` at 0x10043b4 (one
iovec, more than one AD chunk) is taken, to 0x10043fc with the state of `AtKO`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem branchC {k : State → State} (p : ApiArgs) (s E : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : AHyp p s E b2 fs)
    (hm : AMid0 E p.stackLo b2 p.tagLen V)
    (hx1 : ∀ b, (E b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx4 : ∀ b, (E b).regs.read 4#5 = BitVec.ofNat 64 12)
    (hx5 : ∀ b, (E b).regs.read 5#5 = p.tag.1)
    (hx6 : ∀ b, (E b).regs.read 6#5 = BitVec.ofNat 64 p.tagLen)
    (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
    (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
    (htl : p.tagLen < 2 ^ 64)
    (hc : 1 < p.iov.length ∨ 1 < p.adv.length)
    (hlen48 : 24 * p.iov.length < 2 ^ 64) (hadvl : p.adv.length < 2 ^ 64)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, OpenAsm1.AtKO p b2 0x10043fc#64 V W → Reach k s W Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hm0 := hm.m0
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have rw' : ∀ b (o n : Nat), o + n ≤ fs → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm0.fr.mem b).rwN ((H.tmem b).rwN (rwN_frame p.stackLo b2 fs o n h (by omega)
      (by omega) (fun a ha => (H.stkF b a ha).1)))
  have rwl : ∀ b (o n : Nat), o + n ≤ 688 → RwN (V b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h i hi => (hm0.fr.mem b).isRw ((H.tmem b).isRw (H.stk b _ (H.frame o n h i hi).1).1)
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (V b).mem
      ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    (Wrote.refl _ _).then64 p.tag.1 (fun i hi => (H.frame 120 8 (by omega) i hi).1)
      (rwl b 120 8 (by omega))
  have gS : ∀ b, Code ((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 120) p.tag.1) := fun b =>
    code_wrote (hm0.fr.good b).1 (wS b) (fun x hx => (H.stk b x hx).2)
  have spal : ∀ b, (V b).spAligned = true := fun b => by
    show ((V b).sp &&& 0xf#64 == 0#64) = true
    rw [hm0.fr.sp b]; exact aligned_of _ (by omega)
  -- cmp x4, #12
  refine stepA 0x10042c0#64 12992 (.addSubImm .W64 .SUBS .xzr (.gpr 4#5) 0x00c#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd, pc := 0x10042c4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) hm0.pc (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm0.x4 b, hx4 b, hm0.pc b]
    rfl
  -- b.ne not taken
  refine stepA 0x10042c4#64 12996 (.bCond .NE 0x64#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldr x24, [x29, #112]
  refine stepLdr 0x10042c8#64 13000 .W64 .X64 24#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 p.tagLen) rfl rfl (by decide) (by decide) rfl
    (fun b => hm0.fr.good b) (fun _ => rfl)
    (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rw' b 112 8 (by omega))
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show ((V b).regs.read 29#5 + 0x70#64, none) = _
    rw [hm0.fr.x29 b, show (0x70#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl, nfk]
  · simp only [ldVal, Mem.readSized]
    exact (hm0.fr.slot b).o112
  -- cmp x6, x24
  refine stepA 0x10042cc#64 13004 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 24#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl]
    dsimp only
    rw [rd_ne _ _ _ _ (by decide), rd_same, hm0.x6 b, hx6 b]
  -- b.ne not taken
  refine stepA 0x10042d0#64 13008 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [OpenErr.eq_of_lt64, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  refine stepLdp 0x10042d4#64 13012 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt) (fun _ => BitVec.ofNat 64 p.adv.length)
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => ha0 b) (fun b => by rw [nf8]; exact ha1 b) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    show (((V b).regs.write 24#5 _).read 29#5 + 0x60#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hm0.fr.x29 b,
      show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  refine reach_norm (fun b => { V b with
    regs := (((V b).regs.write 24#5 (BitVec.ofNat 64 p.tagLen)).write 19#5 p.advAt).write 20#5
      (BitVec.ofNat 64 p.adv.length),
    pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tagLen) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd,
    pc := 0x10042d8#64 }) (fun b => rfl) ?_
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hm0.x2 b, hx2 b]
  have hx1V : ∀ b, (V b).regs.read 1#5 = p.iovAt := fun b => by rw [hm0.x1 b, hx1 b]
  have hx5V : ∀ b, (V b).regs.read 5#5 = p.tag.1 := fun b => by rw [hm.x5 b, hx5 b]
  have hadv' : p.adv.length < 2 ^ 64 := hadvl
  rcases Nat.eq_zero_or_pos p.iov.length with h0 | h1
  · -- no iovec: cbz taken
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 0x88#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_z _ _ _ rfl ?_
      show ((((V b).regs.write 24#5 _).write 19#5 _).write 20#5 _).read 2#5 = 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        hx2V b, h0]
    -- cmp x20, #1
    refine stepA 0x1004360#64 13152 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x1004364#64 13156 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx5V b
    -- b.hi taken
    refine stepA 0x1004368#64 13160 (.bCond .HI 0x94#64)
      (fun _ t => { t with pc := t.pc + 0x94#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
      (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_t _ _ _ ?_
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_true (by omega)]
    refine hcont _ ⟨fun _ => rfl,
      fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h19, h20, h24, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · -- at least one iovec
    have hlen : 24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by
      simp only [List.length_map]; omega
    have hpos : 0 < (p.iov.map fun v => v.2.2).length := by simp only [List.length_map]; omega
    have hn0 : BitVec.ofNat 64 p.iov.length ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    refine stepA 0x10042d8#64 13016 (.cbz .W64 false (.gpr 2#5) 0x88#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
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
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x10042e0#64 13024 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- mov w10, #0x10
    refine stepA 0x10042e4#64 13028 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0010#16 0)
      (fun _ t => { t with regs := t.regs.write 10#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_movz32 _ _ _ rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x10042e8#64 13032 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine OpenErr.sum_loop p.iovAt (p.iov.map fun v => v.2.2) hlen hpos
      (fun b => by rcases H.ra b with h | h <;> rw [h] <;> decide)
      (fun b => hm0.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
      hmem (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx1V b
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b]
      have := times24 _ (show 24 * p.iov.length < 2 ^ 64 by omega)
      simpa using this
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    -- registers after the loop, against `V`
    refine reach_norm (fun b => { V b with regs := R b, pstate := ps b, pc := 0x1004300#64 })
      (fun b => rfl) ?_
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → i ≠ 24#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20 h24
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20, rd_ne _ _ _ _ h24]
    have hR19 : ∀ b, (R b).read 19#5 = p.advAt := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 p.adv.length := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR24 : ∀ b, (R b).read 24#5 = BitVec.ofNat 64 p.tagLen := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hsum64 : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by unfold callLimit at hsum; omega
    -- mov x9, #0x3fffffffc0
    refine stepA 0x1004300#64 13056 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
      (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1004304#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => by rw [exec_movimm _ _ _ rfl]; rfl) ?_
    -- cmp x8, x9
    refine stepA 0x1004304#64 13060 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmp _ _ _ rfl rfl) ?_
    -- b.cc taken
    refine stepA 0x1004308#64 13064 (.bCond .CC 0x9c#64)
      (fun _ t => { t with pc := t.pc + 0x9c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      dsimp only
      rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
        show (0x0000003fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 from rfl,
        cond_cc _ _ hsum64 (by decide), decide_eq_true (by unfold callLimit at hsum; omega),
        if_pos rfl]
    -- cmp x2, #1
    refine stepA 0x10043a4#64 13220 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm0.fr.good b) (fun _ => rfl) (hne _ (by decide) (by decide))
      (fun b => exec_cmpi _ _ _ rfl) ?_
    -- str x5, [sp, #120]
    refine stepStr 0x10043a8#64 13224 .X64 (.gpr 5#5) (.Offset .sp 0x78#64)
      (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm0.fr.good b) (fun _ => rfl)
      (hne _ (by decide) (by decide))
      (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => rwl b 120 8 (by omega)) (fun b => ?_) ?_
    · show ((V b).sp + 0x78#64, none) = _
      rw [hm0.fr.sp b]
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx5V b
    have hl64 : p.iov.length < 2 ^ 64 := by omega
    by_cases hone : p.iov.length = 1
    · -- b.ne not taken
      refine stepA 0x10043ac#64 13228 (.bCond .NE 0x50#64)
        (fun _ t => { t with pc := t.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
        (hne _ (by decide) (by decide)) (fun b => ?_) ?_
      · refine exec_bcond_f _ _ _ ?_
        show ConditionHolds .NE (AddWithCarry64 ((R b).read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
        rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hx2V b, hone, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, OpenErr.eq_of_lt64]
      -- cmp x20, #1
      refine stepA 0x10043b0#64 13232 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
        (fun _ t => { t with
          pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
          pc := t.pc + 4#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
        (hne _ (by decide) (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
      -- b.hi taken
      refine stepA 0x10043b4#64 13236 (.bCond .HI 0x48#64)
        (fun _ t => { t with pc := t.pc + 0x48#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
        (hne _ (by decide) (by decide)) (fun b => ?_) ?_
      · refine exec_bcond_t _ _ _ ?_
        show ConditionHolds .HI (AddWithCarry64 ((R b).read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd = true
        rw [hR20 b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
          cond_hi _ _ hadv' (by decide), decide_eq_true (by omega)]
      refine hcont _ ⟨fun _ => rfl,
        fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
        fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      · dsimp only
        simp only [rd_write, h9, ↓reduceIte]
        exact hRV b i h8 h9 h10 h11 h19 h20 h24
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR19 b
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR20 b
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR24 b
    · -- b.ne taken
      refine stepA 0x10043ac#64 13228 (.bCond .NE 0x50#64)
        (fun _ t => { t with pc := t.pc + 0x50#64 })
        rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
        (fun b => ⟨gS b, (hm0.fr.good b).2.1, (hm0.fr.good b).2.2⟩) (fun _ => rfl)
        (hne _ (by decide) (by decide)) (fun b => ?_) ?_
      · refine exec_bcond_t _ _ _ ?_
        show ConditionHolds .NE (AddWithCarry64 ((R b).read 2#5) (~~~((0x001#12).zeroExtend 64)) true).snd = true
        rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hx2V b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
          cond_ne _ _ hl64 (by decide), decide_eq_true hone]
      refine hcont _ ⟨fun _ => rfl,
        fun b i h8 h9 h10 h11 h19 h20 h24 => ?_, fun b => ?_,
        fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      · dsimp only
        simp only [rd_write, h9, ↓reduceIte]
        exact hRV b i h8 h9 h10 h11 h19 h20 h24
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR19 b
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR20 b
      · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR24 b

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCFacts
/-!
# q791 `open_c_chacha`: facts from the method's precondition about every iovec and AD chunk

`iv p j` is the `j`-th iovec, `pre p j` the total length of the iovecs before it. For each iovec:
its array words, its buffers' bounds, readability and writability; an output byte equals an
input byte only for the same iovec at the same offset (`oi_eq`, the in-place rule of `aead.h`).
Inputs without an in-place partner (the nonce, the AD chunks, the tag) are outside the method's
write set (`ins_ngw`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

theorem iv_eq {p : ApiArgs} {j : Nat} (hj : j < p.iov.length) : iv p j = p.iov[j]'hj := by
  unfold iv; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem av_eq {p : ApiArgs} {j : Nat} (hj : j < p.adv.length) : av p j = p.adv[j]'hj := by
  unfold av; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem pre_succ {p : ApiArgs} {j : Nat} (hj : j < p.iov.length) :
    pre p (j + 1) = pre p j + (iv p j).2.2 := by
  unfold pre lens
  rw [List.take_succ, List.sum_append, iv_eq hj]
  simp [List.getElem?_eq_getElem hj]

theorem pre_zero (p : ApiArgs) : pre p 0 = 0 := by simp [pre]

theorem pre_mono (p : ApiArgs) {i j : Nat} (h : i ≤ j) : pre p i ≤ pre p j := by
  unfold pre
  rw [show j = i + (j - i) by omega, List.take_add, List.sum_append]
  omega

theorem pre_len (p : ApiArgs) : pre p p.iov.length = (lens p).sum := by
  unfold pre lens; rw [List.take_of_length_le (by simp)]

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem oins_iov {j : Nat} (hj : j < p.iov.length) :
    (glueOpenShape p).ins[1 + p.adv.length + j]'(by rw [oins_len]; omega) =
      ((iv p j).2.1, (iv p j).2.2) := by
  simp only [glueOpenShape]
  rw [List.getElem_append_left (by simp <;> omega), List.getElem_append_right (by simp <;> omega)]
  have ej : 1 + p.adv.length + j - (p.adv.length + 1) = j := by omega
  simp [Iovec.inBuf, ej, iv_eq hj]

theorem oouts_iov {j : Nat} (hj : j < p.iov.length) :
    (glueOpenShape p).outs[j]'(by simp [glueOpenShape]; omega) = ((iv p j).1, (iv p j).2.2) := by
  simp [glueOpenShape, Iovec.outBuf, iv_eq hj]

theorem iv_in_mem {j : Nat} (hj : j < p.iov.length) :
    ((iv p j).2.1, (iv p j).2.2) ∈ (glueOpenShape p).ins := by
  rw [← oins_iov hj]; exact List.getElem_mem _

theorem iv_out_mem {j : Nat} (hj : j < p.iov.length) :
    ((iv p j).1, (iv p j).2.2) ∈ (glueOpenShape p).outs := by
  rw [← oouts_iov hj]; exact List.getElem_mem _

theorem av_mem {j : Nat} (hj : j < p.adv.length) : av p j ∈ (glueOpenShape p).ins := by
  simp only [glueOpenShape, List.mem_append, List.mem_cons, List.mem_singleton]
  exact Or.inl (Or.inl (Or.inr (by rw [av_eq hj]; exact List.getElem_mem _)))

/-- The words of the `j`-th iovec in the array. -/
theorem iv_vals (hG : GluePre p s0) {j : Nat} (hj : j < p.iov.length) :
    s0.mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j)) = (iv p j).1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) = (iv p j).2.1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (iv p j).2.2 := by
  obtain ⟨h1, h2, h3⟩ := hG.2.2.2.1 j hj
  rw [iv_eq hj]
  refine ⟨?_, ?_, read64_of_readLe h3⟩
  · rw [read64_of_readLe h1]; simp
  · rw [read64_of_readLe h2]; simp

/-- The words of the `j`-th AD chunk in the array. -/
theorem av_vals (hG : GluePre p s0) {j : Nat} (hj : j < p.adv.length) :
    s0.mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j)) = (av p j).1 ∧
      s0.mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 (av p j).2 := by
  obtain ⟨h1, h2⟩ := hG.2.2.2.2.1 j hj
  rw [av_eq hj]
  refine ⟨?_, read64_of_readLe h2⟩
  rw [read64_of_readLe h1]; simp

/-- An input with no in-place partner is outside the write set. -/
theorem ins_ngw (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {k : Nat}
    (hk : k < (glueOpenShape p).ins.length)
    (hnp : ∀ j, j < p.iov.length → k ≠ 1 + p.adv.length + j) {a : BitVec 64}
    (ha : InBuf ((glueOpenShape p).ins[k]'hk) a) : ¬ GW p (glueOpenShape p) s0 a := by
  have hns := obuf_ns hA (oall_of_ins (List.getElem_mem hk)) ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  rintro (h | ⟨y, hy, hc⟩)
  · exact hns h
  · simp only [glueOpenShape, List.map_nil, List.append_nil] at hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases hal j hj k hk with h | ⟨h, -⟩
    · exact h a hc ha
    · simp only [glueOpenShape, iovInplace, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j', hj', rfl, rfl⟩ := h
      exact hnp j' hj' rfl

theorem tag_ngw (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {a : BitVec 64}
    (ha : InBuf p.tag a) : ¬ GW p (glueOpenShape p) s0 a := by
  have hk : 1 + p.adv.length + p.iov.length < (glueOpenShape p).ins.length := by
    rw [oins_len]; omega
  refine ins_ngw hA hk (fun j' hj' => by omega) ?_
  simp only [glueOpenShape]
  rw [List.getElem_append_right (by simp <;> omega)]
  simpa using ha

/-- An output byte of iovec `j'` at offset `i'` is the input byte of iovec `j` at offset `i` only
in place: `j' = j`, `i' = i`. -/
theorem oi_eq (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {j' i' j i : Nat}
    (hj' : j' < p.iov.length) (hi' : i' < (iv p j').2.2) (hj : j < p.iov.length)
    (hi : i < (iv p j).2.2)
    (h : (iv p j').1 + BitVec.ofNat 64 i' = (iv p j).2.1 + BitVec.ofNat 64 i) : j' = j ∧ i' = i := by
  have hbo := obuf_bound hA (oall_of_outs (iv_out_mem hj'))
  have hbi := obuf_bound hA (oall_of_ins (iv_in_mem hj))
  dsimp only at hbo hbi
  have hin1 := inBuf_add (x := ((iv p j').1, (iv p j').2.2)) hbo hi'
  have hin2 := inBuf_add (x := ((iv p j).2.1, (iv p j).2.2)) hbi hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  have hk : 1 + p.adv.length + j < (glueOpenShape p).ins.length := by rw [oins_len]; omega
  have ho : j' < (glueOpenShape p).outs.length := by simp [glueOpenShape]; omega
  rcases hal j' ho _ hk with hd | ⟨hpl, hst⟩
  · rw [oouts_iov hj', oins_iov hj] at hd
    exact absurd (h ▸ hin2) (hd _ hin1)
  · simp only [glueOpenShape, iovInplace, List.mem_map, List.mem_range, Prod.mk.injEq] at hpl
    obtain ⟨j'', -, rfl, e⟩ := hpl
    have ejj : j'' = j := by omega
    subst ejj
    rw [oouts_iov hj', oins_iov hj] at hst
    dsimp only at hst
    refine ⟨rfl, ?_⟩
    rw [hst] at h
    have := congrArg BitVec.toNat h
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)] at this
    omega

/-- Each iovec's output is its own input or disjoint from it. -/
theorem iv_sd (hA : ApiPre HInv EInv env p (glueOpenShape p) s0) {j : Nat}
    (hj : j < p.iov.length) :
    SameOrDisjoint ((iv p j).1, (iv p j).2.2) ((iv p j).2.1, (iv p j).2.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  have hk : 1 + p.adv.length + j < (glueOpenShape p).ins.length := by rw [oins_len]; omega
  have ho : j < (glueOpenShape p).outs.length := by simp [glueOpenShape]; omega
  have h := hal j ho _ hk
  rw [oouts_iov hj, oins_iov hj] at h
  rcases h with h | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCKey
/-!
# q791 generic `static_c`: the Poly1305 key and `CRYPTO_poly1305_init` (0x10043fc → 0x100443c)

`CC`: what the segments use of the method's precondition, with the Poly1305 representation
`PRep` of `exists_polyOk`. `keyC`: from 0x10043fc (`AtKO`), the 32 zero bytes at `sp + 0x300`
become `chacha20_encrypt(key, 0, nonce, 0^32)`, which is `poly1305_key_gen(key, nonce)`
(`keygen_eq`), and `CRYPTO_poly1305_init` makes the state at `sp + 0x80` represent that key and
the empty message (`K1`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

/-! ## RFC 8439: the Poly1305 key -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  unfold innerBlock; simp [qround_length]

theorem foldl_inner_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => simp [List.foldl, ih, innerBlock_length]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  unfold serialize
  induction st with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]; omega

theorem block_length (k n : List (BitVec 8)) (c : BitVec 32) : (chacha20Block k c n).length = 64 := by
  unfold chacha20Block
  simp [serialize_length, foldl_inner_length, initState, leWords, constants]

theorem zip_zero : ∀ (ks : List (BitVec 8)) (m : Nat), m ≤ ks.length →
    List.zipWith (· ^^^ ·) (List.replicate m 0#8) ks = ks.take m
  | _, 0, _ => by simp
  | [], m + 1, h => by simp at h
  | a :: l, m + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, List.take_succ_cons]
    rw [zip_zero l m (by simp at h; omega)]
    simp

/-- ChaCha20 of 32 zero bytes from block 0 is the Poly1305 key. -/
theorem keygen_eq (k n : List (BitVec 8)) :
    chacha20Encrypt k 0#32 n (List.replicate 32 0#8) = poly1305KeyGen k n := by
  unfold chacha20Encrypt poly1305KeyGen xorBytes
  simp only [List.length_replicate]
  rw [show (32 + 63) / 64 = 1 from rfl]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_zero,
    List.drop_zero, BitVec.add_zero]
  rw [List.take_of_length_le (by simp), zip_zero _ _ (by rw [block_length]; omega)]

/-! ## The context -/

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

theorem CC.hnb (C : CC k HInv EInv env p s E b2 fs K N PRep) : N.toNat + 12 ≤ 2 ^ 48 := C.kb.2

theorem CC.hkb (C : CC k HInv EInv env p s E b2 fs K N PRep) : K.toNat + 32 ≤ 2 ^ 48 := C.kb.1

/-- A byte below `sp3` is in the static's stack. -/
theorem CC.nsb3 (C : CC k HInv EInv env p s E b2 fs K N PRep) {a : BitVec 64}
    (h : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : ¬ stackBelow p.stackLo (sp3 b2) a :=
  fun h' => h (fr_sb C.H h')

/-- A key or nonce byte is outside the static's stack. -/
theorem CC.kn_ns (C : CC k HInv EInv env p s E b2 fs K N PRep) {a : BitVec 64}
    (ha : InBuf (K, 32) a ∨ InBuf (N, 12) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  intro h
  rcases (C.kn false a ha).1 with h' | h'
  · have := C.H.e96; unfold InRange at h'; unfold stackBelow at h; omega
  · exact h' (C.H.gw false h)

theorem CC.nonce_ns (C : CC k HInv EInv env p s E b2 fs K N PRep) {a : BitVec 64}
    (ha : InBuf (N, 12) a) : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a :=
  C.kn_ns (Or.inr ha)

theorem CC.key_ns (C : CC k HInv EInv env p s E b2 fs K N PRep) {a : BitVec 64}
    (ha : InBuf (K, 32) a) : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a :=
  C.kn_ns (Or.inl ha)

/-- A key or nonce byte is readable at a `CG` state. -/
theorem CC.knRd (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State}
    (hG : CG p s E b2 fs X) (b : Bool) {a : BitVec 64} (ha : InBuf (K, 32) a ∨ InBuf (N, 12) a) :
    IsReadable (X b).mem a :=
  isReadable_congr ⟨((hG.mem b).perm a).trans ((C.H.tmem b).perm a).symm,
    ((hG.mem b).vm a).trans ((C.H.tmem b).vm a).symm⟩ (C.kn b a ha).2

theorem CC.keyRd (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State}
    (hG : CG p s E b2 fs X) (b : Bool) {a : BitVec 64} (ha : InBuf (K, 32) a) :
    IsReadable (X b).mem a := C.knRd hG b (Or.inl ha)

theorem CC.nonceRd (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State}
    (hG : CG p s E b2 fs X) (b : Bool) {a : BitVec 64} (ha : InBuf (N, 12) a) :
    IsReadable (X b).mem a := C.knRd hG b (Or.inr ha)

/-- A frame byte at offset `o + i < 864` is in the static's stack. -/
theorem CC.fr_nk (C : CC k HInv EInv env p s E b2 fs K N PRep) {o n : Nat} (h : o + n ≤ 864) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  obtain ⟨i, hi, rfl⟩ := fr_inBuf C.H h ha
  exact (fr_frame C.H o n h i hi).1

end

/-! ## The stores before the key stream -/

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}

theorem e16 (a : BitVec 64) (o : Nat) : a + BitVec.ofNat 64 o + 16#64 = a + BitVec.ofNat 64 (o + 16) :=
  nfk a o 16

theorem ka_fr (H : AHyp p s E b2 fs) {a : BitVec 64} (h : KA b2 a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a ∧ ¬ InRange b2 fs a := by
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := fr_inBuf (o := 104) (n := 16) H (by omega) h
    exact fr_frame H 104 16 (by omega) i hi
  · obtain ⟨i, hi, rfl⟩ := fr_inBuf (o := 768) (n := 32) H (by omega) h
    exact fr_frame H 768 32 (by omega) i hi

theorem kmem_w (H : AHyp p s E b2 fs) (m : Memory) (x y : BitVec 64)
    (hrw : ∀ o n, o + n ≤ 864 → RwN m (sp3 b2 + BitVec.ofNat 64 o) n) :
    Wrote (KA b2) m (kmem b2 m x y) := by
  unfold kmem
  rw [nf8, e16]
  refine Wrote.then128 _ (Wrote.then128 _ (Wrote.then64 _ (Wrote.then64 _ (Wrote.refl _ _)
    (fun i hi => Or.inl (fr_inR H (o' := 104) (n := 16) (by omega) (by omega) (by omega) i hi))
    (hrw 104 8 (by omega)))
    (fun i hi => Or.inl (fr_inR H (o' := 104) (n := 16) (by omega) (by omega) (by omega) i hi))
    (hrw 112 8 (by omega)))
    (fun i hi => Or.inr (fr_inR H (o' := 768) (n := 32) (by omega) (by omega) (by omega) i hi))
    (hrw 768 16 (by omega)))
    (fun i hi => Or.inr (fr_inR H (o' := 768) (n := 32) (by omega) (by omega) (by omega) i hi))
    (hrw 784 16 (by omega))

theorem kmem_hi (H : AHyp p s E b2 fs) (m : Memory) (x y : BitVec 64)
    (hrw : ∀ o n, o + n ≤ 864 → RwN m (sp3 b2 + BitVec.ofNat 64 o) n) :
    Wrote (InRange (sp3 b2 + BitVec.ofNat 64 768) 32)
      ((m.write64 (sp3 b2 + BitVec.ofNat 64 104) x).write64 (sp3 b2 + BitVec.ofNat 64 112) y)
      (kmem b2 m x y) := by
  have w0 : Wrote (KA b2) m
      ((m.write64 (sp3 b2 + BitVec.ofNat 64 104) x).write64 (sp3 b2 + BitVec.ofNat 64 112) y) :=
    Wrote.then64 _ (Wrote.then64 _ (Wrote.refl _ _)
      (fun i hi => Or.inl (fr_inR H (o' := 104) (n := 16) (by omega) (by omega) (by omega) i hi))
      (hrw 104 8 (by omega)))
      (fun i hi => Or.inl (fr_inR H (o' := 104) (n := 16) (by omega) (by omega) (by omega) i hi))
      (hrw 112 8 (by omega))
  unfold kmem
  rw [nf8, e16]
  exact Wrote.then128 _ (Wrote.then128 _ (Wrote.refl _ _)
    (fr_inR H (o' := 768) (n := 32) (by omega) (by omega) (by omega))
    (w0.rwN (hrw 768 16 (by omega))))
    (fr_inR H (o' := 768) (n := 32) (by omega) (by omega) (by omega))
    (w0.rwN (hrw 784 16 (by omega)))

theorem kmem_104 (H : AHyp p s E b2 fs) (m : Memory) (x y : BitVec 64)
    (hrw : ∀ o n, o + n ≤ 864 → RwN m (sp3 b2 + BitVec.ofNat 64 o) n) :
    (kmem b2 m x y).read64 (sp3 b2 + BitVec.ofNat 64 104) = x ∧
    (kmem b2 m x y).read64 (sp3 b2 + BitVec.ofNat 64 112) = y := by
  have w := kmem_hi H m x y hrw
  refine ⟨?_, ?_⟩
  · rw [read64_congr (P := fun a => ¬ InRange (sp3 b2 + BitVec.ofNat 64 768) 32 a) w.rd _
      (fun i hi => fr_nin H (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (apart_nat _ 104 8 112 8 (by omega) (by omega) (by omega)),
      read64_write64_same]
  · rw [read64_congr (P := fun a => ¬ InRange (sp3 b2 + BitVec.ofNat 64 768) 32 a) w.rd _
      (fun i hi => fr_nin H (by omega) (by omega) (by omega)), read64_write64_same]

theorem r8w128 (m : Memory) (base : BitVec 64) (v : BitVec 128) (o o' : Nat)
    (h : o < o' ∨ o' + 16 ≤ o) (ho : o < 2 ^ 31) (ho' : o' + 8 < 2 ^ 31) :
    (m.write128 (base + BitVec.ofNat 64 o') v).read8 (base + BitVec.ofNat 64 o)
      = m.read8 (base + BitVec.ofNat 64 o) := by
  simp only [Mem.write128]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
    r8w64 _ _ _ o (o' + 8) (by omega) ho ho', r8w64 _ _ _ o o' (by omega) ho (by omega)]

theorem z128 (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.write128 a 0#128).read8 (a + BitVec.ofNat 64 j) = 0#8 := by
  rw [read8_write128_in _ _ _ _ hj]; simp

theorem kmem_zero (m : Memory) (x y : BitVec 64) :
    readBytes (kmem b2 m x y) (sp3 b2 + BitVec.ofNat 64 768) 32 = List.replicate 32 0#8 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [readBytes], fun c hc => ?_⟩
  unfold readBytes at hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hj : j < 32 := List.mem_range.mp hj
  unfold kmem
  rw [add_add_ofNat (sp3 b2) 768 j]
  by_cases h : j < 16
  · rw [e16, r8w128 _ _ _ _ _ (by omega) (by omega) (by omega), ← add_add_ofNat, z128 _ _ _ h]
  · rw [show sp3 b2 + BitVec.ofNat 64 (768 + j) =
      sp3 b2 + BitVec.ofNat 64 768 + 16#64 + BitVec.ofNat 64 (j - 16) by
      rw [e16, add_add_ofNat, show 768 + 16 + (j - 16) = 768 + j by omega]]
    exact z128 _ _ _ (by omega)

end

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
/-- `add x0, sp, #0x80; add x1, sp, #0x300; bl CRYPTO_poly1305_init`. -/
theorem keyC2 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop) (X : Bool → State) (hX : K0 p s E b2 fs K N X)
    (hcont : ∀ Y, K1 p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  -- add x0, sp, #0x80
  refine stepA 0x1004430#64 13360 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.sp + (0x080#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hX.gen.good hX.pc (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- add x1, sp, #0x300
  refine stepA 0x1004434#64 13364 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.sp + (0x300#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hX.gen.good (fun b => by simp only [hX.pc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_addfromsp _ _ _ rfl) ?_
  have hG := hX.gen.regUpd' (fun b => ((X b).regs.write 0#5 ((X b).sp + (0x080#12).zeroExtend 64)).write
    1#5 ((X b).sp + (0x300#12).zeroExtend 64)) (fun b => (X b).pc + 4#64 + 4#64)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  have hfr : ∀ b a, InBuf (sp3 b2 + BitVec.ofNat 64 768, 32) a → IsRw (X b).mem a := fun b a ha => by
    obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
    exact (hX.wst b).isRw (H.stkE b _ (fr_frame H 768 32 (by omega) i hi).1).1
  have hfq : ∀ b a, InBuf (qst b2, 512) a → IsRw (X b).mem a := fun b a ha => by
    obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
    exact (hX.wst b).isRw (H.stkE b _ (fr_frame H 128 512 (by omega) i hi).1).1
  refine pinitC C.hP H _ hG 0x1004438#64 13368
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩
    (fun b => by show (X b).pc + 4#64 + 4#64 = _; rw [hX.pc b]; rfl)
    (qst b2) (sp3 b2 + BitVec.ofNat 64 768)
    (fun b => by
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hX.gen.sp b]; rfl)
    (fun b => by
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hX.gen.sp b]; rfl)
    ?_ ?_ (fun b a ha => isReadable_of_isRw (hfr b a ha)) (fun b a ha => hfq b a ha)
    (fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_inA H b 128 512 (by omega) i hi) ?_ (fun T hGT hpcT hreg hmem hperm hrep => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl)
    · exact ⟨by omega, by show (sp3 b2 + BitVec.ofNat 64 768).toNat + 32 ≤ _; rw [fr_toNat H _ (by omega)]; omega⟩
    · exact ⟨by omega, by show (sp3 b2 + BitVec.ofNat 64 128).toNat + 512 ≤ _; rw [fr_toNat H _ (by omega)]; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl) a ha
    · obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_nsb H (by omega)
    · obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_nsb H (by omega)
  · intro a h1 h2
    simp only [stBuf, InBuf, InRange] at h1 h2
    rw [fr_toNat H _ (by omega)] at h1 h2
    omega
  have hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (X b).regs.read i :=
    fun b i h1 h2 => (hreg b i h1 h2).trans (by
      show (((X b).regs.write 0#5 _).write 1#5 _).read i = _
      rw [rd_ne _ _ _ _ (by rintro rfl; simp at h1), rd_ne _ _ _ _ (by rintro rfl; simp at h1)])
  have hm : ∀ b a, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a →
      (T b).mem.read8 a = (X b).mem.read8 a := fun b a ha =>
    hmem b a (fun h => ha (C.fr_nk (o := 128) (n := 512) (by omega) h)) (fun h => ha (fr_sb H h))
  have h64 : ∀ b (o : Nat), o + 8 ≤ 128 →
      (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o ho => read64_congr (P := fun a => ¬ InBuf (qst b2, 512) a ∧ ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha => hmem b a ha.1 ha.2) _ (fun i hi => ⟨fr_nin H (by omega) (by omega) (by omega),
        fr_nsb H (by omega)⟩)
  refine hcont T ⟨hGT, fun b => by rw [hpcT b]; rfl, fun b => (hr b 19#5 (by decide) (by decide)).trans (hX.x19 b),
    fun b => (hr b 20#5 (by decide) (by decide)).trans (hX.x20 b),
    fun b => (hr b 22#5 (by decide) (by decide)).trans (hX.x22 b),
    fun b => (hr b 23#5 (by decide) (by decide)).trans (hX.x23 b),
    fun b => (hr b 24#5 (by decide) (by decide)).trans (hX.x24 b),
    fun b => (h64 b 104 (by omega)).trans (hX.o104 b), fun b => (h64 b 112 (by omega)).trans (hX.o112 b),
    fun b => (h64 b 120 (by omega)).trans (hX.o120 b),
    fun b => (hX.wst b).trans ⟨fun x => (hperm b x).1, fun x => (hperm b x).2, fun x hx => hm b x hx⟩,
    fun b => ?_⟩
  have h := hrep b
  rw [show readBytes (X b).mem (sp3 b2 + BitVec.ofNat 64 768) 32 = pkey E K N b from hX.ks b] at h
  exact h

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
theorem keyC {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop) (W : Bool → State) (hG : AGen p s E b2 fs W)
    (hw : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (W b).mem)
    (hpc : ∀ b, (W b).pc = 0x10043fc#64)
    (ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (hx0 : ∀ b, (W b).regs.read 0#5 = K) (hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (W b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx3 : ∀ b, (W b).regs.read 3#5 = N)
    (hx19 : ∀ b, (W b).regs.read 19#5 = p.advAt)
    (hx20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 p.adv.length)
    (hcont : ∀ X, K1 p s E b2 fs K N PRep X → Reach k s X Q) :
    Reach k s W Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hC := hG.toC
  have rwW : ∀ b (o n : Nat), o + n ≤ 864 → RwN (W b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (fr_rwS H b o n h)
  have spal : ∀ b, (W b).spAligned = true := fun b => by
    show ((W b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  have hnb := C.hnb
  -- movi v0.2d, #0
  refine stepA 0x10043fc#64 13308 (.simdImmShift true true 0x0#4 0x0#3 0x1c#5 0x00#5 0x00#5)
    (fun _ t => { t with vregs := t.vregs.write 0#5 0#128, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide) (by decide)) (fun b => exec_movi0 _) ?_
  -- mov x8, x0
  refine stepA 0x1004400#64 13312 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x22, x2
  refine stepA 0x1004404#64 13316 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x23, x1
  refine stepA 0x1004408#64 13320 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- add x0, sp, #0x300
  refine stepA 0x100440c#64 13324 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x300#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.sp + (0x300#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- add x1, sp, #0x300
  refine stepA 0x1004410#64 13328 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.sp + (0x300#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov w2, #0x20
  refine stepA 0x1004414#64 13332 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0020#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0020#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movz32 _ _ _ rfl) ?_
  -- mov x4, x3
  refine stepA 0x1004418#64 13336 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 4#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x3, x8
  refine stepA 0x100441c#64 13340 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.regs.read 8#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov w5, wzr
  refine stepA 0x1004420#64 13344 (.logicalShift .W32 .ORR (.gpr 5#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 5#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hpc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  -- the registers so far
  refine reach_norm (fun b => { W b with
    regs := ((((((((((W b).regs.write 8#5 ((W b).regs.read 0#5)).write 22#5 ((W b).regs.read 2#5)).write
      23#5 ((W b).regs.read 1#5)).write 0#5 ((W b).sp + (0x300#12).zeroExtend 64)).write 1#5
      ((W b).sp + (0x300#12).zeroExtend 64)).write 2#5 ((0x0020#16).zeroExtend 64)).write 4#5
      ((W b).regs.read 3#5)).write 3#5 ((W b).regs.read 0#5)).write 5#5 0#64),
    vregs := (W b).vregs.write 0#5 0#128,
    pc := (W b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 })
    (fun b => rfl) ?_
  have hpc' : ∀ (n : Nat) b, (W b).pc + BitVec.ofNat 64 n = 0x10043fc#64 + BitVec.ofNat 64 n :=
    fun n b => by rw [hpc b]
  have w1 : ∀ b, Wrote (AGA p s b2 fs b) (W b).mem
      (((W b).mem.write64 (sp3 b2 + BitVec.ofNat 64 104) ((W b).regs.read 0#5)).write64
        (sp3 b2 + BitVec.ofNat 64 104 + 8#64) ((W b).regs.read 3#5)) := fun b =>
    Wrote.then64 _ (Wrote.then64 _ (Wrote.refl _ _) (fr_inA H b 104 8 (by omega)) (rwW b 104 8 (by omega)))
      (by rw [nf8]; exact fr_inA H b 112 8 (by omega)) (by rw [nf8]; exact rwW b 112 8 (by omega))
  have g1 : ∀ b, Code (((W b).mem.write64 (sp3 b2 + BitVec.ofNat 64 104) ((W b).regs.read 0#5)).write64
        (sp3 b2 + BitVec.ofNat 64 104 + 8#64) ((W b).regs.read 3#5)) := fun b =>
    code_wrote (hG.good b).1 (w1 b) (fun x hx => H.gwI b x hx.1)
  -- stp x8, x4, [sp, #104]
  refine stepStp 0x1004424#64 13348 (.gpr 8#5) (.gpr 4#5) (.Offset .sp 0x68#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun b => (W b).regs.read 0#5) (fun b => (W b).regs.read 3#5)
    rfl rfl (by decide) (by decide) hG.good (fun b => by simp only [hpc b]; rfl)
    (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b)
    (fun b => by show ((W b).sp + 0x68#64, none) = _; rw [hG.sp b])
    (fun b => rwW b 104 8 (by omega)) (fun b => by rw [nf8]; exact rwW b 112 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  -- stp q0, q0, [sp, #768]
  refine stepStpQ 0x1004428#64 13352 0#5 0#5 (.Offset .sp 0x300#64) (sp3 b2 + BitVec.ofNat 64 768)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b, (hG.good b).2.1, (hG.good b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b)
    (fun b => by show ((W b).sp + 0x300#64, none) = _; rw [hG.sp b])
    (fun b => (w1 b).rwN (rwW b 768 32 (by omega))) ?_
  obtain ⟨Y, hY⟩ : ∃ Y : Bool → State, Y = fun b => { W b with
      regs := ((((((((((W b).regs.write 8#5 ((W b).regs.read 0#5)).write 22#5 ((W b).regs.read 2#5)).write
        23#5 ((W b).regs.read 1#5)).write 0#5 ((W b).sp + (0x300#12).zeroExtend 64)).write 1#5
        ((W b).sp + (0x300#12).zeroExtend 64)).write 2#5 ((0x0020#16).zeroExtend 64)).write 4#5
        ((W b).regs.read 3#5)).write 3#5 ((W b).regs.read 0#5)).write 5#5 0#64),
      vregs := (W b).vregs.write 0#5 0#128,
      mem := kmem b2 (W b).mem ((W b).regs.read 0#5) ((W b).regs.read 3#5),
      pc := 0x100442c#64 } := ⟨_, rfl⟩
  refine reach_norm Y (fun b => by subst hY; rfl) ?_
  have hYm : ∀ b, (Y b).mem = kmem b2 (W b).mem (K) N := fun b => by
    subst hY; dsimp only; rw [hx0 b, hx3 b]
  have hYpc : ∀ b, (Y b).pc = 0x100442c#64 := fun b => by subst hY; rfl
  have hYr : ∀ b (i : BitVec 5), (Y b).regs.read i = if i = 5#5 then 0#64 else if i = 3#5 then K
      else if i = 4#5 then N else if i = 2#5 then BitVec.ofNat 64 32
      else if i = 1#5 then sp3 b2 + BitVec.ofNat 64 768 else if i = 0#5 then sp3 b2 + BitVec.ofNat 64 768
      else if i = 23#5 then p.iovAt else if i = 22#5 then BitVec.ofNat 64 p.iov.length
      else if i = 8#5 then K else (W b).regs.read i := fun b i => by
    subst hY; dsimp only; simp only [rd_write]
    rw [hx0 b, hx1 b, hx2 b, hx3 b, hG.sp b]; rfl
  have kw : ∀ b, Wrote (KA b2) (W b).mem (Y b).mem := fun b => by
    rw [hYm b]; exact kmem_w H _ _ _ (fun o n h => rwW b o n h)
  have wY : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (Y b).mem :=
    fun b => (hw b).trans (Q791.SealAsm1.Wrote.mono (kw b) fun a h => (ka_fr H h).1)
  have hYG : CG p s E b2 fs Y := by
    refine CG.ofWrote H hC (fun b => Q791.SealAsm1.Wrote.mono (kw b) fun a h => ⟨H.gw b (ka_fr H h).1, (ka_fr H h).2⟩)
      (fun b => by subst hY; rfl) (fun b => by subst hY; rfl) (fun b => by subst hY; rfl)
      (fun b => by subst hY; rfl) (fun b => by subst hY; rfl) (fun b i h1 h2 => ?_)
      (fun b => by subst hY; rfl) (fun b => by subst hY; rfl) (fun b => ?_) (fun b => ?_)
    · subst hY; dsimp only; rw [vread_write_ne _ _ _ _ (by rintro rfl; simp at h1)]
    · rw [hYr]; simp (config := { decide := true }) only [↓reduceIte]
    · rw [hYr]; simp (config := { decide := true }) only [↓reduceIte]
  have hfrY : ∀ b a, InBuf (sp3 b2 + BitVec.ofNat 64 768, 32) a → IsRw (Y b).mem a := fun b a ha => by
    obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
    exact (wY b).isRw (H.stkE b _ (fr_frame H 768 32 (by omega) i hi).1).1
  have hr5 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i ≠ 22#5 → i ≠ 23#5 →
      (Y b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 h3 => by
      rw [hYr]
      have : ∀ j : BitVec 5, j.toNat < 19 → i ≠ j := fun j hj e => by subst e; omega
      rw [if_neg (this 5#5 (by decide)), if_neg (this 3#5 (by decide)), if_neg (this 4#5 (by decide)),
        if_neg (this 2#5 (by decide)), if_neg (this 1#5 (by decide)), if_neg (this 0#5 (by decide)),
        if_neg h3, if_neg h2,
        if_neg (this 8#5 (by decide))]
  refine chC hk H Y hYG 0x100442c#64 13356
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ hYpc
    (sp3 b2 + BitVec.ofNat 64 768) (sp3 b2 + BitVec.ofNat 64 768) (K) N 0#64 32
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    (fun b => by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte])
    ?_ ?_ ?_ hfrY (fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_inA H b 768 32 (by omega) i hi) (Or.inl rfl)
    (fun T hGT hpcT hreg hmem hperm hout => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hk := C.hkb
    have hn := C.hnb
    rintro y (rfl | rfl | rfl | rfl)
    · exact ⟨by omega, by show (sp3 b2 + BitVec.ofNat 64 768).toNat + 32 ≤ _; rw [fr_toNat H _ (by omega)]; omega⟩
    · exact ⟨by omega, by show (K).toNat + 32 ≤ _; omega⟩
    · exact ⟨by omega, by show N.toNat + 12 ≤ _; omega⟩
    · exact ⟨by omega, by show (sp3 b2 + BitVec.ofNat 64 768).toNat + 32 ≤ _; rw [fr_toNat H _ (by omega)]; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl) a ha
    · obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_nsb H (by omega)
    · exact C.nsb3 (C.key_ns ha)
    · exact C.nsb3 (C.nonce_ns ha)
    · obtain ⟨i, hi, rfl⟩ := fr_inBuf H (by omega) ha
      exact fr_nsb H (by omega)
  · intro b
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl) a ha
    · exact isReadable_of_isRw (hfrY b a ha)
    · exact isReadable_congr ⟨(wY b).perm a, (wY b).vm a⟩ (C.kn b a (Or.inl ha)).2
    · exact isReadable_congr ⟨(wY b).perm a, (wY b).vm a⟩ (C.kn b a (Or.inr ha)).2
  -- after the key stream
  have hTY : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (Y b).mem (T b).mem :=
    fun b => ⟨fun x => (hperm b x).1, fun x => (hperm b x).2, fun x hx => hmem b x
      (fun h => hx (C.fr_nk (o := 768) (n := 32) (by omega) h)) (fun h => hx (fr_sb H h))⟩
  have h64 : ∀ b (o : Nat), o + 8 ≤ 768 →
      (T b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (Y b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o ho => read64_congr (P := fun a => ¬ InBuf (sp3 b2 + BitVec.ofNat 64 768, 32) a ∧
      ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha => hmem b a ha.1 ha.2) _ (fun i hi => ⟨fr_nin H (by omega) (by omega) (by omega),
        fr_nsb H (by omega)⟩)
  have kd : BufDisjoint (sp3 b2 + BitVec.ofNat 64 768, 32) (K, 32) := fun a h1 h2 =>
    C.key_ns h2 (C.fr_nk (o := 768) (n := 32) (by omega) h1)
  have nd : BufDisjoint (sp3 b2 + BitVec.ofNat 64 768, 32) (N, 12) := fun a h1 h2 =>
    C.nonce_ns h2 (C.fr_nk (o := 768) (n := 32) (by omega) h1)
  refine keyC2 C Q T ⟨hGT, fun b => by rw [hpcT b]; rfl,
    fun b => (hreg b 19#5 (by decide) (by decide)).trans ((hr5 b _ (by decide) (by decide) (by decide)).trans (hx19 b)),
    fun b => (hreg b 20#5 (by decide) (by decide)).trans ((hr5 b _ (by decide) (by decide) (by decide)).trans (hx20 b)),
    fun b => (hreg b 22#5 (by decide) (by decide)).trans (by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte]),
    fun b => (hreg b 23#5 (by decide) (by decide)).trans (by rw [hYr]; simp (config := { decide := true }) only [↓reduceIte]),
    fun b => (hreg b 24#5 (by decide) (by decide)).trans ((hr5 b _ (by decide) (by decide) (by decide)).trans (hG.x24 b)),
    fun b => (h64 b 104 (by omega)).trans (by rw [hYm b]; exact (kmem_104 H _ _ _ (fun o n h => rwW b o n h)).1),
    fun b => (h64 b 112 (by omega)).trans (by rw [hYm b]; exact (kmem_104 H _ _ _ (fun o n h => rwW b o n h)).2),
    fun b => (h64 b 120 (by omega)).trans ((read64_congr (P := fun a => ¬ KA b2 a) (kw b).rd _
      (fun i hi h => by
        rcases h with h | h
        · exact fr_nin H (o := 120) (o' := 104) (n := 16) (by omega) (by omega) (by omega) h
        · exact fr_nin H (o := 120) (o' := 768) (n := 32) (by omega) (by omega) (by omega) h)).trans
      (ho120 b)),
    fun b => (wY b).trans (hTY b), fun b => ?_⟩ hcont
  rw [hout b kd nd]
  unfold chOut pkey ckey cnon
  dsimp only
  rw [show readBytes (Y b).mem (sp3 b2 + BitVec.ofNat 64 768) 32 = List.replicate 32 0#8 by
      rw [hYm b]; exact kmem_zero _ _ _,
    readBytes_congr (fun j hj => (wY b).rd _ (C.key_ns (inBuf_add (by have := C.hkb; omega) hj))),
    readBytes_congr (fun j hj => (wY b).rd _ (C.nonce_ns (inBuf_add (by have := C.hnb; omega) hj)))]
  exact keygen_eq _ _

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCInv
/-!
# q791 `open_c_chacha`: the messages and the loop invariant

`adB`/`ctB`: the AD and the ciphertext of run `b` (entry memory), as `glueOpenOk` reads them.
`msgC p s b T`: the Poly1305 message after the AD, its padding and the first `T` ciphertext bytes.
`InOk p s T X`: every input byte at a global position `≥ T` still holds its entry value.
`LB`: what every state of the ciphertext loop keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

/-! ## Lists -/

theorem flatten_take_pre {α : Type} (bs : List (List α)) (j i : Nat) (hj : j < bs.length)
    (hi : i ≤ (bs[j]'hj).length) :
    bs.flatten.take (((bs.map List.length).take j).sum + i) =
      (bs.take j).flatten ++ (bs[j]'hj).take i := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hi
      simp [List.take_append_of_le_length hi]
    | succ j =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ, List.length_cons] at hj hi ⊢
      rw [Nat.add_assoc, List.take_length_add_append, ih j (by omega) hi, List.append_assoc]

theorem ctB_len (p : ApiArgs) (s : Bool → State) (b : Bool) : (ctB p s b).length = ctLen p := by
  unfold ctB ctLen lens; exact OpenErr.len_ct _ _

theorem adB_len (p : ApiArgs) (s : Bool → State) (b : Bool) : (adB p s b).length = adLen p := by
  unfold adB adLen
  induction p.adv with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, ih]
    simp [bufBytes, OpenErr.len_readBytes]

theorem readBytes_add (m : Memory) (a : BitVec 64) (i n : Nat) :
    readBytes m a (i + n) = readBytes m a i ++ readBytes m (a + BitVec.ofNat 64 i) n := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, add_add_ofNat]

/-- The ciphertext up to `pre j + i + n`, for `i + n ≤ ℓ_j`. -/
theorem ctB_take (p : ApiArgs) (s : Bool → State) (b : Bool) {j i n : Nat} (hj : j < p.iov.length)
    (hin : i + n ≤ (iv p j).2.2) :
    (ctB p s b).take (pre p j + i + n) =
      (ctB p s b).take (pre p j + i) ++ readBytes (s b).mem ((iv p j).2.1 + BitVec.ofNat 64 i) n := by
  have hl : ∀ k (hk : k < p.iov.length),
      ((p.iov.map fun v => bufBytes (s b).mem v.inBuf)[k]'(by simpa using hk)).length =
        (iv p k).2.2 := fun k hk => by
    simp [bufBytes, OpenErr.len_readBytes, Iovec.inBuf, iv_eq hk]
  have hpre : ((p.iov.map fun v => bufBytes (s b).mem v.inBuf).map List.length).take j =
      (lens p).take j := by
    congr 1
    simp only [List.map_map, lens]
    apply List.map_congr_left
    intro v _
    simp [Function.comp, bufBytes, OpenErr.len_readBytes, Iovec.inBuf]
  have e1 := flatten_take_pre (p.iov.map fun v => bufBytes (s b).mem v.inBuf) j (i + n)
    (by simpa using hj) (by rw [hl j hj]; omega)
  have e2 := flatten_take_pre (p.iov.map fun v => bufBytes (s b).mem v.inBuf) j i
    (by simpa using hj) (by rw [hl j hj]; omega)
  rw [hpre] at e1 e2
  unfold ctB
  rw [show pre p j + i + n = ((lens p).take j).sum + (i + n) by unfold pre; omega, e1,
    show pre p j + i = ((lens p).take j).sum + i by unfold pre; omega, e2, List.append_assoc]
  congr 1
  have hg : (p.iov.map fun v => bufBytes (s b).mem v.inBuf)[j]'(by simpa using hj) =
      readBytes (s b).mem (iv p j).2.1 (iv p j).2.2 := by
    simp [bufBytes, Iovec.inBuf, iv_eq hj]
  rw [hg, readBytes_take _ _ (by omega : i + n ≤ (iv p j).2.2),
    readBytes_take _ _ (by omega : i ≤ (iv p j).2.2), readBytes_add]

/-- The whole ciphertext. -/
theorem ctB_take_all (p : ApiArgs) (s : Bool → State) (b : Bool) :
    (ctB p s b).take (ctLen p) = ctB p s b := by
  exact List.take_of_length_le (Nat.le_of_eq (ctB_len p s b))

/-! ## The states -/

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCCmp
/-!
# q791 generic `static_c`: the tag comparison (0x100480c), for any computed tag

`cmpSegC`: `Q791.GOpenAsm1.acmpSeg` with the computed tag at `sp + 0x280` an arbitrary `tv b`
(`AtKC`, the generic `Q791.OpenC.AtKC`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem cmpSegC {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s E : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (T : Bool → State)
    (H : AHyp p s E b2 fs) (tv : Bool → Bytes) (hT : AtKC p s E b2 fs tv T)
    (htl : p.tagLen ≤ 16) (htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48)
    (htns : ∀ a, InBuf (p.tag.1, p.tagLen) a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a)
    (htrd : ∀ b a, InBuf (p.tag.1, p.tagLen) a → IsReadable (s b).mem a)
    (hok : ∀ b, (tv b).take p.tagLen = readBytes (E b).mem p.tag.1 p.tagLen ↔ p.ok = true)
    (hcont : ∀ U, AGen p s E b2 fs U → (∀ b, (U b).pc = if p.ok then 0x1004860#64 else 0x1004820#64) →
      Reach k s U Q) :
    Reach k s T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have hG := hT.gen
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  -- ldr x1, [sp, #0x78]
  refine stepLdr 0x100480c#64 14348 .W64 .X64 1#5 (.Offset .sp 0x78#64)
    (sp3 b2 + BitVec.ofNat 64 120) (fun _ => p.tag.1) rfl rfl (by decide) (by decide) rfl
    hG.good hT.pc (hne _ (by decide) (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 120 8 (by omega)) (fun b => ?_) ?_
  · show ((T b).sp + 0x78#64, none) = _
    rw [hG.sp b]
  · simp only [ldVal, Mem.readSized]
    exact hT.o120 b
  -- add x0, sp, #0x280
  refine stepA 0x1004810#64 14352 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 0#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x24
  refine stepA 0x1004814#64 14356 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl CRYPTO_memcmp
  refine stepA 0x1004818#64 14360 (.bl 0x19d4#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x19d4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide) (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) (fun b => rfl) ?_
  have e640 : (0x280#12).zeroExtend 64 = BitVec.ofNat 64 640 := rfl
  have hGU : AGen p s E b2 fs (fun b => { T b with
    regs := ((((T b).regs.write 1#5 p.tag.1).write 0#5
      ((T b).sp + (0x280#12).zeroExtend 64)).write 2#5 ((T b).regs.read 24#5)).write 30#5
      0x100481c#64,
    pc := cryptoMemcmpAddr }) := by
    refine AGen.ofWrote H hG (fun b => Wrote.refl _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hx24 := hG.x24
  refine areach_leaf (ChachaPolyCt.memcmpOk k hk)
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨sp3 b2 + BitVec.ofNat 64 640, p.tag.1, p.tagLen⟩⟩
    H hGU (fun _ => rfl) 0x100481c#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun U hGT hpcT hpost => ?_)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [cmpShape]; omega)⟩,
      by simp [cmpShape], by simp [cmpShape], by simp [cmpShape], fun i hi h => ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, trivial⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cmpShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = sp3 b2 + BitVec.ofNat 64 640
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e640]
      · show _ = p.tag.1
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · show _ = len64 p.tagLen
        dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hx24 b]; rfl
    · simp only [cmpShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl)
      · refine ⟨by show p.tagLen < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 640).toNat + p.tagLen ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
      · exact ⟨by show p.tagLen < 2 ^ 64; omega, by show p.tag.1.toNat + p.tagLen ≤ 2 ^ 64; omega⟩
    · simp only [cmpShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        exact isReadable_of_isRw ((hGU.mem b).isRw (H.stk b _ (H.frame 640 p.tagLen (by omega) i hi).1).1)
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (htrd b a ha)
    · simp [cmpShape]
    · simp only [cmpShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil]
      rintro x (rfl | rfl) a ha
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
        show ¬ stackBelow p.stackLo (T b).sp _
        rw [hG.sp b]; exact H.nsb (by omega)
      · intro h'
        exact htns a ha (H.sub (H.hsb (by rw [← hG.sp b]; exact h')))
    · simp [cmpShape]
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (T b).sp.toNat; rw [hG.sp b]; omega,
        by show (T b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (H.hsb ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hx24, hx24]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [plainSecOut, Secrets.afterCall, callSec] using h')
  · rintro b c ⟨x, hx, -⟩
    simp [cmpShape] at hx
  · -- the comparison's result
    have hz : ∀ b, (retInt (U b) = 0#32) ↔ p.ok = true := by
      intro b
      rw [(hpost b).2, ← hok b]
      show readBytes (T b).mem _ p.tagLen = readBytes (T b).mem p.tag.1 p.tagLen ↔ _
      rw [hT.tagk b, ← readBytes_take _ _ htl, hT.tagv b]
    -- cbz w0
    refine stepA 0x100481c#64 14364 (.cbz .W32 false (.gpr 0#5) 0x44#64)
      (fun _ t => { t with pc := if p.ok then t.pc + 0x44#64 else t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [exec_cbz32 _ _ _ rfl]
      have := hz b
      unfold retInt at this
      change (BitVec.setWidth 32 ((U b).regs.read 0#5) = 0#32) ↔ _ at this
      by_cases ho : p.ok = true
      · rw [if_pos (this.2 ho), if_pos ho]
      · rw [if_neg (fun h => ho (this.1 h)), if_neg ho]
    refine hcont _ (hGT.pcUpd _) (fun b => ?_)
    show (if p.ok then (U b).pc + 0x44#64 else (U b).pc + 4#64) = _
    rw [hpcT b]
    split <;> rfl

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCTag
/-!
# q791 generic `static_c`: `calc_tag_post` (0x10047f8), `CRYPTO_memcmp` and the verdict

`tagSeg`: from `AtF` (the whole ciphertext absorbed), `calc_tag_post(sp+0x80, sp+0x280, ct_len,
ad_len)` (`CalcTag.calc_tag`) leaves RFC 8439's tag at `sp + 0x280` (`tail_eq`), then the shared
comparison (`cmpSegC`) and `Q791.GOpenAsm1.afinS`/`afinF` to the static's return. The
comparison's condition is `StaticPre.ok` (`VerdictT`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

/-! ## The message -/

theorem num8_eq (n : Nat) : numTo8LeBytes n = CalcTag.le64 (BitVec.ofNat 64 n) := by
  unfold numTo8LeBytes CalcTag.le64
  apply List.map_congr_left
  intro i hi
  have hi : i < 8 := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem pad16_eq (x : Bytes) :
    pad16 x = List.replicate (CalcTag.padLen (BitVec.ofNat 64 x.length)) 0#8 := by
  unfold pad16 CalcTag.padLen
  simp only [BitVec.toNat_ofNat]
  split
  · rw [show (16 - x.length % 2 ^ 64 % 16) % 16 = 0 by omega]; rfl
  · congr 1; omega

/-- RFC 8439's MAC data: the message absorbed before `calc_tag_post`, then its tail. -/
theorem tail_eq (p : ApiArgs) (s : Bool → State) (b : Bool) :
    msgC p s b (ctLen p) ++ CalcTag.tailMsg (BitVec.ofNat 64 (ctLen p)) (BitVec.ofNat 64 (adLen p)) =
      macData (adB p s b) (ctB p s b) := by
  unfold msgC CalcTag.tailMsg macData
  rw [ctB_take_all, pad16_eq (ctB p s b), num8_eq, num8_eq, ctB_len, adB_len]
  simp only [List.append_assoc]

theorem msgC_len (p : ApiArgs) (s : Bool → State) (b : Bool) (T : Nat) :
    (msgC p s b T).length = mlenC p T := by
  unfold msgC mlenC pad16
  rw [List.length_append, List.length_append, adB_len, List.length_take, ctB_len]
  split <;> simp

/-! ## Helpers -/

theorem reach_gen {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, (∀ b, U b = S b) → Reach k s₀ U Q) : Reach k s₀ S Q := h S (fun _ => rfl)

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}

theorem CG.ofSame {X U : Bool → State} (hG : CG p s E b2 fs X)
    (h : ∀ b, U b = { X b with regs := (U b).regs, pc := (U b).pc, pstate := (U b).pstate })
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5) : CG p s E b2 fs U := by
  have := hG.regUpd (fun b => (U b).regs) (fun b => (U b).pstate) (fun b => (U b).pc) h31 h29
  rw [show U = _ from funext h]
  exact this

end

/-! ## The segment -/

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- From `calc_tag_post`'s call to the end. -/
theorem tagSeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hErr : ErrOk (kernelProgram k) HInv EInv) {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}
    (C : CC k HInv EInv env p s E b2 fs K N PRep) {R : BitVec 64}
    (SP : StaticPre HInv EInv env p s E b2 fs K N R) {Q : (Bool → State) → Prop}
    (hcont : ∀ U, StaticOut HInv EInv env p s E b2 fs R U → Reach k s U Q)
    (X : Bool → State) (hX : AtF p s E b2 fs K N PRep X) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have fs120 := H.fs120
  have hG := hX.lb.gen
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    H.low
  -- add x0, sp, #0x80
  refine stepA 0x10047f8#64 14328 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.sp + (0x080#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hX.pc (hne _ (by decide) (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- add x1, sp, #0x280
  refine stepA 0x10047fc#64 14332 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x280#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.sp + (0x280#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hX.pc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x22
  refine stepA 0x1004800#64 14336 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 22#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hX.pc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x3, x21
  refine stepA 0x1004804#64 14340 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.regs.read 21#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hX.pc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl calc_tag_post
  refine stepA 0x1004808#64 14344 (.bl 0xfffffffffffffa08#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffffa08#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by simp only [hX.pc b]; rfl) (hne _ (by decide) (by decide))
    (fun b => exec_bl _ _) ?_
  refine reach_gen fun U hU => ?_
  have hUpc : ∀ b, (U b).pc = 0x1004210#64 := fun b => by
    rw [hU b]; dsimp only; rw [hX.pc b]; rfl
  have hUr : ∀ b (i : BitVec 5), 4 ≤ i.toNat → i ≠ 30#5 → (U b).regs.read i = (X b).regs.read i :=
    fun b i h1 h2 => by
      rw [hU b]; dsimp only
      rw [rd_ne _ _ _ _ h2, rd_ne _ _ _ _ (by rintro rfl; simp at h1),
        rd_ne _ _ _ _ (by rintro rfl; simp at h1), rd_ne _ _ _ _ (by rintro rfl; simp at h1),
        rd_ne _ _ _ _ (by rintro rfl; simp at h1)]
  have hGU : CG p s E b2 fs U := CG.ofSame hG (fun b => by rw [hU b])
    (fun b => hUr b _ (by decide) (by decide)) (fun b => hUr b _ (by decide) (by decide))
  have hUm : ∀ b, (U b).mem = (X b).mem := fun b => by rw [hU b]
  have hfrS : ∀ b, ∀ o n, o + n ≤ 864 → ∀ a, InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a →
      IsRw (U b).mem a ∧ ¬ InImage a := fun b o n h a ha => by
    obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
    have := H.stk b _ (fr_frame H o n h i hi).1
    exact ⟨(hGU.mem b).isRw this.1, this.2⟩
  have hsb3 : (sp3 b2).toNat < (s false).sp.toNat := by
    rw [H.sp false, toNat_add_of _ _ (by omega)]; omega
  have hU0 : ∀ b, (U b).regs.read 0#5 = qst b2 := fun b => by
    rw [hU b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hG.sp b]; rfl
  have hU1 : ∀ b, (U b).regs.read 1#5 = sp3 b2 + BitVec.ofNat 64 640 := fun b => by
    rw [hU b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hG.sp b]; rfl
  have hU2 : ∀ b, (U b).regs.read 2#5 = BitVec.ofNat 64 (ctLen p) := fun b => by
    rw [hU b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hX.x22 b
  have hU3 : ∀ b, (U b).regs.read 3#5 = BitVec.ofNat 64 (adLen p) := fun b => by
    rw [hU b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hX.lb.x21 b
  have hU30 : ∀ b, (U b).regs.read 30#5 = 0x100480c#64 := fun b => by
    rw [hU b]; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hX.pc b]; rfl
  refine CalcTag.calc_tag C.hP (c31 := p.sec.regs 31) (stackLo := p.stackLo) (spv := sp3 b2)
    (st := qst b2) (tag := sp3 b2 + BitVec.ofNat 64 640) (ret := 0x100480c#64)
    (clen := BitVec.ofNat 64 (ctLen p)) (adlen := BitVec.ofNat 64 (adLen p))
    (mlen := mlenC p (ctLen p)) U ⟨hGU.good, hGU.il, fun b => hGU.envOk H b, hUpc, hU0,
      hU1, hU2, hU3, hU30, hGU.sp, by omega,
      fun b => by rw [H.sp b, toNat_add_of _ _ (by omega)]; omega,
      fun b a h1 h2 => ne_ra (H.ra b) (fun e => by subst e; simp at h2)
        (fun e => by subst e; simp at h2),
      by omega, by omega,
      fun b a ha => by
        have := H.stk b a (fr_sb H ha)
        exact ⟨(hGU.mem b).isRw this.1, this.2⟩,
      by show (sp3 b2 + BitVec.ofNat 64 128).toNat + 512 ≤ _; rw [fr_toNat H _ (by omega)]; omega,
      by show (sp3 b2 + BitVec.ofNat 64 640).toNat + 16 ≤ _; rw [fr_toNat H _ (by omega)]; omega,
      fun b a ha => (hfrS b 128 512 (by omega) a ha).1,
      fun b a ha => (hfrS b 640 16 (by omega) a ha).1,
      fun a ha => by
        obtain ⟨i, hi, rfl⟩ := fr_inBuf H (o := 128) (n := 512) (by omega) ha
        exact fr_nsb H (by omega),
      fun a ha => by
        obtain ⟨i, hi, rfl⟩ := fr_inBuf H (o := 640) (n := 16) (by omega) ha
        exact fr_nsb H (by omega),
      fun a ha => (hfrS false 128 512 (by omega) a ha).2,
      fun a ha hf => (hfrS false 640 16 (by omega) a ha).2 (frozen_image hf),
      fun a h1 h2 => by
        simp only [stBuf, InBuf, InRange] at h1 h2
        rw [fr_toNat H _ (by omega)] at h1 h2
        omega,
      fun b => ⟨pkey E K N b, msgC p s b (ctLen p), msgC_len p s b _, by rw [hUm b]; exact hX.lb.rep b⟩,
      ⟨fun a => by rw [(hGU.mem false).perm, (hGU.mem true).perm]; exact lperm a,
        fun a => by rw [(hGU.mem false).vm, (hGU.mem true).vm]; exact lvm a,
        by rw [hGU.os, hGU.os]; exact los, by rw [hGU.tp, hGU.tp]; exact ltp, hGU.fpsr, hGU.excl,
        hGU.x31⟩⟩ (fun T hT => ?_)
  -- after calc_tag_post
  have hTm : ∀ b a, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a →
      (T b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
    rw [← hUm b]
    exact hT.mem b a (fun h => ha (C.fr_nk (o := 128) (n := 512) (by omega) h))
      (fun h => ha (C.fr_nk (o := 640) (n := 16) (by omega) h)) (fun h => ha (fr_sb H h))
  have hfA : ∀ b o n, o + n ≤ 864 → ∀ a, InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a →
      AGA p s b2 fs b a := fun b o n h a ha => by
    obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
    exact fr_inA H b o n h i hi
  have wT : ∀ b, Wrote (AGA p s b2 fs b) (U b).mem (T b).mem := fun b =>
    ⟨hT.perm b, hT.vm b, fun a ha => hT.mem b a
      (fun h => ha (hfA b 128 512 (by omega) a h)) (fun h => ha (hfA b 640 16 (by omega) a h))
      (fun h => ha ⟨H.gw b (fr_sb H h), fr_sbR H h⟩)⟩
  have hGT : CG p s E b2 fs T := ⟨hT.good, hT.il, hT.sp, fun b => (hGU.mem b).trans
      (Q791.SealAsm1.Wrote.mono (wT b) fun a h => h.1),
    fun b => (hT.os b).trans (hGU.os b), fun b => (hT.tp b).trans (hGU.tp b),
    fun b i h1 h2 => (hT.v8 b i h1 h2).trans (hGU.v8 b i h1 h2), hT.agree.fpsr, hT.agree.excl,
    hT.agree.x31,
    fun b => fsl_congr (hGU.slot b) (by omega) H.fs120 (fun a ha => (wT b).rd a (fun h => h.2 ha)),
    fun b => (hT.regs b 29#5 (by decide) (by decide)).trans (hGU.x29 b)⟩
  have htb : p.tag.1.toNat + p.tagLen ≤ 2 ^ 48 := by
    have := obuf_bound (C.hA false) (oall_of_ins (otag_in (p := p))); rw [C.htag] at this
    exact this
  have tagI : ∀ a, InBuf (p.tag.1, p.tagLen) a → InBuf p.tag a := fun a ha => by
    unfold InBuf at *; rw [C.htag]; exact ha
  have tagNs : ∀ a, InBuf (p.tag.1, p.tagLen) a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun a ha => by
    rw [← H.sp false]; exact obuf_ns (C.hA false) (oall_of_ins otag_in) (tagI a ha)
  refine cmpSegC hk p s E b2 fs _ T H
    (fun b => aeadTag (ckey E K b) (cnon E N b) (adB p s b) (ctB p s b))
    ⟨hGT.toA (fun b => (hT.regs b 24#5 (by decide) (by decide)).trans
        ((hUr b _ (by decide) (by decide)).trans (hX.x24 b))),
      hT.pc, fun b => ?_, fun b => ?_, fun b => ?_⟩ C.htl16 htb tagNs
    (fun b a ha => obuf_rd (C.hA b) otag_in (tagI a ha))
    (fun b => by
      rw [C.hok b]
      unfold VerdictT
      have et : readBytes (E b).mem p.tag.1 p.tagLen = bufBytes (s b).mem p.tag := by
        unfold bufBytes; rw [C.htag]
        exact readBytes_congr (fun j hj =>
          (H.tmem b).rd _ (tagNs _ (inBuf_add (x := (p.tag.1, p.tagLen)) htb hj)))
      rw [et]
      exact ⟨fun h => ⟨C.htag, C.hsmall, h⟩, fun h => h.2.2⟩)
    (fun V hGV hpcV => ?_)
  · rw [read64_congr (P := fun a => ¬ InBuf (stBuf (qst b2)) a ∧
        ¬ InBuf (sp3 b2 + BitVec.ofNat 64 640, 16) a ∧ ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a h => hT.mem b a h.1 h.2.1 h.2.2) _ (fun i hi => ⟨fr_nin H (by omega) (by omega) (by omega),
        fr_nin H (by omega) (by omega) (by omega), fr_nsb H (by omega)⟩), hUm b]
    exact hX.lb.o120 b
  · rw [hT.tagv b (pkey E K N b) (msgC p s b (ctLen p)) (by rw [hUm b]; exact hX.lb.rep b), tail_eq]
    rfl
  · refine readBytes_congr (fun j hj => ?_)
    have hin := inBuf_add (x := (p.tag.1, p.tagLen)) htb hj
    rw [hTm b _ (fun h => tagNs _ hin (H.sub h)), (hG.mem b).rd _ (tag_ngw (C.hA b) (tagI _ hin))]
    exact ((H.tmem b).rd _ (tagNs _ hin)).symm
  cases hb : p.ok
  · exact afinF C.hH hErr env p s E b2 fs K N R SP H Q hcont C.h30 C.hreg7 C.hstkO V hGV
      (fun b => by rw [hpcV b, hb]; rfl) hb
  · exact afinS C.hH hErr env p s E b2 fs K N R SP H Q hcont V hGV
      (fun b => by rw [hpcV b, hb]; rfl) hb

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCLem
/-!
# q791 generic `static_c`: facts the loop segments share

The argument arrays (readable, unchanged since entry), the AD padding constant at 0x10003b0, the
input and output buffers of the iovecs, and how `LB` survives a leaf call whose footprint is a
frame buffer or an output range.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem exec_addlsl (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (hsh : sh < 64) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with
          regs := s.regs.write d (s.regs.read n + s.regs.read m <<< sh),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add,
    Nat.mod_eq_of_lt hsh]

theorem cond_ne_bv (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).snd = decide (x ≠ y) := by
  simp only [ConditionHolds, addWC_z]
  by_cases h : x = y <;> simp [h]

theorem cond_eq_bv (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).snd = decide (x = y) := by
  simp only [ConditionHolds, addWC_z]

theorem add_ofNat_inj (a : BitVec 64) {x y : Nat} (hx : a.toNat + x < 2 ^ 64) (hy : a.toNat + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_add_of _ _ hx, toNat_add_of _ _ hy] at this
    omega
  · rintro rfl; rfl

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

/-! ## The arrays -/

/-- A word of an argument array: readable, and as on entry. -/
theorem CC.arr64 (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {x : Buf} (hx : x ∈ (glueOpenShape p).arrays) (o : Nat) (ho : o + 8 ≤ x.2) (b : Bool) :
    (X b).mem.canRead (x.1 + BitVec.ofNat 64 o) 8 = true ∧
      (X b).mem.read64 (x.1 + BitVec.ofNat 64 o) = (s b).mem.read64 (x.1 + BitVec.ofNat 64 o) := by
  have h := fun i (hi : i < 8) => oarr_ok (C.hA b) hx (i := o + i) (by omega)
  refine ⟨canRead_r fun i hi => ?_, read64_congr (P := fun a => ¬ GW p (glueOpenShape p) (s b) a)
    (fun a ha => (hG.mem b).rd a ha) _ fun i hi => ?_⟩
  · rw [add_add_ofNat]
    exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ (h i hi).1
  · rw [add_add_ofNat]; exact (h i hi).2

/-- The words of the `j`-th iovec. -/
theorem CC.iov64 (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {j : Nat} (hj : j < p.iov.length) (b : Bool) :
    ((X b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j)) 8 = true ∧
      (X b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j)) = (iv p j).1) ∧
    ((X b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) 8 = true ∧
      (X b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 8)) = (iv p j).2.1) ∧
    ((X b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (X b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (iv p j).2.2) := by
  obtain ⟨v1, v2, v3⟩ := iv_vals (C.hGP b) hj
  have a1 := C.arr64 hG oiov_arr (24 * j) (by simp; omega) b
  have a2 := C.arr64 hG oiov_arr (24 * j + 8) (by simp; omega) b
  have a3 := C.arr64 hG oiov_arr (24 * j + 16) (by simp; omega) b
  exact ⟨⟨a1.1, a1.2.trans v1⟩, ⟨a2.1, a2.2.trans v2⟩, ⟨a3.1, a3.2.trans v3⟩⟩

/-- The words of the `j`-th AD chunk. -/
theorem CC.adv64 (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {j : Nat} (hj : j < p.adv.length) (b : Bool) :
    ((X b).mem.canRead (p.advAt + BitVec.ofNat 64 (16 * j)) 8 = true ∧
      (X b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j)) = (av p j).1) ∧
    ((X b).mem.canRead (p.advAt + BitVec.ofNat 64 (16 * j + 8)) 8 = true ∧
      (X b).mem.read64 (p.advAt + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 (av p j).2) := by
  obtain ⟨v1, v2⟩ := av_vals (C.hGP b) hj
  have a1 := C.arr64 hG oad_arr (16 * j) (by simp; omega) b
  have a2 := C.arr64 hG oad_arr (16 * j + 8) (by simp; omega) b
  exact ⟨⟨a1.1, a1.2.trans v1⟩, ⟨a2.1, a2.2.trans v2⟩⟩

theorem CC.iovB (C : CC k HInv EInv env p s E b2 fs K N PRep) : p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 :=
  obuf_bound (C.hA false) (oall_of_arrays oiov_arr)

theorem CC.advB (C : CC k HInv EInv env p s E b2 fs K N PRep) : p.advAt.toNat + 16 * p.adv.length ≤ 2 ^ 48 :=
  obuf_bound (C.hA false) (oall_of_arrays oad_arr)

/-! ## The iovecs' buffers -/

theorem CC.inB (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length) :
    (iv p j).2.1.toNat + (iv p j).2.2 ≤ 2 ^ 48 :=
  obuf_bound (C.hA false) (oall_of_ins (iv_in_mem hj))

theorem CC.outB (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length) :
    (iv p j).1.toNat + (iv p j).2.2 ≤ 2 ^ 48 :=
  obuf_bound (C.hA false) (oall_of_outs (iv_out_mem hj))

theorem CC.inNsF (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length)
    {a : BitVec 64} (ha : InBuf ((iv p j).2.1, (iv p j).2.2) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  rw [← C.H.sp false]; exact obuf_ns (C.hA false) (oall_of_ins (iv_in_mem hj)) ha

theorem CC.inNs (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length)
    {a : BitVec 64} (ha : InBuf ((iv p j).2.1, (iv p j).2.2) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  exact C.H.ns96 (by rw [← C.H.sp false]; exact obuf_ns (C.hA false) (oall_of_ins (iv_in_mem hj)) ha)

theorem CC.outNs (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length)
    {a : BitVec 64} (ha : InBuf ((iv p j).1, (iv p j).2.2) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  exact C.H.ns96 (by rw [← C.H.sp false]; exact obuf_ns (C.hA false) (oall_of_outs (iv_out_mem hj)) ha)

theorem CC.adNsF (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.adv.length)
    {a : BitVec 64} (ha : InBuf (av p j) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  rw [← C.H.sp false]; exact obuf_ns (C.hA false) (oall_of_ins (av_mem hj)) ha

theorem CC.adNs (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.adv.length)
    {a : BitVec 64} (ha : InBuf (av p j) a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  exact C.H.ns96 (by rw [← C.H.sp false]; exact obuf_ns (C.hA false) (oall_of_ins (av_mem hj)) ha)

theorem CC.inRd (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {j : Nat} (hj : j < p.iov.length) (b : Bool)
    {a : BitVec 64} (ha : InBuf ((iv p j).2.1, (iv p j).2.2) a) : IsReadable (X b).mem a :=
  isReadable_congr ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩ (obuf_rd (C.hA b) (iv_in_mem hj) ha)

theorem CC.adRd (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {j : Nat} (hj : j < p.adv.length) (b : Bool)
    {a : BitVec 64} (ha : InBuf (av p j) a) : IsReadable (X b).mem a :=
  isReadable_congr ⟨(hG.mem b).perm a, (hG.mem b).vm a⟩ (obuf_rd (C.hA b) (av_mem hj) ha)

theorem CC.outRw (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    {j : Nat} (hj : j < p.iov.length) (b : Bool)
    {a : BitVec 64} (ha : InBuf ((iv p j).1, (iv p j).2.2) a) : IsRw (X b).mem a :=
  (hG.mem b).isRw (obuf_rw (C.hA b) (iv_out_mem hj) ha)

theorem CC.outGA (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length) (b : Bool)
    {a : BitVec 64} (ha : InBuf ((iv p j).1, (iv p j).2.2) a) : AGA p s b2 fs b a := by
  refine ⟨ogw_out (iv_out_mem hj) ha, fun h => ?_⟩
  have h' := obuf_ns (C.hA false) (oall_of_outs (iv_out_mem hj)) ha
  rw [C.H.sp false] at h'
  apply h'
  have := C.H.f3
  have := C.H.lo
  have := C.H.efs
  unfold InRange at h; unfold stackBelow
  omega

/-- A sub-range of a buffer. -/
theorem inBuf_sub {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i n : Nat} (hin : i + n ≤ x.2)
    {a : BitVec 64} (ha : InBuf (x.1 + BitVec.ofNat 64 i, n) a) : InBuf x a := by
  unfold InBuf InRange at *
  rw [toNat_add_of _ _ (by omega)] at ha
  omega

/-- A byte of a sub-range, by its index. -/
theorem inBuf_sub_eq {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i n : Nat} (hin : i + n ≤ x.2)
    {a : BitVec 64} (ha : InBuf (x.1 + BitVec.ofNat 64 i, n) a) :
    ∃ t, t < n ∧ a = x.1 + BitVec.ofNat 64 (i + t) := by
  unfold InBuf InRange at ha
  rw [toNat_add_of _ _ (by omega)] at ha
  refine ⟨a.toNat - (x.1.toNat + i), by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by omega)]
  dsimp only at ha
  omega

theorem sub_bound {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i n : Nat} (hin : i + n ≤ x.2) :
    n < 2 ^ 64 ∧ (x.1 + BitVec.ofNat 64 i).toNat + n ≤ 2 ^ 64 := by
  refine ⟨by omega, ?_⟩
  rw [toNat_add_of _ _ (by omega)]; omega

/-- Same-or-disjoint for the same sub-range of an iovec's output and input. -/
theorem CC.sd (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.iov.length) {i n : Nat}
    (hin : i + n ≤ (iv p j).2.2) :
    SameOrDisjoint ((iv p j).1 + BitVec.ofNat 64 i, n) ((iv p j).2.1 + BitVec.ofNat 64 i, n) := by
  rcases iv_sd (C.hA false) hj with h | h
  · left; simp only at h ⊢; rw [h]
  · right
    intro a h1 h2
    exact h a (inBuf_sub (x := ((iv p j).1, (iv p j).2.2)) (C.outB hj) hin h1)
      (inBuf_sub (x := ((iv p j).2.1, (iv p j).2.2)) (C.inB hj) hin h2)

/-! ## The frame -/

theorem CG.frRw (H : AHyp p s E b2 fs) {X : Bool → State} (hG : CG p s E b2 fs X) (b : Bool) {o n : Nat}
    (h : o + n ≤ 864) {a : BitVec 64} (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) :
    IsRw (X b).mem a := by
  obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
  exact (hG.mem b).isRw (H.stk b _ (fr_frame H o n h i hi).1).1

theorem frGA (H : AHyp p s E b2 fs) (b : Bool) {o n : Nat} (h : o + n ≤ 864) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) : AGA p s b2 fs b a := by
  obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
  exact fr_inA H b o n h i hi

theorem frNs (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 864) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) : ¬ stackBelow p.stackLo (sp3 b2) a := by
  obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
  exact fr_nsb H (by omega)

theorem frSb (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 864) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
  obtain ⟨i, hi, rfl⟩ := fr_inBuf H h ha
  exact (fr_frame H o n h i hi).1

theorem frBound (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 864) :
    n < 2 ^ 64 ∧ (sp3 b2 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by
  have := H.f3
  have := H.lo
  have := H.h48
  by_cases hn : n = 0
  · subst hn; exact ⟨by omega, by have := (sp3 b2 + BitVec.ofNat 64 o).isLt; omega⟩
  · exact ⟨by omega, by rw [fr_toNat H o (by omega)]; omega⟩

/-- Two disjoint frame buffers. -/
theorem frDis (H : AHyp p s E b2 fs) {o1 n1 o2 n2 : Nat} (h1 : o1 + n1 ≤ 864) (h2 : o2 + n2 ≤ 864)
    (ho2 : o2 < 864) (h : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) :
    BufDisjoint (sp3 b2 + BitVec.ofNat 64 o1, n1) (sp3 b2 + BitVec.ofNat 64 o2, n2) := by
  intro a ha hb
  obtain ⟨i, hi, rfl⟩ := fr_inBuf H h1 ha
  exact fr_nin H (by omega) (by omega) (by omega) hb

/-- A frame buffer and a buffer outside the stack. -/
theorem frDisNs (H : AHyp p s E b2 fs) {o n : Nat} (h : o + n ≤ 864) {B : Buf}
    (hB : ∀ a, InBuf B a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    BufDisjoint (sp3 b2 + BitVec.ofNat 64 o, n) B :=
  fun a ha hb => hB a hb (frSb H h ha)

/-! ## Keeping `LB` through a leaf call -/

/-- After a call that wrote `B` (and the stack below `sp3`): a frame word apart from `B`. -/
theorem keep64 (H : AHyp p s E b2 fs) {Y T : State} {B : Buf}
    (hm : ∀ a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a → T.mem.read8 a = Y.mem.read8 a)
    (o : Nat) (ho : o + 8 ≤ 864)
    (hB : ∀ i, i < 8 → ¬ InBuf B (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    T.mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = Y.mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
  read64_congr (P := fun a => ¬ InBuf B a ∧ ¬ stackBelow p.stackLo (sp3 b2) a)
    (fun a h => hm a h.1 h.2) _ (fun i hi => ⟨hB i hi, fr_nsb H (by omega)⟩)

/-- A frame buffer `[o', o' + n)` misses the frame word at `o`. -/
theorem frB (H : AHyp p s E b2 fs) {o' n o : Nat} (h1 : o' < 864) (h2 : o + 8 ≤ 864)
    (h : o + 8 ≤ o' ∨ o' + n ≤ o) :
    ∀ i, i < 8 → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 o', n) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi hin => fr_nin H (o := o) (i := i) (o' := o') (n := n) (by omega) (by omega) (by omega) hin

/-- A buffer outside the stack misses every frame word. -/
theorem nsB (H : AHyp p s E b2 fs) {B : Buf}
    (hB : ∀ a, InBuf B a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) {o : Nat}
    (h2 : o + 8 ≤ 864) :
    ∀ i, i < 8 → ¬ InBuf B (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi hin => hB _ hin (fr_frame H o 8 h2 i hi).1

/-- `InOk` survives a call that wrote a frame buffer (or nothing outside the stack). -/
theorem CC.inokF (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} {Y Z : Bool → State} {B : Buf}
    (hB : ∀ a, InBuf B a → stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a)
    (hm : ∀ b a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a → (Z b).mem.read8 a = (Y b).mem.read8 a)
    (h : InOk p s T Y) : InOk p s T Z := by
  intro b j i hj hi hT
  have hin := inBuf_add (C.inB hj) hi
  rw [hm b _ (fun h' => C.inNs hj hin (hB _ h')) (fun h' => C.inNs hj hin (fr_sb C.H h'))]
  exact h b j i hj hi hT

/-- `InOk T'` survives a call that wrote the output range `[i₀, i₀ + n)` of iovec `j₀`, all of it
before `T'`. -/
theorem CC.inokO (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} {Y Z : Bool → State}
    {j₀ i₀ n : Nat} (hj₀ : j₀ < p.iov.length) (hin : i₀ + n ≤ (iv p j₀).2.2)
    (hT : pre p j₀ + i₀ + n ≤ T)
    (hm : ∀ b a, ¬ InBuf ((iv p j₀).1 + BitVec.ofNat 64 i₀, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
      (Z b).mem.read8 a = (Y b).mem.read8 a)
    (h : InOk p s T Y) : InOk p s T Z := by
  intro b j i hj hi hT'
  have hinb := inBuf_add (C.inB hj) hi
  rw [hm b _ (fun h' => ?_) (fun h' => C.inNs hj hinb (fr_sb C.H h'))]
  · exact h b j i hj hi hT'
  · obtain ⟨t, ht, e⟩ := inBuf_sub_eq (x := ((iv p j₀).1, (iv p j₀).2.2)) (C.outB hj₀) hin h'
    obtain ⟨rfl, rfl⟩ := oi_eq (C.hA false) hj₀ (by omega) hj hi e.symm
    have := pre_mono p (Nat.le_refl j₀)
    omega

/-- `InOk` for a smaller bound. -/
theorem InOk.mono {T T' : Nat} {X : Bool → State} (h : InOk p s T X) (hT : T ≤ T') :
    InOk p s T' X := fun b j i hj hi h' => h b j i hj hi (by omega)

/-- The current bytes of an input range at or after `T` are the ciphertext's. -/
theorem InOk.bytes {T : Nat} {X : Bool → State} (h : InOk p s T X) (b : Bool) {j i n : Nat}
    (hj : j < p.iov.length) (hin : i + n ≤ (iv p j).2.2) (hT : T ≤ pre p j + i) :
    readBytes (X b).mem ((iv p j).2.1 + BitVec.ofNat 64 i) n =
      readBytes (s b).mem ((iv p j).2.1 + BitVec.ofNat 64 i) n := by
  refine readBytes_congr fun t ht => ?_
  rw [add_add_ofNat]
  exact h b j (i + t) hj (by omega) (by omega)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCStep
/-!
# q791 generic `static_c`: abstract one-instruction steps from a `CG` state

Each wrapper runs one instruction in lockstep and hands the continuation an opaque state `U` with
`CG`, its `pc`, the registers kept (`KR U S l`: every register outside `l`), the written values,
and memory and flags as before. Proofs chain these facts instead of normalizing state terms.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

theorem KR.trans {U V S : Bool → State} {l1 l2 : List (BitVec 5)} (h1 : KR V U l1)
    (h2 : KR U S l2) : KR V S (l1 ++ l2) := fun b j hj => by
  rw [List.mem_append, not_or] at hj
  exact (h1 b j hj.1).trans (h2 b j hj.2)

theorem KR.refl (S : Bool → State) : KR S S [] := fun _ _ _ => rfl

theorem KR.mono {U S : Bool → State} {l l' : List (BitVec 5)} (h : KR U S l)
    (hl : ∀ j, j ∈ l → j ∈ l') : KR U S l' := fun b j hj => h b j (fun h' => hj (hl j h'))

/-- A register outside `l`, by `decide`. -/
theorem KR.get {U S : Bool → State} {l : List (BitVec 5)} (h : KR U S l) (b : Bool) (j : BitVec 5)
    (hj : j ∉ l := by decide) : (U b).regs.read j = (S b).regs.read j := h b j hj

/-- Registers from `x19` on, when `l` lists only lower ones. -/
theorem KR.hi {U S : Bool → State} {l : List (BitVec 5)} (h : KR U S l)
    (hl : ∀ j ∈ l, j.toNat < 19) (b : Bool) (i : BitVec 5) (hi : 19 ≤ i.toNat) :
    (U b).regs.read i = (S b).regs.read i :=
  h b i fun hm => by have := hl i hm; omega

/-- `mov wd, wm`. -/
theorem exec_movw (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (w32 (s.regs.read m)), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, w32]

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := exec_movx0 s d hd

/-! ## Small facts -/

theorem pcn {U : Bool → State} {a off c : BitVec 64} (h : ∀ b, (U b).pc = a + off)
    (e : a + off = c := by decide) : ∀ b, (U b).pc = c := fun b => (h b).trans e

theorem eam_off (s : State) (n : BitVec 5) (imm : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode s (.Offset (.gpr n) imm) = (s.regs.read n + imm, none) := by
  simp [evalAddrMode, CpuState.readReg64, hn]

theorem mem2 {P : Buf → Prop} {x y : Buf} (hx : P x) (hy : P y) : ∀ z ∈ [x, y], P z := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem addz (a : BitVec 64) (x : Nat) (imm : BitVec 12) :
    a + BitVec.ofNat 64 x + imm.zeroExtend 64 = a + BitVec.ofNat 64 (x + imm.toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := imm.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem ofNat_add2 (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add]

theorem ofNat_sub2 {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem and15 (n : Nat) : BitVec.ofNat 64 n &&& 0x000000000000000f#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have e : (0x000000000000000f#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The zero bytes at 0x10003b0 (the AD padding of the C path). -/
theorem pad0_bytes (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 16) :
    s.mem.read8 (0x10003b0#64 + BitVec.ofNat 64 i) = 0#8 ∧
      IsReadable s.mem (0x10003b0#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x3b0 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x3b0 + i)
      = 0x10003b0#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  have hz : ∀ j, j < 16 → scriptElfAt (0x3b0 + j) = 0#8 := by decide +kernel
  have hpr : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  exact ⟨this.2.2.trans (hz i hi), ⟨_, this.1, hpr⟩, this.2.1⟩

theorem pad0_eq {n : Nat} (hn : n ≤ 16) {a : BitVec 64} (ha : InBuf (0x10003b0#64, n) a) :
    ∃ i, i < n ∧ a = 0x10003b0#64 + BitVec.ofNat 64 i := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  refine ⟨a.toNat - 0x10003b0, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem pad0_img {n : Nat} (hn : n ≤ 16) {a : BitVec 64} (ha : InBuf (0x10003b0#64, n) a) :
    InImage a := by
  unfold InBuf InRange at ha
  simp only [BitVec.toNat_ofNat] at ha
  unfold InImage InRange
  simp only [BitVec.toNat_ofNat]
  omega

theorem pad0_rb (s : State) (h : ImageLoaded s) (n : Nat) (hn : n ≤ 16) :
    readBytes s.mem 0x10003b0#64 n = List.replicate n 0#8 := by
  unfold readBytes
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp only [List.length_map, List.length_range] at h1
  exact (pad0_bytes s h i (by omega)).1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64}

/-- After a call writing the frame buffer `[o, o + n)` (and the stack below `sp3`). -/
theorem wrF (H : AHyp p s E b2 fs) {Y T : State} {o n : Nat} (h : o + n ≤ 864)
    (hm : ∀ a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
      T.mem.read8 a = Y.mem.read8 a)
    (hp : ∀ a, T.mem.perm a = Y.mem.perm a ∧ T.mem.vmMeta a = Y.mem.vmMeta a) :
    Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) Y.mem T.mem :=
  ⟨fun a => (hp a).1, fun a => (hp a).2,
    fun a ha => hm a (fun h' => ha (frSb H h h')) (fun h' => ha (fr_sb H h'))⟩

/-- An image address is not on the stack. -/
theorem img_ns (H : AHyp p s E b2 fs) {a : BitVec 64} (h : InImage a) :
    ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := fun h' => (H.stk false a h').2 h

end

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {k : State → State}
  {Q : (Bool → State) → Prop}

/-- A register write. -/
theorem sW {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (d : BitVec 5) (v : Bool → BitVec 64) (h31 : (31#5 : BitVec 5) ≠ d) (h29 : (29#5 : BitVec 5) ≠ d)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (v b), pc := (S b).pc + 4#64 })
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d] →
      (∀ b, (U b).regs.read d = v b) → (∀ b, (U b).mem = (S b).mem) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepA pcv o i (fun b t => { t with regs := t.regs.write d (v b), pc := t.pc + 4#64 })
    hdec ha ho h4 hi hcov hbase hG.good hpc hra hx ?_ hm
  exact h _ (hG.regUpd' (fun b => (S b).regs.write d (v b)) (fun b => (S b).pc + 4#64)
    (fun b => rd_ne _ _ _ _ h31) (fun b => rd_ne _ _ _ _ h29))
    (fun b => by dsimp only; rw [hpc b])
    (fun b j hj => rd_ne _ _ _ _ (fun e => hj (by rw [e]; exact List.mem_singleton_self _)))
    (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- A register write and new flags. -/
theorem sWF {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (d : BitVec 5) (v : Bool → BitVec 64) (ps : Bool → PState) (h31 : (31#5 : BitVec 5) ≠ d)
    (h29 : (29#5 : BitVec 5) ≠ d)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (v b), pstate := ps b, pc := (S b).pc + 4#64 })
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d] →
      (∀ b, (U b).regs.read d = v b) → (∀ b, (U b).mem = (S b).mem) →
      (∀ b, (U b).pstate = ps b) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepA pcv o i
    (fun b t => { t with regs := t.regs.write d (v b), pstate := ps b, pc := t.pc + 4#64 })
    hdec ha ho h4 hi hcov hbase hG.good hpc hra hx ?_ hm
  exact h _ (hG.regUpd (fun b => (S b).regs.write d (v b)) ps (fun b => (S b).pc + 4#64)
    (fun b => rd_ne _ _ _ _ h31) (fun b => rd_ne _ _ _ _ h29))
    (fun b => by dsimp only; rw [hpc b])
    (fun b j hj => rd_ne _ _ _ _ (fun e => hj (by rw [e]; exact List.mem_singleton_self _)))
    (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- New flags only. -/
theorem sF {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ps : Bool → PState)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := ps b, pc := (S b).pc + 4#64 })
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [] →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = ps b) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepA pcv o i (fun b t => { t with pstate := ps b, pc := t.pc + 4#64 })
    hdec ha ho h4 hi hcov hbase hG.good hpc hra hx ?_ hm
  exact h _ (hG.regUpd (fun b => (S b).regs) ps (fun b => (S b).pc + 4#64)
    (fun b => rfl) (fun b => rfl))
    (fun b => by dsimp only; rw [hpc b]) (fun b j hj => rfl) (fun b => rfl) (fun b => rfl)

/-- A jump (or a branch whose direction is known): only `pc` changes. -/
theorem sB {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : BitVec 64)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := (S b).pc + off })
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + off) → KR U S [] →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepA pcv o i (fun b t => { t with pc := t.pc + off })
    hdec ha ho h4 hi hcov hbase hG.good hpc hra hx ?_ hm
  exact h _ (hG.pcUpd (fun b => (S b).pc + off))
    (fun b => by dsimp only; rw [hpc b]) (fun b j hj => rfl) (fun b => rfl) (fun b => rfl)

/-- `ldr x_d` of a doubleword from readable memory. -/
theorem sLd {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (h29 : (29#5 : BitVec 5) ≠ d)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea 8 = true)
    (hv : ∀ b, (S b).mem.read64 ea = v b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d] →
      (∀ b, (U b).regs.read d = v b) → (∀ b, (U b).mem = (S b).mem) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31 : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  refine stepLdrR pcv o d addr ea v hdec ha ho h4 hd hG.good hpc hra hal hea hr hv ?_ hm
  exact h _ (hG.regUpd' (fun b => (S b).regs.write d (v b)) (fun b => pcv + 4#64)
    (fun b => rd_ne _ _ _ _ h31) (fun b => rd_ne _ _ _ _ h29))
    (fun b => rfl)
    (fun b j hj => rd_ne _ _ _ _ (fun e => hj (by rw [e]; exact List.mem_singleton_self _)))
    (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- `ldp x_d1, x_d2` of two doublewords from readable memory. -/
theorem sLdp {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (h29a : (29#5 : BitVec 5) ≠ d1) (h29b : (29#5 : BitVec 5) ≠ d2) (hne : d1 ≠ d2)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 8 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d1, d2] →
      (∀ b, (U b).regs.read d1 = v1 b) → (∀ b, (U b).regs.read d2 = v2 b) →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31a : (31#5 : BitVec 5) ≠ d1 := fun e => by subst e; simp at h1
  have h31b : (31#5 : BitVec 5) ≠ d2 := fun e => by subst e; simp at h2
  refine stepLdpR pcv o d1 d2 addr ea v1 v2 hdec ha ho h4 h1 h2 hG.good hpc hra hal hea hr1 hr2
    hv1 hv2 ?_ hm
  exact h _ (hG.regUpd' (fun b => ((S b).regs.write d1 (v1 b)).write d2 (v2 b)) (fun b => pcv + 4#64)
    (fun b => (rd_ne _ _ _ _ h31b).trans (rd_ne _ _ _ _ h31a))
    (fun b => (rd_ne _ _ _ _ h29b).trans (rd_ne _ _ _ _ h29a)))
    (fun b => rfl)
    (fun b j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      show (((S b).regs.write d1 (v1 b)).write d2 (v2 b)).read j = _
      rw [rd_ne _ _ _ _ hj.2, rd_ne _ _ _ _ hj.1])
    (fun b => by
      show (((S b).regs.write d1 (v1 b)).write d2 (v2 b)).read d1 = _
      rw [rd_ne _ _ _ _ hne, rd_same])
    (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

end

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

/-- `LB` through register-only steps. -/
theorem LB.mv {T : Nat} {X Z : Bool → State} (h : LB p s E b2 fs K N PRep T X) (hG : CG p s E b2 fs Z)
    (hm : ∀ b, (Z b).mem = (X b).mem)
    (h21 : ∀ b, (Z b).regs.read 21#5 = (X b).regs.read 21#5) : LB p s E b2 fs K N PRep T Z :=
  ⟨hG, fun b => by rw [hm b]; exact h.o104 b, fun b => by rw [hm b]; exact h.o112 b,
    fun b => by rw [hm b]; exact h.o120 b, fun b => (h21 b).trans (h.x21 b),
    fun b j i hj hi hT => by rw [hm b]; exact h.inok b j i hj hi hT,
    fun b => by rw [hm b]; exact h.rep b⟩

/-- `LB` through a call that writes only `B` (apart from the frame's `[104, 640)`) and the stack
below `sp3`. -/
theorem LB.call (H : AHyp p s E b2 fs) {T : Nat} {X Z : Bool → State} (h : LB p s E b2 fs K N PRep T X)
    (hG : CG p s E b2 fs Z) {B : Buf}
    (hm : ∀ b a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a →
      (Z b).mem.read8 a = (X b).mem.read8 a)
    (hB : ∀ o, 104 ≤ o → o < 640 → ¬ InBuf B (sp3 b2 + BitVec.ofNat 64 o))
    (h21 : ∀ b, (Z b).regs.read 21#5 = (X b).regs.read 21#5)
    (hok : InOk p s T Z) : LB p s E b2 fs K N PRep T Z := by
  have k64 : ∀ b o, 104 ≤ o → o + 8 ≤ 128 →
      (Z b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o h1 h2 => keep64 H (hm b) o (by omega)
      (fun i hi => by rw [add_add_ofNat]; exact hB _ (by omega) (by omega))
  refine ⟨hG, fun b => (k64 b 104 (by omega) (by omega)).trans (h.o104 b),
    fun b => (k64 b 112 (by omega) (by omega)).trans (h.o112 b),
    fun b => (k64 b 120 (by omega) (by omega)).trans (h.o120 b),
    fun b => (h21 b).trans (h.x21 b), hok, fun b => ?_⟩
  rw [show readBytes (Z b).mem (qst b2) 512 = readBytes (X b).mem (qst b2) 512 from
    readBytes_congr fun i hi => by
      show (Z b).mem.read8 (sp3 b2 + BitVec.ofNat 64 128 + BitVec.ofNat 64 i) = _
      exact hm b _ (by rw [add_add_ofNat]; exact hB _ (by omega) (by omega)) (fr_nsb H (by omega))]
  exact h.rep b

theorem CG.spal (H : AHyp p s E b2 fs) {X : Bool → State} (hG : CG p s E b2 fs X) (b : Bool) (imm : BitVec 64) :
    checkAddrSPAligned (X b) (.Offset .sp imm) = true := by
  have := H.f3
  unfold checkAddrSPAligned checkRegSPAligned
  show ((X b).sp &&& 0xf#64 == 0#64) = true
  rw [hG.sp b]; exact aligned_of _ (by omega)

theorem CG.frRwN (H : AHyp p s E b2 fs) {X : Bool → State} (hG : CG p s E b2 fs X) (b : Bool) {o n : Nat}
    (h : o + n ≤ 864) : RwN (X b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
  (hG.mem b).rwN (fr_rwS H b o n h)

theorem CG.frRd (H : AHyp p s E b2 fs) {X : Bool → State} (hG : CG p s E b2 fs X) (b : Bool) {o : Nat}
    (h : o + 8 ≤ 864) : (X b).mem.canRead (sp3 b2 + BitVec.ofNat 64 o) 8 = true :=
  canRead_rw (hG.frRwN H b h)

theorem inBuf_nil {x : BitVec 64} {a : BitVec 64} : ¬ InBuf (x, 0) a := by
  unfold InBuf InRange; dsimp only; omega

end


section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {k : State → State}
  {Q : (Bool → State) → Prop}

theorem exec_negr (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (0#64 - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, addWC_sub]

attribute [local irreducible] Mem.write64 Mem.read64 in
/-- `str x_t, [sp, #off]` into the frame. -/
theorem sStF (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (rt : Reg) (imm : BitVec 64) (off : Nat)
    (hdec : decode (word o) = some (.str .X64 rt (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (himm : imm = BitVec.ofNat 64 off) (hoff : off + 8 ≤ 864)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (v : Bool → BitVec 64) (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [] →
      (∀ b, (U b).mem = (S b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v b)) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepStr pcv o .X64 rt (.Offset .sp imm) (sp3 b2 + BitVec.ofNat 64 off) v hdec ha ho h4
    hG.good hpc hra (fun b => hG.spal H b imm)
    (fun b => by show ((S b).sp + imm, none) = _; rw [hG.sp b, himm]) (fun b => hG.frRwN H b hoff)
    hv ?_ hm
  have w : ∀ b, Wrote (AGA p s b2 fs b) (S b).mem
      ((S b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v b)) := fun b =>
    Wrote.w64 _ (fr_inA H b off 8 hoff) (hG.frRwN H b hoff)
  exact h _ (CG.ofWrote H hG w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (fun b => rfl) (fun b j _ => rfl) (fun b => rfl) (fun b => rfl)

/-- A frame word apart from a frame store. -/
theorem r64_fr (H : AHyp p s E b2 fs) (m : Memory) (v : BitVec 64) {o o' : Nat} (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o + 8 ≤ 864) (ho' : o' + 8 ≤ 864) :
    (m.write64 (sp3 b2 + BitVec.ofNat 64 o') v).read64 (sp3 b2 + BitVec.ofNat 64 o) =
      m.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
  r64w64 _ _ _ o o' h (by omega) (by omega)

end


theorem read8_write64_out (m : Memory) (a v x : BitVec 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hx : ¬ InBuf (a, 8) x) : (m.write64 a v).read8 x = m.read8 x := by
  apply read8_write64_off
  unfold Off
  unfold InBuf InRange at hx
  dsimp only at hx
  rw [BitVec.toNat_sub]
  have := x.isLt
  omega

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

/-- `LB` through a frame store outside `[104, 640)`. -/
theorem LB.st64 (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} {X U : Bool → State}
    (h : LB p s E b2 fs K N PRep T X) (hG : CG p s E b2 fs U) {off : Nat} (hoff : off + 8 ≤ 104 ∨ 640 ≤ off)
    (hoff2 : off + 8 ≤ 864) (v : Bool → BitVec 64)
    (hm : ∀ b, (U b).mem = (X b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v b))
    (h21 : ∀ b, (U b).regs.read 21#5 = (X b).regs.read 21#5) : LB p s E b2 fs K N PRep T U := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hm' : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 off, 8) a → ¬ stackBelow p.stackLo (sp3 b2) a →
      (U b).mem.read8 a = (X b).mem.read8 a := fun b a ha _ => by
    rw [hm b]; exact read8_write64_out _ _ _ _ (by rw [fr_toNat H _ (by omega)]; omega) ha
  refine h.call H hG hm' (fun o h1 h2 ha => ?_) h21
    (C.inokF (B := (sp3 b2 + BitVec.ofNat 64 off, 8)) (fun a ha => frSb H hoff2 ha) hm' h.inok)
  unfold InBuf InRange at ha
  dsimp only at ha
  rw [fr_toNat H _ (by omega), fr_toNat H _ (by omega)] at ha
  omega

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCAd
/-!
# q791 generic `static_c`: the AD loop and its padding (0x100443c-0x1004494)

`AdI j`: at the loop's head (0x1004448) with the first `j` AD chunks absorbed. `AdE`: after the
loop (0x1004468), the whole AD absorbed. `AdP`: after the padding (0x1004488).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem adPre_len (p : ApiArgs) (s : Bool → State) (b : Bool) (j : Nat) :
    (adPre p s b j).length = adPL p j := by
  unfold adPre adPL
  rw [List.length_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [Function.comp, bufBytes, OpenErr.len_readBytes]

theorem adPre_succ (p : ApiArgs) (s : Bool → State) (b : Bool) {j : Nat} (hj : j < p.adv.length) :
    adPre p s b (j + 1) = adPre p s b j ++ bufBytes (s b).mem (av p j) := by
  unfold adPre
  rw [List.take_succ, List.map_append, List.flatten_append, List.getElem?_eq_getElem hj, av_eq hj]
  simp

theorem adPL_succ (p : ApiArgs) {j : Nat} (hj : j < p.adv.length) :
    adPL p (j + 1) = adPL p j + (av p j).2 := by
  unfold adPL
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hj, av_eq hj]
  simp

theorem adPre_all (p : ApiArgs) (s : Bool → State) (b : Bool) :
    adPre p s b p.adv.length = adB p s b := by
  unfold adPre adB; rw [List.take_length]

theorem adPL_all (p : ApiArgs) : adPL p p.adv.length = adLen p := by
  unfold adPL adLen; rw [List.take_length]

theorem msgC0 (p : ApiArgs) (s : Bool → State) (b : Bool) :
    msgC p s b 0 = adB p s b ++ pad16 (adB p s b) := by
  simp [msgC]

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

theorem CC.avB (C : CC k HInv EInv env p s E b2 fs K N PRep) {j : Nat} (hj : j < p.adv.length) :
    (av p j).1.toNat + (av p j).2 ≤ 2 ^ 48 :=
  obuf_bound (C.hA false) (oall_of_ins (av_mem hj))

/-- `LB 0` from the facts after the AD. -/
theorem CC.lb0 (C : CC k HInv EInv env p s E b2 fs K N PRep) {X : Bool → State} (hG : CG p s E b2 fs X)
    (o104 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 104) = K)
    (o112 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 112) = N)
    (o120 : ∀ b, (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1)
    (x21 : ∀ b, (X b).regs.read 21#5 = BitVec.ofNat 64 (adLen p))
    (wst : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (X b).mem)
    (rep : ∀ b, PRep (qst b2) (readBytes (X b).mem (qst b2) 512) (pkey E K N b)
      (adB p s b ++ pad16 (adB p s b))) : LB p s E b2 fs K N PRep 0 X :=
  ⟨hG, o104, o112, o120, x21,
    fun b j i hj hi _ => ((wst b).rd _ (C.inNs hj (inBuf_add (C.inB hj) hi))).trans
      ((C.H.tmem b).rd _ (C.inNsF hj (inBuf_add (C.inB hj) hi))),
    fun b => by rw [msgC0]; exact rep b⟩

end

section
variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- One AD chunk. -/
theorem adBody (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (j : Nat) (X : Bool → State) (hX : AdI p s E b2 fs K N PRep j X)
    (hI : ∀ Y, AdI p s E b2 fs K N PRep (j + 1) Y → Reach k s Y Q)
    (hE : ∀ Y, AdE p s E b2 fs K N PRep Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hj := hX.lt
  have hAB := C.advB
  have hab := C.avB hj
  have hA := C.adv64 hX.gen hj
  -- ldp x1, x2, [x19]
  refine sLdp hX.gen 0x1004448#64 13384 1#5 2#5 (.Offset (.gpr 19#5) 0#64)
    (p.advAt + BitVec.ofNat 64 (16 * j)) (fun _ => (av p j).1) (fun _ => BitVec.ofNat 64 (av p j).2)
    rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) hX.pc
    (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, hX.x19 b, BitVec.add_zero])
    (fun b => (hA b).1.1) (fun b => by rw [nf8]; exact (hA b).2.1)
    (fun b => (hA b).1.2) (fun b => by rw [nf8]; exact (hA b).2.2)
    (fun U1 g1 pc1 k1 r1 r2 m1 _ => ?_)
  -- add x0, sp, #0x80
  refine sW g1 0x100444c#64 13388 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    0#5 (fun b => (U1 b).sp + (0x080#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addfromsp _ _ _ rfl) (fun U2 g2 pc2 k2 r0 m2 _ => ?_)
  have hm21 : ∀ b, (U2 b).mem = (X b).mem := fun b => (m2 b).trans (m1 b)
  have hbuf : ∀ b, readBytes (X b).mem (av p j).1 (av p j).2 = bufBytes (s b).mem (av p j) :=
    fun b => readBytes_congr fun i hi => ((hX.wst b).rd _ (C.adNs hj (inBuf_add hab hi))).trans
      ((C.H.tmem b).rd _ (C.adNsF hj (inBuf_add hab hi)))
  -- bl CRYPTO_poly1305_update
  refine pupdC C.hP H U2 g2 0x1004450#64 13392
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc2) (qst b2) (av p j).1 (av p j).2 (adPL p j)
    (fun b => by rw [r0 b, g1.sp b]; rfl)
    (fun b => (k2.get b 1#5).trans (r1 b)) (fun b => (k2.get b 2#5).trans (r2 b))
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · dsimp only; exact ⟨by omega, by omega⟩
      · exact frBound H (by omega))
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun a ha h' => C.adNs hj ha (fr_sb H h')
      · exact fun a ha => frNs H (o := 128) (by omega) ha)
    (fun b a ha => C.adRd g2 hj b ha) (fun b a ha => g2.frRw H b (o := 128) (by omega) ha)
    (fun b a ha => frGA H b (o := 128) (by omega) ha)
    (frDisNs H (o := 128) (by omega) (fun a ha => C.adNs hj ha))
    (fun b => ⟨pkey E K N b, adPre p s b j, adPre_len p s b j, by rw [hm21 b]; exact hX.rep b⟩)
    (fun T gT pcT regT memT permT repT => ?_)
  have kTX : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (X b).regs.read i := fun b i h1 h2 => by
    rw [regT b i h1 h2, (k2.trans k1).hi (by decide) b i h1]
  have hA' := C.adv64 gT hj
  -- ldr x8, [x19, #8]
  refine sLd gT 0x1004454#64 13396 8#5 (.Offset (.gpr 19#5) 8#64)
    (p.advAt + BitVec.ofNat 64 (16 * j + 8)) (fun _ => BitVec.ofNat 64 (av p j).2) rfl rfl
    (by decide) (by decide) rfl (by decide) (pcn pcT) (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, kTX b 19#5 (by decide) (by decide), hX.x19 b, nf8])
    (fun b => (hA' b).2.1) (fun b => (hA' b).2.2) (fun U3 g3 pc3 k3 r8 m3 _ => ?_)
  -- add x19, x19, #16
  refine sW g3 0x1004458#64 13400 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x010#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
    (hne _ (by decide) (by decide))
    19#5 (fun b => (U3 b).regs.read 19#5 + (0x010#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r19 m4 _ => ?_)
  -- cmp x19, x20
  refine sF g4 0x100445c#64 13404 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide))
    (fun b => (AddWithCarry64 ((U4 b).regs.read 19#5) (~~~((U4 b).regs.read 20#5)) true).snd)
    (fun b => exec_cmp _ _ _ rfl rfl) (fun U5 g5 pc5 k5 m5 ps5 => ?_)
  -- add x21, x8, x21
  refine sW g5 0x1004460#64 13408 (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 8#5) (.gpr 21#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide))
    21#5 (fun b => (U5 b).regs.read 8#5 + (U5 b).regs.read 21#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U6 g6 pc6 k6 r21 m6 ps6 => ?_)
  -- the facts before the branch
  have e19 : ∀ b, (U4 b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * (j + 1)) := fun b => by
    rw [r19 b, k3.get b 19#5, kTX b 19#5 (by decide) (by decide), hX.x19 b, addz,
      show (0x010#12 : BitVec 12).toNat = 16 from rfl, show 16 * j + 16 = 16 * (j + 1) by omega]
  have e20 : ∀ b, (U4 b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length) := fun b => by
    rw [k4.get b 20#5, k3.get b 20#5, kTX b 20#5 (by decide) (by decide), hX.x20 b]
  have hcnd : ∀ b, ConditionHolds .NE (U6 b).pstate = decide (j + 1 ≠ p.adv.length) := fun b => by
    rw [ps6 b, ps5 b, cond_ne_bv, e19 b, e20 b, decide_eq_decide, ne_eq, ne_eq,
      add_ofNat_inj _ (by omega) (by omega)]
    constructor <;> intro h1 h2 <;> apply h1 <;> omega
  have e21 : ∀ b, (U6 b).regs.read 21#5 = BitVec.ofNat 64 (adPL p (j + 1)) := fun b => by
    rw [r21 b, k5.get b 8#5, k4.get b 8#5, r8 b, k5.get b 21#5, k4.get b 21#5, k3.get b 21#5,
      kTX b 21#5 (by decide) (by decide), hX.x21 b, ofNat_add2, adPL_succ p hj, Nat.add_comm]
  have kk := k6.trans (k5.trans (k4.trans k3))
  have g20 : ∀ b, (U6 b).regs.read 20#5 = p.advAt + BitVec.ofNat 64 (16 * p.adv.length) :=
    fun b => (k6.get b 20#5).trans ((k5.get b 20#5).trans (e20 b))
  have g19 : ∀ b, (U6 b).regs.read 19#5 = p.advAt + BitVec.ofNat 64 (16 * (j + 1)) :=
    fun b => (k6.get b 19#5).trans ((k5.get b 19#5).trans (e19 b))
  have g22 : ∀ b, (U6 b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length :=
    fun b => (kk.get b 22#5).trans ((kTX b 22#5 (by decide) (by decide)).trans (hX.x22 b))
  have g23 : ∀ b, (U6 b).regs.read 23#5 = p.iovAt :=
    fun b => (kk.get b 23#5).trans ((kTX b 23#5 (by decide) (by decide)).trans (hX.x23 b))
  have g24 : ∀ b, (U6 b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen :=
    fun b => (kk.get b 24#5).trans ((kTX b 24#5 (by decide) (by decide)).trans (hX.x24 b))
  have hmT : ∀ b, (U6 b).mem = (T b).mem :=
    fun b => (m6 b).trans ((m5 b).trans ((m4 b).trans (m3 b)))
  have wT : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (E b).mem (U6 b).mem :=
    fun b => by
      rw [hmT b]
      exact (hX.wst b).trans (by
        rw [← hm21 b]; exact wrF H (o := 128) (n := 512) (by omega) (memT b) (permT b))
  have o64 : ∀ b (o : Nat), o + 8 ≤ 128 → (U6 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) =
      (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) := fun b o ho => by
    rw [hmT b, ← hm21 b]
    exact keep64 H (memT b) o (by omega)
      (frB H (o' := 128) (n := 512) (by omega) (by omega) (Or.inl (by omega)))
  have rp : ∀ b, PRep (qst b2) (readBytes (U6 b).mem (qst b2) 512) (pkey E K N b)
      (adPre p s b (j + 1)) := fun b => by
    rw [hmT b, adPre_succ p s b hj, ← hbuf b, ← hm21 b]
    exact repT b _ _ (by rw [hm21 b]; exact hX.rep b)
  by_cases hn : j + 1 = p.adv.length
  · -- b.ne not taken
    refine sB g6 0x1004464#64 13412 (.bCond .NE 0xffffffffffffffe4#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide)) 4#64
      (fun b => exec_bcond_f _ _ _ (by rw [hcnd b]; simp [hn])) (fun U7 g7 pc7 k7 m7 _ => ?_)
    refine hE U7 ⟨g7, pcn pc7, fun b => ?_, fun b => (k7.get b 22#5).trans (g22 b),
      fun b => (k7.get b 23#5).trans (g23 b), fun b => (k7.get b 24#5).trans (g24 b),
      fun b => by rw [m7 b, o64 b 104 (by omega)]; exact hX.o104 b,
      fun b => by rw [m7 b, o64 b 112 (by omega)]; exact hX.o112 b,
      fun b => by rw [m7 b, o64 b 120 (by omega)]; exact hX.o120 b,
      fun b => by rw [m7 b]; exact wT b, fun b => ?_⟩
    · rw [k7.get b 21#5, e21 b, hn, adPL_all]
    · rw [m7 b, ← adPre_all, ← hn]; exact rp b
  · -- b.ne taken
    refine sB g6 0x1004464#64 13412 (.bCond .NE 0xffffffffffffffe4#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
      0xffffffffffffffe4#64
      (fun b => exec_bcond_t _ _ _ (by rw [hcnd b]; simp [hn])) (fun U7 g7 pc7 k7 m7 _ => ?_)
    exact hI U7 ⟨g7, pcn pc7, by omega, fun b => (k7.get b 19#5).trans (g19 b),
      fun b => (k7.get b 20#5).trans (g20 b), fun b => (k7.get b 21#5).trans (e21 b),
      fun b => (k7.get b 22#5).trans (g22 b),
      fun b => (k7.get b 23#5).trans (g23 b), fun b => (k7.get b 24#5).trans (g24 b),
      fun b => by rw [m7 b, o64 b 104 (by omega)]; exact hX.o104 b,
      fun b => by rw [m7 b, o64 b 112 (by omega)]; exact hX.o112 b,
      fun b => by rw [m7 b, o64 b 120 (by omega)]; exact hX.o120 b,
      fun b => by rw [m7 b]; exact wT b, fun b => by rw [m7 b]; exact rp b⟩

/-- The AD loop. -/
theorem adLoop (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (hE : ∀ Y, AdE p s E b2 fs K N PRep Y → Reach k s Y Q) :
    ∀ (m j : Nat) (X : Bool → State), p.adv.length - j = m → AdI p s E b2 fs K N PRep j X →
      Reach k s X Q := by
  intro m
  induction m with
  | zero => intro j X hm hX; have := hX.lt; omega
  | succ m ih =>
    intro j X hm hX
    exact adBody hk C j X hX (fun Y hY => ih (j + 1) Y (by omega) hY) hE

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The AD padding (0x1004468-0x1004484). -/
theorem adPad (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (X : Bool → State) (hX : AdE p s E b2 fs K N PRep X)
    (hP : ∀ Y, AdP p s E b2 fs K N PRep Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  -- ands x8, x21, #0xf
  refine sWF hX.gen 0x1004468#64 13416
    (.logicalImm .W64 .ANDS (.gpr 8#5) (.gpr 21#5) 0x000000000000000f#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
    8#5 (fun b => (X b).regs.read 21#5 &&& 0x000000000000000f#64)
    (fun b => andsPS ((X b).regs.read 21#5) 0x000000000000000f#64) (by decide) (by decide)
    (fun b => exec_ands _ _ _ _ rfl rfl) (fun U1 g1 pc1 k1 r8 m1 ps1 => ?_)
  have e8 : ∀ b, (U1 b).regs.read 8#5 = BitVec.ofNat 64 (adLen p % 16) := fun b => by
    rw [r8 b, hX.x21 b, and15]
  by_cases h0 : adLen p % 16 = 0
  · -- b.eq taken
    refine sB g1 0x100446c#64 13420 (.bCond .EQ 0x000000000000001c#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      0x000000000000001c#64
      (fun b => exec_bcond_t _ _ _ (by
        rw [ps1 b, cond_eq_ands, hX.x21 b, and15, h0]; rfl)) (fun U2 g2 pc2 k2 m2 _ => ?_)
    have kk := k2.trans k1
    refine hP U2 ⟨g2, pcn pc2, fun b => (kk.get b 21#5).trans (hX.x21 b),
      fun b => (kk.get b 22#5).trans (hX.x22 b), fun b => (kk.get b 23#5).trans (hX.x23 b),
      fun b => (kk.get b 24#5).trans (hX.x24 b),
      fun b => by rw [m2 b, m1 b]; exact hX.o104 b, fun b => by rw [m2 b, m1 b]; exact hX.o112 b,
      fun b => by rw [m2 b, m1 b]; exact hX.o120 b, fun b => by rw [m2 b, m1 b]; exact hX.wst b,
      fun b => ?_⟩
    have : pad16 (adB p s b) = [] := by unfold pad16; rw [adB_len, if_pos h0]
    rw [this, List.append_nil, m2 b, m1 b]; exact hX.rep b
  have hr : adLen p % 16 < 16 := Nat.mod_lt _ (by omega)
  -- b.eq not taken
  refine sB g1 0x100446c#64 13420 (.bCond .EQ 0x000000000000001c#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_bcond_f _ _ _ (by
      rw [ps1 b, cond_eq_ands, hX.x21 b, and15]
      refine decide_eq_false fun e => h0 ?_
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega)) (fun U2 g2 pc2 k2 m2 _ => ?_)
  -- mov w9, #16
  refine sW g2 0x1004470#64 13424 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0010#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
    9#5 (fun _ => (0x0010#16).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_movz32 _ _ _ rfl) (fun U3 g3 pc3 k3 r9 m3 _ => ?_)
  -- nop
  refine sB g3 0x1004474#64 13428 .nop rfl rfl (by decide) (by decide) (by decide) rfl
    (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_nop _) (fun U4 g4 pc4 k4 m4 _ => ?_)
  -- adr x1, 0x10003b0
  refine sW g4 0x1004478#64 13432 (.adr false (.gpr 1#5) 0xffffffffffffbf38#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
    1#5 (fun b => (U4 b).pc + 0xffffffffffffbf38#64) (by decide) (by decide)
    (fun b => exec_adr _ _ _ rfl) (fun U5 g5 pc5 k5 r1 m5 _ => ?_)
  -- sub x2, x9, x8
  refine sW g5 0x100447c#64 13436 (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 9#5) (.gpr 8#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide))
    2#5 (fun b => (U5 b).regs.read 9#5 - (U5 b).regs.read 8#5) (by decide) (by decide)
    (fun b => exec_subr _ _ _ _ rfl rfl rfl) (fun U6 g6 pc6 k6 r2 m6 _ => ?_)
  -- add x0, sp, #0x80
  refine sW g6 0x1004480#64 13440 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
    0#5 (fun b => (U6 b).sp + (0x080#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addfromsp _ _ _ rfl) (fun U7 g7 pc7 k7 r0 m7 _ => ?_)
  have hm7 : ∀ b, (U7 b).mem = (X b).mem := fun b => by
    rw [m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have kk := k7.trans (k6.trans (k5.trans (k4.trans (k3.trans (k2.trans k1)))))
  have e1 : ∀ b, (U7 b).regs.read 1#5 = 0x10003b0#64 := fun b => by
    have hp4 : ∀ b, (U4 b).pc = 0x1004478#64 := pcn pc4
    rw [k7.get b 1#5, k6.get b 1#5, r1 b, hp4 b]; rfl
  have e2 : ∀ b, (U7 b).regs.read 2#5 = BitVec.ofNat 64 (16 - adLen p % 16) := fun b => by
    rw [k7.get b 2#5, r2 b, k5.get b 9#5, k4.get b 9#5, r9 b, k5.get b 8#5, k4.get b 8#5,
      k3.get b 8#5, k2.get b 8#5, e8 b, show ((0x0010#16 : BitVec 16).zeroExtend 64 : BitVec 64) =
        BitVec.ofNat 64 16 from rfl, ofNat_sub2 (by omega) (by omega)]
  have hpb : ∀ b, readBytes (U7 b).mem 0x10003b0#64 (16 - adLen p % 16) = pad16 (adB p s b) := by
    intro b
    rw [pad0_rb _ (g7.il b) _ (by omega)]
    unfold pad16; rw [adB_len, if_neg h0]
  -- bl CRYPTO_poly1305_update
  refine pupdC C.hP H U7 g7 0x1004484#64 13444
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc7) (qst b2) 0x10003b0#64 (16 - adLen p % 16) (adLen p)
    (fun b => by rw [r0 b, g6.sp b]; rfl) e1 e2
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · dsimp only; simp only [BitVec.toNat_ofNat]; exact ⟨by omega, by omega⟩
      · exact frBound H (by omega))
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun a ha h' => img_ns H (pad0_img (n := 16 - adLen p % 16) (by omega) ha) (fr_sb H h')
      · exact fun a ha => frNs H (o := 128) (by omega) ha)
    (fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := pad0_eq (by omega) ha
      exact (pad0_bytes _ (g7.il b) i (by omega)).2)
    (fun b a ha => g7.frRw H b (o := 128) (by omega) ha)
    (fun b a ha => frGA H b (o := 128) (by omega) ha)
    (frDisNs H (o := 128) (by omega) (fun a ha => img_ns H (pad0_img (n := 16 - adLen p % 16)
      (by omega) ha)))
    (fun b => ⟨pkey E K N b, adB p s b, adB_len p s b, by rw [hm7 b]; exact hX.rep b⟩)
    (fun T gT pcT regT memT permT repT => ?_)
  have kTX : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (X b).regs.read i := fun b i h1 h2 => by
    rw [regT b i h1 h2, kk.hi (by decide) b i h1]
  refine hP T ⟨gT, pcn pcT, fun b => (kTX b 21#5 (by decide) (by decide)).trans (hX.x21 b),
    fun b => (kTX b 22#5 (by decide) (by decide)).trans (hX.x22 b),
    fun b => (kTX b 23#5 (by decide) (by decide)).trans (hX.x23 b),
    fun b => (kTX b 24#5 (by decide) (by decide)).trans (hX.x24 b),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [keep64 H (memT b) 104 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega))), hm7 b]; exact hX.o104 b
  · rw [keep64 H (memT b) 112 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega))), hm7 b]; exact hX.o112 b
  · rw [keep64 H (memT b) 120 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega))), hm7 b]; exact hX.o120 b
  · exact (hX.wst b).trans (by
      rw [← hm7 b]; exact wrF H (o := 128) (n := 512) (by omega) (memT b) (permT b))
  · rw [← hpb b]
    exact repT b _ _ (by rw [hm7 b]; exact hX.rep b)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- After the padding: `cbnz x22` to the scan, else the empty path. -/
theorem adTail
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (X : Bool → State) (hX : AdP p s E b2 fs K N PRep X)
    (hS : ∀ Y, AtS p s E b2 fs K N PRep Y → Reach k s Y Q) (hE : ∀ Y, AtE p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hIB := C.iovB
  have hLB := C.lb0 hX.gen hX.o104 hX.o112 hX.o120 hX.x21 hX.wst hX.rep
  by_cases h0 : p.iov.length = 0
  · refine sB hX.gen 0x1004488#64 13448 (.cbz .W64 true (.gpr 22#5) 0x0000000000000010#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
      4#64 (fun b => exec_cbnz_z _ _ _ rfl (by rw [hX.x22 b, h0]))
      (fun U1 g1 pc1 k1 m1 _ => ?_)
    refine sB g1 0x100448c#64 13452 (.b 0x0000000000000038#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      0x0000000000000038#64 (fun b => exec_b _ _) (fun U2 g2 pc2 k2 m2 _ => ?_)
    have kk := k2.trans k1
    refine hE U2 ⟨⟨g2, fun b => by rw [m2 b, m1 b]; exact hLB.o104 b,
      fun b => by rw [m2 b, m1 b]; exact hLB.o112 b, fun b => by rw [m2 b, m1 b]; exact hLB.o120 b,
      fun b => (kk.get b 21#5).trans (hLB.x21 b),
      fun b j i hj _ _ => by omega, fun b => by rw [m2 b, m1 b]; exact hLB.rep b⟩,
      pcn pc2, ?_, fun b => (kk.get b 24#5).trans (hX.x24 b)⟩
    unfold ctLen lens
    rw [List.length_eq_zero_iff.mp h0]; rfl
  · refine sB hX.gen 0x1004488#64 13448 (.cbz .W64 true (.gpr 22#5) 0x0000000000000010#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
      0x0000000000000010#64 (fun b => exec_cbnz_nz _ _ _ rfl (by
        rw [hX.x22 b]; intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega))
      (fun U1 g1 pc1 k1 m1 _ => ?_)
    refine hS U1 ⟨⟨g1, fun b => by rw [m1 b]; exact hLB.o104 b,
      fun b => by rw [m1 b]; exact hLB.o112 b, fun b => by rw [m1 b]; exact hLB.o120 b,
      fun b => (k1.get b 21#5).trans (hLB.x21 b),
      fun b j i hj hi hT => by rw [m1 b]; exact hLB.inok b j i hj hi hT,
      fun b => by rw [m1 b]; exact hLB.rep b⟩,
      pcn pc1, h0, fun b => (k1.get b 22#5).trans (hX.x22 b), fun b => (k1.get b 23#5).trans (hX.x23 b),
      fun b => (k1.get b 24#5).trans (hX.x24 b)⟩

end

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The AD loop: `msgC … 0` absorbed, then the scan or the empty path. -/
theorem adSeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (X : Bool → State) (hX : K1 p s E b2 fs K N PRep X)
    (hS : ∀ Y, AtS p s E b2 fs K N PRep Y → Reach k s Y Q) (hE : ∀ Y, AtE p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hIB := C.iovB
  have hAB := C.advB
  by_cases ha0 : p.adv.length = 0
  · -- cbz x20 taken
    have hadv : p.adv = [] := List.length_eq_zero_iff.mp ha0
    have hadB : ∀ b, adB p s b = [] := fun b => by unfold adB; rw [hadv]; rfl
    have hadL : adLen p = 0 := by unfold adLen; rw [hadv]; rfl
    refine sB hX.gen 0x100443c#64 13372 (.cbz .W64 false (.gpr 20#5) 0x0000000000000054#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
      0x0000000000000054#64 (fun b => exec_cbz_z _ _ _ rfl (by rw [hX.x20 b, ha0]))
      (fun U1 g1 pc1 k1 m1 _ => ?_)
    -- mov x21, xzr
    refine sW g1 0x1004490#64 13456 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr .xzr .LSL 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      21#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
      (fun U2 g2 pc2 k2 r21 m2 _ => ?_)
    have kk := k2.trans k1
    have hLB : LB p s E b2 fs K N PRep 0 U2 := C.lb0 g2 (fun b => by rw [m2 b, m1 b]; exact hX.o104 b)
      (fun b => by rw [m2 b, m1 b]; exact hX.o112 b) (fun b => by rw [m2 b, m1 b]; exact hX.o120 b)
      (fun b => by rw [r21 b, hadL]) (fun b => by rw [m2 b, m1 b]; exact hX.wst b)
      (fun b => by rw [hadB b, m2 b, m1 b]; exact hX.rep b)
    by_cases h0 : p.iov.length = 0
    · refine sB g2 0x1004494#64 13460 (.cbz .W64 false (.gpr 22#5) 0x0000000000000030#64) rfl rfl
        (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
        (hne _ (by decide) (by decide)) 0x0000000000000030#64
        (fun b => exec_cbz_z _ _ _ rfl (by rw [kk.get b 22#5, hX.x22 b, h0]))
        (fun U3 g3 pc3 k3 m3 _ => ?_)
      refine hE U3 ⟨⟨g3, fun b => by rw [m3 b]; exact hLB.o104 b,
        fun b => by rw [m3 b]; exact hLB.o112 b, fun b => by rw [m3 b]; exact hLB.o120 b,
        fun b => (k3.get b 21#5).trans (hLB.x21 b),
        fun b j i hj _ _ => by omega, fun b => by rw [m3 b]; exact hLB.rep b⟩,
        pcn pc3, ?_, fun b => (k3.get b 24#5).trans ((kk.get b 24#5).trans (hX.x24 b))⟩
      unfold ctLen lens
      rw [List.length_eq_zero_iff.mp h0]; rfl
    · refine sB g2 0x1004494#64 13460 (.cbz .W64 false (.gpr 22#5) 0x0000000000000030#64) rfl rfl
        (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
        (hne _ (by decide) (by decide)) 4#64
        (fun b => exec_cbz_nz _ _ _ rfl (by
          rw [kk.get b 22#5, hX.x22 b]; intro e
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          omega))
        (fun U3 g3 pc3 k3 m3 _ => ?_)
      refine hS U3 ⟨⟨g3, fun b => by rw [m3 b]; exact hLB.o104 b,
        fun b => by rw [m3 b]; exact hLB.o112 b, fun b => by rw [m3 b]; exact hLB.o120 b,
        fun b => (k3.get b 21#5).trans (hLB.x21 b),
        fun b j i hj hi hT => by rw [m3 b]; exact hLB.inok b j i hj hi hT,
        fun b => by rw [m3 b]; exact hLB.rep b⟩,
        pcn pc3, h0, fun b => (k3.get b 22#5).trans ((kk.get b 22#5).trans (hX.x22 b)),
        fun b => (k3.get b 23#5).trans ((kk.get b 23#5).trans (hX.x23 b)),
        fun b => (k3.get b 24#5).trans ((kk.get b 24#5).trans (hX.x24 b))⟩
  · -- cbz x20 not taken
    refine sB hX.gen 0x100443c#64 13372 (.cbz .W64 false (.gpr 20#5) 0x0000000000000054#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
      4#64 (fun b => exec_cbz_nz _ _ _ rfl (by
        rw [hX.x20 b]; intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega))
      (fun U1 g1 pc1 k1 m1 _ => ?_)
    -- add x20, x19, x20, lsl #4
    refine sW g1 0x1004440#64 13376
      (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 19#5) (.gpr 20#5) .LSL 4) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      20#5 (fun b => (U1 b).regs.read 19#5 + (U1 b).regs.read 20#5 <<< 4) (by decide) (by decide)
      (fun b => exec_addlsl _ _ _ _ 4 rfl rfl rfl (by omega)) (fun U2 g2 pc2 k2 r20 m2 _ => ?_)
    -- mov x21, xzr
    refine sW g2 0x1004444#64 13380 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr .xzr .LSL 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
      21#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
      (fun U3 g3 pc3 k3 r21 m3 _ => ?_)
    have kk := k3.trans (k2.trans k1)
    refine adLoop hk C (fun Y hY => adPad hk C Y hY (fun Z hZ => adTail C Z hZ hS hE))
      _ 0 U3 rfl ⟨g3, pcn pc3, by omega,
        fun b => by rw [kk.get b 19#5, hX.x19 b]; simp,
        fun b => by rw [k3.get b 20#5, r20 b, k1.get b 19#5, k1.get b 20#5, hX.x19 b, hX.x20 b, shl4],
        fun b => by rw [r21 b]; rfl,
        fun b => (kk.get b 22#5).trans (hX.x22 b), fun b => (kk.get b 23#5).trans (hX.x23 b),
        fun b => (kk.get b 24#5).trans (hX.x24 b),
        fun b => by rw [m3 b, m2 b, m1 b]; exact hX.o104 b,
        fun b => by rw [m3 b, m2 b, m1 b]; exact hX.o112 b,
        fun b => by rw [m3 b, m2 b, m1 b]; exact hX.o120 b,
        fun b => by rw [m3 b, m2 b, m1 b]; exact hX.wst b,
        fun b => by rw [m3 b, m2 b, m1 b]; exact hX.rep b⟩

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCSeg
/-!
# q791 generic `static_c`: the leaf calls on a chunk of an iovec

`updIov`: `CRYPTO_poly1305_update` of the input bytes `[i, i + n)` of iovec `j`, at global position
`T = pre j + i`: `LB T` becomes `LB (T + n)`. `chaIov`: `CRYPTO_chacha_20` of the same chunk into
the output, keeping `LB T` for any `T ≥ pre j + i + n`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

theorem fr_sb1 (H : AHyp p s E b2 fs) {o : Nat} (h : o < 864) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) (sp3 b2 + BitVec.ofNat 64 o) :=
  frSb H (o := o) (n := 1) (by omega) (by unfold InBuf InRange; dsimp only; omega)

theorem msgC_add (p : ApiArgs) (s : Bool → State) (b : Bool) {j i n : Nat} (hj : j < p.iov.length)
    (hin : i + n ≤ (iv p j).2.2) :
    msgC p s b (pre p j + i + n) =
      msgC p s b (pre p j + i) ++ readBytes (s b).mem ((iv p j).2.1 + BitVec.ofNat 64 i) n := by
  unfold msgC
  rw [ctB_take p s b hj hin]
  simp only [List.append_assoc]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- `CRYPTO_poly1305_update(sp + 0x80, in_j + i, n)`. -/
theorem updIov (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} (Y : Bool → State)
    (hL : LB p s E b2 fs K N PRep T Y) (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o polyUpdateAddr)
    (hpc : ∀ b, (Y b).pc = pcv) {j i n : Nat} (hj : j < p.iov.length)
    (hin : i + n ≤ (iv p j).2.2) (hT : T = pre p j + i)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = qst b2)
    (hx1 : ∀ b, (Y b).regs.read 1#5 = (iv p j).2.1 + BitVec.ofNat 64 i)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hcont : ∀ Z : Bool → State, LB p s E b2 fs K N PRep (T + n) Z → (∀ b, (Z b).pc = pcv + 4#64) →
      (∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Z b).regs.read r = (Y b).regs.read r) →
      (∀ b a, ¬ InBuf (qst b2, 512) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (Z b).mem.read8 a = (Y b).mem.read8 a) → Reach k s Z Q) :
    Reach k s Y Q := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hib := C.inB hj
  have hsub : ∀ {a}, InBuf ((iv p j).2.1 + BitVec.ofNat 64 i, n) a → InBuf ((iv p j).2.1, (iv p j).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p j).2.1, (iv p j).2.2)) hib hin ha
  refine pupdC C.hP H Y hL.gen pcv o hbl hpc (qst b2) ((iv p j).2.1 + BitVec.ofNat 64 i) n
    (mlenC p T) hx0 hx1 hx2
    (mem2 (sub_bound (x := ((iv p j).2.1, (iv p j).2.2)) hib hin) (frBound H (o := 128) (by omega)))
    (mem2 (P := fun y => ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha h' => C.inNs hj (hsub ha) (fr_sb H h')) (fun a ha => frNs H (o := 128) (by omega) ha))
    (fun b a ha => C.inRd hL.gen hj b (hsub ha)) (fun b a ha => hL.gen.frRw H b (o := 128) (by omega) ha)
    (fun b a ha => frGA H b (o := 128) (by omega) ha)
    (frDisNs H (o := 128) (by omega) (fun a ha => C.inNs hj (hsub ha)))
    (fun b => ⟨pkey E K N b, msgC p s b T, msgC_len p s b T, hL.rep b⟩)
    (fun Z gZ pcZ regZ memZ permZ repZ => hcont Z ?_ pcZ regZ memZ)
  refine ⟨gZ, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => (regZ b 21#5 (by decide) (by decide)).trans (hL.x21 b),
    (C.inokF (B := (qst b2, 512)) (fun a ha => frSb H (o := 128) (by omega) ha) memZ hL.inok).mono
      (by omega), fun b => ?_⟩
  · rw [keep64 H (memZ b) 104 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o104 b
  · rw [keep64 H (memZ b) 112 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o112 b
  · rw [keep64 H (memZ b) 120 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o120 b
  · have := repZ b _ _ (hL.rep b)
    rw [hL.inok.bytes b hj hin (by omega), hT, ← msgC_add p s b hj hin] at this
    rw [hT]; exact this

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- `CRYPTO_chacha_20(out_j + i, in_j + i, n, key, nonce, c5)`. -/
theorem chaIov (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} (Y : Bool → State)
    (hL : LB p s E b2 fs K N PRep T Y) (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o chacha20Addr)
    (hpc : ∀ b, (Y b).pc = pcv) {j i n : Nat} (hj : j < p.iov.length)
    (hin : i + n ≤ (iv p j).2.2) (hT : pre p j + i + n ≤ T) (c5 : BitVec 64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = (iv p j).1 + BitVec.ofNat 64 i)
    (hx1 : ∀ b, (Y b).regs.read 1#5 = (iv p j).2.1 + BitVec.ofNat 64 i)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hx3 : ∀ b, (Y b).regs.read 3#5 = K) (hx4 : ∀ b, (Y b).regs.read 4#5 = N)
    (hx5 : ∀ b, (Y b).regs.read 5#5 = c5)
    (hcont : ∀ Z : Bool → State, LB p s E b2 fs K N PRep T Z → (∀ b, (Z b).pc = pcv + 4#64) →
      (∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Z b).regs.read r = (Y b).regs.read r) →
      (∀ b a, ¬ InBuf ((iv p j).1 + BitVec.ofNat 64 i, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (Z b).mem.read8 a = (Y b).mem.read8 a) → Reach k s Z Q) :
    Reach k s Y Q := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hib := C.inB hj
  have hob := C.outB hj
  have hsub : ∀ {a}, InBuf ((iv p j).2.1 + BitVec.ofNat 64 i, n) a → InBuf ((iv p j).2.1, (iv p j).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p j).2.1, (iv p j).2.2)) hib hin ha
  have osub : ∀ {a}, InBuf ((iv p j).1 + BitVec.ofNat 64 i, n) a → InBuf ((iv p j).1, (iv p j).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p j).1, (iv p j).2.2)) hob hin ha
  have hkb := C.hkb
  have hnb := C.hnb
  refine chC hk H Y hL.gen pcv o hbl hpc ((iv p j).1 + BitVec.ofNat 64 i)
    ((iv p j).2.1 + BitVec.ofNat 64 i) (K) N c5 n hx0 hx1 hx2 hx3 hx4 hx5
    ?_ ?_ ?_ (fun b a ha => C.outRw hL.gen hj b (osub ha)) (fun b a ha => C.outGA hj b (osub ha))
    (C.sd hj hin) (fun Z gZ pcZ regZ memZ permZ _ => hcont Z ?_ pcZ regZ memZ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl)
    · exact sub_bound (x := ((iv p j).2.1, (iv p j).2.2)) hib hin
    · exact ⟨by omega, by show (K).toNat + 32 ≤ _; omega⟩
    · exact ⟨by omega, by show N.toNat + 12 ≤ _; omega⟩
    · exact sub_bound (x := ((iv p j).1, (iv p j).2.2)) hob hin
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl) a ha
    · exact C.nsb3 (C.inNs hj (hsub ha))
    · exact C.nsb3 (C.key_ns ha)
    · exact C.nsb3 (C.nonce_ns ha)
    · exact C.nsb3 (C.outNs hj (osub ha))
  · intro b
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl) a ha
    · exact C.inRd hL.gen hj b (hsub ha)
    · exact C.keyRd hL.gen b ha
    · exact C.nonceRd hL.gen b ha
  exact hL.call H gZ memZ (fun o' h1 h2 ha => C.outNs hj (osub ha) (fr_sb1 H (by omega)))
    (fun b => regZ b 21#5 (by decide) (by decide)) (C.inokO hj hin hT memZ hL.inok)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCFin
/-!
# q791 generic `static_c`: the last chunk (0x10047c8-0x10047f4)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The last chunk: `update` and `CRYPTO_chacha_20` of the rest of the iovec. -/
theorem finSeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (c o : Nat) (X : Bool → State) (hX : AtZ p s E b2 fs K N PRep c o X)
    (hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  have hc := hX.c_lt
  have hol := hX.o_le
  have hends := hX.ends
  have hps := pre_succ hc
  have hsm := C.hsmall
  have hct : ctLen p < 2 ^ 64 := by
    have : ctLen p = (p.iov.map fun v => v.2.2).sum := rfl
    have : callLimit < 2 ^ 64 := by unfold callLimit; omega
    omega
  -- ldr x20, [sp, #96]
  refine sLd hG 0x10047c8#64 14280 20#5 (.Offset .sp 0x0000000000000060#64)
    (sp3 b2 + BitVec.ofNat 64 96) (fun _ => BitVec.ofNat 64 ((iv p c).2.2 - o)) rfl rfl
    (by decide) (by decide) rfl (by decide) hX.pc (hne _ (by decide) (by decide))
    (fun b => hG.spal H b _) (fun b => by show ((X b).sp + 0x60#64, none) = _; rw [hG.sp b])
    (fun b => hG.frRd H b (by omega)) (fun b => hX.o96 b) (fun U1 g1 pc1 k1 r20 m1 _ => ?_)
  -- add x0, sp, #0x80
  refine sW g1 0x10047cc#64 14284 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    0#5 (fun b => (U1 b).sp + (0x080#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addfromsp _ _ _ rfl) (fun U2 g2 pc2 k2 r0 m2 _ => ?_)
  -- mov x1, x25
  refine sW g2 0x10047d0#64 14288 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
    1#5 (fun b => (U2 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U3 g3 pc3 k3 r1 m3 _ => ?_)
  -- mov x2, x20
  refine sW g3 0x10047d4#64 14292 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
    2#5 (fun b => (U3 b).regs.read 20#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r2 m4 _ => ?_)
  have kk := k4.trans (k3.trans (k2.trans k1))
  have hm4 : ∀ b, (U4 b).mem = (X b).mem := fun b => by rw [m4 b, m3 b, m2 b, m1 b]
  have lb4 := hX.lb.mv g4 hm4 (fun b => kk.get b 21#5)
  have e20 : ∀ b, (U4 b).regs.read 20#5 = BitVec.ofNat 64 ((iv p c).2.2 - o) := fun b => by
    rw [k4.get b 20#5, k3.get b 20#5, k2.get b 20#5, r20 b]
  -- bl CRYPTO_poly1305_update(sp + 0x80, in_c + o, len_c - o)
  refine updIov C U4 lb4 0x10047d8#64 14296
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc4) (j := c) (i := o) (n := (iv p c).2.2 - o) hc (by omega) rfl
    (fun b => by rw [k4.get b 0#5, k3.get b 0#5, r0 b, g1.sp b]; rfl)
    (fun b => by rw [k4.get b 1#5, r1 b, k2.get b 25#5, k1.get b 25#5, hX.x25 b])
    (fun b => by rw [r2 b, k3.get b 20#5, k2.get b 20#5, r20 b])
    (fun Z lbZ pcZ regZ memZ => ?_)
  have kZ : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 20#5 →
      (Z b).regs.read r = (X b).regs.read r := fun b r h1 h2 h3 => by
    rw [regZ b r h1 h2]
    have hl : ∀ j ∈ ([2#5] ++ ([1#5] ++ ([0#5] ++ [20#5])) : List (BitVec 5)),
        j.toNat < 19 ∨ j = 20#5 := by decide
    exact kk b r fun hm => (hl r hm).elim (fun h => by omega) h3
  -- ldp x3, x4, [sp, #104]
  refine sLdp lbZ.gen 0x10047dc#64 14300 3#5 4#5 (.Offset .sp 0x0000000000000068#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun _ => K) (fun _ => N)
    rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pcZ)
    (hne _ (by decide) (by decide)) (fun b => lbZ.gen.spal H b _)
    (fun b => by show ((Z b).sp + 0x68#64, none) = _; rw [lbZ.gen.sp b])
    (fun b => lbZ.gen.frRd H b (by omega)) (fun b => by rw [nf8]; exact lbZ.gen.frRd H b (by omega))
    (fun b => lbZ.o104 b) (fun b => by rw [nf8]; exact lbZ.o112 b)
    (fun U5 g5 pc5 k5 r3 r4 m5 _ => ?_)
  -- mov x0, x22
  refine sW g5 0x10047e0#64 14304 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
    0#5 (fun b => (U5 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r0' m6 _ => ?_)
  -- mov x1, x25
  refine sW g6 0x10047e4#64 14308 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
    1#5 (fun b => (U6 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r1' m7 _ => ?_)
  -- mov x2, x20
  refine sW g7 0x10047e8#64 14312 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7) (hne _ (by decide) (by decide))
    2#5 (fun b => (U7 b).regs.read 20#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r2' m8 _ => ?_)
  -- mov w5, w23
  refine sW g8 0x10047ec#64 14316 (.logicalShift .W32 .ORR (.gpr 5#5) .xzr (.gpr 23#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc8) (hne _ (by decide) (by decide))
    5#5 (fun b => w32 ((U8 b).regs.read 23#5)) (by decide) (by decide)
    (fun b => exec_movw _ _ _ rfl rfl) (fun U9 g9 pc9 k9 r5 m9 _ => ?_)
  have kk9 := k9.trans (k8.trans (k7.trans (k6.trans k5)))
  have hm9 : ∀ b, (U9 b).mem = (Z b).mem := fun b => by rw [m9 b, m8 b, m7 b, m6 b, m5 b]
  have lb9 := lbZ.mv g9 hm9 (fun b => kk9.get b 21#5)
  have z23 : ∀ b, (U9 b).regs.read 5#5 = w32 ((X false).regs.read 23#5) := fun b => by
    rw [r5 b, k8.get b 23#5, k7.get b 23#5, k6.get b 23#5, k5.get b 23#5, kZ b 23#5 (by decide) (by decide) (by decide)]
    cases b
    · rfl
    · rw [hX.x23]
  have hT : pre p c + o + ((iv p c).2.2 - o) = ctLen p := by omega
  -- bl CRYPTO_chacha_20(out_c + o, in_c + o, len_c - o, key, nonce, w23)
  refine chaIov hk C U9 lb9 0x10047f0#64 14320
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc9) (j := c) (i := o) (n := (iv p c).2.2 - o) hc (by omega)
    (by omega) _
    (fun b => by rw [k9.get b 0#5, k8.get b 0#5, k7.get b 0#5, r0' b, k5.get b 22#5,
      kZ b 22#5 (by decide) (by decide) (by decide), hX.x22 b])
    (fun b => by rw [k9.get b 1#5, k8.get b 1#5, r1' b, k6.get b 25#5, k5.get b 25#5,
      kZ b 25#5 (by decide) (by decide) (by decide), hX.x25 b])
    (fun b => by rw [k9.get b 2#5, r2' b, k7.get b 20#5, k6.get b 20#5, k5.get b 20#5,
      regZ b 20#5 (by decide) (by decide), e20 b])
    (fun b => by rw [k9.get b 3#5, k8.get b 3#5, k7.get b 3#5, k6.get b 3#5, r3 b])
    (fun b => by rw [k9.get b 4#5, k8.get b 4#5, k7.get b 4#5, k6.get b 4#5, r4 b]) z23
    (fun V lbV pcV regV memV => ?_)
  -- add x22, x20, x19
  refine sW lbV.gen 0x10047f4#64 14324
    (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 20#5) (.gpr 19#5) .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pcV) (hne _ (by decide) (by decide))
    22#5 (fun b => (V b).regs.read 20#5 + (V b).regs.read 19#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W gW pcW kW r22 mW _ => ?_)
  have lbW := lbV.mv gW mW (fun b => kW.get b 21#5)
  rw [hT] at lbW
  refine hF W ⟨lbW, pcn pcW, fun b => ?_, fun b => ?_⟩
  · rw [r22 b, regV b 20#5 (by decide) (by decide), kk9.get b 20#5, regZ b 20#5 (by decide) (by decide),
      e20 b, regV b 19#5 (by decide) (by decide), kk9.get b 19#5,
      kZ b 19#5 (by decide) (by decide) (by decide), hX.x19 b, ofNat_add2, ← hT]
    congr 1; omega
  · rw [kW.get b 24#5, regV b 24#5 (by decide) (by decide), kk9.get b 24#5,
      kZ b 24#5 (by decide) (by decide) (by decide), hX.x24 b]

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCFirst
/-!
# q791 generic `static_c`: the first iovec (0x10044f4-0x1004518, 0x10047c0)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem rr64 (s : State) (i : BitVec 5) (h : (i == 31#5) = false) :
    s.readReg64 (.gpr i) = s.regs.read i := by
  simp [CpuState.readReg64, h]

/-- After the last nonempty iovec the ciphertext ends. -/
theorem Last.ends {p : ApiArgs} {L : Nat} (h : Last p L) : pre p (L + 1) = ctLen p := by
  have hl := h.lt
  have key : ∀ m, L + 1 + m ≤ p.iov.length → pre p (L + 1 + m) = pre p (L + 1) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← Nat.add_assoc, pre_succ (by omega), h.tail _ (by omega) (by omega), Nat.add_zero,
        ih (by omega)]
  have e := key (p.iov.length - (L + 1)) (by omega)
  rw [show L + 1 + (p.iov.length - (L + 1)) = p.iov.length by omega, pre_len] at e
  unfold ctLen; exact e.symm

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The first iovec: the loop's head, or the last chunk when it is the only nonempty one. -/
theorem firstSeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (L : Nat) (X : Bool → State) (hX : AtL p s E b2 fs K N PRep L X)
    (hH : ∀ c o Y, AtH p s E b2 fs K N PRep L c o Y → Reach k s Y Q)
    (hZ : ∀ c o Y, AtZ p s E b2 fs K N PRep c o Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  have hIB := C.iovB
  have hL := hX.last
  have h0 : 0 < p.iov.length := by have := hL.lt; omega
  have hv := C.iov64 hG h0
  -- ldp x22, x25, [x23]
  refine sLdp hG 0x10044f4#64 13556 22#5 25#5 (.Offset (.gpr 23#5) 0#64)
    (p.iovAt + BitVec.ofNat 64 (24 * 0)) (fun _ => (iv p 0).1) (fun _ => (iv p 0).2.1)
    rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) hX.pc
    (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, hX.x23 b])
    (fun b => (hv b).1.1) (fun b => by rw [nf8]; exact (hv b).2.1.1)
    (fun b => (hv b).1.2) (fun b => by rw [nf8]; exact (hv b).2.1.2)
    (fun U1 g1 pc1 k1 r22 r25 m1 _ => ?_)
  have hv1 := C.iov64 g1 h0
  -- ldr x9, [x23, #16]
  refine sLd g1 0x10044f8#64 13560 9#5 (.Offset (.gpr 23#5) 0x0000000000000010#64)
    (p.iovAt + BitVec.ofNat 64 (24 * 0 + 16)) (fun _ => BitVec.ofNat 64 (iv p 0).2.2) rfl rfl
    (by decide) (by decide) rfl (by decide) (pcn pc1) (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, k1.get b 23#5, hX.x23 b])
    (fun b => (hv1 b).2.2.1) (fun b => (hv1 b).2.2.2) (fun U2 g2 pc2 k2 r9 m2 _ => ?_)
  -- str x9, [sp, #96]
  refine sStF H g2 0x10044fc#64 13564 (.gpr 9#5) 0x0000000000000060#64 96 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn pc2) (hne _ (by decide) (by decide))
    (fun _ => BitVec.ofNat 64 (iv p 0).2.2) (fun b => (rr64 _ _ rfl).trans (r9 b))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have kk3 := k3.trans (k2.trans k1)
  have lb3 := (hX.lb.mv g2 (fun b => (m2 b).trans (m1 b)) (fun b => (k2.trans k1).get b 21#5)).st64 C
    g3 (off := 96) (by omega) (by omega) _ m3 (fun b => k3.get b 21#5)
  have o96 : ∀ b, (U3 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 96) = BitVec.ofNat 64 (iv p 0).2.2 :=
    fun b => by rw [m3 b]; exact read64_write64_same _ _ _
  have e8 : ∀ b, (U3 b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 L := fun b =>
    (kk3.get b 8#5).trans (hX.x8 b)
  have e22 : ∀ b, (U3 b).regs.read 22#5 = (iv p 0).1 + BitVec.ofNat 64 0 := fun b => by
    rw [k3.get b 22#5, k2.get b 22#5, r22 b]; exact (BitVec.add_zero _).symm
  have e25 : ∀ b, (U3 b).regs.read 25#5 = (iv p 0).2.1 + BitVec.ofNat 64 0 := fun b => by
    rw [k3.get b 25#5, k2.get b 25#5, r25 b]; exact (BitVec.add_zero _).symm
  have e24 : ∀ b, (U3 b).regs.read 24#5 = BitVec.ofNat 64 p.tagLen := fun b =>
    (kk3.get b 24#5).trans (hX.x24 b)
  have hp0 : pre p 0 + 0 = 0 := by rw [pre_zero]
  by_cases hL0 : L = 0
  · subst hL0
    -- cbz x8 taken
    refine sB g3 0x1004500#64 13568 (.cbz .W64 false (.gpr 8#5) 0x00000000000002c0#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
      0x00000000000002c0#64 (fun b => exec_cbz_z _ _ _ rfl (by rw [e8 b]; rfl))
      (fun U4 g4 pc4 k4 m4 _ => ?_)
    -- mov x19, xzr
    refine sW g4 0x10047c0#64 14272 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr .xzr .LSL 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
      19#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
      (fun U5 g5 pc5 k5 r19 m5 _ => ?_)
    -- mov w23, #1
    refine sW g5 0x10047c4#64 14276 (.moveWide .W32 .MOVZ (.gpr 23#5) 0x0001#16 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
      23#5 (fun _ => (0x0001#16).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_movz32 _ _ _ rfl) (fun U6 g6 pc6 k6 r23 m6 _ => ?_)
    have kk := k6.trans (k5.trans k4)
    have hm6 : ∀ b, (U6 b).mem = (U3 b).mem := fun b => by rw [m6 b, m5 b, m4 b]
    have lb6 := lb3.mv g6 hm6 (fun b => kk.get b 21#5)
    rw [← hp0] at lb6
    refine hZ 0 0 U6 ⟨lb6, pcn pc6, h0, by omega, hL.ends, fun b => (kk.get b 25#5).trans (e25 b),
      fun b => (kk.get b 22#5).trans (e22 b), fun b => by rw [hm6 b, o96 b]; rfl,
      fun b => by rw [k6.get b 19#5, r19 b, hp0], by rw [r23, r23],
      fun b => (kk.get b 24#5).trans (e24 b)⟩
  · -- cbz x8 not taken
    have hLn : L < 2 ^ 44 := by have := hL.lt; omega
    refine sB g3 0x1004500#64 13568 (.cbz .W64 false (.gpr 8#5) 0x00000000000002c0#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
      4#64 (fun b => exec_cbz_nz _ _ _ rfl (by
        rw [e8 b]; intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega))
      (fun U4 g4 pc4 k4 m4 _ => ?_)
    -- str x24, [sp, #56]
    refine sStF H g4 0x1004504#64 13572 (.gpr 24#5) 0x0000000000000038#64 56 rfl rfl (by decide)
      (by decide) rfl (by omega) (pcn pc4) (hne _ (by decide) (by decide))
      (fun _ => BitVec.ofNat 64 p.tagLen) (fun b => (rr64 _ _ rfl).trans ((k4.get b 24#5).trans (e24 b)))
      (fun U5 g5 pc5 k5 m5 _ => ?_)
    have lb5 := (lb3.mv g4 m4 (fun b => k4.get b 21#5)).st64 C g5 (off := 56) (by omega) (by omega) _ m5
      (fun b => k5.get b 21#5)
    -- mov x24, xzr
    refine sW g5 0x1004508#64 13576 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr .xzr .LSL 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
      24#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
      (fun U6 g6 pc6 k6 r24 m6 _ => ?_)
    -- neg x9, x8
    refine sW g6 0x100450c#64 13580 (.addSubShift .W64 .SUB (.gpr 9#5) .xzr (.gpr 8#5) .LSL 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
      9#5 (fun b => 0#64 - (U6 b).regs.read 8#5) (by decide) (by decide)
      (fun b => exec_negr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r9' m7 _ => ?_)
    -- add x26, x23, #0x18
    refine sW g7 0x1004510#64 13584 (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 23#5) 0x018#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
      (hne _ (by decide) (by decide))
      26#5 (fun b => (U7 b).regs.read 23#5 + (0x018#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_addi _ _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r26 m8 _ => ?_)
    -- mov w23, #1
    refine sW g8 0x1004514#64 13588 (.moveWide .W32 .MOVZ (.gpr 23#5) 0x0001#16 0) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc8) (hne _ (by decide) (by decide))
      23#5 (fun _ => (0x0001#16).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_movz32 _ _ _ rfl) (fun U9 g9 pc9 k9 r23 m9 _ => ?_)
    -- b 0x1004530
    refine sB g9 0x1004518#64 13592 (.b 0x0000000000000018#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc9) (hne _ (by decide) (by decide))
      0x0000000000000018#64 (fun b => exec_b _ _) (fun U10 g10 pc10 k10 m10 _ => ?_)
    have kk := k10.trans (k9.trans (k8.trans (k7.trans (k6.trans k5))))
    have hm10 : ∀ b, (U10 b).mem = (U5 b).mem := fun b => by rw [m10 b, m9 b, m8 b, m7 b, m6 b]
    have kk' := k10.trans (k9.trans (k8.trans (k7.trans k6)))
    have lb10 := lb5.mv g10 hm10 (fun b => kk'.get b 21#5)
    rw [← hp0] at lb10
    refine hH 0 0 U10 ⟨lb10, pcn pc10, hL, by omega, by omega, by rw [hp0],
      fun b => (kk.get b 25#5).trans ((k4.get b 25#5).trans (e25 b)),
      fun b => (kk.get b 22#5).trans ((k4.get b 22#5).trans (e22 b)),
      fun b => by
        rw [hm10 b, m5 b, r64_fr H _ _ (o := 96) (o' := 56) (by omega) (by omega) (by omega), m4 b,
          o96 b]; rfl,
      fun b => by
        rw [k10.get b 9#5, k9.get b 9#5, k8.get b 9#5, r9' b, k6.get b 8#5, k5.get b 8#5,
          k4.get b 8#5, e8 b]
        simp,
      fun b => by
        rw [k10.get b 26#5, k9.get b 26#5, r26 b, k7.get b 23#5, k6.get b 23#5, k5.get b 23#5,
          k4.get b 23#5, kk3.get b 23#5, hX.x23 b]; rfl,
      by rw [k10.get false 23#5, k10.get true 23#5, r23, r23],
      fun b => by rw [k10.get b 24#5, k9.get b 24#5, k8.get b 24#5, k7.get b 24#5, r24 b, hp0],
      fun b => by rw [hm10 b, m5 b]; exact read64_write64_same _ _ _⟩

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCByte
/-!
# q791 generic `static_c`: byte loads and stores, and the other instructions of the gather/scatter

Exec lemmas for `ldrb`/`strb` (post-index, register offset, `sp` offset), the 32-bit `and`/`cmp`/
`add`, `csel`, `add .., lsr #6`, and abstract step wrappers for them in the style of `sW`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

theorem zb_w32 (v : BitVec 8) : ((zb v).truncate 32).zeroExtend 64 = zb v := by
  unfold zb; apply BitVec.eq_of_toNat_eq; simp

theorem exec_ldrbpost (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) 1#64)) s
      = { s with
          regs := (s.regs.write n (s.regs.read n + 1#64)).write d (zb (s.mem.read8 (s.regs.read n))),
          pc := s.pc + 4#64 } := by
  have := zb_w32 (s.mem.read8 (s.regs.read n))
  unfold zb at this
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, zb, this]

theorem exec_strbpost (s : State) (t n : BitVec 5) (ht : (t == 31#5) = false)
    (hn : (n == 31#5) = false) (hw : s.mem.canWrite (s.regs.read n) 1 = true) :
    execInstPure (.str .B8 (.gpr t) (.PostIndex (.gpr n) 1#64)) s
      = { s with
          mem := s.mem.write8 (s.regs.read n) ((s.regs.read t).truncate 8),
          regs := s.regs.write n (s.regs.read n + 1#64),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hw, Mem.writeSized, CpuState.setMem,
    CpuState.writeReg64, CpuState.advancePC, ht, hn]

theorem exec_strbreg (s : State) (t n m : BitVec 5) (ht : (t == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hw : s.mem.canWrite (s.regs.read n + s.regs.read m) 1 = true) :
    execInstPure (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)) s
      = { s with
          mem := s.mem.write8 (s.regs.read n + s.regs.read m) ((s.regs.read t).truncate 8),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, extendVal, CpuState.readReg64, MemWidth.bytes, hw, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC, ht, hn, hm]

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

theorem exec_cmpwi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmpwPS (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, cmpwPS]

theorem cond_cs_w (v : Nat) (hv : v < 2 ^ 32) (imm : BitVec 12) :
    ConditionHolds .CS (cmpwPS (BitVec.ofNat 64 v) imm) = decide (imm.toNat ≤ v) := by
  have := imm.isLt
  simp only [ConditionHolds, cmpwPS, AddWithCarry32]
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_decide, if_true]
  omega

theorem cond_eq_w (v : Nat) (hv : v < 2 ^ 32) (imm : BitVec 12) :
    ConditionHolds .EQ (cmpwPS (BitVec.ofNat 64 v) imm) = decide (v = imm.toNat) := by
  have := imm.isLt
  simp only [ConditionHolds, cmpwPS, AddWithCarry32]
  have key : ∀ x : BitVec 32, (x == 0#32) = decide (x.toNat = 0) := by
    intro x; by_cases h : x = 0#32
    · subst h; rfl
    · have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
      simp [h, this]
  rw [key]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_decide, if_true]
  omega

theorem exec_and64 (s : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) imm) s
      = { s with regs := s.regs.write d (s.regs.read n &&& imm), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]

theorem exec_andwff (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) {v : Nat} (hv : s.regs.read n = BitVec.ofNat 64 v) (h : v < 256) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x000000ff000000ff#64) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 v), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hv]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have e : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem exec_addw3 (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) {a c : Nat}
    (ha : s.regs.read n = BitVec.ofNat 64 a) (hc : s.regs.read m = BitVec.ofNat 64 c)
    (h : a + c < 2 ^ 32) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 (a + c)), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm,
    ha, hc, AddWithCarry32]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with
          regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

theorem exec_addlsr6 (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR 6) s
      = { s with
          regs := s.regs.write d (s.regs.read n + (s.regs.read m >>> 6)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

end Q791.GOpenC

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {k : State → State}
  {Q : (Bool → State) → Prop}

theorem eff_str (s s' : State) (sz : MemWidth) (rt : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hw : s.mem.canWrite ea sz.bytes = true) :
    instEffects s s' (.str sz rt addr) = [.memWrite ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hw, Bool.not_true, Bool.false_eq_true, if_false]

theorem add0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

theorem fr_w8 (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (b : Bool) {off : Nat}
    (h : off < 864) (v : BitVec 8) :
    Wrote (AGA p s b2 fs b) (S b).mem ((S b).mem.write8 (sp3 b2 + BitVec.ofNat 64 off) v) := by
  have h1 := fr_inA H b off 1 (by omega) 0 (by omega)
  have h2 := hG.frRwN H b (o := off) (n := 1) (by omega) 0 (by omega)
  rw [add0] at h1 h2
  exact Wrote.w8 v h1 h2

theorem fr_canW (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (b : Bool) {off n : Nat}
    (h : off + n ≤ 864) : (S b).mem.canWrite (sp3 b2 + BitVec.ofNat 64 off) n = true :=
  canWrite_rw (hG.frRwN H b h)

theorem canRead1 {m : Memory} {a : BitVec 64} (h : IsReadable m a) : m.canRead a 1 = true :=
  canRead_r fun i hi => by
    have : i = 0 := by omega
    subst this; rw [add0]; exact h

/-- `ldrb w_d, [x_n], #1` from readable memory. -/
theorem sLdbP {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (d n : BitVec 5)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) 1#64)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (h29d : (29#5 : BitVec 5) ≠ d)
    (h29n : (29#5 : BitVec 5) ≠ n) (hdn : n ≠ d)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ea : BitVec 64) (hea : ∀ b, (S b).regs.read n = ea) (hr : ∀ b, IsReadable (S b).mem ea)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [n, d] →
      (∀ b, (U b).regs.read n = ea + 1#64) → (∀ b, (U b).regs.read d = zb ((S b).mem.read8 ea)) →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31d : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  have h31n : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  refine step pcv o _ [.memRead ea 1]
    (fun b t => { t with
      regs := (t.regs.write n (ea + 1#64)).write d (zb (t.mem.read8 ea)),
      pc := t.pc + 4#64 })
    hdec ha ho h4 (by simp) hG.good hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_ hm
  · rw [exec_ldrbpost _ _ _ hd hn (by rw [hea b]; exact canRead1 (hr b)), hea b]
  · exact eff_ldr _ _ .W32 .B8 _ _ ea (hG.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hn, hea b]) (canRead1 (hr b))
  · exact h _ (hG.regUpd' (fun b => ((S b).regs.write n (ea + 1#64)).write d (zb ((S b).mem.read8 ea)))
      (fun b => (S b).pc + 4#64)
      (fun b => (rd_ne _ _ _ _ h31d).trans (rd_ne _ _ _ _ h31n))
      (fun b => (rd_ne _ _ _ _ h29d).trans (rd_ne _ _ _ _ h29n)))
      (fun b => by dsimp only; rw [hpc b])
      (fun b j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        show (((S b).regs.write n _).write d _).read j = _
        rw [rd_ne _ _ _ _ hj.2, rd_ne _ _ _ _ hj.1])
      (fun b => by
        show (((S b).regs.write n _).write d _).read n = _
        rw [rd_ne _ _ _ _ hdn, rd_same])
      (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- `ldrb w_d, [sp, #off]` from the frame. -/
theorem sLdbF (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (d : BitVec 5) (imm : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (h29 : (29#5 : BitVec 5) ≠ d)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : Nat) (himm : imm = BitVec.ofNat 64 off) (hoff : off < 864)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d] →
      (∀ b, (U b).regs.read d = zb ((S b).mem.read8 (sp3 b2 + BitVec.ofNat 64 off))) →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31 : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  refine stepLdr pcv o .W32 .B8 d (.Offset .sp imm) (sp3 b2 + BitVec.ofNat 64 off)
    (fun b => zb ((S b).mem.read8 (sp3 b2 + BitVec.ofNat 64 off))) hdec ha ho h4 hd hG.good hpc hra
    (fun b => hG.spal H b imm) (fun b => by show ((S b).sp + imm, none) = _; rw [hG.sp b, himm])
    (fun b => hG.frRwN H b (o := off) (n := 1) (by show off + 1 ≤ 864; omega))
    (fun b => by simp only [ldVal, Mem.readSized, MemWidth.bytes]; exact zb_w32 _) ?_ hm
  exact h _ (hG.regUpd' (fun b => (S b).regs.write d (zb ((S b).mem.read8 (sp3 b2 + BitVec.ofNat 64 off))))
      (fun b => pcv + 4#64) (fun b => rd_ne _ _ _ _ h31) (fun b => rd_ne _ _ _ _ h29))
    (fun b => rfl)
    (fun b j hj => rd_ne _ _ _ _ (fun e => hj (by rw [e]; exact List.mem_singleton_self _)))
    (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- `strb w_t, [x_n], #1` into the frame. -/
theorem sStbP (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (t n : BitVec 5)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) (.PostIndex (.gpr n) 1#64)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (ht : (t == 31#5) = false) (hn : (n == 31#5) = false) (h29 : (29#5 : BitVec 5) ≠ n)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : Nat) (hoff : off < 864) (hea : ∀ b, (S b).regs.read n = sp3 b2 + BitVec.ofNat 64 off)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [n] →
      (∀ b, (U b).regs.read n = sp3 b2 + BitVec.ofNat 64 (off + 1)) →
      (∀ b, (U b).mem = (S b).mem.write8 (sp3 b2 + BitVec.ofNat 64 off) (((S b).regs.read t).truncate 8)) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31 : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  have e1 : sp3 b2 + BitVec.ofNat 64 off + 1#64 = sp3 b2 + BitVec.ofNat 64 (off + 1) :=
    add_add_ofNat _ _ 1
  refine step pcv o _ [.memWrite (sp3 b2 + BitVec.ofNat 64 off) 1]
    (fun b u => { u with
      mem := u.mem.write8 (sp3 b2 + BitVec.ofNat 64 off) ((u.regs.read t).truncate 8),
      regs := u.regs.write n (sp3 b2 + BitVec.ofNat 64 (off + 1)),
      pc := u.pc + 4#64 })
    hdec ha ho h4 (by simp) hG.good hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) ?_ hm
  · rw [exec_strbpost _ _ _ ht hn (by rw [hea b]; exact fr_canW H hG b (by omega)), hea b, e1]
  · exact eff_str _ _ .B8 _ _ _ (hG.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hn, hea b]) (fr_canW H hG b (by show off + 1 ≤ 864; omega))
  · refine h _ (CG.ofWrote H hG (fun b => fr_w8 H hG b hoff _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => rd_ne _ _ _ _ h31) (fun b => rd_ne _ _ _ _ h29))
      (fun b => by dsimp only; rw [hpc b])
      (fun b j hj => rd_ne _ _ _ _ (fun e => hj (by rw [e]; exact List.mem_singleton_self _)))
      (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

/-- `strb w_t, [x_n, x_m]` into the frame. -/
theorem sStbR (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (t n m : BitVec 5)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (ht : (t == 31#5) = false) (hn : (n == 31#5) = false) (hmm : (m == 31#5) = false)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : Nat) (hoff : off < 864)
    (hea : ∀ b, (S b).regs.read n + (S b).regs.read m = sp3 b2 + BitVec.ofNat 64 off)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [] →
      (∀ b, (U b).mem = (S b).mem.write8 (sp3 b2 + BitVec.ofNat 64 off) (((S b).regs.read t).truncate 8)) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine step pcv o _ [.memWrite (sp3 b2 + BitVec.ofNat 64 off) 1]
    (fun b u => { u with
      mem := u.mem.write8 (sp3 b2 + BitVec.ofNat 64 off) ((u.regs.read t).truncate 8),
      pc := u.pc + 4#64 })
    hdec ha ho h4 (by simp) hG.good hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) ?_ hm
  · rw [exec_strbreg _ _ _ _ ht hn hmm (by rw [hea b]; exact fr_canW H hG b (by omega)), hea b]
  · exact eff_str _ _ .B8 _ _ _ (hG.good b).2.2 rfl
      (by simp [evalAddrMode, extendVal, CpuState.readReg64, hn, hmm, hea b])
      (fr_canW H hG b (by show off + 1 ≤ 864; omega))
  · refine h _ (CG.ofWrote H hG (fun b => fr_w8 H hG b hoff _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => rfl) (fun b => rfl))
      (fun b => by dsimp only; rw [hpc b]) (fun b j hj => rfl) (fun b => rfl) (fun b => rfl)

/-- `strb w_t, [sp, #off]` (or `wzr`) into the frame. -/
theorem sStbF (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (rt : Reg) (imm : BitVec 64)
    (hdec : decode (word o) = some (.str .B8 rt (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : Nat) (himm : imm = BitVec.ofNat 64 off) (hoff : off < 864)
    (v : Bool → BitVec 64) (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [] →
      (∀ b, (U b).mem = (S b).mem.write8 (sp3 b2 + BitVec.ofNat 64 off) ((v b).truncate 8)) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  refine stepStr pcv o .B8 rt (.Offset .sp imm) (sp3 b2 + BitVec.ofNat 64 off) v hdec ha ho h4
    hG.good hpc hra (fun b => hG.spal H b imm)
    (fun b => by show ((S b).sp + imm, none) = _; rw [hG.sp b, himm])
    (fun b => hG.frRwN H b (o := off) (n := 1) (by show off + 1 ≤ 864; omega)) hv ?_ hm
  exact h _ (CG.ofWrote H hG (fun b => fr_w8 H hG b hoff _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => rfl) (fun b => rfl))
    (fun b => rfl) (fun b j hj => rfl) (fun b => rfl) (fun b => rfl)

/-- `ldr x_d, [x_n], #off` of a readable doubleword. -/
theorem sLdP {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (d n : BitVec 5)
    (off : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (h29d : (29#5 : BitVec 5) ≠ d)
    (h29n : (29#5 : BitVec 5) ≠ n) (hdn : n ≠ d)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (ea : BitVec 64) (hea : ∀ b, (S b).regs.read n = ea) (hr : ∀ b, (S b).mem.canRead ea 8 = true)
    (v : Bool → BitVec 64) (hv : ∀ b, (S b).mem.read64 ea = v b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [n, d] →
      (∀ b, (U b).regs.read n = ea + off) → (∀ b, (U b).regs.read d = v b) →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have h31d : (31#5 : BitVec 5) ≠ d := fun e => by subst e; simp at hd
  have h31n : (31#5 : BitVec 5) ≠ n := fun e => by subst e; simp at hn
  refine step pcv o _ [.memRead ea 8]
    (fun b t => { t with regs := (t.regs.write n (ea + off)).write d (v b), pc := t.pc + 4#64 })
    hdec ha ho h4 (by simp) hG.good hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_ hm
  · rw [exec_ldrpost _ _ _ _ hd hn (by rw [hea b]; exact hr b), hea b, hv b]
  · exact eff_ldr _ _ .W64 .X64 _ _ ea (hG.good b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hn, hea b]) (hr b)
  · exact h _ (hG.regUpd' (fun b => ((S b).regs.write n (ea + off)).write d (v b))
      (fun b => (S b).pc + 4#64)
      (fun b => (rd_ne _ _ _ _ h31d).trans (rd_ne _ _ _ _ h31n))
      (fun b => (rd_ne _ _ _ _ h29d).trans (rd_ne _ _ _ _ h29n)))
      (fun b => by dsimp only; rw [hpc b])
      (fun b j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        show (((S b).regs.write n _).write d _).read j = _
        rw [rd_ne _ _ _ _ hj.2, rd_ne _ _ _ _ hj.1])
      (fun b => by
        show (((S b).regs.write n _).write d _).read n = _
        rw [rd_ne _ _ _ _ hdn, rd_same])
      (fun b => rd_same _ _ _) (fun b => rfl) (fun b => rfl)

attribute [local irreducible] Mem.write64 Mem.read64 in
/-- `stp x_1, x_2, [sp, #off]` into the frame. -/
theorem sStpF (H : AHyp p s E b2 fs) {S : Bool → State} (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat)
    (r1 r2 : Reg) (imm : BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (off : Nat) (himm : imm = BitVec.ofNat 64 off) (hoff : off + 16 ≤ 864)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (v1 v2 : Bool → BitVec 64) (hv1 : ∀ b, (S b).readReg64 r1 = v1 b)
    (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [] →
      (∀ b, (U b).mem = ((S b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v1 b)).write64
        (sp3 b2 + BitVec.ofNat 64 (off + 8)) (v2 b)) →
      (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q := by
  have e8 : sp3 b2 + BitVec.ofNat 64 off + 8#64 = sp3 b2 + BitVec.ofNat 64 (off + 8) :=
    add_add_ofNat _ _ 8
  refine stepStp pcv o r1 r2 (.Offset .sp imm) (sp3 b2 + BitVec.ofNat 64 off) v1 v2 hdec ha ho h4
    hG.good hpc hra (fun b => hG.spal H b imm)
    (fun b => by show ((S b).sp + imm, none) = _; rw [hG.sp b, himm])
    (fun b => hG.frRwN H b (o := off) (n := 8) (by omega))
    (fun b => by rw [e8]; exact hG.frRwN H b (o := off + 8) (n := 8) (by omega)) hv1 hv2 ?_ hm
  rw [e8]
  have w : ∀ b, Wrote (AGA p s b2 fs b) (S b).mem
      (((S b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v1 b)).write64
        (sp3 b2 + BitVec.ofNat 64 (off + 8)) (v2 b)) := fun b =>
    (Wrote.w64 _ (fr_inA H b off 8 (by omega)) (hG.frRwN H b (by omega))).then64 _
      (fr_inA H b (off + 8) 8 (by omega)) (hG.frRwN H b (by omega))
  exact h _ (CG.ofWrote H hG w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (fun b => rfl) (fun b j _ => rfl) (fun b => rfl) (fun b => rfl)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCCopy
/-!
# q791 generic `static_c`: the two byte-copy loops of the gather

`copy1` (0x10045c4-0x10045d0): `n > 0` bytes from `[A, A + n)` to the frame at `F`, both pointers
post-incremented. `copy2` (0x1004628-0x1004638): bytes to the frame at `768 + g .. 832`, the index
`x8` counting up to 64.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem zb_t8 (v : BitVec 8) : (zb v).truncate 8 = v := by
  unfold zb; apply BitVec.eq_of_toNat_eq; simp

theorem r8_w8_ne (m : Memory) {a x : BitVec 64} (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).read8 x = m.read8 x := by
  rw [read8_write8, if_neg h]

section
variable {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {k : State → State}
  {Q : (Bool → State) → Prop}

theorem fr_inBuf_iff (H : AHyp p s E b2 fs) {F d i : Nat} (h : F + d ≤ 864) (hi : F + i < 864) :
    InBuf (sp3 b2 + BitVec.ofNat 64 F, d) (sp3 b2 + BitVec.ofNat 64 (F + i)) ↔ i < d := by
  unfold InBuf InRange
  dsimp only
  have h1 := fr_toNat H (F + i) hi
  by_cases hd : d = 0
  · subst hd; simp
  have h2 := fr_toNat H F (by omega)
  rw [h1, h2]
  omega

theorem inBuf_le {x : BitVec 64} {d n : Nat} {a : BitVec 64} (h : d ≤ n) (ha : InBuf (x, d) a) :
    InBuf (x, n) a := by
  unfold InBuf InRange at *; dsimp only at *; omega

/-- A frame byte outside `[F, F + d + 1)`: outside `[F, F + d)` and not `F + d`. -/
theorem fr_out_succ (H : AHyp p s E b2 fs) {F d : Nat} (h : F + d + 1 ≤ 864) {a : BitVec 64}
    (ha : ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, d + 1) a) :
    ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, d) a ∧ a ≠ sp3 b2 + BitVec.ofNat 64 (F + d) := by
  refine ⟨fun h' => ha (inBuf_le (by omega) h'), ?_⟩
  rintro rfl
  exact ha ((fr_inBuf_iff H (by omega) (by omega)).2 (by omega))

set_option maxHeartbeats 4000000 in
/-- The loop of `copy1`, `d` bytes done and `m + 1` to go. -/
theorem copy1 (H : AHyp p s E b2 fs) (Y0 : Bool → State) (A : BitVec 64) (F n : Nat)
    (hF : F + n ≤ 864)
    (hA : ∀ i, i < n → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, n) (A + BitVec.ofNat 64 i))
    (hrd : ∀ (Y : Bool → State), CG p s E b2 fs Y → ∀ b i, i < n → IsReadable (Y b).mem (A + BitVec.ofNat 64 i))
    (hcont : ∀ Z : Bool → State, CG p s E b2 fs Z → (∀ b, (Z b).pc = 0x10045d4#64) →
      KR Z Y0 [25#5, 10#5, 11#5, 8#5] →
      (∀ b, (Z b).regs.read 25#5 = A + BitVec.ofNat 64 n) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, n) a → (Z b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ b i, i < n → (Z b).mem.read8 (sp3 b2 + BitVec.ofNat 64 (F + i)) =
        (Y0 b).mem.read8 (A + BitVec.ofNat 64 i)) →
      Reach k s Z Q) :
    ∀ m d (Y : Bool → State), n = d + m + 1 → CG p s E b2 fs Y → (∀ b, (Y b).pc = 0x10045c4#64) →
      KR Y Y0 [25#5, 10#5, 11#5, 8#5] →
      (∀ b, (Y b).regs.read 25#5 = A + BitVec.ofNat 64 d) →
      (∀ b, (Y b).regs.read 8#5 = sp3 b2 + BitVec.ofNat 64 (F + d)) →
      (∀ b, (Y b).regs.read 10#5 = BitVec.ofNat 64 (n - d)) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, d) a → (Y b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ b i, i < d → (Y b).mem.read8 (sp3 b2 + BitVec.ofNat 64 (F + i)) =
        (Y0 b).mem.read8 (A + BitVec.ofNat 64 i)) →
      Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  -- one pass of the body, to the `b.ne`
  have body : ∀ d (Y : Bool → State), d < n → CG p s E b2 fs Y → (∀ b, (Y b).pc = 0x10045c4#64) →
      KR Y Y0 [25#5, 10#5, 11#5, 8#5] →
      (∀ b, (Y b).regs.read 25#5 = A + BitVec.ofNat 64 d) →
      (∀ b, (Y b).regs.read 8#5 = sp3 b2 + BitVec.ofNat 64 (F + d)) →
      (∀ b, (Y b).regs.read 10#5 = BitVec.ofNat 64 (n - d)) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 F, d) a → (Y b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = 0x10045d0#64) →
        KR U Y0 [25#5, 10#5, 11#5, 8#5] →
        (∀ b, (U b).regs.read 25#5 = A + BitVec.ofNat 64 (d + 1)) →
        (∀ b, (U b).regs.read 8#5 = sp3 b2 + BitVec.ofNat 64 (F + (d + 1))) →
        (∀ b, (U b).regs.read 10#5 = BitVec.ofNat 64 (n - (d + 1))) →
        (∀ b, ConditionHolds .NE (U b).pstate = decide (n - d ≠ 1)) →
        (∀ b, (U b).mem = (Y b).mem.write8 (sp3 b2 + BitVec.ofNat 64 (F + d))
          ((Y0 b).mem.read8 (A + BitVec.ofNat 64 d))) → Reach k s U Q) →
      Reach k s Y Q := by
    intro d Y hd gY pcY kY x25 x8 x10 mY hU
    -- ldrb w11, [x25], #1
    refine sLdbP gY 0x10045c4#64 13764 11#5 25#5 rfl rfl (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide) pcY (hne _ (by decide) (by decide))
      (A + BitVec.ofNat 64 d) x25 (fun b => hrd Y gY b d hd) (fun U1 g1 pc1 k1 r25 r11 m1 _ => ?_)
    -- subs x10, x10, #1
    refine sWF g1 0x10045c8#64 13768 (.addSubImm .W64 .SUBS (.gpr 10#5) (.gpr 10#5) 0x001#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
      (hne _ (by decide) (by decide)) 10#5
      (fun b => (U1 b).regs.read 10#5 - (0x001#12).zeroExtend 64)
      (fun b => (AddWithCarry64 ((U1 b).regs.read 10#5) (~~~((0x001#12).zeroExtend 64)) true).snd)
      (by decide) (by decide) (fun b => exec_subsi _ _ _ _ rfl rfl) (fun U2 g2 pc2 k2 r10 m2 ps2 => ?_)
    -- strb w11, [x8], #1
    refine sStbP H g2 0x10045cc#64 13772 11#5 8#5 rfl rfl (by decide) (by decide) rfl rfl
      (by decide) (pcn pc2) (hne _ (by decide) (by decide)) (F + d) (by omega)
      (fun b => by rw [k2.get b 8#5, k1.get b 8#5, x8 b]) (fun U3 g3 pc3 k3 r8 m3 ps3 => ?_)
    have e10 : ∀ b, (U1 b).regs.read 10#5 = BitVec.ofNat 64 (n - d) :=
      fun b => (k1.get b 10#5).trans (x10 b)
    refine hU U3 g3 (pcn pc3) ((k3.trans (k2.trans (k1.trans kY))).mono (by decide))
      (fun b => by rw [k3.get b 25#5, k2.get b 25#5, r25 b, add_add_ofNat])
      (fun b => by rw [r8 b, Nat.add_assoc])
      (fun b => by
        rw [k3.get b 10#5, r10 b, e10 b]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
        omega)
      (fun b => by
        rw [ps3 b, ps2 b, cond_ne_bv, e10 b, decide_eq_decide]
        have : ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        rw [this]
        constructor
        · intro h1 h2; apply h1; rw [h2]
        · intro h1 h2; apply h1
          have := congrArg BitVec.toNat h2
          simp only [BitVec.toNat_ofNat] at this; omega)
      (fun b => by
        rw [m3 b, m2 b, m1 b, k2.get b 11#5, r11 b, zb_t8]
        congr 1
        exact mY b _ (fun h' => hA d hd (inBuf_le (by omega) h')))
  intro m
  induction m with
  | zero =>
    intro d Y hn gY pcY kY x25 x8 x10 mY bY
    refine body d Y (by omega) gY pcY kY x25 x8 x10 mY (fun U gU pcU kU u25 u8 u10 psU mU => ?_)
    refine sB gU 0x10045d0#64 13776 (.bCond .NE 0xfffffffffffffff4#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) pcU (hne _ (by decide) (by decide)) 4#64
      (fun b => exec_bcond_f _ _ _ (by rw [psU b]; simp; omega)) (fun U7 g7 pc7 k7 m7 _ => ?_)
    refine hcont U7 g7 (pcn pc7) ((k7.trans kU).mono (by decide))
      (fun b => by rw [k7.get b 25#5, u25 b, hn]) (fun b a ha => ?_) (fun b i hi => ?_)
    · obtain ⟨h1, h2⟩ := fr_out_succ H (F := F) (d := d) (by omega) (by rw [← hn]; exact ha)
      rw [m7 b, mU b, r8_w8_ne _ _ h2]
      exact mY b a h1
    · rw [m7 b, mU b, read8_write8]
      by_cases e : i = d
      · subst e; rw [if_pos rfl]
      · rw [if_neg (fun h' => e (by
          have := congrArg BitVec.toNat h'
          rw [fr_toNat H _ (by omega), fr_toNat H _ (by omega)] at this; omega))]
        exact bY b i (by omega)
  | succ m ih =>
    intro d Y hn gY pcY kY x25 x8 x10 mY bY
    refine body d Y (by omega) gY pcY kY x25 x8 x10 mY (fun U gU pcU kU u25 u8 u10 psU mU => ?_)
    refine sB gU 0x10045d0#64 13776 (.bCond .NE 0xfffffffffffffff4#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) pcU (hne _ (by decide) (by decide))
      0xfffffffffffffff4#64
      (fun b => exec_bcond_t _ _ _ (by rw [psU b]; simp; omega)) (fun U7 g7 pc7 k7 m7 _ => ?_)
    refine ih (d + 1) U7 (by omega) g7 (pcn pc7) ((k7.trans kU).mono (by decide))
      (fun b => by rw [k7.get b 25#5, u25 b]) (fun b => by rw [k7.get b 8#5, u8 b])
      (fun b => by rw [k7.get b 10#5, u10 b]) (fun b a ha => ?_) (fun b i hi => ?_)
    · obtain ⟨h1, h2⟩ := fr_out_succ H (F := F) (d := d) (by omega) ha
      rw [m7 b, mU b, r8_w8_ne _ _ h2]
      exact mY b a h1
    · rw [m7 b, mU b, read8_write8]
      by_cases e : i = d
      · subst e; rw [if_pos rfl]
      · rw [if_neg (fun h' => e (by
          have := congrArg BitVec.toNat h'
          rw [fr_toNat H _ (by omega), fr_toNat H _ (by omega)] at this; omega))]
        exact bY b i (by omega)

set_option maxHeartbeats 4000000 in
/-- The loop of `copy2`: bytes `[g, 64)` of the bounce buffer from `[A, A + 64 - g)`, `d` done. -/
theorem copy2 (H : AHyp p s E b2 fs) (Y0 : Bool → State) (A : BitVec 64) (g : Nat) (hg : g < 64)
    (hA : ∀ i, i < 64 - g → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), 64 - g) (A + BitVec.ofNat 64 i))
    (hrd : ∀ (Y : Bool → State), CG p s E b2 fs Y → ∀ b i, i < 64 - g →
      IsReadable (Y b).mem (A + BitVec.ofNat 64 i))
    (hcont : ∀ Z : Bool → State, CG p s E b2 fs Z → (∀ b, (Z b).pc = 0x100463c#64) →
      KR Z Y0 [9#5, 12#5, 8#5] →
      (∀ b, (Z b).regs.read 9#5 = A + BitVec.ofNat 64 (64 - g)) →
      (∀ b, (Z b).regs.read 8#5 = BitVec.ofNat 64 64) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), 64 - g) a →
        (Z b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ b i, i < 64 - g → (Z b).mem.read8 (sp3 b2 + BitVec.ofNat 64 (768 + g + i)) =
        (Y0 b).mem.read8 (A + BitVec.ofNat 64 i)) →
      Reach k s Z Q) :
    ∀ m d (Y : Bool → State), 64 - g = d + m + 1 → CG p s E b2 fs Y →
      (∀ b, (Y b).pc = 0x1004628#64) → KR Y Y0 [9#5, 12#5, 8#5] →
      (∀ b, (Y b).regs.read 9#5 = A + BitVec.ofNat 64 d) →
      (∀ b, (Y b).regs.read 8#5 = BitVec.ofNat 64 (g + d)) →
      (∀ b, (Y b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), d) a →
        (Y b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ b i, i < d → (Y b).mem.read8 (sp3 b2 + BitVec.ofNat 64 (768 + g + i)) =
        (Y0 b).mem.read8 (A + BitVec.ofNat 64 i)) →
      Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have body : ∀ d (Y : Bool → State), d < 64 - g → CG p s E b2 fs Y →
      (∀ b, (Y b).pc = 0x1004628#64) → KR Y Y0 [9#5, 12#5, 8#5] →
      (∀ b, (Y b).regs.read 9#5 = A + BitVec.ofNat 64 d) →
      (∀ b, (Y b).regs.read 8#5 = BitVec.ofNat 64 (g + d)) →
      (∀ b, (Y b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), d) a →
        (Y b).mem.read8 a = (Y0 b).mem.read8 a) →
      (∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = 0x1004638#64) →
        KR U Y0 [9#5, 12#5, 8#5] →
        (∀ b, (U b).regs.read 9#5 = A + BitVec.ofNat 64 (d + 1)) →
        (∀ b, (U b).regs.read 8#5 = BitVec.ofNat 64 (g + (d + 1))) →
        (∀ b, (U b).regs.read 15#5 = sp3 b2 + BitVec.ofNat 64 768) →
        (∀ b, ConditionHolds .NE (U b).pstate = decide (g + (d + 1) ≠ 64)) →
        (∀ b, (U b).mem = (Y b).mem.write8 (sp3 b2 + BitVec.ofNat 64 (768 + g + d))
          ((Y0 b).mem.read8 (A + BitVec.ofNat 64 d))) → Reach k s U Q) →
      Reach k s Y Q := by
    intro d Y hd gY pcY kY x9 x8 x15 mY hU
    -- ldrb w12, [x9], #1
    refine sLdbP gY 0x1004628#64 13864 12#5 9#5 rfl rfl (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide) pcY (hne _ (by decide) (by decide))
      (A + BitVec.ofNat 64 d) x9 (fun b => hrd Y gY b d hd) (fun U1 g1 pc1 k1 r9 r12 m1 _ => ?_)
    -- strb w12, [x15, x8]
    refine sStbR H g1 0x100462c#64 13868 12#5 15#5 8#5 rfl rfl (by decide) (by decide) rfl rfl rfl
      (pcn pc1) (hne _ (by decide) (by decide)) (768 + g + d) (by omega)
      (fun b => by rw [k1.get b 15#5, k1.get b 8#5, x15 b, x8 b, add_add_ofNat, Nat.add_assoc])
      (fun U2 g2 pc2 k2 m2 ps2 => ?_)
    -- add x8, x8, #1
    refine sW g2 0x1004630#64 13872 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide))
      8#5 (fun b => (U2 b).regs.read 8#5 + (0x001#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_addi _ _ _ _ rfl rfl) (fun U3 g3 pc3 k3 r8 m3 _ => ?_)
    have e8 : ∀ b, (U3 b).regs.read 8#5 = BitVec.ofNat 64 (g + (d + 1)) := fun b => by
      rw [r8 b, k2.get b 8#5, k1.get b 8#5, x8 b]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    -- cmp x8, #64
    refine sF g3 0x1004634#64 13876 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x040#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
      (hne _ (by decide) (by decide))
      (fun b => (AddWithCarry64 ((U3 b).regs.read 8#5) (~~~((0x040#12).zeroExtend 64)) true).snd)
      (fun b => exec_cmpi _ _ _ rfl) (fun U4 g4 pc4 k4 m4 ps4 => ?_)
    refine hU U4 g4 (pcn pc4) ((k4.trans (k3.trans (k2.trans (k1.trans kY)))).mono (by decide))
      (fun b => by rw [k4.get b 9#5, k3.get b 9#5, k2.get b 9#5, r9 b, add_add_ofNat])
      (fun b => by rw [k4.get b 8#5, e8 b])
      (fun b => by rw [k4.get b 15#5, k3.get b 15#5, k2.get b 15#5, k1.get b 15#5, x15 b])
      (fun b => by
        rw [ps4 b, cond_ne_bv, e8 b, decide_eq_decide]
        have : ((0x040#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 64 := rfl
        rw [this]
        constructor
        · intro h1 h2; apply h1; rw [h2]
        · intro h1 h2; apply h1
          have := congrArg BitVec.toNat h2
          simp only [BitVec.toNat_ofNat] at this; omega)
      (fun b => by
        rw [m4 b, m3 b, m2 b, m1 b, r12 b, zb_t8]
        congr 1
        exact mY b _ (fun h' => hA d hd (inBuf_le (by omega) h')))
  intro m
  induction m with
  | zero =>
    intro d Y hn gY pcY kY x9 x8 x15 mY bY
    refine body d Y (by omega) gY pcY kY x9 x8 x15 mY (fun U gU pcU kU u9 u8 u15 psU mU => ?_)
    refine sB gU 0x1004638#64 13880 (.bCond .NE 0xfffffffffffffff0#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) pcU (hne _ (by decide) (by decide)) 4#64
      (fun b => exec_bcond_f _ _ _ (by rw [psU b]; simp; omega)) (fun U7 g7 pc7 k7 m7 _ => ?_)
    refine hcont U7 g7 (pcn pc7) ((k7.trans kU).mono (by decide))
      (fun b => by rw [k7.get b 9#5, u9 b, hn])
      (fun b => by rw [k7.get b 8#5, u8 b]; congr 1; omega) (fun b a ha => ?_) (fun b i hi => ?_)
    · obtain ⟨h1, h2⟩ := fr_out_succ H (F := 768 + g) (d := d) (by omega) (by rw [← hn]; exact ha)
      rw [m7 b, mU b, r8_w8_ne _ _ h2]
      exact mY b a h1
    · rw [m7 b, mU b, read8_write8]
      by_cases e : i = d
      · subst e; rw [if_pos rfl]
      · rw [if_neg (fun h' => e (by
          have := congrArg BitVec.toNat h'
          rw [fr_toNat H _ (by omega), fr_toNat H _ (by omega)] at this; omega))]
        exact bY b i (by omega)
  | succ m ih =>
    intro d Y hn gY pcY kY x9 x8 x15 mY bY
    refine body d Y (by omega) gY pcY kY x9 x8 x15 mY (fun U gU pcU kU u9 u8 u15 psU mU => ?_)
    refine sB gU 0x1004638#64 13880 (.bCond .NE 0xfffffffffffffff0#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) pcU (hne _ (by decide) (by decide))
      0xfffffffffffffff0#64
      (fun b => exec_bcond_t _ _ _ (by rw [psU b]; simp; omega)) (fun U7 g7 pc7 k7 m7 _ => ?_)
    refine ih (d + 1) U7 (by omega) g7 (pcn pc7) ((k7.trans kU).mono (by decide))
      (fun b => by rw [k7.get b 9#5, u9 b]) (fun b => by rw [k7.get b 8#5, u8 b])
      (fun b => by rw [k7.get b 15#5, u15 b]) (fun b a ha => ?_) (fun b i hi => ?_)
    · obtain ⟨h1, h2⟩ := fr_out_succ H (F := 768 + g) (d := d) (by omega) ha
      rw [m7 b, mU b, r8_w8_ne _ _ h2]
      exact mY b a h1
    · rw [m7 b, mU b, read8_write8]
      by_cases e : i = d
      · subst e; rw [if_pos rfl]
      · rw [if_neg (fun h' => e (by
          have := congrArg BitVec.toNat h'
          rw [fr_toNat H _ (by omega), fr_toNat H _ (by omega)] at this; omega))]
        exact bY b i (by omega)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCGath
/-!
# q791 generic `static_c`: the gather of a 64-byte block into the bounce buffer (0x1004598-0x1004658)

The head left `r = ℓ_c - o` bytes (`0 < r < 64`) of iovec `c` at the global position `T`
(a multiple of 64). The gather copies them, then whole iovecs, into the bounce buffer at
`sp + 768`, until 64 bytes are gathered (`B64`, the bounce of a full block) or the iovecs run out
(`LBE`, the last bounce). `GK`: what the whole gather keeps.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

/-- A frame word apart from a frame range. -/
theorem fr_keep64 (H : AHyp p s E b2 fs) {m m' : Memory} {lo n : Nat} (hlo : lo < 864)
    (hm : ∀ a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a → m'.read8 a = m.read8 a)
    (o : Nat) (ho : o + 8 ≤ 864) (hd : n = 0 ∨ o + 8 ≤ lo ∨ lo + n ≤ o) :
    m'.read64 (sp3 b2 + BitVec.ofNat 64 o) = m.read64 (sp3 b2 + BitVec.ofNat 64 o) := by
  refine read64_congr (P := fun a => ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a) hm _
    (fun i hi => ?_)
  rcases hd with rfl | hd
  · exact inBuf_nil
  · exact fr_nin H (by omega) hlo (by omega)

/-- A frame byte apart from a frame range. -/
theorem fr_keep8 (H : AHyp p s E b2 fs) {m m' : Memory} {lo n : Nat} (hlo : lo < 864)
    (hm : ∀ a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a → m'.read8 a = m.read8 a)
    (o : Nat) (ho : o < 864) (hd : n = 0 ∨ o < lo ∨ lo + n ≤ o) :
    m'.read8 (sp3 b2 + BitVec.ofNat 64 o) = m.read8 (sp3 b2 + BitVec.ofNat 64 o) := by
  refine hm _ ?_
  rcases hd with rfl | hd
  · exact inBuf_nil
  have := fr_nin H (o := o) (i := 0) (o' := lo) (n := n) (by omega) hlo (by omega)
  rwa [add0] at this

/-- `LB` through frame writes outside `[104, 640)`. -/
theorem LB.frW (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} {X Y : Bool → State}
    (h : LB p s E b2 fs K N PRep T X) (hG : CG p s E b2 fs Y) {lo n : Nat} (hlo : lo + n ≤ 864) (hlo' : lo < 864)
    (hB : n = 0 ∨ lo + n ≤ 104 ∨ 640 ≤ lo)
    (hm : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a → (Y b).mem.read8 a = (X b).mem.read8 a)
    (h21 : ∀ b, (Y b).regs.read 21#5 = (X b).regs.read 21#5) : LB p s E b2 fs K N PRep T Y := by
  have H := C.H
  refine h.call H hG (fun b a ha _ => hm b a ha) (fun o h1 h2 ha => ?_) h21
    (C.inokF (B := (sp3 b2 + BitVec.ofNat 64 lo, n)) (fun a ha => frSb H hlo ha)
      (fun b a ha _ => hm b a ha) h.inok)
  rcases hB with rfl | hB
  · exact inBuf_nil ha
  have := fr_nin H (o := o) (i := 0) (o' := lo) (n := n) (by omega) (by omega) (by omega)
  rw [add0] at this
  exact this ha

/-- `GK` through register steps and frame writes apart from its words. -/
theorem GK.keep (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o T : Nat} {X Y : Bool → State}
    (h : GK p s E b2 fs K N PRep L c o T X) (hG : CG p s E b2 fs Y) {l : List (BitVec 5)} (kk : KR Y X l)
    (hl : ∀ r ∈ [14#5, 15#5, 21#5, 23#5, 24#5, 26#5, 27#5, 28#5], r ∉ l)
    {lo n : Nat} (hlo : lo + n ≤ 864) (hlo' : lo < 864)
    (hB : n = 0 ∨ (96 ≤ lo ∧ lo + n ≤ 104) ∨ 640 ≤ lo ∨ (64 ≤ lo ∧ lo + n ≤ 88))
    (hm : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a → (Y b).mem.read8 a = (X b).mem.read8 a) :
    GK p s E b2 fs K N PRep L c o T Y := by
  have H := C.H
  have g : ∀ r ∈ [14#5, 15#5, 21#5, 23#5, 24#5, 26#5, 27#5, 28#5], ∀ b,
      (Y b).regs.read r = (X b).regs.read r := fun r hr b => kk b r (hl r hr)
  refine ⟨h.lb.frW C hG hlo hlo' (by omega) hm (g 21#5 (by decide)), h.last, h.cL, h.hT, h.m64, h.o_lt,
    h.r64, fun b => (g 14#5 (by decide) b).trans (h.x14 b),
    fun b => (g 15#5 (by decide) b).trans (h.x15 b), fun b => (g 24#5 (by decide) b).trans (h.x24 b),
    fun b => (g 26#5 (by decide) b).trans (h.x26 b), fun b => (g 27#5 (by decide) b).trans (h.x27 b),
    fun b => (g 28#5 (by decide) b).trans (h.x28 b),
    by rw [g 23#5 (by decide), g 23#5 (by decide)]; exact h.x23,
    fun b => (fr_keep64 H hlo' (hm b) 56 (by omega) (by omega)).trans (h.o56 b),
    fun b => (fr_keep64 H hlo' (hm b) 88 (by omega) (by omega)).trans (h.o88 b)⟩

theorem w32_ofNat {v : Nat} (h : v < 2 ^ 32) : w32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  unfold w32; apply BitVec.eq_of_toNat_eq; simp; omega

theorem zb_ofNat {v : Nat} (h : v < 256) : zb (BitVec.ofNat 8 v) = BitVec.ofNat 64 v := by
  unfold zb; apply BitVec.eq_of_toNat_eq; simp; omega

theorem rbc {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = m'.read8 (a + BitVec.ofNat 64 i)) :
    readBytes m a n = readBytes m' a n := by
  unfold readBytes; exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem rbc2 {m m' : Memory} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = m'.read8 (a' + BitVec.ofNat 64 i)) :
    readBytes m a n = readBytes m' a' n := by
  unfold readBytes
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simpa using h1)

/-- An input byte of iovec `j`, after offset `i0`. -/
theorem CC.inA (C : CC k HInv EInv env p s E b2 fs K N PRep) {j i0 i : Nat} (hj : j < p.iov.length)
    (hi : i0 + i < (iv p j).2.2) :
    InBuf ((iv p j).2.1, (iv p j).2.2) ((iv p j).2.1 + BitVec.ofNat 64 i0 + BitVec.ofNat 64 i) := by
  rw [add_add_ofNat]; exact inBuf_add (C.inB hj) hi

/-- The bounce buffer grows by a copied input chunk. -/
theorem BufOk.grow {T f j i0 n : Nat} {X Z : Bool → State} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (h : BufOk p s b2 T f X) (hok : InOk p s T X) (hj : j < p.iov.length)
    (hin : i0 + n ≤ (iv p j).2.2) (hpos : T + f = pre p j + i0)
    (hkeep : ∀ b i, i < f → (Z b).mem.read8 (sp3 b2 + BitVec.ofNat 64 768 + BitVec.ofNat 64 i) =
      (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 768 + BitVec.ofNat 64 i))
    (hnew : ∀ b i, i < n → (Z b).mem.read8 (sp3 b2 + BitVec.ofNat 64 (768 + f + i)) =
      (X b).mem.read8 ((iv p j).2.1 + BitVec.ofNat 64 i0 + BitVec.ofNat 64 i)) :
    BufOk p s b2 T (f + n) Z := by
  intro b
  rw [show T + (f + n) = pre p j + i0 + n by omega, ctB_take p s b hj hin, ← hpos, h b,
    readBytes_add, List.append_assoc]
  congr 1
  congr 1
  · exact (rbc fun i hi => hkeep b i hi).symm
  · rw [← hok.bytes b hj hin (by omega)]
    refine rbc2 fun i hi => ?_
    rw [add_add_ofNat, add_add_ofNat, add_add_ofNat, show 768 + (f + i) = 768 + f + i by omega, hnew b i hi,
      add_add_ofNat]

set_option maxHeartbeats 8000000 in
/-- From the gather loop's head to the end of the copy of iovec `j`. -/
theorem glStep (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T f j i0 n : Nat} (X : Bool → State) (hX : GL p s E b2 fs K N PRep L c o T f j i0 n X)
    (hcont : ∀ Y, GJ p s E b2 fs K N PRep L c o T f (f + n) j Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.gk.lb.gen
  have hjN : j < p.iov.length := Nat.lt_of_le_of_lt hX.jL hX.gk.last.lt
  have hfn := hX.hfn
  -- mov x9, x17
  refine sW hG 0x10045b0#64 13744 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 17#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 9#5 (fun b => (X b).regs.read 17#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U1 g1 pc1 k1 r9 m1 ps1 => ?_)
  -- mov w12, w8
  refine sW g1 0x10045b4#64 13748 (.logicalShift .W32 .ORR (.gpr 12#5) .xzr (.gpr 8#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 12#5 (fun b => w32 ((U1 b).regs.read 8#5)) (by decide)
    (by decide) (fun b => exec_movw _ _ _ rfl rfl) (fun U2 g2 pc2 k2 r12 m2 ps2 => ?_)
  have e9 : ∀ b, (U2 b).regs.read 9#5 = BitVec.ofNat 64 n := fun b => by
    rw [k2.get b 9#5, r9 b, hX.x17 b]
  have e12 : ∀ b, (U2 b).regs.read 12#5 = BitVec.ofNat 64 f := fun b => by
    rw [r12 b, k1.get b 8#5, hX.x8 b, w32_ofNat (by omega)]
  have k21 := k2.trans k1
  have m21 : ∀ b, (U2 b).mem = (X b).mem := fun b => (m2 b).trans (m1 b)
  by_cases hn0 : n = 0
  · -- cbz x17 taken
    subst hn0
    refine sB g2 0x10045b8#64 13752 (.cbz .W64 false (.gpr 17#5) 0x0000000000000020#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x0000000000000020#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [k21.get b 17#5, hX.x17 b]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    have kk := k3.trans k21
    have m3X : ∀ b, (U3 b).mem = (X b).mem := fun b => (m3 b).trans (m21 b)
    refine hcont U3 ⟨hX.gk.keep C g3 kk (by decide) (lo := 0) (n := 0) (by omega) (by omega)
      (Or.inl rfl) (fun b a _ => by rw [m3X b]), pcn pc3, hX.cj, hX.jL, ?_, by omega,
      by have := hX.pos; omega, by omega,
      fun b => (k3.get b 12#5).trans (e12 b), fun b => by rw [k3.get b 9#5, e9 b]; simp,
      fun b => (kk.get b 19#5).trans (hX.x19 b), fun b => (kk.get b 20#5).trans (hX.x20 b),
      fun b => by rw [m3X b]; exact hX.b832 b, fun b => by rw [m3X b, Nat.add_zero]; exact hX.buf b⟩
    rw [pre_succ hjN, Nat.add_zero, hX.hpos, ← hX.hfull, Nat.add_zero]
  · -- cbz x17 not taken
    refine sB g2 0x10045b8#64 13752 (.cbz .W64 false (.gpr 17#5) 0x0000000000000020#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 4#64
      (fun b => exec_cbz_nz _ _ _ rfl (by
        rw [k21.get b 17#5, hX.x17 b]; intro h
        have := congrArg BitVec.toNat h; simp at this; omega))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    -- add x8, x15, x13
    refine sW g3 0x10045bc#64 13756 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 15#5) (.gpr 13#5) .LSL 0)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
      (hne _ (by decide) (by decide)) 8#5
      (fun b => (U3 b).regs.read 15#5 + (U3 b).regs.read 13#5) (by decide) (by decide)
      (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U4 g4 pc4 k4 r8 m4 ps4 => ?_)
    -- mov x10, x9
    refine sW g4 0x10045c0#64 13760 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 9#5) .LSL 0)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
      (hne _ (by decide) (by decide)) 10#5 (fun b => (U4 b).regs.read 9#5) (by decide) (by decide)
      (fun b => exec_movr _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r10 m5 ps5 => ?_)
    have kU5 := k5.trans (k4.trans (k3.trans k21))
    have m5X : ∀ b, (U5 b).mem = (X b).mem := fun b => ((m5 b).trans ((m4 b).trans (m3 b))).trans (m21 b)
    have hA : ∀ i, i < n → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + f), n)
        ((iv p j).2.1 + BitVec.ofNat 64 i0 + BitVec.ofNat 64 i) := fun i hi h' =>
      C.inNs hjN (C.inA hjN (by have := hX.hfull; omega)) (frSb H (by omega) h')
    refine copy1 H U5 ((iv p j).2.1 + BitVec.ofNat 64 i0) (768 + f) n (by omega) hA
      (fun Y gY b i hi => C.inRd gY hjN b (C.inA hjN (by have := hX.hfull; omega)))
      (fun Z gZ pcZ kZ z25 mZ bZ => ?_) (n - 1) 0 U5 (by omega) g5 (pcn pc5)
      ((KR.refl U5).mono (by decide))
      (fun b => by rw [kU5.get b 25#5, hX.x25 b, add0])
      (fun b => by
        rw [k5.get b 8#5, r8 b, k3.get b 15#5, k21.get b 15#5, hX.gk.x15 b, k3.get b 13#5,
          k21.get b 13#5, hX.x13 b, add_add_ofNat, Nat.add_zero])
      (fun b => by rw [r10 b, k4.get b 9#5, k3.get b 9#5, e9 b, Nat.sub_zero])
      (fun b a _ => rfl) (fun b i hi => absurd hi (by omega))
    -- ldrb w12, [sp, #0x340]
    refine sLdbF H gZ 0x10045d4#64 13780 12#5 0x0000000000000340#64 rfl rfl (by decide)
      (by decide) rfl (by decide) pcZ (hne _ (by decide) (by decide)) 832 rfl (by omega)
      (fun U6 g6 pc6 k6 r12' m6 ps6 => ?_)
    have mZ' : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + f), n) a →
        (U6 b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
      rw [m6 b, mZ b a ha, m5X b]
    have kk := k6.trans (kZ.trans kU5)
    refine hcont U6 ⟨hX.gk.keep C g6 kk (by decide) (lo := 768 + f) (n := n) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega)))) mZ', pcn pc6, hX.cj, hX.jL, ?_, by omega,
      by have := hX.pos; omega, by omega,
      fun b => ?_, fun b => ?_, fun b => (kk.get b 19#5).trans (hX.x19 b),
      fun b => (kk.get b 20#5).trans (hX.x20 b), fun b => ?_, ?_⟩
    · have := hX.hpos; rw [pre_succ hjN, ← hX.hfull]; omega
    · rw [r12' b, fr_keep8 H (m := (X b).mem) (lo := 768 + f) (n := n) (by omega)
        (fun a ha => by rw [mZ b a ha, m5X b]) 832 (by omega) (Or.inr (Or.inr (by omega))),
        hX.b832 b, zb_ofNat (by omega)]
    · rw [k6.get b 9#5, kZ.get b 9#5, k5.get b 9#5, k4.get b 9#5, k3.get b 9#5, e9 b]
      congr 1; omega
    · rw [fr_keep8 H (m := (X b).mem) (lo := 768 + f) (n := n) (by omega) (mZ' b) 832 (by omega)
        (Or.inr (Or.inr (by omega)))]
      exact hX.b832 b
    · refine hX.buf.grow C hX.gk.lb.inok hjN (by have := hX.hfull; omega) hX.hpos
        (fun b i hi => ?_) (fun b i hi => ?_)
      · rw [add_add_ofNat]
        exact fr_keep8 H (m := (X b).mem) (lo := 768 + f) (n := n) (by omega) (mZ' b) (768 + i)
          (by omega) (Or.inr (Or.inl (by omega)))
      · rw [m6 b, bZ b i hi, m5X b]

theorem w8_out (H : AHyp p s E b2 fs) (m : Memory) {off : Nat} (h : off < 864) (v : BitVec 8) :
    ∀ a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 off, 1) a →
      (m.write8 (sp3 b2 + BitVec.ofNat 64 off) v).read8 a = m.read8 a := fun a ha =>
  r8_w8_ne _ _ (fun e => ha (by
    subst e; unfold InBuf InRange; dsimp only; omega))

theorem w64_out (H : AHyp p s E b2 fs) (m : Memory) {off : Nat} (h : off + 8 ≤ 864) (v : BitVec 64) :
    ∀ a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 off, 8) a →
      (m.write64 (sp3 b2 + BitVec.ofNat 64 off) v).read8 a = m.read8 a := fun a ha =>
  read8_write64_out _ _ _ _ (by have := H.f3; have := H.lo; have := H.h48; rw [fr_toNat H _ (by omega)]; omega) ha

theorem BufOk.keep {T f : Nat} {X Y : Bool → State} (h : BufOk p s b2 T f X)
    (hm : ∀ b i, i < f → (Y b).mem.read8 (sp3 b2 + BitVec.ofNat 64 768 + BitVec.ofNat 64 i) =
      (X b).mem.read8 (sp3 b2 + BitVec.ofNat 64 768 + BitVec.ofNat 64 i)) : BufOk p s b2 T f Y :=
  fun b => by rw [h b, rbc fun i hi => (hm b i hi).symm]

/-- `BufOk` through frame writes in `[lo, lo + n)` apart from the buffer's first `f` bytes. -/
theorem BufOk.keepF (H : AHyp p s E b2 fs) {T f : Nat} {X Y : Bool → State} (h : BufOk p s b2 T f X)
    (hf : f ≤ 64) {lo n : Nat} (hlo : lo < 864) (hd : n = 0 ∨ lo + n ≤ 768 ∨ 768 + f ≤ lo)
    (hm : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) a → (Y b).mem.read8 a = (X b).mem.read8 a) :
    BufOk p s b2 T f Y :=
  h.keep fun b i hi => by
    rw [add_add_ofNat]
    exact fr_keep8 H hlo (hm b) (768 + i) (by omega) (by omega)

theorem trunc8_ofNat (v : Nat) : (BitVec.ofNat 64 v).truncate 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem and255 {v : Nat} (h : v < 256) : BitVec.ofNat 64 v &&& 0x00000000000000ff#64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have e : (0x00000000000000ff#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCScan
/-!
# q791 generic `static_c`: the scan for the last nonempty iovec (0x1004498) and the empty path (0x10044c4)

`ScI c`: at the scan loop (0x10044ac) about to read the length of iovec `c`; every later iovec is
empty; `x8 = -c`, `x9 = 24 c + 16`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem exec_movn (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVN (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (~~~(imm.zeroExtend 64)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_madd (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with
          regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_subi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

theorem scan_x9 (n : Nat) (h1 : 1 ≤ n) (h2 : 24 * n < 2 ^ 64) :
    ~~~((0x0007#16 : BitVec 16).zeroExtend 64) + BitVec.ofNat 64 n * (0x0018#16 : BitVec 16).zeroExtend 64
      = BitVec.ofNat 64 (24 * (n - 1) + 16) := by
  apply BitVec.eq_of_toNat_eq
  have e1 : ((0x0007#16 : BitVec 16).zeroExtend 64 : BitVec 64).toNat = 7 := rfl
  have e2 : ((0x0018#16 : BitVec 16).zeroExtend 64 : BitVec 64).toNat = 24 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_not, e1, e2, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem scan_x8 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    (0x0001#16 : BitVec 16).zeroExtend 64 - BitVec.ofNat 64 n = 0#64 - BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem neg_inc (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 63) :
    0#64 - BitVec.ofNat 64 c + (0x001#12 : BitVec 12).zeroExtend 64 = 0#64 - BitVec.ofNat 64 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem neg_ne1 (c : Nat) (h2 : c < 2 ^ 63) :
    0#64 - BitVec.ofNat 64 c ≠ (0x001#12 : BitVec 12).zeroExtend 64 := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem dec24 (c : Nat) (h1 : 1 ≤ c) (h2 : 24 * c + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (24 * c + 16) - (0x018#12 : BitVec 12).zeroExtend 64 =
      BitVec.ofNat 64 (24 * (c - 1) + 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ctLen_zero {p : ApiArgs} (h : ∀ j, j < p.iov.length → (iv p j).2.2 = 0) : ctLen p = 0 := by
  have e : lens p = List.replicate p.iov.length 0 := by
    apply List.ext_getElem (by simp [lens])
    intro i h1 h2
    simp only [lens, List.length_map] at h1
    have := h i h1
    rw [iv_eq h1] at this
    simp [lens, this]
  unfold ctLen
  rw [e]
  generalize p.iov.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]

section
variable {k : State → State} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- One length of the scan. -/
theorem scanBody
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (c : Nat) (X : Bool → State) (hX : ScI p s E b2 fs K N PRep c X)
    (hI : 0 < c → ∀ Y, ScI p s E b2 fs K N PRep (c - 1) Y → Reach k s Y Q)
    (hL : ∀ L Y, AtL p s E b2 fs K N PRep L Y → Reach k s Y Q) (hE : ∀ Y, AtE p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hIB := C.iovB
  have hc := hX.lt
  have hin := C.inB hc
  have hv := C.iov64 hX.lb.gen hc
  -- ldr x10, [x23, x9]
  refine sLd hX.lb.gen 0x10044ac#64 13484 10#5 (.RegOffset (.gpr 23#5) (.gpr 9#5) .UXTX 0)
    (p.iovAt + BitVec.ofNat 64 (24 * c + 16)) (fun _ => BitVec.ofNat 64 (iv p c).2.2) rfl rfl
    (by decide) (by decide) rfl (by decide) hX.pc (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_reg _ _ _ rfl rfl, hX.x23 b, hX.x9 b])
    (fun b => (hv b).2.2.1) (fun b => (hv b).2.2.2) (fun U1 g1 pc1 k1 r10 m1 _ => ?_)
  have lb1 := hX.lb.mv g1 m1 (fun b => k1.get b 21#5)
  by_cases hz : (iv p c).2.2 = 0
  · -- cbnz not taken
    refine sB g1 0x10044b0#64 13488 (.cbz .W64 true (.gpr 10#5) 0x0000000000000044#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      4#64 (fun b => exec_cbnz_z _ _ _ rfl (by rw [r10 b, hz]))
      (fun U2 g2 pc2 k2 m2 _ => ?_)
    -- add x8, x8, #1
    refine sW g2 0x10044b4#64 13492 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
      8#5 (fun b => (U2 b).regs.read 8#5 + (0x001#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_addi _ _ _ _ rfl rfl) (fun U3 g3 pc3 k3 r8 m3 _ => ?_)
    -- sub x9, x9, #24
    refine sW g3 0x10044b8#64 13496 (.addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 0x018#12 false) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
      9#5 (fun b => (U3 b).regs.read 9#5 - (0x018#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_subi _ _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r9 m4 _ => ?_)
    -- cmp x8, #1
    refine sF g4 0x10044bc#64 13500 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x001#12 false) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
      (fun b => (AddWithCarry64 ((U4 b).regs.read 8#5) (~~~((0x001#12).zeroExtend 64)) true).snd)
      (fun b => exec_cmpi _ _ _ rfl) (fun U5 g5 pc5 k5 m5 ps5 => ?_)
    have e8 : ∀ b, (U4 b).regs.read 8#5 = 0#64 - BitVec.ofNat 64 c + (0x001#12).zeroExtend 64 :=
      fun b => by rw [k4.get b 8#5, r8 b, k2.get b 8#5, k1.get b 8#5, hX.x8 b]
    have kk := k5.trans (k4.trans (k3.trans (k2.trans k1)))
    have hmm : ∀ b, (U5 b).mem = (X b).mem := fun b => by rw [m5 b, m4 b, m3 b, m2 b, m1 b]
    have lb5 := hX.lb.mv g5 hmm (fun b => kk.get b 21#5)
    by_cases hc0 : c = 0
    · -- b.ne not taken: no nonempty iovec
      subst hc0
      refine sB g5 0x10044c0#64 13504 (.bCond .NE 0xffffffffffffffec#64) rfl rfl (by decide)
        (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide)) 4#64
        (fun b => exec_bcond_f _ _ _ (by rw [ps5 b, cond_ne_bv, e8 b]; rfl))
        (fun U6 g6 pc6 k6 m6 _ => ?_)
      refine hE U6 ⟨lb5.mv g6 m6 (fun b => k6.get b 21#5), pcn pc6, ctLen_zero fun j hj => ?_,
        fun b => (k6.get b 24#5).trans ((kk.get b 24#5).trans (hX.x24 b))⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact hz
      · exact hX.tail j h hj
    · -- b.ne taken
      refine sB g5 0x10044c0#64 13504 (.bCond .NE 0xffffffffffffffec#64) rfl rfl (by decide)
        (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
        0xffffffffffffffec#64
        (fun b => exec_bcond_t _ _ _ (by
          rw [ps5 b, cond_ne_bv, e8 b, neg_inc c (by omega) (by omega)]
          exact decide_eq_true (neg_ne1 _ (by omega))))
        (fun U6 g6 pc6 k6 m6 _ => ?_)
      refine hI (by omega) U6 ⟨lb5.mv g6 m6 (fun b => k6.get b 21#5), pcn pc6, by omega,
        fun j h1 h2 => ?_, fun b => ?_, fun b => ?_,
        fun b => (k6.get b 23#5).trans ((kk.get b 23#5).trans (hX.x23 b)),
        fun b => (k6.get b 24#5).trans ((kk.get b 24#5).trans (hX.x24 b))⟩
      · rcases Nat.lt_or_ge c j with h | h
        · exact hX.tail j h h2
        · have : j = c := by omega
          subst this; exact hz
      · rw [k6.get b 8#5, k5.get b 8#5, e8 b, neg_inc c (by omega) (by omega)]
      · rw [k6.get b 9#5, k5.get b 9#5, r9 b, k3.get b 9#5, k2.get b 9#5, k1.get b 9#5, hX.x9 b,
          dec24 c (by omega) (by omega)]
  · -- cbnz taken: iovec `c` is the last nonempty one
    refine sB g1 0x10044b0#64 13488 (.cbz .W64 true (.gpr 10#5) 0x0000000000000044#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      0x0000000000000044#64 (fun b => exec_cbnz_nz _ _ _ rfl (by
        rw [r10 b]; intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega))
      (fun U2 g2 pc2 k2 m2 _ => ?_)
    refine hL c U2 ⟨lb1.mv g2 m2 (fun b => k2.get b 21#5), pcn pc2, ⟨hc, hz, hX.tail⟩,
      fun b => (k2.get b 8#5).trans ((k1.get b 8#5).trans (hX.x8 b)),
      fun b => (k2.get b 23#5).trans ((k1.get b 23#5).trans (hX.x23 b)),
      fun b => (k2.get b 24#5).trans ((k1.get b 24#5).trans (hX.x24 b))⟩

end

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The scan. -/
theorem scanSeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (X : Bool → State) (hX : AtS p s E b2 fs K N PRep X)
    (hL : ∀ L Y, AtL p s E b2 fs K N PRep L Y → Reach k s Y Q) (hE : ∀ Y, AtE p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hIB := C.iovB
  have hn := hX.n0
  -- mov w8, #0x18
  refine sW hX.lb.gen 0x1004498#64 13464 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0018#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
    8#5 (fun _ => (0x0018#16).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_movz32 _ _ _ rfl) (fun U1 g1 pc1 k1 r8 m1 _ => ?_)
  -- mov x9, #-8
  refine sW g1 0x100449c#64 13468 (.moveWide .W64 .MOVN (.gpr 9#5) 0x0007#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    9#5 (fun _ => ~~~((0x0007#16).zeroExtend 64)) (by decide) (by decide)
    (fun b => exec_movn _ _ _ rfl) (fun U2 g2 pc2 k2 r9 m2 _ => ?_)
  -- madd x9, x22, x8, x9
  refine sW g2 0x10044a0#64 13472 (.dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 22#5) (.gpr 8#5) (.gpr 9#5))
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide))
    9#5 (fun b => (U2 b).regs.read 9#5 + (U2 b).regs.read 22#5 * (U2 b).regs.read 8#5) (by decide)
    (by decide) (fun b => exec_madd _ _ _ _ _ rfl rfl rfl rfl) (fun U3 g3 pc3 k3 r9' m3 _ => ?_)
  -- mov w8, #1
  refine sW g3 0x10044a4#64 13476 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
    8#5 (fun _ => (0x0001#16).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_movz32 _ _ _ rfl) (fun U4 g4 pc4 k4 r8' m4 _ => ?_)
  -- sub x8, x8, x22
  refine sW g4 0x10044a8#64 13480 (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide))
    8#5 (fun b => (U4 b).regs.read 8#5 - (U4 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_subr _ _ _ _ rfl rfl rfl) (fun U5 g5 pc5 k5 r8'' m5 _ => ?_)
  have kk := k5.trans (k4.trans (k3.trans (k2.trans k1)))
  have hmm : ∀ b, (U5 b).mem = (X b).mem := fun b => by rw [m5 b, m4 b, m3 b, m2 b, m1 b]
  have h22 : ∀ b, (U2 b).regs.read 22#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [k2.get b 22#5, k1.get b 22#5, hX.x22 b]
  have main : ∀ (m c : Nat) (Y : Bool → State), c = m → ScI p s E b2 fs K N PRep c Y → Reach k s Y Q := by
    intro m
    induction m with
    | zero => intro c Y hc hY; exact scanBody C c Y hY (fun h => absurd h (by omega)) hL hE
    | succ m ih =>
      intro c Y hc hY; exact scanBody C c Y hY (fun _ Z hZ => ih (c - 1) Z (by omega) hZ) hL hE
  refine main (p.iov.length - 1) (p.iov.length - 1) U5 rfl ⟨hX.lb.mv g5 hmm (fun b => kk.get b 21#5), pcn pc5, by omega,
    fun j h1 h2 => by omega, fun b => ?_, fun b => ?_,
    fun b => (kk.get b 23#5).trans (hX.x23 b), fun b => (kk.get b 24#5).trans (hX.x24 b)⟩
  · rw [r8'' b, r8' b, k4.get b 22#5, k3.get b 22#5, h22 b,
      scan_x8 _ (by omega) (by omega)]
  · rw [k5.get b 9#5, k4.get b 9#5, r9' b, k2.get b 8#5, r8 b, h22 b, r9 b,
      scan_x9 _ (by omega) (by omega)]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- The empty path: `update(0, 0)`, `CRYPTO_chacha_20(0, 0, 0, …)`, then `calc_tag_post`. -/
theorem emptySeg {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (X : Bool → State) (hX : AtE p s E b2 fs K N PRep X)
    (hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  -- add x0, sp, #0x80
  refine sW hG 0x10044c4#64 13508 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
    0#5 (fun b => (X b).sp + (0x080#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addfromsp _ _ _ rfl) (fun U1 g1 pc1 k1 r0 m1 _ => ?_)
  -- mov x1, xzr
  refine sW g1 0x10044c8#64 13512 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    1#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U2 g2 pc2 k2 r1 m2 _ => ?_)
  -- mov x2, xzr
  refine sW g2 0x10044cc#64 13516 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
    2#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U3 g3 pc3 k3 r2 m3 _ => ?_)
  have hm3 : ∀ b, (U3 b).mem = (X b).mem := fun b => by rw [m3 b, m2 b, m1 b]
  have kk3 := k3.trans (k2.trans k1)
  -- bl CRYPTO_poly1305_update(sp + 0x80, 0, 0)
  refine pupdC C.hP H U3 g3 0x10044d0#64 13520
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc3) (qst b2) 0#64 0 (mlenC p 0)
    (fun b => by rw [k3.get b 0#5, k2.get b 0#5, r0 b, hG.sp b]; rfl)
    (fun b => by rw [k3.get b 1#5, r1 b]) (fun b => by rw [r2 b])
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact frBound H (by omega))
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun a ha => absurd ha inBuf_nil
      · exact fun a ha => frNs H (o := 128) (by omega) ha)
    (fun b a ha => absurd ha inBuf_nil) (fun b a ha => g3.frRw H b (o := 128) (by omega) ha)
    (fun b a ha => frGA H b (o := 128) (by omega) ha)
    (fun a _ ha => inBuf_nil ha)
    (fun b => ⟨pkey E K N b, msgC p s b 0, msgC_len p s b 0,
      by rw [hm3 b]; exact hX.lb.rep b⟩)
    (fun T gT pcT regT memT permT repT => ?_)
  have lbT : LB p s E b2 fs K N PRep 0 T := by
    refine ⟨gT, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => (regT b 21#5 (by decide) (by decide)).trans ((kk3.get b 21#5).trans (hX.lb.x21 b)),
      C.inokF (B := (qst b2, 512)) (fun a ha => frSb H (o := 128) (by omega) ha)
        (fun b a h1 h2 => (memT b a h1 h2).trans (by rw [hm3 b])) hX.lb.inok, fun b => ?_⟩
    · rw [keep64 H (memT b) 104 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
        (Or.inl (by omega))), hm3 b]; exact hX.lb.o104 b
    · rw [keep64 H (memT b) 112 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
        (Or.inl (by omega))), hm3 b]; exact hX.lb.o112 b
    · rw [keep64 H (memT b) 120 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
        (Or.inl (by omega))), hm3 b]; exact hX.lb.o120 b
    · have := repT b _ _ (by rw [hm3 b]; exact hX.lb.rep b)
      rwa [show readBytes (U3 b).mem 0#64 0 = [] from rfl, List.append_nil] at this
  -- ldp x3, x4, [sp, #104]
  refine sLdp gT 0x10044d4#64 13524 3#5 4#5 (.Offset .sp 0x0000000000000068#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun _ => K) (fun _ => N)
    rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pcT)
    (hne _ (by decide) (by decide)) (fun b => gT.spal H b _)
    (fun b => by show ((T b).sp + 0x68#64, none) = _; rw [gT.sp b])
    (fun b => gT.frRd H b (by omega)) (fun b => by rw [nf8]; exact gT.frRd H b (by omega))
    (fun b => lbT.o104 b) (fun b => by rw [nf8]; exact lbT.o112 b)
    (fun U4 g4 pc4 k4 r3 r4 m4 _ => ?_)
  -- mov x0, xzr
  refine sW g4 0x10044d8#64 13528 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
    0#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U5 g5 pc5 k5 r0' m5 _ => ?_)
  -- mov x1, xzr
  refine sW g5 0x10044dc#64 13532 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
    1#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U6 g6 pc6 k6 r1' m6 _ => ?_)
  -- mov x2, xzr
  refine sW g6 0x10044e0#64 13536 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
    2#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U7 g7 pc7 k7 r2' m7 _ => ?_)
  -- mov w5, #1
  refine sW g7 0x10044e4#64 13540 (.moveWide .W32 .MOVZ (.gpr 5#5) 0x0001#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7) (hne _ (by decide) (by decide))
    5#5 (fun _ => (0x0001#16).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_movz32 _ _ _ rfl) (fun U8 g8 pc8 k8 r5 m8 _ => ?_)
  have hm8 : ∀ b, (U8 b).mem = (T b).mem := fun b => by rw [m8 b, m7 b, m6 b, m5 b, m4 b]
  have kk8 := k8.trans (k7.trans (k6.trans (k5.trans k4)))
  have lb8 := lbT.mv g8 hm8 (fun b => kk8.get b 21#5)
  have hkb := C.hkb
  have hnb := C.hnb
  -- bl CRYPTO_chacha_20(0, 0, 0, key, nonce, 1)
  refine chC hk H U8 g8 0x10044e8#64 13544
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc8) 0#64 0#64 (K) N ((0x0001#16).zeroExtend 64) 0
    (fun b => by rw [k8.get b 0#5, k7.get b 0#5, k6.get b 0#5, r0' b])
    (fun b => by rw [k8.get b 1#5, k7.get b 1#5, r1' b])
    (fun b => by rw [k8.get b 2#5, r2' b])
    (fun b => by rw [k8.get b 3#5, k7.get b 3#5, k6.get b 3#5, k5.get b 3#5, r3 b])
    (fun b => by rw [k8.get b 4#5, k7.get b 4#5, k6.get b 4#5, k5.get b 4#5, r4 b]) (fun b => r5 b)
    ?_ ?_ ?_ (fun b a ha => absurd ha inBuf_nil) (fun b a ha => absurd ha inBuf_nil) (Or.inl rfl)
    (fun T2 gT2 pcT2 regT2 memT2 permT2 _ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, by decide⟩
    · exact ⟨by omega, by show (K).toNat + 32 ≤ _; omega⟩
    · exact ⟨by omega, by show N.toNat + 12 ≤ _; omega⟩
    · exact ⟨by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl) a ha
    · exact absurd ha inBuf_nil
    · exact C.nsb3 (C.key_ns ha)
    · exact C.nsb3 (C.nonce_ns ha)
    · exact absurd ha inBuf_nil
  · intro b
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl) a ha
    · exact absurd ha inBuf_nil
    · exact C.keyRd g8 b ha
    · exact C.nonceRd g8 b ha
  have lbT2 : LB p s E b2 fs K N PRep 0 T2 := lb8.call H gT2 (B := (0#64, 0)) memT2
    (fun o _ _ ha => inBuf_nil ha)
    (fun b => regT2 b 21#5 (by decide) (by decide))
    (C.inokF (B := (0#64, 0)) (fun a ha => absurd ha inBuf_nil) memT2 lb8.inok)
  -- mov x22, xzr
  refine sW gT2 0x10044ec#64 13548 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr .xzr .LSL 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pcT2)
    (hne _ (by decide) (by decide))
    22#5 (fun _ => 0#64) (by decide) (by decide) (fun b => exec_movxzr _ _ rfl)
    (fun U9 g9 pc9 k9 r22 m9 _ => ?_)
  -- b 0x10047f8
  refine sB g9 0x10044f0#64 13552 (.b 0x0000000000000308#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc9) (hne _ (by decide) (by decide))
    0x0000000000000308#64 (fun b => exec_b _ _) (fun U10 g10 pc10 k10 m10 _ => ?_)
  have lb10 := (lbT2.mv g9 m9 (fun b => k9.get b 21#5)).mv g10 m10 (fun b => k10.get b 21#5)
  rw [← hX.zero] at lb10
  refine hF U10 ⟨lb10, pcn pc10, fun b => by rw [k10.get b 22#5, r22 b, hX.zero], fun b => ?_⟩
  rw [k10.get b 24#5, k9.get b 24#5, regT2 b 24#5 (by decide) (by decide), kk8.get b 24#5,
    regT b 24#5 (by decide) (by decide), kk3.get b 24#5, hX.x24 b]

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCGathJ
/-!
# q791 generic `static_c`: the gather after a copy (0x10045d8-0x100463c)

`gjStep`: the fill byte is stored; then the last bounce if no iovec is left, else the next
iovec `j + 1` is loaded: copied whole if it fits (back to the loop's head), else the block is
completed from its start (`copy2`) and the gather ends (`G40`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

theorem ofNat_ne0 {v : Nat} (h0 : 0 < v) (h : v < 2 ^ 64) : BitVec.ofNat 64 v ≠ 0#64 := by
  intro e; have := congrArg BitVec.toNat e; simp at this; omega

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 16000000 in
/-- From the end of a copy (0x10045d8) to the loop's head, `G40` or the last bounce. -/
theorem gjStep (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T f g j : Nat} (X : Bool → State) (hX : GJ p s E b2 fs K N PRep L c o T f g j X)
    (hL : ∀ Y, GL p s E b2 fs K N PRep L c o T g (j + 1) 0 (iv p (j + 1)).2.2 Y → Reach k s Y Q)
    (h40 : ∀ Y, G40 p s E b2 fs K N PRep L c o T g (j + 1) Y → Reach k s Y Q)
    (hE : ∀ Y, LBE p s E b2 fs K N PRep L c o T g Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.gk.lb.gen
  have hLN := hX.gk.last.lt
  have hjN : j < p.iov.length := by have := hX.jL; omega
  have hg64 := hX.g64
  have hg0 := hX.g0
  have hfg := hX.fg
  have hiovB := C.iovB
  -- add w8, w12, w9
  refine sW hG 0x10045d8#64 13784 (.addSubShift .W32 .ADD (.gpr 8#5) (.gpr 12#5) (.gpr 9#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 8#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => by
      rw [exec_addw3 _ _ _ _ rfl rfl rfl (hX.x12 b) (hX.x9 b) (by omega),
        show f + (g - f) = g by have := hX.fg; omega])
    (fun U1 g1 pc1 k1 r8 m1 _ => ?_)
  -- strb w8, [sp, #0x340]
  refine sStbF H g1 0x10045dc#64 13788 (.gpr 8#5) 0x0000000000000340#64 rfl rfl (by decide)
    (by decide) (pcn pc1) (hne _ (by decide) (by decide)) 832 rfl (by omega)
    (fun _ => BitVec.ofNat 64 g) (fun b => by rw [rr64 _ _ rfl, r8 b])
    (fun U2 g2 pc2 k2 m2 _ => ?_)
  have hm2 : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 832, 1) a →
      (U2 b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
    rw [m2 b, w8_out H _ (by omega) _ a ha, m1 b]
  have k12 := k2.trans k1
  have gk2 := hX.gk.keep C g2 k12 (by decide) (lo := 832) (n := 1) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inl (by omega)))) hm2
  have buf2 := hX.buf.keepF H hg64 (lo := 832) (n := 1) (by omega) (Or.inr (Or.inr (by omega))) hm2
  have b2' : ∀ b, (U2 b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 g := fun b => by
    rw [m2 b, read8_write8, if_pos rfl, trunc8_ofNat]
  have e8 : ∀ b, (U2 b).regs.read 8#5 = BitVec.ofNat 64 g := fun b => (k2.get b 8#5).trans (r8 b)
  by_cases hjL : j = L
  · -- cbz x20 taken: the last bounce
    subst hjL
    refine sB g2 0x10045e0#64 13792 (.cbz .W64 false (.gpr 20#5) 0x0000000000000140#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x0000000000000140#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [k12.get b 20#5, hX.x20 b, Nat.sub_self]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    exact hE U3 ⟨gk2.keep C g3 k3 (by decide) (lo := 0) (n := 0) (by omega) (by omega) (Or.inl rfl)
        (fun b a _ => by rw [m3 b]), pcn pc3, by rw [hX.hpos, hX.gk.last.ends], hg0, hg64,
      fun b => (k3.get b 8#5).trans (e8 b), fun b => by rw [m3 b]; exact b2' b,
      buf2.keep fun b i _ => by rw [m3 b]⟩
  have hj1 : j + 1 < p.iov.length := by have := hX.jL; omega
  have hjL' : j < L := by have := hX.jL; omega
  have hIb := C.inB hj1
  -- cbz x20 not taken
  refine sB g2 0x10045e0#64 13792 (.cbz .W64 false (.gpr 20#5) 0x0000000000000140#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by
      rw [k12.get b 20#5, hX.x20 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have e19 : ∀ b, (U3 b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1)) :=
    fun b => by rw [k3.get b 19#5, k12.get b 19#5, hX.x19 b]
  have hI3 := C.iov64 g3 hj1
  -- ldp x16, x25, [x19]
  refine sLdp g3 0x10045e4#64 13796 16#5 25#5 (.Offset (.gpr 19#5) 0x0000000000000000#64)
    (p.iovAt + BitVec.ofNat 64 (24 * (j + 1))) (fun _ => (iv p (j + 1)).1)
    (fun _ => (iv p (j + 1)).2.1) rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (pcn pc3) (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, e19 b, BitVec.add_zero])
    (fun b => (hI3 b).1.1) (fun b => by rw [nf8]; exact (hI3 b).2.1.1)
    (fun b => (hI3 b).1.2) (fun b => by rw [nf8]; exact (hI3 b).2.1.2)
    (fun U4 g4 pc4 k4 r16 r25 m4 _ => ?_)
  -- and w10, w8, #0xff
  refine sW g4 0x10045e8#64 13800 (.logicalImm .W32 .AND (.gpr 10#5) (.gpr 8#5) 0x000000ff000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 10#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => exec_andwff _ _ _ rfl rfl (by rw [k4.get b 8#5, k3.get b 8#5, e8 b]) (by omega))
    (fun U5 g5 pc5 k5 r10 m5 _ => ?_)
  have hI5 := C.iov64 g5 hj1
  -- ldr x17, [x19, #16]
  refine sLd g5 0x10045ec#64 13804 17#5 (.Offset (.gpr 19#5) 0x0000000000000010#64)
    (p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16)) (fun _ => BitVec.ofNat 64 (iv p (j + 1)).2.2)
    rfl rfl (by decide) (by decide) rfl (by decide) (pcn pc5) (hne _ (by decide) (by decide))
    (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, k5.get b 19#5, k4.get b 19#5, e19 b, e16])
    (fun b => (hI5 b).2.2.1) (fun b => (hI5 b).2.2.2) (fun U6 g6 pc6 k6 r17 m6 _ => ?_)
  -- cmp w10, #0x41
  refine sF g6 0x10045f0#64 13808 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x041#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) (fun b => cmpwPS ((U6 b).regs.read 10#5) 0x041#12)
    (fun b => exec_cmpwi _ _ _ rfl) (fun U7 g7 pc7 k7 m7 ps7 => ?_)
  -- add x19, x19, #0x18
  refine sW g7 0x10045f4#64 13812 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 19#5) 0x018#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
    (hne _ (by decide) (by decide))
    19#5 (fun b => (U7 b).regs.read 19#5 + (0x018#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r19 m8 ps8 => ?_)
  -- sub x20, x20, #1
  refine sW g8 0x10045f8#64 13816 (.addSubImm .W64 .SUB (.gpr 20#5) (.gpr 20#5) 0x001#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc8)
    (hne _ (by decide) (by decide))
    20#5 (fun b => (U8 b).regs.read 20#5 - (0x001#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_subi _ _ _ _ rfl rfl) (fun U9 g9 pc9 k9 r20 m9 ps9 => ?_)
  -- b.cs (not taken)
  refine sB g9 0x10045fc#64 13820 (.bCond .CS 0x0000000000000078#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc9) (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_bcond_f _ _ _ (by
      rw [ps9 b, ps8 b, ps7 b, k6.get b 10#5, r10 b, cond_cs_w g (by omega)]; simp; omega))
    (fun U10 g10 pc10 k10 m10 ps10 => ?_)
  have kA := k10.trans (k9.trans (k8.trans (k7.trans (k6.trans (k5.trans (k4.trans k3))))))
  have e8' : ∀ b, (U10 b).regs.read 8#5 = BitVec.ofNat 64 g := fun b => (kA.get b 8#5).trans (e8 b)
  -- and x13, x8, #0xff
  refine sW g10 0x1004600#64 13824 (.logicalImm .W64 .AND (.gpr 13#5) (.gpr 8#5) 0x00000000000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc10)
    (hne _ (by decide) (by decide)) 13#5 (fun b => (U10 b).regs.read 8#5 &&& 0x00000000000000ff#64)
    (by decide) (by decide) (fun b => exec_and64 _ _ _ _ rfl rfl) (fun U11 g11 pc11 k11 r13 m11 _ => ?_)
  -- sub x11, x14, x13
  refine sW g11 0x1004604#64 13828 (.addSubShift .W64 .SUB (.gpr 11#5) (.gpr 14#5) (.gpr 13#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc11)
    (hne _ (by decide) (by decide)) 11#5
    (fun b => (U11 b).regs.read 14#5 - (U11 b).regs.read 13#5) (by decide) (by decide)
    (fun b => exec_subr _ _ _ _ rfl rfl rfl) (fun U12 g12 pc12 k12' r11 m12 _ => ?_)
  -- subs x10, x17, x11
  refine sWF g12 0x1004608#64 13832 (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 17#5) (.gpr 11#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc12)
    (hne _ (by decide) (by decide)) 10#5
    (fun b => (U12 b).regs.read 17#5 - (U12 b).regs.read 11#5)
    (fun b => (AddWithCarry64 ((U12 b).regs.read 17#5) (~~~((U12 b).regs.read 11#5)) true).snd)
    (by decide) (by decide) (fun b => exec_subsr _ _ _ _ rfl rfl rfl)
    (fun U13 g13 pc13 k13 r10' m13 ps13 => ?_)
  have e13 : ∀ b, (U11 b).regs.read 13#5 = BitVec.ofNat 64 g := fun b => by
    rw [r13 b, e8' b, and255 (by omega)]
  have e11 : ∀ b, (U12 b).regs.read 11#5 = BitVec.ofNat 64 (64 - g) := fun b => by
    rw [r11 b, k11.get b 14#5, kA.get b 14#5, gk2.x14 b, e13 b, ofNat_sub2 hg64 (by omega)]
  have e17 : ∀ b, (U12 b).regs.read 17#5 = BitVec.ofNat 64 (iv p (j + 1)).2.2 := fun b => by
    rw [k12'.get b 17#5, k11.get b 17#5, k10.get b 17#5, k9.get b 17#5, k8.get b 17#5,
      k7.get b 17#5, r17 b]
  have hlt : (iv p (j + 1)).2.2 < 2 ^ 64 := by omega
  have kB := k13.trans (k12'.trans (k11.trans kA))
  have mB : ∀ b, (U13 b).mem = (U2 b).mem := fun b => by
    rw [m13 b, m12 b, m11 b, m10 b, m9 b, m8 b, m7 b, m6 b, m5 b, m4 b, m3 b]
  have e19' : ∀ b, (U13 b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1 + 1)) :=
    fun b => by
      rw [k13.get b 19#5, k12'.get b 19#5, k11.get b 19#5, k10.get b 19#5, k9.get b 19#5, r19 b,
        k7.get b 19#5, k6.get b 19#5, k5.get b 19#5, k4.get b 19#5, e19 b, addz,
        show (0x018#12 : BitVec 12).toNat = 24 from rfl]
      congr 2
  have e20' : ∀ b, (U13 b).regs.read 20#5 = BitVec.ofNat 64 (L - (j + 1)) := fun b => by
    rw [k13.get b 20#5, k12'.get b 20#5, k11.get b 20#5, k10.get b 20#5, r20 b, k8.get b 20#5,
      k7.get b 20#5, k6.get b 20#5, k5.get b 20#5, k4.get b 20#5, k3.get b 20#5, k12.get b 20#5,
      hX.x20 b, show ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_sub2 (by omega) (by omega)]
    congr 1
  have e16 : ∀ b, (U13 b).regs.read 16#5 = (iv p (j + 1)).1 := fun b => by
    rw [k13.get b 16#5, k12'.get b 16#5, k11.get b 16#5, k10.get b 16#5, k9.get b 16#5,
      k8.get b 16#5, k7.get b 16#5, k6.get b 16#5, k5.get b 16#5, r16 b]
  have e25 : ∀ b, (U13 b).regs.read 25#5 = (iv p (j + 1)).2.1 := fun b => by
    rw [k13.get b 25#5, k12'.get b 25#5, k11.get b 25#5, k10.get b 25#5, k9.get b 25#5,
      k8.get b 25#5, k7.get b 25#5, k6.get b 25#5, k5.get b 25#5, r25 b]
  have e10 : ∀ b, (U13 b).regs.read 10#5 =
      BitVec.ofNat 64 (iv p (j + 1)).2.2 - BitVec.ofNat 64 (64 - g) := fun b => by
    rw [r10' b, e17 b, e11 b]
  have hcls : ∀ b, ConditionHolds .LS (U13 b).pstate = decide ((iv p (j + 1)).2.2 ≤ 64 - g) :=
    fun b => by rw [ps13 b, e17 b, e11 b, cond_ls _ _ hlt (by omega)]
  have e8B : ∀ b, (U13 b).regs.read 8#5 = BitVec.ofNat 64 g := fun b => by
    rw [k13.get b 8#5, k12'.get b 8#5, k11.get b 8#5, e8' b]
  by_cases hls : (iv p (j + 1)).2.2 ≤ 64 - g
  · -- b.ls taken: the next iovec is copied whole
    refine sB g13 0x100460c#64 13836 (.bCond .LS 0xffffffffffffffa4#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc13) (hne _ (by decide) (by decide))
      0xffffffffffffffa4#64 (fun b => exec_bcond_t _ _ _ (by rw [hcls b]; simp [hls]))
      (fun U14 g14 pc14 k14 m14 _ => ?_)
    have kC := k14.trans kB
    exact hL U14 ⟨gk2.keep C g14 kC (by decide) (lo := 0) (n := 0) (by omega) (by omega) (Or.inl rfl)
        (fun b a _ => by rw [m14 b, mB b]), pcn pc14, by have := hX.cj; omega, by omega,
      by have := hX.hpos; omega, by omega, by omega, by omega,
      fun b => by rw [k14.get b 17#5, k13.get b 17#5]; exact e17 b,
      fun b => by rw [k14.get b 8#5, e8B b],
      fun b => by rw [k14.get b 13#5, k13.get b 13#5, k12'.get b 13#5, e13 b],
      fun b => by rw [k14.get b 25#5, e25 b, add0],
      fun b => by rw [k14.get b 19#5, e19' b], fun b => by rw [k14.get b 20#5, e20' b],
      fun b => by rw [m14 b, mB b]; exact b2' b, buf2.keep fun b i _ => by rw [m14 b, mB b]⟩
  -- b.ls not taken
  refine sB g13 0x100460c#64 13836 (.bCond .LS 0xffffffffffffffa4#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc13) (hne _ (by decide) (by decide))
    4#64 (fun b => exec_bcond_f _ _ _ (by rw [hcls b]; simp [hls]))
    (fun U14 g14 pc14 k14 m14 _ => ?_)
  -- and w8, w8, #0xff
  refine sW g14 0x1004610#64 13840 (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x000000ff000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc14)
    (hne _ (by decide) (by decide)) 8#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => exec_andwff _ _ _ rfl rfl (by rw [k14.get b 8#5, e8B b]) (by omega))
    (fun U15 g15 pc15 k15 r8' m15 _ => ?_)
  -- cmp w8, #0x40
  refine sF g15 0x1004614#64 13844 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x040#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc15)
    (hne _ (by decide) (by decide)) (fun b => cmpwPS ((U15 b).regs.read 8#5) 0x040#12)
    (fun b => exec_cmpwi _ _ _ rfl) (fun U16 g16 pc16 k16 m16 ps16 => ?_)
  have hceq : ∀ b, ConditionHolds .EQ (U16 b).pstate = decide (g = 64) := fun b => by
    rw [ps16 b, r8' b, cond_eq_w g (by omega)]; rfl
  have kD := k16.trans (k15.trans (k14.trans kB))
  have mD : ∀ b, (U16 b).mem = (U2 b).mem := fun b => by rw [m16 b, m15 b, m14 b, mB b]
  have e11D : ∀ b, (U16 b).regs.read 11#5 = BitVec.ofNat 64 (64 - g) := fun b => by
    rw [k16.get b 11#5, k15.get b 11#5, k14.get b 11#5, k13.get b 11#5, e11 b]
  have e10D : ∀ b, (U16 b).regs.read 10#5 = BitVec.ofNat 64 ((iv p (j + 1)).2.2 - (64 - g)) :=
    fun b => by
      rw [k16.get b 10#5, k15.get b 10#5, k14.get b 10#5, e10 b, ofNat_sub2 (by omega) hlt]
  by_cases hg : g = 64
  · -- b.eq taken
    refine sB g16 0x1004618#64 13848 (.bCond .EQ 0x0000000000000028#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc16) (hne _ (by decide) (by decide))
      0x0000000000000028#64 (fun b => exec_bcond_t _ _ _ (by rw [hceq b]; simp [hg]))
      (fun U17 g17 pc17 k17 m17 _ => ?_)
    have kE := k17.trans kD
    exact h40 U17 ⟨gk2.keep C g17 kE (by decide) (lo := 0) (n := 0) (by omega) (by omega)
        (Or.inl rfl) (fun b a _ => by rw [m17 b, mD b]), pcn pc17, by have := hX.cj; omega,
      by omega, hX.hpos, hg64, by omega,
      fun b => by rw [k17.get b 8#5, k16.get b 8#5, r8' b],
      fun b => by rw [k17.get b 11#5, e11D b], fun b => by rw [k17.get b 10#5, e10D b],
      fun b => by rw [k17.get b 16#5, k16.get b 16#5, k15.get b 16#5, k14.get b 16#5, e16 b],
      fun b => by rw [k17.get b 25#5, k16.get b 25#5, k15.get b 25#5, k14.get b 25#5, e25 b],
      fun b => by rw [k17.get b 19#5, k16.get b 19#5, k15.get b 19#5, k14.get b 19#5, e19' b],
      fun b => by rw [k17.get b 20#5, k16.get b 20#5, k15.get b 20#5, k14.get b 20#5, e20' b],
      by rw [← hg]; exact buf2.keep fun b i _ => by rw [m17 b, mD b]⟩
  -- b.eq not taken
  refine sB g16 0x1004618#64 13848 (.bCond .EQ 0x0000000000000028#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc16) (hne _ (by decide) (by decide))
    4#64 (fun b => exec_bcond_f _ _ _ (by rw [hceq b]; simp [hg]))
    (fun U17 g17 pc17 k17 m17 _ => ?_)
  -- add w8, w12, w9
  refine sW g17 0x100461c#64 13852 (.addSubShift .W32 .ADD (.gpr 8#5) (.gpr 12#5) (.gpr 9#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc17)
    (hne _ (by decide) (by decide)) 8#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => by
      have kk := k17.trans (kD.trans k12)
      rw [exec_addw3 _ _ _ _ rfl rfl rfl (by rw [kk.get b 12#5, hX.x12 b])
        (by rw [kk.get b 9#5, hX.x9 b]) (by omega), show f + (g - f) = g by omega])
    (fun U18 g18 pc18 k18 r8a m18 _ => ?_)
  -- mov x9, x25
  refine sW g18 0x1004620#64 13856 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc18)
    (hne _ (by decide) (by decide)) 9#5 (fun b => (U18 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U19 g19 pc19 k19 r9 m19 _ => ?_)
  -- and x8, x8, #0xff
  refine sW g19 0x1004624#64 13860 (.logicalImm .W64 .AND (.gpr 8#5) (.gpr 8#5) 0x00000000000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc19)
    (hne _ (by decide) (by decide)) 8#5 (fun b => (U19 b).regs.read 8#5 &&& 0x00000000000000ff#64)
    (by decide) (by decide) (fun b => exec_and64 _ _ _ _ rfl rfl) (fun U20 g20 pc20 k20 r8b m20 _ => ?_)
  have kF := k20.trans (k19.trans (k18.trans (k17.trans kD)))
  have mF : ∀ b, (U20 b).mem = (U2 b).mem := fun b => by rw [m20 b, m19 b, m18 b, m17 b, mD b]
  have hg' : g < 64 := by omega
  have hA : ∀ i, i < 64 - g → ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), 64 - g)
      ((iv p (j + 1)).2.1 + BitVec.ofNat 64 i) := fun i hi h' =>
    C.inNs hj1 (inBuf_add hIb (by omega)) (frSb H (by omega) h')
  refine copy2 H U20 (iv p (j + 1)).2.1 g hg' hA
    (fun Y gY b i hi => C.inRd gY hj1 b (inBuf_add hIb (by omega)))
    (fun Z gZ pcZ kZ z9 z8 mZ bZ => ?_) (64 - g - 1) 0 U20 (by omega) g20 (pcn pc20)
    ((KR.refl U20).mono (by decide))
    (fun b => by
      rw [k20.get b 9#5, r9 b, k18.get b 25#5, k17.get b 25#5, k16.get b 25#5, k15.get b 25#5,
        k14.get b 25#5, e25 b, add0])
    (fun b => by rw [r8b b, k19.get b 8#5, r8a b, and255 (by omega), Nat.add_zero])
    (fun b => by rw [kF.get b 15#5, gk2.x15 b])
    (fun b a _ => rfl) (fun b i hi => absurd hi (by omega))
  -- ldrb w8, [sp, #0x340]
  refine sLdbF H gZ 0x100463c#64 13884 8#5 0x0000000000000340#64 rfl rfl (by decide)
    (by decide) rfl (by decide) pcZ (hne _ (by decide) (by decide)) 832 rfl (by omega)
    (fun U21 g21 pc21 k21 r8c m21 _ => ?_)
  have mZ' : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 (768 + g), 64 - g) a →
      (U21 b).mem.read8 a = (U2 b).mem.read8 a := fun b a ha => by
    rw [m21 b, mZ b a ha, mF b]
  have kG := k21.trans (kZ.trans kF)
  refine h40 U21 ⟨gk2.keep C g21 kG (by decide) (lo := 768 + g) (n := 64 - g) (by omega)
      (by omega) (Or.inr (Or.inr (Or.inl (by omega)))) mZ', pcn pc21,
    by have := hX.cj; omega, by omega, hX.hpos, hg64, by omega, fun b => ?_,
    fun b => by
      rw [k21.get b 11#5, kZ.get b 11#5, k20.get b 11#5, k19.get b 11#5, k18.get b 11#5,
        k17.get b 11#5, e11D b],
    fun b => by
      rw [k21.get b 10#5, kZ.get b 10#5, k20.get b 10#5, k19.get b 10#5, k18.get b 10#5,
        k17.get b 10#5, e10D b],
    fun b => by
      rw [k21.get b 16#5, kZ.get b 16#5, k20.get b 16#5, k19.get b 16#5, k18.get b 16#5,
        k17.get b 16#5, k16.get b 16#5, k15.get b 16#5, k14.get b 16#5, e16 b],
    fun b => by
      rw [k21.get b 25#5, kZ.get b 25#5, k20.get b 25#5, k19.get b 25#5, k18.get b 25#5,
        k17.get b 25#5, k16.get b 25#5, k15.get b 25#5, k14.get b 25#5, e25 b],
    fun b => by
      rw [k21.get b 19#5, kZ.get b 19#5, k20.get b 19#5, k19.get b 19#5, k18.get b 19#5,
        k17.get b 19#5, k16.get b 19#5, k15.get b 19#5, k14.get b 19#5, e19' b],
    fun b => by
      rw [k21.get b 20#5, kZ.get b 20#5, k20.get b 20#5, k19.get b 20#5, k18.get b 20#5,
        k17.get b 20#5, k16.get b 20#5, k15.get b 20#5, k14.get b 20#5, e20' b], ?_⟩
  · rw [r8c b, fr_keep8 H (m := (U20 b).mem) (lo := 768 + g) (n := 64 - g) (by omega)
      (fun a ha => mZ b a ha) 832 (by omega) (Or.inr (Or.inr (by omega))), mF b, b2' b,
      zb_ofNat (by omega)]
  · have := buf2.grow C gk2.lb.inok hj1 (i0 := 0) (n := 64 - g) (Z := U21) (by omega)
      (by have := hX.hpos; omega) (fun b i hi => ?_) (fun b i hi => ?_)
    · rwa [show g + (64 - g) = 64 by omega] at this
    · rw [add_add_ofNat]
      exact fr_keep8 H (m := (U2 b).mem) (lo := 768 + g) (n := 64 - g) (by omega) (mZ' b) (768 + i)
        (by omega) (Or.inr (Or.inl (by omega)))
    · rw [m21 b, bZ b i hi, mF b, add0]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- The end of the gather (0x1004640-0x1004658): the iovec `m`'s pointers and length saved. -/
theorem g40Step (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T g m : Nat} (X : Bool → State) (hX : G40 p s E b2 fs K N PRep L c o T g m X)
    (hB : ∀ Y, B64 p s E b2 fs K N PRep L c o T m (64 - g) Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.gk.lb.gen
  have hg64 := hX.g64
  -- add w8, w8, w11
  refine sW hG 0x1004640#64 13888 (.addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 11#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 8#5 (fun _ => BitVec.ofNat 64 64) (by decide) (by decide)
    (fun b => by
      rw [exec_addw3 _ _ _ _ rfl rfl rfl (hX.x8 b) (hX.x11 b) (by omega),
        show g + (64 - g) = 64 by omega])
    (fun U1 g1 pc1 k1 r8 m1 _ => ?_)
  -- add x16, x16, x11
  refine sW g1 0x1004644#64 13892 (.addSubShift .W64 .ADD (.gpr 16#5) (.gpr 16#5) (.gpr 11#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 16#5
    (fun b => (U1 b).regs.read 16#5 + (U1 b).regs.read 11#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U2 g2 pc2 k2 r16 m2 _ => ?_)
  -- add x25, x25, x11
  refine sW g2 0x1004648#64 13896 (.addSubShift .W64 .ADD (.gpr 25#5) (.gpr 25#5) (.gpr 11#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 25#5
    (fun b => (U2 b).regs.read 25#5 + (U2 b).regs.read 11#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U3 g3 pc3 k3 r25 m3 _ => ?_)
  -- strb w8, [sp, #0x340]
  refine sStbF H g3 0x100464c#64 13900 (.gpr 8#5) 0x0000000000000340#64 rfl rfl (by decide)
    (by decide) (pcn pc3) (hne _ (by decide) (by decide)) 832 rfl (by omega)
    (fun _ => BitVec.ofNat 64 64)
    (fun b => by rw [rr64 _ _ rfl, k3.get b 8#5, k2.get b 8#5, r8 b])
    (fun U4 g4 pc4 k4 m4 _ => ?_)
  have k31 := k3.trans (k2.trans k1)
  have gk4 := hX.gk.keep C g4 (k4.trans k31) (by decide) (lo := 832) (n := 1) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inl (by omega))))
    (fun b a ha => by rw [m4 b, w8_out H _ (by omega) _ a ha, m3 b, m2 b, m1 b])
  -- str x16, [sp, #0x50]
  refine sStF H g4 0x1004650#64 13904 (.gpr 16#5) 0x0000000000000050#64 80 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn pc4) (hne _ (by decide) (by decide))
    (fun _ => (iv p m).1 + BitVec.ofNat 64 (64 - g))
    (fun b => by rw [rr64 _ _ rfl, k4.get b 16#5, k3.get b 16#5, r16 b, k1.get b 16#5, hX.x16 b,
      k1.get b 11#5, hX.x11 b])
    (fun U5 g5 pc5 k5 m5 _ => ?_)
  have gk5 := gk4.keep C g5 k5 (by decide) (lo := 80) (n := 8) (by omega) (by omega)
    (Or.inr (Or.inr (Or.inr (by omega)))) (fun b a ha => by rw [m5 b, w64_out H _ (by omega) _ a ha])
  -- str x10, [sp, #0x60]
  refine sStF H g5 0x1004654#64 13908 (.gpr 10#5) 0x0000000000000060#64 96 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn pc5) (hne _ (by decide) (by decide))
    (fun _ => BitVec.ofNat 64 ((iv p m).2.2 - (64 - g)))
    (fun b => by rw [rr64 _ _ rfl, k5.get b 10#5, k4.get b 10#5, k31.get b 10#5, hX.x10 b])
    (fun U6 g6 pc6 k6 m6 _ => ?_)
  have gk6 := gk5.keep C g6 k6 (by decide) (lo := 96) (n := 8) (by omega) (by omega)
    (Or.inr (Or.inl (by omega))) (fun b a ha => by rw [m6 b, w64_out H _ (by omega) _ a ha])
  -- b 0x100467c
  refine sB g6 0x1004658#64 13912 (.b 0x0000000000000024#64) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl) (pcn pc6) (hne _ (by decide) (by decide))
    0x0000000000000024#64 (fun b => exec_b _ _) (fun U7 g7 pc7 k7 m7 _ => ?_)
  have kk := k7.trans (k6.trans (k5.trans (k4.trans k31)))
  have hm74 : ∀ b, (U7 b).mem = (((U4 b).mem.write64 (sp3 b2 + BitVec.ofNat 64 80)
      ((iv p m).1 + BitVec.ofNat 64 (64 - g))).write64 (sp3 b2 + BitVec.ofNat 64 96)
      (BitVec.ofNat 64 ((iv p m).2.2 - (64 - g)))) := fun b => by rw [m7 b, m6 b, m5 b]
  have hm4 : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 832, 1) a →
      (U4 b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
    rw [m4 b, w8_out H _ (by omega) _ a ha, m3 b, m2 b, m1 b]
  have buf4 := hX.buf.keepF H (by omega) (lo := 832) (n := 1) (by omega) (Or.inr (Or.inr (by omega))) hm4
  have buf5 := buf4.keepF H (by omega) (lo := 80) (n := 8) (Y := U5) (by omega)
    (Or.inr (Or.inl (by omega))) (fun b a ha => by rw [m5 b, w64_out H _ (by omega) _ a ha])
  have buf6 := buf5.keepF H (by omega) (lo := 96) (n := 8) (Y := U6) (by omega)
    (Or.inr (Or.inl (by omega))) (fun b a ha => by rw [m6 b, w64_out H _ (by omega) _ a ha])
  refine hB U7 ⟨gk6.keep C g7 k7 (by decide) (lo := 0) (n := 0) (by omega) (by omega) (Or.inl rfl)
      (fun b a _ => by rw [m7 b]), pcn pc7, hX.cm, hX.mL, by have := hX.hpos; omega, by
      have := hX.lt; omega, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, buf6.keep fun b i _ => by rw [m7 b]⟩
  · rw [k7.get b 8#5, k6.get b 8#5, k5.get b 8#5, k4.get b 8#5, k3.get b 8#5, k2.get b 8#5, r8 b]
  · rw [k7.get b 25#5, k6.get b 25#5, k5.get b 25#5, k4.get b 25#5, r25 b, k2.get b 25#5,
      k1.get b 25#5, hX.x25 b, k2.get b 11#5, k1.get b 11#5, hX.x11 b]
  · rw [kk.get b 19#5, hX.x19 b]
  · rw [kk.get b 20#5, hX.x20 b]
  · rw [hm74 b, r64_fr H _ _ (by omega) (by omega) (by omega), read64_write64_same]
  · rw [hm74 b, read64_write64_same]
  · rw [hm74 b, w64_out H _ (by omega) _ _ (fun h => by
      have := fr_nin H (o := 832) (i := 0) (o' := 96) (n := 8) (by omega) (by omega) (by omega)
      rw [add0] at this; exact this h), w64_out H _ (by omega) _ _ (fun h => by
      have := fr_nin H (o := 832) (i := 0) (o' := 80) (n := 8) (by omega) (by omega) (by omega)
      rw [add0] at this; exact this h), m4 b, read8_write8, if_pos rfl, trunc8_ofNat]

/-- The gather: from the loop's head to a full block's bounce or the last bounce. -/
theorem gather (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop} {L c o T : Nat}
    (hB : ∀ m e Y, B64 p s E b2 fs K N PRep L c o T m e Y → Reach k s Y Q)
    (hE : ∀ g Y, LBE p s E b2 fs K N PRep L c o T g Y → Reach k s Y Q) :
    ∀ (M f j i0 n : Nat) (X : Bool → State), L - j = M → GL p s E b2 fs K N PRep L c o T f j i0 n X →
      Reach k s X Q := by
  intro M
  induction M with
  | zero =>
    intro f j i0 n X hM hX
    refine glStep C X hX fun Y hY => gjStep C Y hY (fun Z hZ => absurd hZ.jL (by omega))
      (fun Z hZ => g40Step C Z hZ (hB _ _)) (hE _)
  | succ M ih =>
    intro f j i0 n X hM hX
    refine glStep C X hX fun Y hY => gjStep C Y hY (fun Z hZ => ih _ _ _ _ Z (by omega) hZ)
      (fun Z hZ => g40Step C Z hZ (hB _ _)) (hE _)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCScat
/-!
# q791 generic `static_c`: the scatter of a bounced block, and the return to the loop's head

`BK`: what the bounce of a full block keeps (the block absorbed: `LB (T + 64)`; the iovec `m` and
offset `e` where the gather stopped, saved in `x19`, `x20`, `x25`, `[sp, #80]`, `[sp, #96]`).
`SC`: the scatter loop (0x10046d8), at iovec `j` from offset `i`, `u` bytes of the block done.
`N24` (0x1004524): the next chunk is iovec `m` from offset `e`, to the head or the last chunk.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}

/-- `ldr x_d, [sp, #off]` of a frame word. -/
theorem sLdF (H : AHyp p s E b2 fs) {Q : (Bool → State) → Prop} {S : Bool → State}
    (hG : CG p s E b2 fs S) (pcv : BitVec 64) (o : Nat) (d : BitVec 5) (imm : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset .sp imm)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (h29 : (29#5 : BitVec 5) ≠ d)
    (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s b).regs.read 30)
    (off : Nat) (himm : imm = BitVec.ofNat 64 off) (hoff : off + 8 ≤ 864)
    (h : ∀ U : Bool → State, CG p s E b2 fs U → (∀ b, (U b).pc = pcv + 4#64) → KR U S [d] →
      (∀ b, (U b).regs.read d = (S b).mem.read64 (sp3 b2 + BitVec.ofNat 64 off)) →
      (∀ b, (U b).mem = (S b).mem) → (∀ b, (U b).pstate = (S b).pstate) → Reach k s U Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) : Reach k s S Q :=
  sLd hG pcv o d (.Offset .sp imm) (sp3 b2 + BitVec.ofNat 64 off)
    (fun b => (S b).mem.read64 (sp3 b2 + BitVec.ofNat 64 off)) hdec ha ho h4 hd h29 hpc hra
    (fun b => hG.spal H b imm) (fun b => by show ((S b).sp + imm, none) = _; rw [hG.sp b, himm])
    (fun b => hG.frRd H b hoff) (fun b => rfl) h hm

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- From 0x1004524 to the loop's head or the last chunk. -/
theorem n24Step (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop} {L m e : Nat}
    (X : Bool → State) (hX : N24 p s E b2 fs K N PRep L m e X)
    (hH : ∀ Y, AtH p s E b2 fs K N PRep L m e Y → Reach k s Y Q)
    (hZ : ∀ c o Y, AtZ p s E b2 fs K N PRep c o Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hX.lb.gen
  have hLN := hX.last.lt
  have hiovB := C.iovB
  -- mov x9, x20
  refine sW hG 0x1004524#64 13604 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 20#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 9#5 (fun b => (X b).regs.read 20#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U1 g1 pc1 k1 r9 m1 _ => ?_)
  -- mov x26, x19
  refine sW g1 0x1004528#64 13608 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 19#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 26#5 (fun b => (U1 b).regs.read 19#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U2 g2 pc2 k2 r26 m2 _ => ?_)
  have k21 := k2.trans k1
  have m21 : ∀ b, (U2 b).mem = (X b).mem := fun b => (m2 b).trans (m1 b)
  by_cases hmL : m = L
  · subst hmL
    -- cbz x20 taken
    refine sB g2 0x100452c#64 13612 (.cbz .W64 false (.gpr 20#5) 0x000000000000033c#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x000000000000033c#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [k21.get b 20#5, hX.x20 b, Nat.sub_self]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    -- mov x19, x24
    refine sW g3 0x1004868#64 14440 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 24#5) .LSL 0)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
      (hne _ (by decide) (by decide)) 19#5 (fun b => (U3 b).regs.read 24#5) (by decide) (by decide)
      (fun b => exec_movr _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r19 m4 _ => ?_)
    -- ldr x24, [sp, #0x38]
    refine sLdF H g4 0x100486c#64 14444 24#5 0x0000000000000038#64 rfl rfl (by decide) (by decide)
      rfl (by decide) (pcn pc4) (hne _ (by decide) (by decide)) 56 rfl (by omega)
      (fun U5 g5 pc5 k5 r24 m5 _ => ?_)
    -- b 0x10047c8
    refine sB g5 0x1004870#64 14448 (.b 0xffffffffffffff58#64) rfl rfl (by decide) (by decide)
      (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
      0xffffffffffffff58#64 (fun b => exec_b _ _) (fun U6 g6 pc6 k6 m6 _ => ?_)
    have kk := k6.trans (k5.trans (k4.trans (k3.trans k21)))
    have mm : ∀ b, (U6 b).mem = (X b).mem := fun b => by rw [m6 b, m5 b, m4 b, m3 b, m21 b]
    exact hZ _ _ U6 ⟨hX.lb.mv g6 mm (fun b => kk.get b 21#5), pcn pc6, hLN, hX.e_le,
      hX.last.ends, fun b => by rw [kk.get b 25#5, hX.x25 b],
      fun b => by rw [kk.get b 22#5, hX.x22 b], fun b => by rw [mm b, hX.o96 b],
      fun b => by rw [k6.get b 19#5, k5.get b 19#5, r19 b, k3.get b 24#5, k21.get b 24#5, hX.x24 b],
      by rw [kk.get false 23#5, kk.get true 23#5]; exact hX.x23,
      fun b => by rw [k6.get b 24#5, r24 b, m4 b, m3 b, m21 b, hX.o56 b]⟩
  · -- cbz x20 not taken
    have hmL' : m < L := by have := hX.mL; omega
    refine sB g2 0x100452c#64 13612 (.cbz .W64 false (.gpr 20#5) 0x000000000000033c#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 4#64
      (fun b => exec_cbz_nz _ _ _ rfl (by
        rw [k21.get b 20#5, hX.x20 b]; exact ofNat_ne0 (by omega) (by omega)))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    have kk := k3.trans k21
    have mm : ∀ b, (U3 b).mem = (X b).mem := fun b => by rw [m3 b, m21 b]
    exact hH U3 ⟨hX.lb.mv g3 mm (fun b => kk.get b 21#5), pcn pc3, hX.last, hmL', hX.e_le,
      hX.m64, fun b => by rw [kk.get b 25#5, hX.x25 b], fun b => by rw [kk.get b 22#5, hX.x22 b],
      fun b => by rw [mm b, hX.o96 b], fun b => by rw [k3.get b 9#5, k2.get b 9#5, r9 b, hX.x20 b],
      fun b => by rw [k3.get b 26#5, r26 b, k1.get b 19#5, hX.x19 b],
      by rw [kk.get false 23#5, kk.get true 23#5]; exact hX.x23,
      fun b => by rw [kk.get b 24#5, hX.x24 b], fun b => by rw [mm b, hX.o56 b]⟩

/-- `BK` through register steps. -/
theorem BK.mv {L c o T m e : Nat} {X Y : Bool → State} (h : BK p s E b2 fs K N PRep L c o T m e X)
    (hG : CG p s E b2 fs Y) {l : List (BitVec 5)} (kk : KR Y X l)
    (hl : ∀ r ∈ [19#5, 20#5, 21#5, 25#5], r ∉ l) (hm : ∀ b, (Y b).mem = (X b).mem) :
    BK p s E b2 fs K N PRep L c o T m e Y := by
  have g : ∀ r ∈ [19#5, 20#5, 21#5, 25#5], ∀ b, (Y b).regs.read r = (X b).regs.read r :=
    fun r hr b => kk b r (hl r hr)
  exact ⟨h.lb.mv hG hm (g 21#5 (by decide)), h.last, h.cL, h.hT, h.m64, h.o_lt, h.cm, h.mL, h.hpos,
    h.e_lt, fun b => (g 19#5 (by decide) b).trans (h.x19 b),
    fun b => (g 20#5 (by decide) b).trans (h.x20 b), fun b => (g 25#5 (by decide) b).trans (h.x25 b),
    by rw [hm, hm]; exact h.o64, fun b => by rw [hm]; exact h.o72 b,
    fun b => by rw [hm]; exact h.o80 b, fun b => by rw [hm]; exact h.o96 b,
    fun b => by rw [hm]; exact h.o56 b⟩

/-- `BK` through a call writing a buffer off the stack (and the stack below `sp3`). -/
theorem BK.call (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o T m e : Nat} {X Y : Bool → State}
    (h : BK p s E b2 fs K N PRep L c o T m e X) (hG : CG p s E b2 fs Y) {B : Buf}
    (hBns : ∀ a, InBuf B a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a)
    (hm : ∀ b a, ¬ InBuf B a → ¬ stackBelow p.stackLo (sp3 b2) a →
      (Y b).mem.read8 a = (X b).mem.read8 a)
    (hr : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Y b).regs.read r = (X b).regs.read r)
    (hok : InOk p s (T + 64) Y) : BK p s E b2 fs K N PRep L c o T m e Y := by
  have H := C.H
  have k64 : ∀ b o, o + 8 ≤ 864 →
      (Y b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o ho => keep64 H (hm b) o ho (nsB H hBns ho)
  exact ⟨h.lb.call H hG hm (fun o h1 h2 ha => hBns _ ha (fr_frame H o 1 (by omega) 0 (by omega) |>.1 |>
      fun h' => by rwa [add0] at h')) (fun b => hr b 21#5 (by decide) (by decide)) hok,
    h.last, h.cL, h.hT, h.m64, h.o_lt, h.cm, h.mL, h.hpos,
    h.e_lt, fun b => (hr b 19#5 (by decide) (by decide)).trans (h.x19 b),
    fun b => (hr b 20#5 (by decide) (by decide)).trans (h.x20 b),
    fun b => (hr b 25#5 (by decide) (by decide)).trans (h.x25 b),
    by rw [k64 false 64 (by omega), k64 true 64 (by omega)]; exact h.o64,
    fun b => by rw [k64 b 72 (by omega)]; exact h.o72 b,
    fun b => by rw [k64 b 80 (by omega)]; exact h.o80 b,
    fun b => by rw [k64 b 96 (by omega)]; exact h.o96 b,
    fun b => by rw [k64 b 56 (by omega)]; exact h.o56 b⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 8000000 in
/-- From the scatter's end (0x100451c) to 0x1004524. -/
theorem x1cStep (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T m e : Nat} (X : Bool → State) (hX : BK p s E b2 fs K N PRep L c o T m e X)
    (hpc : ∀ b, (X b).pc = 0x100451c#64)
    (hN : ∀ Y, N24 p s E b2 fs K N PRep L m e Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hX.lb.gen
  -- ldp x23, x24, [sp, #0x40]
  refine sLdp hG 0x100451c#64 13596 23#5 24#5 (.Offset .sp 0x0000000000000040#64)
    (sp3 b2 + BitVec.ofNat 64 64) (fun b => (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 64))
    (fun _ => BitVec.ofNat 64 (T + 64)) rfl rfl (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide) hpc (hne _ (by decide) (by decide)) (fun b => hG.spal H b _)
    (fun b => by show ((X b).sp + _, none) = _; rw [hG.sp b])
    (fun b => hG.frRd H b (by omega)) (fun b => by rw [nf8]; exact hG.frRd H b (by omega))
    (fun b => rfl) (fun b => by rw [nf8]; exact hX.o72 b) (fun U1 g1 pc1 k1 r23 r24 m1 _ => ?_)
  -- ldr x22, [sp, #0x50]
  refine sLdF H g1 0x1004520#64 13600 22#5 0x0000000000000050#64 rfl rfl (by decide) (by decide)
    rfl (by decide) (pcn pc1) (hne _ (by decide) (by decide)) 80 rfl (by omega)
    (fun U2 g2 pc2 k2 r22 m2 _ => ?_)
  have kk := k2.trans k1
  have mm : ∀ b, (U2 b).mem = (X b).mem := fun b => (m2 b).trans (m1 b)
  have hb := hX.mv g2 kk (by decide) mm
  refine hN U2 ⟨by rw [← hX.hpos]; exact hb.lb, pcn pc2, hX.last, hX.mL, by have := hX.e_lt; omega,
    by rw [← hX.hpos]; have := hX.m64; omega, hb.x20, hb.x19,
    fun b => by rw [r22 b, m1 b, hX.o80 b], hb.x25, hb.o96, ?_, fun b => ?_, hb.o56⟩
  · rw [k2.get false 23#5, k2.get true 23#5, r23, r23]; exact hX.o64
  · rw [k2.get b 24#5, r24 b, ← hX.hpos]

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 16000000 in
/-- The scatter's join (0x10046fc): `v` more bytes of the block are out. -/
theorem scJoin (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T m e j i u v : Nat} (Y : Bool → State) (hb : BK p s E b2 fs K N PRep L c o T m e Y)
    (hpc : ∀ b, (Y b).pc = 0x10046fc#64) (hcj : c ≤ j) (hjm : j ≤ m) (hiv : i + v ≤ (iv p j).2.2)
    (hu : T + u = pre p j + i) (huv : u + v ≤ 64) (hv : v = 64 - u ∨ v = (iv p j).2.2 - i)
    (y23 : ∀ b, (Y b).regs.read 23#5 = BitVec.ofNat 64 (64 - u))
    (y22 : ∀ b, (Y b).regs.read 22#5 = BitVec.ofNat 64 v)
    (y9 : ∀ b, (Y b).regs.read 9#5 = BitVec.ofNat 64 (L - j))
    (y24 : ∀ b, (Y b).regs.read 24#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16))
    (y26 : ∀ b, (Y b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1)))
    (y28 : ∀ b, (Y b).regs.read 28#5 = sp3 b2 + BitVec.ofNat 64 (704 + u))
    (hE : ∀ Z, BK p s E b2 fs K N PRep L c o T m e Z → (∀ b, (Z b).pc = 0x100451c#64) → Reach k s Z Q)
    (hN : ∀ u' Z, SC p s E b2 fs K N PRep L c o T m e (j + 1) 0 u'
      (p.iovAt + BitVec.ofNat 64 (24 * (j + 1))) Z → Reach k s Z Q) : Reach k s Y Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hb.lb.gen
  have hLN := hb.last.lt
  have hiovB := C.iovB
  have hmL := hb.mL
  -- subs x23, x23, x22
  refine sWF hG 0x10046fc#64 14076 (.addSubShift .W64 .SUBS (.gpr 23#5) (.gpr 23#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hpc
    (hne _ (by decide) (by decide)) 23#5
    (fun b => (Y b).regs.read 23#5 - (Y b).regs.read 22#5)
    (fun b => (AddWithCarry64 ((Y b).regs.read 23#5) (~~~((Y b).regs.read 22#5)) true).snd)
    (by decide) (by decide) (fun b => exec_subsr _ _ _ _ rfl rfl rfl)
    (fun U1 g1 pc1 k1 r23 m1 ps1 => ?_)
  have hceq : ∀ b, ConditionHolds .EQ (U1 b).pstate = decide (64 - u = v) := fun b => by
    rw [ps1 b, y23 b, y22 b, cond_eq_bv]
    by_cases h : 64 - u = v
    · rw [h]; simp only [decide_true]
    · have : BitVec.ofNat 64 (64 - u) ≠ BitVec.ofNat 64 v := fun h' => h (by
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat] at this
        omega)
      simp [h, this]
  by_cases hfull : 64 - u = v
  · refine sB g1 0x1004700#64 14080 (.bCond .EQ 0xfffffffffffffe1c#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      0xfffffffffffffe1c#64 (fun b => exec_bcond_t _ _ _ (by rw [hceq b]; simp [hfull]))
      (fun U2 g2 pc2 k2 m2 _ => ?_)
    exact hE U2 (hb.mv g2 (k2.trans k1) (by decide) (fun b => (m2 b).trans (m1 b))) (pcn pc2)
  have hvl : v = (iv p j).2.2 - i := by omega
  have hjm' : j < m := by
    rcases Nat.lt_or_ge j m with h | h
    · exact h
    · exfalso
      have hj : j = m := by omega
      rw [hj] at hu hiv hvl
      have := hb.hpos
      have := hb.e_lt
      omega
  have hj1 : j + 1 < p.iov.length := by omega
  have hjN : j < p.iov.length := by omega
  refine sB g1 0x1004700#64 14080 (.bCond .EQ 0xfffffffffffffe1c#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    4#64 (fun b => exec_bcond_f _ _ _ (by rw [hceq b]; simp [hfull]))
    (fun U2 g2 pc2 k2 m2 _ => ?_)
  -- cbz x9 (not taken)
  refine sB g2 0x1004704#64 14084 (.cbz .W64 false (.gpr 9#5) 0x0000000000000170#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by
      rw [k2.get b 9#5, k1.get b 9#5, y9 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have hI := C.iov64 g3 hj1
  -- ldr x27, [x24], #24
  refine sLdP g3 0x1004708#64 14088 27#5 24#5 0x0000000000000018#64 rfl rfl (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pc3)
    (hne _ (by decide) (by decide)) (p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16))
    (fun b => by rw [k3.get b 24#5, k2.get b 24#5, k1.get b 24#5, y24 b])
    (fun b => (hI b).2.2.1) (fun _ => BitVec.ofNat 64 (iv p (j + 1)).2.2) (fun b => (hI b).2.2.2)
    (fun U4 g4 pc4 k4 r24 r27 m4 _ => ?_)
  -- mov x8, x26
  refine sW g4 0x100470c#64 14092 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 26#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 8#5 (fun b => (U4 b).regs.read 26#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r8 m5 _ => ?_)
  -- add x26, x26, #0x18
  refine sW g5 0x1004710#64 14096 (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 0x018#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide))
    26#5 (fun b => (U5 b).regs.read 26#5 + (0x018#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r26 m6 _ => ?_)
  -- add x28, x28, x22
  refine sW g6 0x1004714#64 14100 (.addSubShift .W64 .ADD (.gpr 28#5) (.gpr 28#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide))
    28#5 (fun b => (U6 b).regs.read 28#5 + (U6 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U7 g7 pc7 k7 r28 m7 _ => ?_)
  -- sub x9, x9, #1
  refine sW g7 0x1004718#64 14104 (.addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 0x001#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
    (hne _ (by decide) (by decide))
    9#5 (fun b => (U7 b).regs.read 9#5 - (0x001#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_subi _ _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r9 m8 _ => ?_)
  -- b 0x10046d8
  refine sB g8 0x100471c#64 14108 (.b 0xffffffffffffffbc#64) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl) (pcn pc8) (hne _ (by decide) (by decide))
    0xffffffffffffffbc#64 (fun b => exec_b _ _) (fun U9 g9 pc9 k9 m9 _ => ?_)
  have kk := k9.trans (k8.trans (k7.trans (k6.trans (k5.trans (k4.trans (k3.trans (k2.trans k1)))))))
  have mm : ∀ b, (U9 b).mem = (Y b).mem := fun b => by
    rw [m9 b, m8 b, m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  refine hN (u + v) U9 ⟨hb.mv g9 kk (by decide) mm, pcn pc9, by omega, by omega,
    Or.inr ⟨by omega, rfl, rfl⟩, Nat.zero_le _, by rw [pre_succ hjN]; omega, by omega,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [k9.get b 23#5, k8.get b 23#5, k7.get b 23#5, k6.get b 23#5, k5.get b 23#5, k4.get b 23#5,
      k3.get b 23#5, k2.get b 23#5, r23 b, y23 b, y22 b, ofNat_sub2 (by omega) (by omega)]
    congr 1 <;> omega
  · rw [k9.get b 27#5, k8.get b 27#5, k7.get b 27#5, k6.get b 27#5, k5.get b 27#5, r27 b,
      Nat.sub_zero]
  · rw [k9.get b 8#5, k8.get b 8#5, k7.get b 8#5, k6.get b 8#5, r8 b, k4.get b 26#5,
      k3.get b 26#5, k2.get b 26#5, k1.get b 26#5, y26 b]
  · rw [k9.get b 28#5, k8.get b 28#5, r28 b, k6.get b 28#5, k5.get b 28#5, k4.get b 28#5,
      k3.get b 28#5, k2.get b 28#5, k1.get b 28#5, y28 b, k6.get b 22#5, k5.get b 22#5,
      k4.get b 22#5, k3.get b 22#5, k2.get b 22#5, k1.get b 22#5, y22 b, add_add_ofNat]
    congr 2 <;> omega
  · rw [k9.get b 24#5, k8.get b 24#5, k7.get b 24#5, k6.get b 24#5, k5.get b 24#5, r24 b,
      show (0x0000000000000018#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]
    congr 2 <;> omega
  · rw [k9.get b 26#5, k8.get b 26#5, k7.get b 26#5, r26 b, k5.get b 26#5, k4.get b 26#5,
      k3.get b 26#5, k2.get b 26#5, k1.get b 26#5, y26 b, addz,
      show (0x018#12 : BitVec 12).toNat = 24 from rfl]
    congr 2 <;> omega
  · rw [k9.get b 9#5, r9 b, k7.get b 9#5, k6.get b 9#5, k5.get b 9#5, k4.get b 9#5,
      k3.get b 9#5, k2.get b 9#5, k1.get b 9#5, y9 b,
      show ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_sub2 (by omega) (by omega)]
    congr 1 <;> omega

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 16000000 in
/-- One pass of the scatter loop (0x10046d8). -/
theorem scStep (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T m e j i u : Nat} {a8 : BitVec 64} (X : Bool → State)
    (hX : SC p s E b2 fs K N PRep L c o T m e j i u a8 X)
    (hE : ∀ Z, BK p s E b2 fs K N PRep L c o T m e Z → (∀ b, (Z b).pc = 0x100451c#64) → Reach k s Z Q)
    (hN : ∀ u' Z, SC p s E b2 fs K N PRep L c o T m e (j + 1) 0 u'
      (p.iovAt + BitVec.ofNat 64 (24 * (j + 1))) Z → Reach k s Z Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.bk.lb.gen
  have hLN := hX.bk.last.lt
  have hmL := hX.bk.mL
  have hjN : j < p.iov.length := by have := hX.jm; omega
  have hob := C.outB hjN
  have hil := hX.i_le
  have hu64 := hX.u64
  obtain ⟨v, hvd⟩ : ∃ v, v = min (64 - u) ((iv p j).2.2 - i) := ⟨_, rfl⟩
  -- cmp x23, x27
  refine sF hG 0x10046d8#64 14040 (.addSubShift .W64 .SUBS .xzr (.gpr 23#5) (.gpr 27#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide))
    (fun b => (AddWithCarry64 ((X b).regs.read 23#5) (~~~((X b).regs.read 27#5)) true).snd)
    (fun b => exec_cmp _ _ _ rfl rfl) (fun U1 g1 pc1 k1 m1 ps1 => ?_)
  have hsel : ∀ b, (if ConditionHolds .CC (U1 b).pstate then (U1 b).regs.read 23#5
      else (U1 b).regs.read 27#5) = BitVec.ofNat 64 v := fun b => by
    rw [ps1 b, k1.get b 23#5, k1.get b 27#5, hX.x23 b, hX.x27 b, cond_cc _ _ (by omega) (by omega)]
    by_cases h : 64 - u < (iv p j).2.2 - i
    · rw [if_pos (by simpa using h), hvd, Nat.min_eq_left (by omega)]
    · rw [if_neg (by simpa using h), hvd, Nat.min_eq_right (by omega)]
  -- csel x22, x23, x27, cc
  refine sW g1 0x10046dc#64 14044 (.condSelect .W64 .CSEL (.gpr 22#5) (.gpr 23#5) (.gpr 27#5) .CC)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 22#5 (fun _ => BitVec.ofNat 64 v) (by decide) (by decide)
    (fun b => by rw [exec_csel _ _ _ _ _ rfl rfl rfl, hsel b]) (fun U2 g2 pc2 k2 r22 m2 _ => ?_)
  have k21 := k2.trans k1
  have hjoin : ∀ Y : Bool → State, BK p s E b2 fs K N PRep L c o T m e Y → (∀ b, (Y b).pc = 0x10046fc#64) →
      (∀ b r, r ∈ [22#5, 23#5, 24#5, 26#5, 28#5] → (Y b).regs.read r = (U2 b).regs.read r) →
      (∀ b, (Y b).regs.read 9#5 = BitVec.ofNat 64 (L - j)) →
      Reach k s Y Q := fun Y hY hpcY kY y9 => by
    refine scJoin C Y hY hpcY hX.cj hX.jm (v := v) (by omega) hX.hu (by omega) (by omega)
      (fun b => by rw [kY b 23#5 (by decide), k21.get b 23#5, hX.x23 b])
      (fun b => by rw [kY b 22#5 (by decide), r22 b]) y9
      (fun b => by rw [kY b 24#5 (by decide), k21.get b 24#5, hX.x24 b])
      (fun b => by rw [kY b 26#5 (by decide), k21.get b 26#5, hX.x26 b])
      (fun b => by rw [kY b 28#5 (by decide), k21.get b 28#5, hX.x28 b]) hE hN
  by_cases hv0 : v = 0
  · -- cbz x22 taken
    refine sB g2 0x10046e0#64 14048 (.cbz .W64 false (.gpr 22#5) 0x000000000000001c#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x000000000000001c#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [r22 b, hv0]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    exact hjoin U3 (hX.bk.mv g3 (k3.trans k21) (by decide) (fun b => by rw [m3 b, m2 b, m1 b]))
      (pcn pc3) (fun b r hr => k3 b r (by simp)) (fun b => by rw [k3.get b 9#5, k21.get b 9#5, hX.x9 b])
  -- cbz x22 not taken
  refine sB g2 0x10046e0#64 14048 (.cbz .W64 false (.gpr 22#5) 0x000000000000001c#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [r22 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have k31 := k3.trans k21
  have hrv : ∀ b, (U3 b).mem.canRead a8 8 = true ∧
      (U3 b).mem.read64 a8 = (iv p j).1 + BitVec.ofNat 64 i := fun b => by
    rcases hX.hj with ⟨rfl, rfl, rfl, h688⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨g3.frRd H b (by omega), by rw [m3 b, m2 b, m1 b]; exact h688 b⟩
    · have := C.iov64 g3 hjN b
      exact ⟨this.1.1, by rw [this.1.2, add0]⟩
  -- ldr x0, [x8]
  refine sLd g3 0x10046e4#64 14052 0#5 (.Offset (.gpr 8#5) 0x0000000000000000#64) a8
    (fun _ => (iv p j).1 + BitVec.ofNat 64 i) rfl rfl (by decide) (by decide) rfl (by decide)
    (pcn pc3) (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, k31.get b 8#5, hX.x8 b, BitVec.add_zero])
    (fun b => (hrv b).1) (fun b => (hrv b).2) (fun U4 g4 pc4 k4 r0 m4 _ => ?_)
  -- mov x1, x28
  refine sW g4 0x10046e8#64 14056 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 28#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 1#5 (fun b => (U4 b).regs.read 28#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r1 m5 _ => ?_)
  -- mov x2, x22
  refine sW g5 0x10046ec#64 14060 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (U5 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r2 m6 _ => ?_)
  -- mov x27, x9
  refine sW g6 0x10046f0#64 14064 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 9#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) 27#5 (fun b => (U6 b).regs.read 9#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r27 m7 _ => ?_)
  have k71 := k7.trans (k6.trans (k5.trans (k4.trans k31)))
  have m71 : ∀ b, (U7 b).mem = (X b).mem := fun b => by
    rw [m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have bk7 := hX.bk.mv g7 k71 (by decide) m71
  have hin : i + v ≤ (iv p j).2.2 := by omega
  have osub : ∀ {a}, InBuf ((iv p j).1 + BitVec.ofNat 64 i, v) a → InBuf ((iv p j).1, (iv p j).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p j).1, (iv p j).2.2)) hob hin ha
  -- bl memmove
  refine mmC hk H U7 g7 0x10046f4#64 14068
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc7) ((iv p j).1 + BitVec.ofNat 64 i)
    (sp3 b2 + BitVec.ofNat 64 (704 + u)) v
    (fun b => by rw [k7.get b 0#5, k6.get b 0#5, k5.get b 0#5, r0 b])
    (fun b => by rw [k7.get b 1#5, k6.get b 1#5, r1 b, k4.get b 28#5, k31.get b 28#5, hX.x28 b])
    (fun b => by rw [k7.get b 2#5, r2 b, k5.get b 22#5, k4.get b 22#5, k3.get b 22#5, r22 b])
    (by omega)
    (mem2 (frBound H (o := 704 + u) (n := v) (by omega))
      (sub_bound (x := ((iv p j).1, (iv p j).2.2)) hob hin))
    (mem2 (P := fun y => ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha => frNs H (by omega) ha) (fun a ha => C.nsb3 (C.outNs hjN (osub ha))))
    (fun b a ha => isReadable_of_isRw (g7.frRw H b (o := 704 + u) (n := v) (by omega) ha))
    (fun b a ha => C.outRw g7 hjN b (osub ha)) (fun b a ha => C.outGA hjN b (osub ha))
    (fun Z gZ pcZ regZ memZ _ _ => ?_)
  have bkZ := bk7.call C gZ (fun a ha => C.outNs hjN (osub ha)) memZ regZ
    (C.inokO hjN hin (by have := hX.hu; omega) memZ (bk7.lb.inok.mono (by omega)))
  -- mov x9, x27
  refine sW gZ 0x10046f8#64 14072 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 27#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pcZ)
    (hne _ (by decide) (by decide)) 9#5 (fun b => (Z b).regs.read 27#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r9 m8 _ => ?_)
  refine hjoin U8 (bkZ.mv g8 k8 (by decide) m8) (pcn pc8) (fun b r hr => ?_) (fun b => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [k8.get b _, regZ b _ (by decide) (by decide), k7.get b _, k6.get b _, k5.get b _,
        k4.get b _, k3.get b _]
  · rw [r9 b, regZ b 27#5 (by decide) (by decide), r27 b, k6.get b 9#5, k5.get b 9#5,
      k4.get b 9#5, k31.get b 9#5, hX.x9 b]

/-- The scatter loop, to `N24`. -/
theorem scatter (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {Q : (Bool → State) → Prop}
    {L c o T m e : Nat} (hN : ∀ Y, N24 p s E b2 fs K N PRep L m e Y → Reach k s Y Q) :
    ∀ M j i u a8 X, m - j = M → SC p s E b2 fs K N PRep L c o T m e j i u a8 X → Reach k s X Q := by
  intro M
  induction M with
  | zero =>
    intro j i u a8 X hM hX
    exact scStep hk C X hX (fun Y hY hpc => x1cStep C Y hY hpc hN)
      (fun u' Y hY => absurd hY.jm (by omega))
  | succ M ih =>
    intro j i u a8 X hM hX
    exact scStep hk C X hX (fun Y hY hpc => x1cStep C Y hY hpc hN)
      (fun u' Y hY => ih (j + 1) 0 u' _ Y (by have := hY.jm; omega) hY)

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCBounce
/-!
# q791 generic `static_c`: the bounce of a gathered block (0x100467c-0x10046d4)

`updB`/`chaB`: `CRYPTO_poly1305_update` of the bounce buffer `sp + 768` and `CRYPTO_chacha_20` of
it into `sp + 704`. `b64Step`: from a full gathered block (`B64`) to the scatter loop (`SC`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

theorem exec_addsp (s : State) (d : BitVec 5) (imm : BitVec 12) (v : BitVec 64)
    (hd : (d == 31#5) = false) (h : s.sp + imm.zeroExtend 64 = v) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_addfromsp _ _ _ hd, h]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- `CRYPTO_poly1305_update(sp + 0x80, sp + 0x300, n)` of the bounce buffer. -/
theorem updB (C : CC k HInv EInv env p s E b2 fs K N PRep) {T n : Nat} (Y : Bool → State)
    (hL : LB p s E b2 fs K N PRep T Y) (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o polyUpdateAddr)
    (hpc : ∀ b, (Y b).pc = pcv) (hn : n ≤ 64) (hbuf : BufOk p s b2 T n Y)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = qst b2)
    (hx1 : ∀ b, (Y b).regs.read 1#5 = sp3 b2 + BitVec.ofNat 64 768)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hcont : ∀ Z : Bool → State, LB p s E b2 fs K N PRep (T + n) Z → (∀ b, (Z b).pc = pcv + 4#64) →
      (∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Z b).regs.read r = (Y b).regs.read r) →
      (∀ b a, ¬ InBuf (qst b2, 512) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (Z b).mem.read8 a = (Y b).mem.read8 a) → Reach k s Z Q) :
    Reach k s Y Q := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  refine pupdC C.hP H Y hL.gen pcv o hbl hpc (qst b2) (sp3 b2 + BitVec.ofNat 64 768) n
    (mlenC p T) hx0 hx1 hx2
    (mem2 (frBound H (o := 768) (by omega)) (frBound H (o := 128) (by omega)))
    (mem2 (P := fun y => ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha => frNs H (o := 768) (by omega) ha) (fun a ha => frNs H (o := 128) (by omega) ha))
    (fun b a ha => isReadable_of_isRw (hL.gen.frRw H b (o := 768) (by omega) ha))
    (fun b a ha => hL.gen.frRw H b (o := 128) (by omega) ha)
    (fun b a ha => frGA H b (o := 128) (by omega) ha)
    (frDis H (o1 := 128) (n1 := 512) (o2 := 768) (n2 := n) (by omega) (by omega) (by omega)
      (Or.inl (by omega)))
    (fun b => ⟨pkey E K N b, msgC p s b T, msgC_len p s b T, hL.rep b⟩)
    (fun Z gZ pcZ regZ memZ permZ repZ => hcont Z ?_ pcZ regZ memZ)
  refine ⟨gZ, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => (regZ b 21#5 (by decide) (by decide)).trans (hL.x21 b),
    (C.inokF (B := (qst b2, 512)) (fun a ha => frSb H (o := 128) (by omega) ha) memZ hL.inok).mono
      (by omega), fun b => ?_⟩
  · rw [keep64 H (memZ b) 104 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o104 b
  · rw [keep64 H (memZ b) 112 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o112 b
  · rw [keep64 H (memZ b) 120 (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
      (Or.inl (by omega)))]; exact hL.o120 b
  · have := repZ b _ _ (hL.rep b)
    have e : msgC p s b (T + n) = msgC p s b T ++ readBytes (Y b).mem (sp3 b2 + BitVec.ofNat 64 768) n := by
      unfold msgC; rw [hbuf b]; simp only [List.append_assoc]
    rw [e]; exact this

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 8000000 in
/-- `CRYPTO_chacha_20(sp + 0x2c0, sp + 0x300, n, key, nonce, c5)` of the bounce buffer. -/
theorem chaB (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {T n : Nat} (Y : Bool → State)
    (hL : LB p s E b2 fs K N PRep T Y) (pcv : BitVec 64) (o : Nat) (hbl : BL pcv o chacha20Addr)
    (hpc : ∀ b, (Y b).pc = pcv) (hn : n ≤ 64) (c5 : BitVec 64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = sp3 b2 + BitVec.ofNat 64 704)
    (hx1 : ∀ b, (Y b).regs.read 1#5 = sp3 b2 + BitVec.ofNat 64 768)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hx3 : ∀ b, (Y b).regs.read 3#5 = K) (hx4 : ∀ b, (Y b).regs.read 4#5 = N)
    (hx5 : ∀ b, (Y b).regs.read 5#5 = c5)
    (hcont : ∀ Z : Bool → State, LB p s E b2 fs K N PRep T Z → (∀ b, (Z b).pc = pcv + 4#64) →
      (∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → (Z b).regs.read r = (Y b).regs.read r) →
      (∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 704, n) a → ¬ stackBelow p.stackLo (sp3 b2) a →
        (Z b).mem.read8 a = (Y b).mem.read8 a) → Reach k s Z Q) :
    Reach k s Y Q := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hkb := C.hkb
  have hnb := C.hnb
  refine chC hk H Y hL.gen pcv o hbl hpc (sp3 b2 + BitVec.ofNat 64 704)
    (sp3 b2 + BitVec.ofNat 64 768) (K) N c5 n hx0 hx1 hx2 hx3 hx4 hx5
    ?_ ?_ ?_ (fun b a ha => hL.gen.frRw H b (o := 704) (by omega) ha)
    (fun b a ha => frGA H b (o := 704) (by omega) ha)
    (Or.inr (frDis H (o1 := 704) (n1 := n) (o2 := 768) (n2 := n) (by omega) (by omega) (by omega)
      (Or.inl (by omega))))
    (fun Z gZ pcZ regZ memZ permZ _ => hcont Z ?_ pcZ regZ memZ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl)
    · exact frBound H (o := 768) (by omega)
    · exact ⟨by omega, by show (K).toNat + 32 ≤ _; omega⟩
    · exact ⟨by omega, by show N.toNat + 12 ≤ _; omega⟩
    · exact frBound H (o := 704) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl) a ha
    · exact frNs H (o := 768) (by omega) ha
    · exact C.nsb3 (C.key_ns ha)
    · exact C.nsb3 (C.nonce_ns ha)
    · exact frNs H (o := 704) (by omega) ha
  · intro b
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl) a ha
    · exact isReadable_of_isRw (hL.gen.frRw H b (o := 768) (by omega) ha)
    · exact C.keyRd hL.gen b ha
    · exact C.nonceRd hL.gen b ha
  exact hL.call H gZ memZ (fun o' h1 h2 ha => by
      have := fr_nin H (o := o') (i := 0) (o' := 704) (n := n) (by omega) (by omega) (by omega)
      rw [add0] at this; exact this ha) (fun b => regZ b 21#5 (by decide) (by decide))
    (C.inokF (B := (sp3 b2 + BitVec.ofNat 64 704, n)) (fun a ha => frSb H (by omega) ha) memZ hL.inok)

attribute [local irreducible] Mem.write64 Mem.read64 in
/-- `LB` through a frame `stp` outside `[104, 640)`. -/
theorem LB.stp (C : CC k HInv EInv env p s E b2 fs K N PRep) {T : Nat} {X U : Bool → State}
    (h : LB p s E b2 fs K N PRep T X) (hG : CG p s E b2 fs U) {off : Nat} (hoff : off + 16 ≤ 104 ∨ 640 ≤ off)
    (hoff2 : off + 16 ≤ 864) (v1 v2 : Bool → BitVec 64)
    (hm : ∀ b, (U b).mem = ((X b).mem.write64 (sp3 b2 + BitVec.ofNat 64 off) (v1 b)).write64
      (sp3 b2 + BitVec.ofNat 64 (off + 8)) (v2 b))
    (h21 : ∀ b, (U b).regs.read 21#5 = (X b).regs.read 21#5) : LB p s E b2 fs K N PRep T U := by
  have H := C.H
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  refine h.frW C hG (lo := off) (n := 16) hoff2 (by omega) (by omega) (fun b a ha => ?_) h21
  unfold InBuf InRange at ha
  dsimp only at ha
  rw [fr_toNat H _ (by omega)] at ha
  rw [hm b, w64_out H _ (by omega) _ a (by
      unfold InBuf InRange; dsimp only; rw [fr_toNat H _ (by omega)]; omega),
    w64_out H _ (by omega) _ a (by
      unfold InBuf InRange; dsimp only; rw [fr_toNat H _ (by omega)]; omega)]

theorem ni8 (H : AHyp p s E b2 fs) {lo n o : Nat} (hlo : lo < 864) (ho : o < 864) (h : o < lo ∨ lo + n ≤ o) :
    ¬ InBuf (sp3 b2 + BitVec.ofNat 64 lo, n) (sp3 b2 + BitVec.ofNat 64 o) := by
  have := fr_nin H (o := o) (i := 0) (o' := lo) (n := n) (by omega) hlo (by omega)
  rw [add0] at this; exact this

theorem ns8 (H : AHyp p s E b2 fs) {o : Nat} (ho : o < 864) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o) := by
  have := fr_nsb H (o := o) (i := 0) (by omega)
  rw [add0] at this; exact this

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 32000000 in
/-- The bounce of a full block (0x100467c), to the scatter loop. -/
theorem b64Step (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep)
    {L c o T m e : Nat} (X : Bool → State) (hX : B64 p s E b2 fs K N PRep L c o T m e X)
    (hS : ∀ Y, SC p s E b2 fs K N PRep L c o T m e c o 0 (sp3 b2 + BitVec.ofNat 64 688) Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.gk.lb.gen
  -- and x22, x8, #0xff
  refine sW hG 0x100467c#64 13948 (.logicalImm .W64 .AND (.gpr 22#5) (.gpr 8#5) 0x00000000000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 22#5 (fun _ => BitVec.ofNat 64 64) (by decide) (by decide)
    (fun b => by rw [exec_and64 _ _ _ _ rfl rfl, hX.x8 b, and255 (by omega)])
    (fun U1 g1 pc1 k1 r22 m1 _ => ?_)
  -- add x0, sp, #0x80
  refine sW g1 0x1004680#64 13952 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    0#5 (fun _ => qst b2) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g1.sp b]; rfl)) (fun U2 g2 pc2 k2 r0 m2 _ => ?_)
  -- add x1, sp, #0x300
  refine sW g2 0x1004684#64 13956 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide))
    1#5 (fun _ => sp3 b2 + BitVec.ofNat 64 768) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g2.sp b]; rfl)) (fun U3 g3 pc3 k3 r1 m3 _ => ?_)
  -- mov x2, x22
  refine sW g3 0x1004688#64 13960 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (U3 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r2 m4 _ => ?_)
  have k41 := k4.trans (k3.trans (k2.trans k1))
  have m41 : ∀ b, (U4 b).mem = (X b).mem := fun b => by rw [m4 b, m3 b, m2 b, m1 b]
  have e22 : ∀ b, (U4 b).regs.read 22#5 = BitVec.ofNat 64 64 := fun b => by
    rw [k4.get b 22#5, k3.get b 22#5, k2.get b 22#5, r22 b]
  -- bl CRYPTO_poly1305_update
  refine updB C U4 (hX.gk.lb.mv g4 m41 (fun b => k41.get b 21#5)) 0x100468c#64 13964
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc4) (n := 64) (by omega) (fun b => by rw [m41 b]; exact hX.buf b)
    (fun b => by rw [k4.get b 0#5, k3.get b 0#5, r0 b])
    (fun b => by rw [k4.get b 1#5, r1 b]) (fun b => by rw [r2 b, k3.get b 22#5, k2.get b 22#5, r22 b])
    (fun Z1 lbZ1 pcZ1 regZ1 memZ1 => ?_)
  have gZ1 := lbZ1.gen
  -- ldp x3, x4, [sp, #0x68]
  refine sLdp gZ1 0x1004690#64 13968 3#5 4#5 (.Offset .sp 0x0000000000000068#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun _ => K) (fun _ => N) rfl rfl (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pcZ1)
    (hne _ (by decide) (by decide)) (fun b => gZ1.spal H b _)
    (fun b => by show ((Z1 b).sp + _, none) = _; rw [gZ1.sp b])
    (fun b => gZ1.frRd H b (by omega)) (fun b => by rw [nf8]; exact gZ1.frRd H b (by omega))
    (fun b => lbZ1.o104 b) (fun b => by rw [nf8]; exact lbZ1.o112 b)
    (fun V1 h1 q1 j1 s3 s4 n1 _ => ?_)
  -- add x0, sp, #0x2c0
  refine sW h1 0x1004694#64 13972 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x2c0#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q1) (hne _ (by decide) (by decide))
    0#5 (fun _ => sp3 b2 + BitVec.ofNat 64 704) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [h1.sp b]; rfl)) (fun V2 h2 q2 j2 t0 n2 _ => ?_)
  -- add x1, sp, #0x300
  refine sW h2 0x1004698#64 13976 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q2) (hne _ (by decide) (by decide))
    1#5 (fun _ => sp3 b2 + BitVec.ofNat 64 768) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [h2.sp b]; rfl)) (fun V3 h3 q3 j3 t1 n3 _ => ?_)
  -- mov x2, x22
  refine sW h3 0x100469c#64 13980 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q3)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (V3 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun V4 h4 q4 j4 t2 n4 _ => ?_)
  -- mov w5, w23
  refine sW h4 0x10046a0#64 13984 (.logicalShift .W32 .ORR (.gpr 5#5) .xzr (.gpr 23#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q4)
    (hne _ (by decide) (by decide)) 5#5 (fun b => w32 ((V4 b).regs.read 23#5)) (by decide) (by decide)
    (fun b => exec_movw _ _ _ rfl rfl) (fun V5 h5 q5 j5 t5 n5 _ => ?_)
  have kV := j5.trans (j4.trans (j3.trans (j2.trans j1)))
  have mV : ∀ b, (V5 b).mem = (Z1 b).mem := fun b => by rw [n5 b, n4 b, n3 b, n2 b, n1 b]
  have hV : ∀ b (r : BitVec 5), r ∈ [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
      (V5 b).regs.read r = (U4 b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [kV.get b _, regZ1 b _ (by decide) (by decide)]
  have hUX : ∀ b (r : BitVec 5), r ∈ [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
      (U4 b).regs.read r = (X b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [k41.get b _]
  -- bl CRYPTO_chacha_20
  refine chaB hk C V5 (lbZ1.mv h5 mV (fun b => kV.get b 21#5)) 0x10046a4#64 13988
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn q5) (n := 64) (by omega) (w32 ((X false).regs.read 23#5))
    (fun b => by rw [j5.get b 0#5, j4.get b 0#5, j3.get b 0#5, t0 b])
    (fun b => by rw [j5.get b 1#5, j4.get b 1#5, t1 b])
    (fun b => by rw [j5.get b 2#5, t2 b, j3.get b 22#5, j2.get b 22#5, j1.get b 22#5,
      regZ1 b 22#5 (by decide) (by decide), e22 b])
    (fun b => by rw [j5.get b 3#5, j4.get b 3#5, j3.get b 3#5, j2.get b 3#5, s3 b])
    (fun b => by rw [j5.get b 4#5, j4.get b 4#5, j3.get b 4#5, j2.get b 4#5, s4 b])
    (fun b => by
      rw [t5 b, j4.get b 23#5, j3.get b 23#5, j2.get b 23#5, j1.get b 23#5,
        regZ1 b 23#5 (by decide) (by decide), hUX b 23#5 (by decide)]
      cases b
      · rfl
      · rw [hX.gk.x23])
    (fun Z2 lbZ2 pcZ2 regZ2 memZ2 => ?_)
  have hZ : ∀ b (r : BitVec 5), r ∈ [19#5, 20#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
      (Z2 b).regs.read r = (X b).regs.read r := fun b r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [regZ2 b _ (by decide) (by decide), hV b _ (by decide), hUX b _ (by decide)]
  have z22 : ∀ b, (Z2 b).regs.read 22#5 = BitVec.ofNat 64 64 := fun b => by
    rw [regZ2 b 22#5 (by decide) (by decide), hV b 22#5 (by decide), e22 b]
  have hZ64 : ∀ b o, o + 8 ≤ 128 →
      (Z2 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o ho => by
      rw [keep64 H (memZ2 b) o (by omega) (frB H (o' := 704) (n := 64) (by omega) (by omega)
          (Or.inl (by omega))), mV b,
        keep64 H (memZ1 b) o (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
          (Or.inl (by omega))), m41 b]
  have z832 : ∀ b, (Z2 b).mem.read8 (sp3 b2 + BitVec.ofNat 64 832) = BitVec.ofNat 8 64 := fun b => by
    rw [memZ2 b _ (ni8 H (by omega) (by omega) (Or.inr (by omega))) (ns8 H (by omega)), mV b,
      memZ1 b _ (ni8 H (by omega) (by omega) (Or.inr (by omega))) (ns8 H (by omega)), m41 b,
      hX.b832 b]
  have gZ2 := lbZ2.gen
  -- mov x8, x23
  refine sW gZ2 0x10046a8#64 13992 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 23#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pcZ2)
    (hne _ (by decide) (by decide)) 8#5 (fun b => (Z2 b).regs.read 23#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun W1 i1 p1 l1 w8a o1 _ => ?_)
  -- ldrb w23, [sp, #0x340]
  refine sLdbF H i1 0x10046ac#64 13996 23#5 0x0000000000000340#64 rfl rfl (by decide) (by decide)
    rfl (by decide) (pcn p1) (hne _ (by decide) (by decide)) 832 rfl (by omega)
    (fun W2 i2 p2 l2 w23 o2 _ => ?_)
  have e23 : ∀ b, (W2 b).regs.read 23#5 = BitVec.ofNat 64 64 := fun b => by
    rw [w23 b, o1 b, z832 b, zb_ofNat (by omega)]
  -- cmp x23, #0x41
  refine sF i2 0x10046b0#64 14000 (.addSubImm .W64 .SUBS .xzr (.gpr 23#5) 0x041#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p2)
    (hne _ (by decide) (by decide))
    (fun b => (AddWithCarry64 ((W2 b).regs.read 23#5) (~~~((0x041#12).zeroExtend 64)) true).snd)
    (fun b => exec_cmpi _ _ _ rfl) (fun W3 i3 p3 l3 o3 ps3 => ?_)
  -- b.cs (not taken)
  refine sB i3 0x10046b4#64 14004 (.bCond .CS 0x00000000000001c0#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p3) (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_bcond_f _ _ _ (by
      rw [ps3 b, e23 b, show ((0x041#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 65 from rfl,
        cond_cs _ _ (by omega) (by omega)]; decide))
    (fun W4 i4 p4 l4 o4 _ => ?_)
  -- add x8, x8, x22, lsr #6
  refine sW i4 0x10046b8#64 14008 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSR 6)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p4)
    (hne _ (by decide) (by decide)) 8#5
    (fun b => (W4 b).regs.read 8#5 + ((W4 b).regs.read 22#5 >>> 6)) (by decide) (by decide)
    (fun b => exec_addlsr6 _ _ _ _ rfl rfl rfl) (fun W5 i5 p5 l5 w8b o5 _ => ?_)
  -- add x24, x24, x22
  refine sW i5 0x10046bc#64 14012 (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p5)
    (hne _ (by decide) (by decide)) 24#5
    (fun b => (W5 b).regs.read 24#5 + (W5 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W6 i6 p6 l6 w24a o6 _ => ?_)
  -- ldr x9, [sp, #0x58]
  refine sLdF H i6 0x10046c0#64 14016 9#5 0x0000000000000058#64 rfl rfl (by decide) (by decide)
    rfl (by decide) (pcn p6) (hne _ (by decide) (by decide)) 88 rfl (by omega)
    (fun W7 i7 p7 l7 w9 o7 _ => ?_)
  -- str x28, [sp, #0x2b0]
  refine sStF H i7 0x10046c4#64 14020 (.gpr 28#5) 0x00000000000002b0#64 688 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn p7) (hne _ (by decide) (by decide))
    (fun b => (W7 b).regs.read 28#5) (fun b => rr64 _ _ rfl) (fun W8 i8 p8 l8 o8 _ => ?_)
  -- add x28, sp, #0x2c0
  refine sW i8 0x10046c8#64 14024 (.addSubImm .W64 .ADD (.gpr 28#5) .sp 0x2c0#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p8) (hne _ (by decide) (by decide))
    28#5 (fun _ => sp3 b2 + BitVec.ofNat 64 (704 + 0)) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [i8.sp b]; rfl)) (fun W9 i9 p9 l9 w28 o9 _ => ?_)
  -- stp x8, x24, [sp, #0x40]
  refine sStpF H i9 0x10046cc#64 14028 (.gpr 8#5) (.gpr 24#5) 0x0000000000000040#64 rfl rfl
    (by decide) (by decide) 64 rfl (by omega) (pcn p9) (hne _ (by decide) (by decide))
    (fun b => (W9 b).regs.read 8#5) (fun b => (W9 b).regs.read 24#5) (fun b => rr64 _ _ rfl)
    (fun b => rr64 _ _ rfl) (fun W10 i10 p10 l10 o10 _ => ?_)
  -- add x24, x26, #0x10
  refine sW i10 0x10046d0#64 14032 (.addSubImm .W64 .ADD (.gpr 24#5) (.gpr 26#5) 0x010#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p10)
    (hne _ (by decide) (by decide))
    24#5 (fun b => (W10 b).regs.read 26#5 + (0x010#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun W11 i11 p11 l11 w24b o11 _ => ?_)
  -- add x8, sp, #0x2b0
  refine sW i11 0x10046d4#64 14036 (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x2b0#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p11) (hne _ (by decide) (by decide))
    8#5 (fun _ => sp3 b2 + BitVec.ofNat 64 688) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [i11.sp b]; rfl)) (fun W12 i12 p12 l12 w8c o12 _ => ?_)
  -- the facts
  have kW := l12.trans (l11.trans (l10.trans (l9.trans (l8.trans (l7.trans (l6.trans (l5.trans
    (l4.trans (l3.trans (l2.trans l1))))))))))
  have mW7 : ∀ b, (W7 b).mem = (Z2 b).mem := fun b => by
    rw [o7 b, o6 b, o5 b, o4 b, o3 b, o2 b, o1 b]
  have mW : ∀ b, (W12 b).mem = (((Z2 b).mem.write64 (sp3 b2 + BitVec.ofNat 64 688)
      ((W7 b).regs.read 28#5)).write64 (sp3 b2 + BitVec.ofNat 64 64) ((W9 b).regs.read 8#5)).write64
      (sp3 b2 + BitVec.ofNat 64 (64 + 8)) ((W9 b).regs.read 24#5) := fun b => by
    rw [o12 b, o11 b, o10 b, o9 b, o8 b, mW7 b]
  have hw : ∀ b o, o + 8 ≤ 64 → (W12 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) =
      (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) := fun b o ho => by
    rw [mW b, r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega),
      r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega),
      r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), hZ64 b o (by omega)]
  have hw' : ∀ b o, 80 ≤ o → o + 8 ≤ 128 → (W12 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) =
      (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) := fun b o h1 ho => by
    rw [mW b, r64_fr H _ _ (Or.inr (by omega)) (by omega) (by omega),
      r64_fr H _ _ (Or.inr (by omega)) (by omega) (by omega),
      r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), hZ64 b o (by omega)]
  have e8 : ∀ b, (W9 b).regs.read 8#5 = (X false).regs.read 23#5 + (BitVec.ofNat 64 64 >>> 6) :=
    fun b => by
      rw [l9.get b 8#5, l8.get b 8#5, l7.get b 8#5, l6.get b 8#5, w8b b, l4.get b 8#5, l3.get b 8#5,
        l2.get b 8#5, w8a b, l4.get b 22#5, l3.get b 22#5, l2.get b 22#5, l1.get b 22#5, z22 b,
        hZ b 23#5 (by decide)]
      cases b
      · rfl
      · rw [hX.gk.x23]
  have e24 : ∀ b, (W9 b).regs.read 24#5 = BitVec.ofNat 64 (T + 64) := fun b => by
    rw [l9.get b 24#5, l8.get b 24#5, l7.get b 24#5, w24a b, l5.get b 24#5, l4.get b 24#5,
      l3.get b 24#5, l2.get b 24#5, l1.get b 24#5, l5.get b 22#5, l4.get b 22#5, l3.get b 22#5,
      l2.get b 22#5, l1.get b 22#5, z22 b, hZ b 24#5 (by decide), hX.gk.x24 b, ofNat_add2]
  have lb7 := lbZ2.mv i7 mW7 (fun b => by
    rw [l7.get b 21#5, l6.get b 21#5, l5.get b 21#5, l4.get b 21#5, l3.get b 21#5, l2.get b 21#5,
      l1.get b 21#5])
  have lb8 := lb7.st64 C i8 (off := 688) (Or.inr (by omega)) (by omega) _ o8 (fun b => l8.get b 21#5)
  have lb9 := lb8.mv i9 o9 (fun b => l9.get b 21#5)
  have lb10 := lb9.stp C i10 (off := 64) (Or.inl (by omega)) (by omega) _ _ o10
    (fun b => l10.get b 21#5)
  have lb12 := lb10.mv i12 (fun b => by rw [o12 b, o11 b]) (fun b => by
    rw [l12.get b 21#5, l11.get b 21#5])
  have hcm := hX.cm
  have hol := hX.gk.o_lt
  refine hS W12 ⟨⟨lb12, hX.gk.last, hX.gk.cL, hX.gk.hT, hX.gk.m64, hX.gk.o_lt, hX.cm, hX.mL,
    hX.hpos, hX.lt, fun b => ?_, fun b => ?_, fun b => ?_, ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_⟩, pcn p12, Nat.le_refl _, by omega,
    Or.inl ⟨rfl, rfl, rfl, fun b => ?_⟩, by omega, by have := hX.gk.hT; omega, by omega,
    fun b => ?_, fun b => ?_, fun b => w8c b, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [kW.get b 19#5, hZ b 19#5 (by decide), hX.x19 b]
  · rw [kW.get b 20#5, hZ b 20#5 (by decide), hX.x20 b]
  · rw [kW.get b 25#5, hZ b 25#5 (by decide), hX.x25 b]
  · have e64 : ∀ b, (W12 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 64) = (W9 b).regs.read 8#5 :=
      fun b => by
        rw [mW b, r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), read64_write64_same]
    rw [e64, e64, e8, e8]
  · rw [mW b]; exact (read64_write64_same _ _ _).trans (e24 b)
  · rw [hw' b 80 (by omega) (by omega), hX.o80 b]
  · rw [hw' b 96 (by omega) (by omega), hX.o96 b]
  · rw [hw b 56 (by omega), hX.gk.o56 b]
  · rw [mW b, r64_fr H _ _ (Or.inr (by omega)) (by omega) (by omega),
      r64_fr H _ _ (Or.inr (by omega)) (by omega) (by omega), read64_write64_same,
      l7.get b 28#5, l6.get b 28#5, l5.get b 28#5, l4.get b 28#5, l3.get b 28#5, l2.get b 28#5, l1.get b 28#5,
      hZ b 28#5 (by decide), hX.gk.x28 b]
  · rw [l12.get b 23#5, l11.get b 23#5, l10.get b 23#5, l9.get b 23#5, l8.get b 23#5,
      l7.get b 23#5, l6.get b 23#5, l5.get b 23#5, l4.get b 23#5, l3.get b 23#5, e23 b]
  · rw [kW.get b 27#5, hZ b 27#5 (by decide), hX.gk.x27 b]
  · rw [l12.get b 28#5, l11.get b 28#5, l10.get b 28#5, w28 b]
  · rw [l12.get b 24#5, w24b b, l10.get b 26#5, l9.get b 26#5, l8.get b 26#5, l7.get b 26#5,
      l6.get b 26#5, l5.get b 26#5, l4.get b 26#5, l3.get b 26#5, l2.get b 26#5, l1.get b 26#5,
      hZ b 26#5 (by decide), hX.gk.x26 b, addz, show (0x010#12 : BitVec 12).toNat = 16 from rfl]
  · rw [kW.get b 26#5, hZ b 26#5 (by decide), hX.gk.x26 b]
  · rw [l12.get b 9#5, l11.get b 9#5, l10.get b 9#5, l9.get b 9#5, l8.get b 9#5, w9 b, o6 b,
      o5 b, o4 b, o3 b, o2 b, o1 b, hZ64 b 88 (by omega), hX.gk.o88 b]

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCLast
/-!
# q791 generic `static_c`: the last bounce (0x1004720-0x10047bc)

The ciphertext ends `g` bytes after the block start `T`: they are absorbed and decrypted into
`sp + 704`, then scattered (`S2`, 0x1004770) into the outputs, and the tag computation starts
(`AtF`, 0x10047f8).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 16000000 in
/-- The last scatter's join (0x1004794). -/
theorem s2Join (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o T g j i u v : Nat} (Y : Bool → State)
    (hL : LB p s E b2 fs K N PRep (ctLen p) Y) (hlast : Last p L)
    (hpc : ∀ b, (Y b).pc = 0x1004794#64) (hcj : c ≤ j) (hjL : j ≤ L) (hiv : i + v ≤ (iv p j).2.2)
    (hu : T + u = pre p j + i) (hug : u + v ≤ g) (hg : T + g = ctLen p) (hg64 : g ≤ 64)
    (hv : v = g - u ∨ v = (iv p j).2.2 - i)
    (y25 : ∀ b, (Y b).regs.read 25#5 = BitVec.ofNat 64 (g - u))
    (y24 : ∀ b, (Y b).regs.read 24#5 = BitVec.ofNat 64 v)
    (y9 : ∀ b, (Y b).regs.read 9#5 = BitVec.ofNat 64 (L - j))
    (y19 : ∀ b, (Y b).regs.read 19#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16))
    (y26 : ∀ b, (Y b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (j + 1)))
    (y23 : ∀ b, (Y b).regs.read 23#5 = sp3 b2 + BitVec.ofNat 64 (704 + u))
    (y22 : ∀ b, (Y b).regs.read 22#5 = BitVec.ofNat 64 (ctLen p))
    (y56 : ∀ b, (Y b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen)
    (hF : ∀ Z, AtF p s E b2 fs K N PRep Z → Reach k s Z Q)
    (hN : ∀ u' Z, S2 p s E b2 fs K N PRep L c o T g (j + 1) 0 u'
      (p.iovAt + BitVec.ofNat 64 (24 * (j + 1))) Z → Reach k s Z Q) : Reach k s Y Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have hG := hL.gen
  have hLN := hlast.lt
  have hiovB := C.iovB
  -- subs x25, x25, x24
  refine sWF hG 0x1004794#64 14228 (.addSubShift .W64 .SUBS (.gpr 25#5) (.gpr 25#5) (.gpr 24#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hpc
    (hne _ (by decide) (by decide)) 25#5
    (fun b => (Y b).regs.read 25#5 - (Y b).regs.read 24#5)
    (fun b => (AddWithCarry64 ((Y b).regs.read 25#5) (~~~((Y b).regs.read 24#5)) true).snd)
    (by decide) (by decide) (fun b => exec_subsr _ _ _ _ rfl rfl rfl)
    (fun U1 g1 pc1 k1 r25 m1 ps1 => ?_)
  have hceq : ∀ b, ConditionHolds .EQ (U1 b).pstate = decide (g - u = v) := fun b => by
    rw [ps1 b, y25 b, y24 b, cond_eq_bv]
    by_cases h : g - u = v
    · rw [h]; simp only [decide_true]
    · have : BitVec.ofNat 64 (g - u) ≠ BitVec.ofNat 64 v := fun h' => h (by
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat] at this
        omega)
      simp [h, this]
  by_cases hfull : g - u = v
  · refine sB g1 0x1004798#64 14232 (.bCond .EQ 0x0000000000000020#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
      0x0000000000000020#64 (fun b => exec_bcond_t _ _ _ (by rw [hceq b]; simp [hfull]))
      (fun U2 g2 pc2 k2 m2 _ => ?_)
    -- ldr x24, [sp, #0x38]
    refine sLdF H g2 0x10047b8#64 14264 24#5 0x0000000000000038#64 rfl rfl (by decide) (by decide)
      rfl (by decide) (pcn pc2) (hne _ (by decide) (by decide)) 56 rfl (by omega)
      (fun U3 g3 pc3 k3 r24 m3 _ => ?_)
    -- b 0x10047f8
    refine sB g3 0x10047bc#64 14268 (.b 0x000000000000003c#64) rfl rfl (by decide) (by decide)
      (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
      0x000000000000003c#64 (fun b => exec_b _ _) (fun U4 g4 pc4 k4 m4 _ => ?_)
    have kk := k4.trans (k3.trans (k2.trans k1))
    exact hF U4 ⟨hL.mv g4 (fun b => by rw [m4 b, m3 b, m2 b, m1 b]) (fun b => kk.get b 21#5),
      pcn pc4, fun b => by rw [kk.get b 22#5, y22 b],
      fun b => by rw [k4.get b 24#5, r24 b, m2 b, m1 b, y56 b]⟩
  have hvl : v = (iv p j).2.2 - i := by omega
  have hjN : j < p.iov.length := by omega
  have hjL' : j < L := by
    rcases Nat.lt_or_ge j L with h | h
    · exact h
    · exfalso
      have hj : j = L := by omega
      have e1 := hlast.ends
      have e2 := pre_succ hjN
      rw [hj] at hu hiv hvl e2
      omega
  have hj1 : j + 1 < p.iov.length := by omega
  refine sB g1 0x1004798#64 14232 (.bCond .EQ 0x0000000000000020#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    4#64 (fun b => exec_bcond_f _ _ _ (by rw [hceq b]; simp [hfull]))
    (fun U2 g2 pc2 k2 m2 _ => ?_)
  -- cbz x9 (not taken)
  refine sB g2 0x100479c#64 14236 (.cbz .W64 false (.gpr 9#5) 0x00000000000000d8#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by
      rw [k2.get b 9#5, k1.get b 9#5, y9 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have hI := C.iov64 g3 hj1
  -- ldr x27, [x19], #24
  refine sLdP g3 0x10047a0#64 14240 27#5 19#5 0x0000000000000018#64 rfl rfl (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pc3)
    (hne _ (by decide) (by decide)) (p.iovAt + BitVec.ofNat 64 (24 * (j + 1) + 16))
    (fun b => by rw [k3.get b 19#5, k2.get b 19#5, k1.get b 19#5, y19 b])
    (fun b => (hI b).2.2.1) (fun _ => BitVec.ofNat 64 (iv p (j + 1)).2.2) (fun b => (hI b).2.2.2)
    (fun U4 g4 pc4 k4 r19 r27 m4 _ => ?_)
  -- mov x8, x26
  refine sW g4 0x10047a4#64 14244 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 26#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 8#5 (fun b => (U4 b).regs.read 26#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r8 m5 _ => ?_)
  -- add x26, x26, #0x18
  refine sW g5 0x10047a8#64 14248 (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 0x018#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide))
    26#5 (fun b => (U5 b).regs.read 26#5 + (0x018#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r26 m6 _ => ?_)
  -- add x23, x23, x24
  refine sW g6 0x10047ac#64 14252 (.addSubShift .W64 .ADD (.gpr 23#5) (.gpr 23#5) (.gpr 24#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide))
    23#5 (fun b => (U6 b).regs.read 23#5 + (U6 b).regs.read 24#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun U7 g7 pc7 k7 r23 m7 _ => ?_)
  -- sub x9, x9, #1
  refine sW g7 0x10047b0#64 14256 (.addSubImm .W64 .SUB (.gpr 9#5) (.gpr 9#5) 0x001#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
    (hne _ (by decide) (by decide))
    9#5 (fun b => (U7 b).regs.read 9#5 - (0x001#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_subi _ _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r9 m8 _ => ?_)
  -- b 0x1004770
  refine sB g8 0x10047b4#64 14260 (.b 0xffffffffffffffbc#64) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl) (pcn pc8) (hne _ (by decide) (by decide))
    0xffffffffffffffbc#64 (fun b => exec_b _ _) (fun U9 g9 pc9 k9 m9 _ => ?_)
  have kk := k9.trans (k8.trans (k7.trans (k6.trans (k5.trans (k4.trans (k3.trans (k2.trans k1)))))))
  have mm : ∀ b, (U9 b).mem = (Y b).mem := fun b => by
    rw [m9 b, m8 b, m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  refine hN (u + v) U9 ⟨hL.mv g9 mm (fun b => kk.get b 21#5), pcn pc9, hlast, by omega, by omega,
    Or.inr ⟨by omega, rfl, rfl⟩, Nat.zero_le _, by rw [pre_succ hjN]; omega, by omega, hg, hg64,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => by rw [mm b, y56 b]⟩
  · rw [k9.get b 25#5, k8.get b 25#5, k7.get b 25#5, k6.get b 25#5, k5.get b 25#5, k4.get b 25#5,
      k3.get b 25#5, k2.get b 25#5, r25 b, y25 b, y24 b, ofNat_sub2 (by omega) (by omega)]
    congr 1 <;> omega
  · rw [k9.get b 27#5, k8.get b 27#5, k7.get b 27#5, k6.get b 27#5, k5.get b 27#5, r27 b,
      Nat.sub_zero]
  · rw [k9.get b 8#5, k8.get b 8#5, k7.get b 8#5, k6.get b 8#5, r8 b, k4.get b 26#5,
      k3.get b 26#5, k2.get b 26#5, k1.get b 26#5, y26 b]
  · rw [k9.get b 23#5, k8.get b 23#5, r23 b, k6.get b 23#5, k5.get b 23#5, k4.get b 23#5,
      k3.get b 23#5, k2.get b 23#5, k1.get b 23#5, y23 b, k6.get b 24#5, k5.get b 24#5,
      k4.get b 24#5, k3.get b 24#5, k2.get b 24#5, k1.get b 24#5, y24 b, add_add_ofNat]
    congr 2 <;> omega
  · rw [k9.get b 19#5, k8.get b 19#5, k7.get b 19#5, k6.get b 19#5, k5.get b 19#5, r19 b,
      show (0x0000000000000018#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]
    congr 2 <;> omega
  · rw [k9.get b 26#5, k8.get b 26#5, k7.get b 26#5, r26 b, k5.get b 26#5, k4.get b 26#5,
      k3.get b 26#5, k2.get b 26#5, k1.get b 26#5, y26 b, addz,
      show (0x018#12 : BitVec 12).toNat = 24 from rfl]
    congr 2 <;> omega
  · rw [k9.get b 9#5, r9 b, k7.get b 9#5, k6.get b 9#5, k5.get b 9#5, k4.get b 9#5,
      k3.get b 9#5, k2.get b 9#5, k1.get b 9#5, y9 b,
      show ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_sub2 (by omega) (by omega)]
    congr 1 <;> omega
  · rw [kk.get b 22#5, y22 b]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 16000000 in
/-- One pass of the last scatter loop (0x1004770). -/
theorem s2Step (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep)
    {L c o T g j i u : Nat} {a8 : BitVec 64} (X : Bool → State)
    (hX : S2 p s E b2 fs K N PRep L c o T g j i u a8 X)
    (hF : ∀ Z, AtF p s E b2 fs K N PRep Z → Reach k s Z Q)
    (hN : ∀ u' Z, S2 p s E b2 fs K N PRep L c o T g (j + 1) 0 u'
      (p.iovAt + BitVec.ofNat 64 (24 * (j + 1))) Z → Reach k s Z Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  have hLN := hX.last.lt
  have hjN : j < p.iov.length := by have := hX.jL; omega
  have hob := C.outB hjN
  have hil := hX.i_le
  have hug := hX.ug
  have hg64 := hX.g64
  obtain ⟨v, hvd⟩ : ∃ v, v = min (g - u) ((iv p j).2.2 - i) := ⟨_, rfl⟩
  -- cmp x25, x27
  refine sF hG 0x1004770#64 14192 (.addSubShift .W64 .SUBS .xzr (.gpr 25#5) (.gpr 27#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide))
    (fun b => (AddWithCarry64 ((X b).regs.read 25#5) (~~~((X b).regs.read 27#5)) true).snd)
    (fun b => exec_cmp _ _ _ rfl rfl) (fun U1 g1 pc1 k1 m1 ps1 => ?_)
  have hsel : ∀ b, (if ConditionHolds .CC (U1 b).pstate then (U1 b).regs.read 25#5
      else (U1 b).regs.read 27#5) = BitVec.ofNat 64 v := fun b => by
    rw [ps1 b, k1.get b 25#5, k1.get b 27#5, hX.x25 b, hX.x27 b, cond_cc _ _ (by omega) (by omega)]
    by_cases h : g - u < (iv p j).2.2 - i
    · rw [if_pos (by simpa using h), hvd, Nat.min_eq_left (by omega)]
    · rw [if_neg (by simpa using h), hvd, Nat.min_eq_right (by omega)]
  -- csel x24, x25, x27, cc
  refine sW g1 0x1004774#64 14196 (.condSelect .W64 .CSEL (.gpr 24#5) (.gpr 25#5) (.gpr 27#5) .CC)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 24#5 (fun _ => BitVec.ofNat 64 v) (by decide) (by decide)
    (fun b => by rw [exec_csel _ _ _ _ _ rfl rfl rfl, hsel b]) (fun U2 g2 pc2 k2 r24 m2 _ => ?_)
  have k21 := k2.trans k1
  have hjoin : ∀ Y : Bool → State, LB p s E b2 fs K N PRep (ctLen p) Y → (∀ b, (Y b).pc = 0x1004794#64) →
      (∀ b r, r ∈ [19#5, 22#5, 23#5, 24#5, 25#5, 26#5] → (Y b).regs.read r = (U2 b).regs.read r) →
      (∀ b, (Y b).regs.read 9#5 = BitVec.ofNat 64 (L - j)) →
      (∀ b, (Y b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen) →
      Reach k s Y Q := fun Y hY hpcY kY y9 y56 => by
    refine s2Join C Y hY hX.last hpcY hX.cj hX.jL (v := v) (by omega) hX.hu (by omega) hX.hg hg64
      (by omega)
      (fun b => by rw [kY b 25#5 (by decide), k21.get b 25#5, hX.x25 b])
      (fun b => by rw [kY b 24#5 (by decide), r24 b]) y9
      (fun b => by rw [kY b 19#5 (by decide), k21.get b 19#5, hX.x19 b])
      (fun b => by rw [kY b 26#5 (by decide), k21.get b 26#5, hX.x26 b])
      (fun b => by rw [kY b 23#5 (by decide), k21.get b 23#5, hX.x23 b])
      (fun b => by rw [kY b 22#5 (by decide), k21.get b 22#5, hX.x22 b]) y56 hF hN
  by_cases hv0 : v = 0
  · -- cbz x24 taken
    refine sB g2 0x1004778#64 14200 (.cbz .W64 false (.gpr 24#5) 0x000000000000001c#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x000000000000001c#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [r24 b, hv0]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    have kk := k3.trans k21
    exact hjoin U3 (hX.lb.mv g3 (fun b => by rw [m3 b, m2 b, m1 b]) (fun b => kk.get b 21#5))
      (pcn pc3) (fun b r hr => k3 b r (by simp))
      (fun b => by rw [kk.get b 9#5, hX.x9 b]) (fun b => by rw [m3 b, m2 b, m1 b, hX.o56 b])
  -- cbz x24 not taken
  refine sB g2 0x1004778#64 14200 (.cbz .W64 false (.gpr 24#5) 0x000000000000001c#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by rw [r24 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  have k31 := k3.trans k21
  have hrv : ∀ b, (U3 b).mem.canRead a8 8 = true ∧
      (U3 b).mem.read64 a8 = (iv p j).1 + BitVec.ofNat 64 i := fun b => by
    rcases hX.hj with ⟨rfl, rfl, rfl, h696⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨g3.frRd H b (by omega), by rw [m3 b, m2 b, m1 b]; exact h696 b⟩
    · have := C.iov64 g3 hjN b
      exact ⟨this.1.1, by rw [this.1.2, add0]⟩
  -- ldr x0, [x8]
  refine sLd g3 0x100477c#64 14204 0#5 (.Offset (.gpr 8#5) 0x0000000000000000#64) a8
    (fun _ => (iv p j).1 + BitVec.ofNat 64 i) rfl rfl (by decide) (by decide) rfl (by decide)
    (pcn pc3) (hne _ (by decide) (by decide)) (fun _ => rfl)
    (fun b => by rw [eam_off _ _ _ rfl, k31.get b 8#5, hX.x8 b, BitVec.add_zero])
    (fun b => (hrv b).1) (fun b => (hrv b).2) (fun U4 g4 pc4 k4 r0 m4 _ => ?_)
  -- mov x1, x23
  refine sW g4 0x1004780#64 14208 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 23#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 1#5 (fun b => (U4 b).regs.read 23#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r1 m5 _ => ?_)
  -- mov x2, x24
  refine sW g5 0x1004784#64 14212 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (U5 b).regs.read 24#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r2 m6 _ => ?_)
  -- mov x20, x9
  refine sW g6 0x1004788#64 14216 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 9#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) 20#5 (fun b => (U6 b).regs.read 9#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r20 m7 _ => ?_)
  have k71 := k7.trans (k6.trans (k5.trans (k4.trans k31)))
  have m71 : ∀ b, (U7 b).mem = (X b).mem := fun b => by
    rw [m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have lb7 := hX.lb.mv g7 m71 (fun b => k71.get b 21#5)
  have hin : i + v ≤ (iv p j).2.2 := by omega
  have osub : ∀ {a}, InBuf ((iv p j).1 + BitVec.ofNat 64 i, v) a → InBuf ((iv p j).1, (iv p j).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p j).1, (iv p j).2.2)) hob hin ha
  -- bl memmove
  refine mmC hk H U7 g7 0x100478c#64 14220
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc7) ((iv p j).1 + BitVec.ofNat 64 i)
    (sp3 b2 + BitVec.ofNat 64 (704 + u)) v
    (fun b => by rw [k7.get b 0#5, k6.get b 0#5, k5.get b 0#5, r0 b])
    (fun b => by rw [k7.get b 1#5, k6.get b 1#5, r1 b, k4.get b 23#5, k31.get b 23#5, hX.x23 b])
    (fun b => by rw [k7.get b 2#5, r2 b, k5.get b 24#5, k4.get b 24#5, k3.get b 24#5, r24 b])
    (by omega)
    (mem2 (frBound H (o := 704 + u) (n := v) (by omega))
      (sub_bound (x := ((iv p j).1, (iv p j).2.2)) hob hin))
    (mem2 (P := fun y => ∀ a, InBuf y a → ¬ stackBelow p.stackLo (sp3 b2) a)
      (fun a ha => frNs H (by omega) ha) (fun a ha => C.nsb3 (C.outNs hjN (osub ha))))
    (fun b a ha => isReadable_of_isRw (g7.frRw H b (o := 704 + u) (n := v) (by omega) ha))
    (fun b a ha => C.outRw g7 hjN b (osub ha)) (fun b a ha => C.outGA hjN b (osub ha))
    (fun Z gZ pcZ regZ memZ _ _ => ?_)
  have lbZ := lb7.call H gZ memZ (fun o' h1 h2 ha => C.outNs hjN (osub ha)
      (fr_frame H o' 1 (by omega) 0 (by omega) |>.1 |> fun h' => by rwa [add0] at h'))
    (fun b => regZ b 21#5 (by decide) (by decide))
    (C.inokO hjN hin (by have := hX.hu; have := hX.hg; omega) memZ lb7.inok)
  -- mov x9, x20
  refine sW gZ 0x1004790#64 14224 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 20#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pcZ)
    (hne _ (by decide) (by decide)) 9#5 (fun b => (Z b).regs.read 20#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r9 m8 _ => ?_)
  refine hjoin U8 (lbZ.mv g8 m8 (fun b => k8.get b 21#5)) (pcn pc8) (fun b r hr => ?_) (fun b => ?_)
    (fun b => by
      rw [m8 b, keep64 H (memZ b) 56 (by omega) (nsB H (fun a ha => C.outNs hjN (osub ha)) (by omega)),
        m71 b, hX.o56 b])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [k8.get b _, regZ b _ (by decide) (by decide), k7.get b _, k6.get b _, k5.get b _,
        k4.get b _, k3.get b _]
  · rw [r9 b, regZ b 20#5 (by decide) (by decide), r20 b, k6.get b 9#5, k5.get b 9#5,
      k4.get b 9#5, k31.get b 9#5, hX.x9 b]

/-- The last scatter loop, to `AtF`. -/
theorem scatter2 (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep)
    {L c o T g : Nat} (hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q) :
    ∀ M j i u a8 X, L - j = M → S2 p s E b2 fs K N PRep L c o T g j i u a8 X → Reach k s X Q := by
  intro M
  induction M with
  | zero =>
    intro j i u a8 X hM hX
    exact s2Step hk C X hX hF (fun u' Y hY => absurd hY.jL (by have := hX.jL; omega))
  | succ M ih =>
    intro j i u a8 X hM hX
    exact s2Step hk C X hX hF
      (fun u' Y hY => ih (j + 1) 0 u' _ Y (by have := hY.jL; omega) hY)

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 32000000 in
/-- The last bounce (0x1004720), to the last scatter loop. -/
theorem lastStep (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep)
    {L c o T g : Nat} (X : Bool → State) (hX : LBE p s E b2 fs K N PRep L c o T g X)
    (hS : ∀ Y, S2 p s E b2 fs K N PRep L c o T g c o 0 (sp3 b2 + BitVec.ofNat 64 696) Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.gk.lb.gen
  have hg64 := hX.g64
  -- and w9, w8, #0xff
  refine sW hG 0x1004720#64 14112 (.logicalImm .W32 .AND (.gpr 9#5) (.gpr 8#5) 0x000000ff000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc
    (hne _ (by decide) (by decide)) 9#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => exec_andwff _ _ _ rfl rfl (hX.x8 b) (by omega)) (fun U1 g1 pc1 k1 r9 m1 _ => ?_)
  -- cmp w9, #0x41
  refine sF g1 0x1004724#64 14116 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x041#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) (fun b => cmpwPS ((U1 b).regs.read 9#5) 0x041#12)
    (fun b => exec_cmpwi _ _ _ rfl) (fun U2 g2 pc2 k2 m2 ps2 => ?_)
  -- b.cs (not taken)
  refine sB g2 0x1004728#64 14120 (.bCond .CS 0x000000000000014c#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2) (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_bcond_f _ _ _ (by rw [ps2 b, r9 b, cond_cs_w g (by omega)]; simp; omega))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  -- and x25, x8, #0xff
  refine sW g3 0x100472c#64 14124 (.logicalImm .W64 .AND (.gpr 25#5) (.gpr 8#5) 0x00000000000000ff#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
    (hne _ (by decide) (by decide)) 25#5 (fun _ => BitVec.ofNat 64 g) (by decide) (by decide)
    (fun b => by rw [exec_and64 _ _ _ _ rfl rfl, k3.get b 8#5, k2.get b 8#5, k1.get b 8#5, hX.x8 b,
      and255 (by omega)])
    (fun U4 g4 pc4 k4 r25 m4 _ => ?_)
  -- add x0, sp, #0x80
  refine sW g4 0x1004730#64 14128 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
    0#5 (fun _ => qst b2) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g4.sp b]; rfl)) (fun U5 g5 pc5 k5 r0 m5 _ => ?_)
  -- add x1, sp, #0x300
  refine sW g5 0x1004734#64 14132 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
    1#5 (fun _ => sp3 b2 + BitVec.ofNat 64 768) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g5.sp b]; rfl)) (fun U6 g6 pc6 k6 r1 m6 _ => ?_)
  -- mov x2, x25
  refine sW g6 0x1004738#64 14136 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (U6 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r2 m7 _ => ?_)
  have k71 := k7.trans (k6.trans (k5.trans (k4.trans (k3.trans (k2.trans k1)))))
  have m71 : ∀ b, (U7 b).mem = (X b).mem := fun b => by
    rw [m7 b, m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have e25 : ∀ b, (U7 b).regs.read 25#5 = BitVec.ofNat 64 g := fun b => by
    rw [k7.get b 25#5, k6.get b 25#5, k5.get b 25#5, r25 b]
  -- bl CRYPTO_poly1305_update
  refine updB C U7 (hX.gk.lb.mv g7 m71 (fun b => k71.get b 21#5)) 0x100473c#64 14140
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc7) (n := g) (by omega) (fun b => by rw [m71 b]; exact hX.buf b)
    (fun b => by rw [k7.get b 0#5, k6.get b 0#5, r0 b])
    (fun b => by rw [k7.get b 1#5, r1 b]) (fun b => by rw [r2 b, k6.get b 25#5, k5.get b 25#5, r25 b])
    (fun Z1 lbZ1 pcZ1 regZ1 memZ1 => ?_)
  rw [hX.hpos] at lbZ1
  have gZ1 := lbZ1.gen
  -- ldp x3, x4, [sp, #0x68]
  refine sLdp gZ1 0x1004740#64 14144 3#5 4#5 (.Offset .sp 0x0000000000000068#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun _ => K) (fun _ => N) rfl rfl (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pcZ1)
    (hne _ (by decide) (by decide)) (fun b => gZ1.spal H b _)
    (fun b => by show ((Z1 b).sp + _, none) = _; rw [gZ1.sp b])
    (fun b => gZ1.frRd H b (by omega)) (fun b => by rw [nf8]; exact gZ1.frRd H b (by omega))
    (fun b => lbZ1.o104 b) (fun b => by rw [nf8]; exact lbZ1.o112 b)
    (fun V1 h1 q1 j1 s3 s4 n1 _ => ?_)
  -- add x0, sp, #0x2c0
  refine sW h1 0x1004744#64 14148 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x2c0#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q1) (hne _ (by decide) (by decide))
    0#5 (fun _ => sp3 b2 + BitVec.ofNat 64 704) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [h1.sp b]; rfl)) (fun V2 h2 q2 j2 t0 n2 _ => ?_)
  -- add x1, sp, #0x300
  refine sW h2 0x1004748#64 14152 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x300#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q2) (hne _ (by decide) (by decide))
    1#5 (fun _ => sp3 b2 + BitVec.ofNat 64 768) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [h2.sp b]; rfl)) (fun V3 h3 q3 j3 t1 n3 _ => ?_)
  -- mov x2, x25
  refine sW h3 0x100474c#64 14156 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q3)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (V3 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun V4 h4 q4 j4 t2 n4 _ => ?_)
  -- mov w5, w23
  refine sW h4 0x1004750#64 14160 (.logicalShift .W32 .ORR (.gpr 5#5) .xzr (.gpr 23#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q4)
    (hne _ (by decide) (by decide)) 5#5 (fun b => w32 ((V4 b).regs.read 23#5)) (by decide) (by decide)
    (fun b => exec_movw _ _ _ rfl rfl) (fun V5 h5 q5 j5 t5 n5 _ => ?_)
  -- add x23, sp, #0x2c0
  refine sW h5 0x1004754#64 14164 (.addSubImm .W64 .ADD (.gpr 23#5) .sp 0x2c0#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q5) (hne _ (by decide) (by decide))
    23#5 (fun _ => sp3 b2 + BitVec.ofNat 64 (704 + 0)) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [h5.sp b]; rfl)) (fun V6 h6 q6 j6 t23 n6 _ => ?_)
  have kV := j6.trans (j5.trans (j4.trans (j3.trans (j2.trans j1))))
  have mV : ∀ b, (V6 b).mem = (Z1 b).mem := fun b => by rw [n6 b, n5 b, n4 b, n3 b, n2 b, n1 b]
  have hUX : ∀ b (r : BitVec 5), r ∈ [19#5, 20#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] →
      (U7 b).regs.read r = (X b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [k71.get b _]
  have hV : ∀ b (r : BitVec 5), r ∈ [24#5, 25#5, 26#5, 28#5] →
      (V6 b).regs.read r = (U7 b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [kV.get b _, regZ1 b _ (by decide) (by decide)]
  -- bl CRYPTO_chacha_20
  refine chaB hk C V6 (lbZ1.mv h6 mV (fun b => kV.get b 21#5)) 0x1004758#64 14168
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn q6) (n := g) (by omega) (w32 ((X false).regs.read 23#5))
    (fun b => by rw [j6.get b 0#5, j5.get b 0#5, j4.get b 0#5, j3.get b 0#5, t0 b])
    (fun b => by rw [j6.get b 1#5, j5.get b 1#5, j4.get b 1#5, t1 b])
    (fun b => by rw [j6.get b 2#5, j5.get b 2#5, t2 b, j3.get b 25#5, j2.get b 25#5,
      j1.get b 25#5, regZ1 b 25#5 (by decide) (by decide), e25 b])
    (fun b => by rw [j6.get b 3#5, j5.get b 3#5, j4.get b 3#5, j3.get b 3#5, j2.get b 3#5, s3 b])
    (fun b => by rw [j6.get b 4#5, j5.get b 4#5, j4.get b 4#5, j3.get b 4#5, j2.get b 4#5, s4 b])
    (fun b => by
      rw [j6.get b 5#5, t5 b, j4.get b 23#5, j3.get b 23#5, j2.get b 23#5, j1.get b 23#5,
        regZ1 b 23#5 (by decide) (by decide), hUX b 23#5 (by decide)]
      cases b
      · rfl
      · rw [hX.gk.x23])
    (fun Z2 lbZ2 pcZ2 regZ2 memZ2 => ?_)
  have hZ64 : ∀ b o, o + 8 ≤ 128 →
      (Z2 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) = (X b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o) :=
    fun b o ho => by
      rw [keep64 H (memZ2 b) o (by omega) (frB H (o' := 704) (n := g) (by omega) (by omega)
          (Or.inl (by omega))), mV b,
        keep64 H (memZ1 b) o (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
          (Or.inl (by omega))), m71 b]
  have hZr : ∀ b (r : BitVec 5), r ∈ [24#5, 25#5, 26#5, 28#5] →
      (Z2 b).regs.read r = (U7 b).regs.read r := fun b r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [regZ2 b _ (by decide) (by decide), hV b _ (by decide)]
  have gZ2 := lbZ2.gen
  -- ldr x9, [sp, #0x58]
  refine sLdF H gZ2 0x100475c#64 14172 9#5 0x0000000000000058#64 rfl rfl (by decide) (by decide)
    rfl (by decide) (pcn pcZ2) (hne _ (by decide) (by decide)) 88 rfl (by omega)
    (fun W1 i1 p1 l1 w9 o1 _ => ?_)
  -- add x22, x24, x25
  refine sW i1 0x1004760#64 14176 (.addSubShift .W64 .ADD (.gpr 22#5) (.gpr 24#5) (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p1)
    (hne _ (by decide) (by decide)) 22#5
    (fun b => (W1 b).regs.read 24#5 + (W1 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W2 i2 p2 l2 w22 o2 _ => ?_)
  -- add x19, x26, #0x10
  refine sW i2 0x1004764#64 14180 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 26#5) 0x010#12 false)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p2)
    (hne _ (by decide) (by decide))
    19#5 (fun b => (W2 b).regs.read 26#5 + (0x010#12).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_addi _ _ _ _ rfl rfl) (fun W3 i3 p3 l3 w19 o3 _ => ?_)
  -- add x8, sp, #0x2b8
  refine sW i3 0x1004768#64 14184 (.addSubImm .W64 .ADD (.gpr 8#5) .sp 0x2b8#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p3) (hne _ (by decide) (by decide))
    8#5 (fun _ => sp3 b2 + BitVec.ofNat 64 696) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [i3.sp b]; rfl)) (fun W4 i4 p4 l4 w8 o4 _ => ?_)
  -- str x28, [sp, #0x2b8]
  refine sStF H i4 0x100476c#64 14188 (.gpr 28#5) 0x00000000000002b8#64 696 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn p4) (hne _ (by decide) (by decide))
    (fun b => (W4 b).regs.read 28#5) (fun b => rr64 _ _ rfl) (fun W5 i5 p5 l5 o5 _ => ?_)
  have kW := l5.trans (l4.trans (l3.trans (l2.trans l1)))
  have mW4 : ∀ b, (W4 b).mem = (Z2 b).mem := fun b => by rw [o4 b, o3 b, o2 b, o1 b]
  have lb4 := lbZ2.mv i4 mW4 (fun b => by
    rw [l4.get b 21#5, l3.get b 21#5, l2.get b 21#5, l1.get b 21#5])
  have lb5 := lb4.st64 C i5 (off := 696) (Or.inr (by omega)) (by omega) _ o5 (fun b => l5.get b 21#5)
  have hgt := hX.g0
  have hcl := hX.gk.cL
  have hol := hX.gk.o_lt
  refine hS W5 ⟨lb5, pcn p5, hX.gk.last, Nat.le_refl _, by omega,
    Or.inl ⟨rfl, rfl, rfl, fun b => ?_⟩, by omega, by have := hX.gk.hT; omega, hgt, hX.hpos, hg64,
    fun b => ?_, fun b => ?_, fun b => by rw [l5.get b 8#5, w8 b], fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · rw [o5 b, read64_write64_same, l4.get b 28#5, l3.get b 28#5, l2.get b 28#5, l1.get b 28#5,
      hZr b 28#5 (by decide), hUX b 28#5 (by decide), hX.gk.x28 b]
  · rw [kW.get b 25#5, hZr b 25#5 (by decide), e25 b, Nat.sub_zero]
  · rw [kW.get b 27#5, regZ2 b 27#5 (by decide) (by decide), kV.get b 27#5,
      regZ1 b 27#5 (by decide) (by decide), hUX b 27#5 (by decide), hX.gk.x27 b]
  · rw [kW.get b 23#5, regZ2 b 23#5 (by decide) (by decide), t23 b]
  · rw [l5.get b 19#5, l4.get b 19#5, w19 b, l2.get b 26#5, l1.get b 26#5, hZr b 26#5 (by decide),
      hUX b 26#5 (by decide), hX.gk.x26 b, addz, show (0x010#12 : BitVec 12).toNat = 16 from rfl]
  · rw [kW.get b 26#5, hZr b 26#5 (by decide), hUX b 26#5 (by decide), hX.gk.x26 b]
  · rw [l5.get b 9#5, l4.get b 9#5, l3.get b 9#5, l2.get b 9#5, w9 b, hZ64 b 88 (by omega),
      hX.gk.o88 b]
  · rw [l5.get b 22#5, l4.get b 22#5, l3.get b 22#5, w22 b, l1.get b 24#5, l1.get b 25#5,
      hZr b 24#5 (by decide), hZr b 25#5 (by decide), hUX b 24#5 (by decide), e25 b,
      hX.gk.x24 b, ofNat_add2, hX.hpos]
  · rw [o5 b, r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), mW4 b, hZ64 b 56 (by omega),
      hX.gk.o56 b]

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCHeadA
/-!
# q791 generic `static_c`: the loop's head after the whole blocks (0x100458c)

`H8`: iovec `c` is consumed up to offset `o`, fewer than 64 bytes of it remain. Either none
remain and the next iovec is loaded (to `N24`), or the rest starts a gather (to `GL`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 16000000 in
/-- From 0x100458c to the next iovec or the gather. -/
theorem h8Step (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o : Nat} (X : Bool → State)
    (hX : H8 p s E b2 fs K N PRep L c o X)
    (hN : ∀ Y, N24 p s E b2 fs K N PRep L (c + 1) 0 Y → Reach k s Y Q)
    (hGL : ∀ Y, GL p s E b2 fs K N PRep L c o (pre p c + o) 0 c o ((iv p c).2.2 - o) Y → Reach k s Y Q) :
    Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  have hLN := hX.last.lt
  have hcL := hX.cL
  have hiovB := C.iovB
  have hcN : c < p.iov.length := by omega
  have hib := C.inB hcN
  have hol := hX.o_le
  -- mov w14, #64
  refine sW hG 0x100458c#64 13708 (.moveWide .W32 .MOVZ (.gpr 14#5) 0x0040#16 0) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hX.pc (hne _ (by decide) (by decide))
    14#5 (fun _ => (0x0040#16).zeroExtend 64) (by decide) (by decide)
    (fun b => exec_movz32 _ _ _ rfl) (fun U1 g1 pc1 k1 r14 m1 _ => ?_)
  -- add x15, sp, #0x300
  refine sW g1 0x1004590#64 13712 (.addSubImm .W64 .ADD (.gpr 15#5) .sp 0x300#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1) (hne _ (by decide) (by decide))
    15#5 (fun _ => sp3 b2 + BitVec.ofNat 64 768) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g1.sp b]; rfl)) (fun U2 g2 pc2 k2 r15 m2 _ => ?_)
  have k21 := k2.trans k1
  have m21 : ∀ b, (U2 b).mem = (X b).mem := fun b => by rw [m2 b, m1 b]
  by_cases h0 : (iv p c).2.2 - o = 0
  · -- cbz x27 taken: the next iovec
    have hoe : o = (iv p c).2.2 := by omega
    have hc1 : c + 1 < p.iov.length := by omega
    refine sB g2 0x1004594#64 13716 (.cbz .W64 false (.gpr 27#5) 0x00000000000000c8#64) rfl rfl
      (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
      (hne _ (by decide) (by decide)) 0x00000000000000c8#64
      (fun b => exec_cbz_z _ _ _ rfl (by rw [k21.get b 27#5, hX.x27 b, h0]))
      (fun U3 g3 pc3 k3 m3 _ => ?_)
    have e26 : ∀ b, (U3 b).regs.read 26#5 = p.iovAt + BitVec.ofNat 64 (24 * (c + 1)) := fun b => by
      rw [k3.get b 26#5, k21.get b 26#5, hX.x26 b]
    have hI3 := C.iov64 g3 hc1
    -- ldp x25, x8, [x26, #8]
    refine sLdp g3 0x100465c#64 13916 25#5 8#5 (.Offset (.gpr 26#5) 0x0000000000000008#64)
      (p.iovAt + BitVec.ofNat 64 (24 * (c + 1) + 8)) (fun _ => (iv p (c + 1)).2.1)
      (fun _ => BitVec.ofNat 64 (iv p (c + 1)).2.2) rfl rfl (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide) (pcn pc3) (hne _ (by decide) (by decide)) (fun _ => rfl)
      (fun b => by rw [eam_off _ _ _ rfl, e26 b, nf8])
      (fun b => (hI3 b).2.1.1)
      (fun b => by rw [nf8, show 24 * (c + 1) + 8 + 8 = 24 * (c + 1) + 16 by omega]
                   exact (hI3 b).2.2.1)
      (fun b => (hI3 b).2.1.2)
      (fun b => by rw [nf8, show 24 * (c + 1) + 8 + 8 = 24 * (c + 1) + 16 by omega]
                   exact (hI3 b).2.2.2)
      (fun U4 g4 pc4 k4 r25 r8 m4 _ => ?_)
    -- add x19, x26, #0x18
    refine sW g4 0x1004660#64 13920 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 26#5) 0x018#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
      (hne _ (by decide) (by decide))
      19#5 (fun b => (U4 b).regs.read 26#5 + (0x018#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_addi _ _ _ _ rfl rfl) (fun U5 g5 pc5 k5 r19 m5 _ => ?_)
    have hI5 := C.iov64 g5 hc1
    -- ldr x22, [x26]
    refine sLd g5 0x1004664#64 13924 22#5 (.Offset (.gpr 26#5) 0x0000000000000000#64)
      (p.iovAt + BitVec.ofNat 64 (24 * (c + 1))) (fun _ => (iv p (c + 1)).1)
      rfl rfl (by decide) (by decide) rfl (by decide) (pcn pc5) (hne _ (by decide) (by decide))
      (fun _ => rfl)
      (fun b => by rw [eam_off _ _ _ rfl, k5.get b 26#5, k4.get b 26#5, e26 b, BitVec.add_zero])
      (fun b => (hI5 b).1.1) (fun b => (hI5 b).1.2) (fun U6 g6 pc6 k6 r22 m6 _ => ?_)
    -- sub x20, x9, #1
    refine sW g6 0x1004668#64 13928 (.addSubImm .W64 .SUB (.gpr 20#5) (.gpr 9#5) 0x001#12 false)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
      (hne _ (by decide) (by decide))
      20#5 (fun b => (U6 b).regs.read 9#5 - (0x001#12).zeroExtend 64) (by decide) (by decide)
      (fun b => exec_subi _ _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r20 m7 _ => ?_)
    -- str x8, [sp, #0x60]
    refine sStF H g7 0x100466c#64 13932 (.gpr 8#5) 0x0000000000000060#64 96 rfl rfl (by decide)
      (by decide) rfl (by omega) (pcn pc7) (hne _ (by decide) (by decide))
      (fun b => (U7 b).regs.read 8#5) (fun b => rr64 _ _ rfl) (fun U8 g8 pc8 k8 m8 _ => ?_)
    -- b 0x1004524
    refine sB g8 0x1004670#64 13936 (.b 0xfffffffffffffeb4#64) rfl rfl (by decide) (by decide)
      (by decide) rfl (fun _ _ => rfl) (pcn pc8) (hne _ (by decide) (by decide))
      0xfffffffffffffeb4#64 (fun b => exec_b _ _) (fun U9 g9 pc9 k9 m9 _ => ?_)
    have kk := k9.trans (k8.trans (k7.trans (k6.trans (k5.trans (k4.trans (k3.trans k21))))))
    have m73 : ∀ b, (U7 b).mem = (X b).mem := fun b => by
      rw [m7 b, m6 b, m5 b, m4 b, m3 b, m21 b]
    have hpe : pre p (c + 1) + 0 = pre p c + o := by rw [pre_succ hcN]; omega
    have lb7 := hX.lb.mv g7 m73 (fun b => by
      rw [k7.get b 21#5, k6.get b 21#5, k5.get b 21#5, k4.get b 21#5, k3.get b 21#5, k21.get b 21#5])
    have lb8 := lb7.st64 C g8 (off := 96) (Or.inl (by omega)) (by omega) _ m8
      (fun b => k8.get b 21#5)
    have lb9 := lb8.mv g9 m9 (fun b => k9.get b 21#5)
    have e8 : ∀ b, (U7 b).regs.read 8#5 = BitVec.ofNat 64 (iv p (c + 1)).2.2 := fun b => by
      rw [k7.get b 8#5, k6.get b 8#5, k5.get b 8#5, r8 b]
    refine hN U9 ⟨by rw [hpe]; exact lb9, pcn pc9, hX.last, by omega, Nat.zero_le _,
      by rw [hpe]; exact hX.m64, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      by rw [kk.get false 23#5, kk.get true 23#5]; exact hX.x23, fun b => ?_, fun b => ?_⟩
    · rw [k9.get b 20#5, k8.get b 20#5, r20 b, k6.get b 9#5, k5.get b 9#5, k4.get b 9#5,
        k3.get b 9#5, k21.get b 9#5, hX.x9 b,
        show ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ofNat_sub2 (by omega) (by omega)]
      congr 1 <;> omega
    · rw [k9.get b 19#5, k8.get b 19#5, k7.get b 19#5, k6.get b 19#5, r19 b, k4.get b 26#5, e26 b,
        addz, show (0x018#12 : BitVec 12).toNat = 24 from rfl]
      congr 2 <;> omega
    · rw [k9.get b 22#5, k8.get b 22#5, k7.get b 22#5, r22 b, add0]
    · rw [k9.get b 25#5, k8.get b 25#5, k7.get b 25#5, k6.get b 25#5, k5.get b 25#5, r25 b, add0]
    · rw [m9 b, m8 b, read64_write64_same, e8 b, Nat.sub_zero]
    · rw [kk.get b 24#5, hX.x24 b, hpe]
    · rw [m9 b, m8 b, r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), m73 b, hX.o56 b]
  -- cbz x27 not taken: the gather
  refine sB g2 0x1004594#64 13716 (.cbz .W64 false (.gpr 27#5) 0x00000000000000c8#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc2)
    (hne _ (by decide) (by decide)) 4#64
    (fun b => exec_cbz_nz _ _ _ rfl (by
      rw [k21.get b 27#5, hX.x27 b]; exact ofNat_ne0 (by omega) (by omega)))
    (fun U3 g3 pc3 k3 m3 _ => ?_)
  -- mov w8, wzr
  refine sW g3 0x1004598#64 13720 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3)
    (hne _ (by decide) (by decide)) 8#5 (fun _ => 0#64) (by decide) (by decide)
    (fun b => exec_movwzr _ _ rfl) (fun U4 g4 pc4 k4 r8 m4 _ => ?_)
  -- mov x13, xzr
  refine sW g4 0x100459c#64 13724 (.logicalShift .W64 .ORR (.gpr 13#5) .xzr .xzr .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4)
    (hne _ (by decide) (by decide)) 13#5 (fun _ => 0#64) (by decide) (by decide)
    (fun b => exec_movxzr _ _ rfl) (fun U5 g5 pc5 k5 r13 m5 _ => ?_)
  -- mov x19, x26
  refine sW g5 0x10045a0#64 13728 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 26#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
    (hne _ (by decide) (by decide)) 19#5 (fun b => (U5 b).regs.read 26#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r19 m6 _ => ?_)
  -- mov x20, x9
  refine sW g6 0x10045a4#64 13732 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 9#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) 20#5 (fun b => (U6 b).regs.read 9#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r20 m7 _ => ?_)
  -- mov x17, x27
  refine sW g7 0x10045a8#64 13736 (.logicalShift .W64 .ORR (.gpr 17#5) .xzr (.gpr 27#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
    (hne _ (by decide) (by decide)) 17#5 (fun b => (U7 b).regs.read 27#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r17 m8 _ => ?_)
  -- strb wzr, [sp, #0x340]
  refine sStbF H g8 0x10045ac#64 13740 .xzr 0x0000000000000340#64 rfl rfl (by decide)
    (by decide) (pcn pc8) (hne _ (by decide) (by decide)) 832 rfl (by omega)
    (fun _ => 0#64) (fun _ => rfl) (fun U9 g9 pc9 k9 m9 _ => ?_)
  have kk := k9.trans (k8.trans (k7.trans (k6.trans (k5.trans (k4.trans (k3.trans k21))))))
  have m83 : ∀ b, (U8 b).mem = (X b).mem := fun b => by
    rw [m8 b, m7 b, m6 b, m5 b, m4 b, m3 b, m21 b]
  have hm9 : ∀ b a, ¬ InBuf (sp3 b2 + BitVec.ofNat 64 832, 1) a →
      (U9 b).mem.read8 a = (X b).mem.read8 a := fun b a ha => by
    rw [m9 b, w8_out H _ (by omega) _ a ha, m83 b]
  have hr : ∀ b (r : BitVec 5), r ∈ [14#5, 15#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
      (U9 b).regs.read r = (U2 b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [k9.get b _, k8.get b _, k7.get b _, k6.get b _, k5.get b _, k4.get b _, k3.get b _]
  have hrX : ∀ b (r : BitVec 5), r ∈ [21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
      (U9 b).regs.read r = (X b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hr b _ (by decide), k21.get b _]
  have hro := hX.r64
  refine hGL U9 ⟨⟨hX.lb.frW C g9 (lo := 832) (n := 1) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
      hm9 (fun b => hrX b 21#5 (by decide)), hX.last, hX.cL, rfl, hX.m64, by omega, by omega,
      fun b => by rw [hr b 14#5 (by decide), k2.get b 14#5, r14 b]; rfl,
      fun b => by rw [hr b 15#5 (by decide), r15 b],
      fun b => by rw [hrX b 24#5 (by decide), hX.x24 b],
      fun b => by rw [hrX b 26#5 (by decide), hX.x26 b],
      fun b => by rw [hrX b 27#5 (by decide), hX.x27 b],
      fun b => by rw [hrX b 28#5 (by decide), hX.x28 b],
      by rw [hrX false 23#5 (by decide), hrX true 23#5 (by decide)]; exact hX.x23,
      fun b => by rw [fr_keep64 H (by omega) (hm9 b) 56 (by omega) (by omega), hX.o56 b],
      fun b => by rw [fr_keep64 H (by omega) (hm9 b) 88 (by omega) (by omega), hX.o88 b]⟩,
    pcn pc9, Nat.le_refl _, by omega, by omega, by omega, by omega, by omega,
    fun b => by rw [k9.get b 17#5, r17 b, k7.get b 27#5, k6.get b 27#5, k5.get b 27#5,
      k4.get b 27#5, k3.get b 27#5, k21.get b 27#5, hX.x27 b],
    fun b => by rw [k9.get b 8#5, k8.get b 8#5, k7.get b 8#5, k6.get b 8#5, k5.get b 8#5, r8 b],
    fun b => by rw [k9.get b 13#5, k8.get b 13#5, k7.get b 13#5, k6.get b 13#5, r13 b],
    fun b => by rw [hrX b 25#5 (by decide), hX.x25 b],
    fun b => by rw [k9.get b 19#5, k8.get b 19#5, k7.get b 19#5, r19 b, k5.get b 26#5,
      k4.get b 26#5, k3.get b 26#5, k21.get b 26#5, hX.x26 b],
    fun b => by rw [k9.get b 20#5, k8.get b 20#5, r20 b, k6.get b 9#5, k5.get b 9#5, k4.get b 9#5,
      k3.get b 9#5, k21.get b 9#5, hX.x9 b],
    fun b => by rw [m9 b, read8_write8, if_pos rfl]; rfl,
    fun b => by rw [Nat.add_zero]; exact (List.append_nil _).symm⟩

end

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCHead
/-!
# q791 generic `static_c`: the ciphertext loop (0x1004530-0x1004870)

`headStep`: one pass from the loop's head (`AtH`): the whole 64-byte blocks of the current iovec
are absorbed and decrypted in place (`updIov`, `chaIov`); the rest either moves on to the next
iovec or is gathered into a bounced block (`gather`, `b64Step`, `scatter`) or ends the
ciphertext (`lastStep`, `scatter2`). Each pass to the head again advances the global position,
or keeps it and advances the iovec: `headLoop` by induction.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

theorem andc0 {n : Nat} (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xffffffffffffffc0#64 = BitVec.ofNat 64 (n - n % 64) := by
  obtain ⟨a1, a2, a3⟩ := and64_facts (BitVec.ofNat 64 n)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at a2 a3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem and3f (n : Nat) : BitVec.ofNat 64 n &&& 0x000000000000003f#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have e : (0x000000000000003f#64 : BitVec 64).toNat = 2 ^ 6 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_ofNat]
  omega

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 32000000 in
/-- From the loop's head (0x1004530) past the whole blocks of iovec `c`, to 0x100458c. -/
theorem headBlocks (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o : Nat}
    (X : Bool → State) (hX : AtH p s E b2 fs K N PRep L c o X)
    (hH8 : ∀ o' Y, o ≤ o' → H8 p s E b2 fs K N PRep L c o' Y → Reach k s Y Q) : Reach k s X Q := by
  have H := C.H
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005a50#64 → pc ≠ 0x1005cb0#64 → ∀ b,
      pc ≠ (s b).regs.read 30 := fun pc h1 h2 b => ne_ra (H.ra b) h1 h2
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hX.lb.gen
  have hLN := hX.last.lt
  have hcL := hX.cL
  have hcN : c < p.iov.length := by omega
  have hib := C.inB hcN
  have hob := C.outB hcN
  have hol := hX.o_le
  have hm64 := hX.m64
  -- ldr x27, [sp, #0x60]
  refine sLdF H hG 0x1004530#64 13616 27#5 0x0000000000000060#64 rfl rfl (by decide) (by decide)
    rfl (by decide) hX.pc (hne _ (by decide) (by decide)) 96 rfl (by omega)
    (fun U1 g1 pc1 k1 r27 m1 _ => ?_)
  -- mov x19, x22
  refine sW g1 0x1004534#64 13620 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc1)
    (hne _ (by decide) (by decide)) 19#5 (fun b => (U1 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U2 g2 pc2 k2 r19 m2 _ => ?_)
  -- str x9, [sp, #0x58]
  refine sStF H g2 0x1004538#64 13624 (.gpr 9#5) 0x0000000000000058#64 88 rfl rfl (by decide)
    (by decide) rfl (by omega) (pcn pc2) (hne _ (by decide) (by decide))
    (fun b => (U2 b).regs.read 9#5) (fun b => rr64 _ _ rfl) (fun U3 g3 pc3 k3 m3 _ => ?_)
  have e27 : ∀ b, (U3 b).regs.read 27#5 = BitVec.ofNat 64 ((iv p c).2.2 - o) := fun b => by
    rw [k3.get b 27#5, k2.get b 27#5, r27 b, hX.o96 b]
  obtain ⟨r, hr⟩ : ∃ r, r = (iv p c).2.2 - o := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = r - r % 64 := ⟨_, rfl⟩
  -- ands x22, x27, #~63
  refine sWF g3 0x100453c#64 13628
    (.logicalImm .W64 .ANDS (.gpr 22#5) (.gpr 27#5) 0xffffffffffffffc0#64) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc3) (hne _ (by decide) (by decide))
    22#5 (fun b => (U3 b).regs.read 27#5 &&& 0xffffffffffffffc0#64)
    (fun b => andsPS ((U3 b).regs.read 27#5) 0xffffffffffffffc0#64) (by decide) (by decide)
    (fun b => exec_ands _ _ _ _ rfl rfl) (fun U4 g4 pc4 k4 r22 m4 ps4 => ?_)
  have e22 : ∀ b, (U4 b).regs.read 22#5 = BitVec.ofNat 64 F := fun b => by
    rw [r22 b, e27 b, ← hr, andc0 (by omega), hF]
  have m31 : ∀ b, (U3 b).mem = ((X b).mem.write64 (sp3 b2 + BitVec.ofNat 64 88)
      ((X b).regs.read 9#5)) := fun b => by
    rw [m3 b, m2 b, m1 b, k2.get b 9#5, k1.get b 9#5]
  have k41 := k4.trans (k3.trans (k2.trans k1))
  have lb3 := (hX.lb.st64 C g3 (off := 88) (Or.inl (by omega)) (by omega) _ m31 (fun b => by
    rw [k3.get b 21#5, k2.get b 21#5, k1.get b 21#5]))
  have lb4 := lb3.mv g4 m4 (fun b => k4.get b 21#5)
  have o88 : ∀ b, (U4 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 88) = BitVec.ofNat 64 (L - c) :=
    fun b => by rw [m4 b, m31 b, read64_write64_same, hX.x9 b]
  have o56 : ∀ b, (U4 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 56) = BitVec.ofNat 64 p.tagLen :=
    fun b => by rw [m4 b, m31 b, r64_fr H _ _ (Or.inl (by omega)) (by omega) (by omega), hX.o56 b]
  have hceq : ∀ b, ConditionHolds .EQ (U4 b).pstate = decide (F = 0) := fun b => by
    rw [ps4 b, cond_eq_ands, e27 b, ← hr, andc0 (by omega), ← hF]
    by_cases h : F = 0
    · rw [h]; rfl
    · have : BitVec.ofNat 64 F ≠ 0#64 := ofNat_ne0 (by omega) (by omega)
      simp [h, this]
  by_cases hF0 : F = 0
  · -- b.eq taken
    refine sB g4 0x1004540#64 13632 (.bCond .EQ 0x0000000000000048#64) rfl rfl (by decide)
      (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
      0x0000000000000048#64 (fun b => exec_bcond_t _ _ _ (by rw [hceq b]; simp [hF0]))
      (fun U5 g5 pc5 k5 m5 _ => ?_)
    -- mov x28, x19
    refine sW g5 0x1004588#64 13704 (.logicalShift .W64 .ORR (.gpr 28#5) .xzr (.gpr 19#5) .LSL 0)
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5)
      (hne _ (by decide) (by decide)) 28#5 (fun b => (U5 b).regs.read 19#5) (by decide) (by decide)
      (fun b => exec_movr _ _ _ rfl rfl) (fun U6 g6 pc6 k6 r28 m6 _ => ?_)
    have kk := k6.trans (k5.trans k41)
    have mm : ∀ b, (U6 b).mem = (U4 b).mem := fun b => by rw [m6 b, m5 b]
    exact hH8 o U6 (Nat.le_refl _) ⟨lb4.mv g6 mm (fun b => by rw [k6.get b 21#5, k5.get b 21#5]),
      pcn pc6, hX.last, hX.cL, hX.o_le, by omega, hX.m64,
      fun b => by rw [k6.get b 27#5, k5.get b 27#5, k4.get b 27#5, e27 b],
      fun b => by rw [r28 b, k5.get b 19#5, k4.get b 19#5, k3.get b 19#5, r19 b, k1.get b 22#5,
        hX.x22 b],
      fun b => by rw [kk.get b 25#5, hX.x25 b], fun b => by rw [kk.get b 24#5, hX.x24 b],
      fun b => by rw [kk.get b 9#5, hX.x9 b], fun b => by rw [kk.get b 26#5, hX.x26 b],
      by rw [kk.get false 23#5, kk.get true 23#5]; exact hX.x23,
      fun b => by rw [mm b, o56 b], fun b => by rw [mm b, o88 b]⟩
  -- b.eq not taken
  refine sB g4 0x1004540#64 13632 (.bCond .EQ 0x0000000000000048#64) rfl rfl (by decide)
    (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc4) (hne _ (by decide) (by decide))
    4#64 (fun b => exec_bcond_f _ _ _ (by rw [hceq b]; simp [hF0]))
    (fun U5 g5 pc5 k5 m5 _ => ?_)
  have hin : o + F ≤ (iv p c).2.2 := by omega
  -- add x0, sp, #0x80
  refine sW g5 0x1004544#64 13636 (.addSubImm .W64 .ADD (.gpr 0#5) .sp 0x080#12 false) rfl rfl
    (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc5) (hne _ (by decide) (by decide))
    0#5 (fun _ => qst b2) (by decide) (by decide)
    (fun b => exec_addsp _ _ _ _ rfl (by rw [g5.sp b]; rfl)) (fun U6 g6 pc6 k6 r0 m6 _ => ?_)
  -- mov x1, x25
  refine sW g6 0x1004548#64 13640 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc6)
    (hne _ (by decide) (by decide)) 1#5 (fun b => (U6 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U7 g7 pc7 k7 r1 m7 _ => ?_)
  -- mov x2, x22
  refine sW g7 0x100454c#64 13644 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn pc7)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (U7 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun U8 g8 pc8 k8 r2 m8 _ => ?_)
  have k84 := k8.trans (k7.trans (k6.trans k5))
  have m84 : ∀ b, (U8 b).mem = (U4 b).mem := fun b => by rw [m8 b, m7 b, m6 b, m5 b]
  -- bl CRYPTO_poly1305_update
  refine updIov C U8 (lb4.mv g8 m84 (fun b => k84.get b 21#5)) 0x1004550#64 13648
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn pc8) hcN hin rfl
    (fun b => by rw [k8.get b 0#5, k7.get b 0#5, r0 b])
    (fun b => by rw [k8.get b 1#5, r1 b, k6.get b 25#5, k5.get b 25#5, k41.get b 25#5, hX.x25 b])
    (fun b => by rw [r2 b, k7.get b 22#5, k6.get b 22#5, k5.get b 22#5, e22 b])
    (fun Z1 lbZ1 pcZ1 regZ1 memZ1 => ?_)
  have gZ1 := lbZ1.gen
  -- ldp x3, x4, [sp, #0x68]
  refine sLdp gZ1 0x1004554#64 13652 3#5 4#5 (.Offset .sp 0x0000000000000068#64)
    (sp3 b2 + BitVec.ofNat 64 104) (fun _ => K) (fun _ => N) rfl rfl (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (pcn pcZ1)
    (hne _ (by decide) (by decide)) (fun b => gZ1.spal H b _)
    (fun b => by show ((Z1 b).sp + _, none) = _; rw [gZ1.sp b])
    (fun b => gZ1.frRd H b (by omega)) (fun b => by rw [nf8]; exact gZ1.frRd H b (by omega))
    (fun b => lbZ1.o104 b) (fun b => by rw [nf8]; exact lbZ1.o112 b)
    (fun V1 h1 q1 j1 s3 s4 n1 _ => ?_)
  -- mov x0, x19
  refine sW h1 0x1004558#64 13656 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q1)
    (hne _ (by decide) (by decide)) 0#5 (fun b => (V1 b).regs.read 19#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun V2 h2 q2 j2 t0 n2 _ => ?_)
  -- mov x1, x25
  refine sW h2 0x100455c#64 13660 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q2)
    (hne _ (by decide) (by decide)) 1#5 (fun b => (V2 b).regs.read 25#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun V3 h3 q3 j3 t1 n3 _ => ?_)
  -- mov x2, x22
  refine sW h3 0x1004560#64 13664 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q3)
    (hne _ (by decide) (by decide)) 2#5 (fun b => (V3 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_movr _ _ _ rfl rfl) (fun V4 h4 q4 j4 t2 n4 _ => ?_)
  -- mov w5, w23
  refine sW h4 0x1004564#64 13668 (.logicalShift .W32 .ORR (.gpr 5#5) .xzr (.gpr 23#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn q4)
    (hne _ (by decide) (by decide)) 5#5 (fun b => w32 ((V4 b).regs.read 23#5)) (by decide) (by decide)
    (fun b => exec_movw _ _ _ rfl rfl) (fun V5 h5 q5 j5 t5 n5 _ => ?_)
  have kV := j5.trans (j4.trans (j3.trans (j2.trans j1)))
  have mV : ∀ b, (V5 b).mem = (Z1 b).mem := fun b => by rw [n5 b, n4 b, n3 b, n2 b, n1 b]
  -- the registers 19..29 from `X` to the call
  have hR : ∀ b (r : BitVec 5), r ∈ [19#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] →
      (V1 b).regs.read r = (U4 b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [j1.get b _, regZ1 b _ (by decide) (by decide), k84.get b _]
  have e19 : ∀ b, (U4 b).regs.read 19#5 = (iv p c).1 + BitVec.ofNat 64 o := fun b => by
    rw [k4.get b 19#5, k3.get b 19#5, r19 b, k1.get b 22#5, hX.x22 b]
  have hXU : ∀ b (r : BitVec 5), r ∈ [23#5, 24#5, 25#5, 26#5] →
      (U4 b).regs.read r = (X b).regs.read r := by
    intro b r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [k41.get b _]
  have osub : ∀ {a}, InBuf ((iv p c).1 + BitVec.ofNat 64 o, F) a → InBuf ((iv p c).1, (iv p c).2.2) a :=
    fun ha => inBuf_sub (x := ((iv p c).1, (iv p c).2.2)) hob hin ha
  -- bl CRYPTO_chacha_20
  refine chaIov hk C V5 (lbZ1.mv h5 mV (fun b => kV.get b 21#5)) 0x1004568#64 13672
    ⟨⟨_, rfl, rfl⟩, rfl, by decide, by decide, by unfold InMain; decide, by decide, by decide,
      by decide, by decide⟩ (pcn q5) hcN hin (Nat.le_refl _) (w32 ((X false).regs.read 23#5))
    (fun b => by rw [j5.get b 0#5, j4.get b 0#5, j3.get b 0#5, t0 b, j1.get b 19#5,
      regZ1 b 19#5 (by decide) (by decide), k84.get b 19#5, e19 b])
    (fun b => by rw [j5.get b 1#5, j4.get b 1#5, t1 b, j2.get b 25#5, hR b 25#5 (by decide),
      hXU b 25#5 (by decide), hX.x25 b])
    (fun b => by rw [j5.get b 2#5, t2 b, j3.get b 22#5, j2.get b 22#5, hR b 22#5 (by decide), e22 b])
    (fun b => by rw [j5.get b 3#5, j4.get b 3#5, j3.get b 3#5, j2.get b 3#5, s3 b])
    (fun b => by rw [j5.get b 4#5, j4.get b 4#5, j3.get b 4#5, j2.get b 4#5, s4 b])
    (fun b => by
      rw [t5 b, j4.get b 23#5, j3.get b 23#5, j2.get b 23#5, hR b 23#5 (by decide),
        hXU b 23#5 (by decide)]
      cases b
      · rfl
      · rw [hX.x23])
    (fun Z2 lbZ2 pcZ2 regZ2 memZ2 => ?_)
  have hZ : ∀ b (r : BitVec 5), r ∈ [19#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] →
      (Z2 b).regs.read r = (U4 b).regs.read r := fun b r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [regZ2 b _ (by decide) (by decide), j5.get b _, j4.get b _, j3.get b _, j2.get b _,
        hR b _ (by decide)]
  have hZ64 : ∀ b o', o' + 8 ≤ 128 → (Z2 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o') =
      (U4 b).mem.read64 (sp3 b2 + BitVec.ofNat 64 o') := fun b o' ho => by
    rw [keep64 H (memZ2 b) o' (by omega) (nsB H (fun a ha => C.outNs hcN (osub ha)) (by omega)),
      mV b, keep64 H (memZ1 b) o' (by omega) (frB H (o' := 128) (n := 512) (by omega) (by omega)
        (Or.inl (by omega))), m84 b]
  have gZ2 := lbZ2.gen
  -- ldr x9, [sp, #0x58]
  refine sLdF H gZ2 0x100456c#64 13676 9#5 0x0000000000000058#64 rfl rfl (by decide) (by decide)
    rfl (by decide) (pcn pcZ2) (hne _ (by decide) (by decide)) 88 rfl (by omega)
    (fun W1 i1 p1 l1 w9 o1 _ => ?_)
  -- add x23, x23, x27, lsr #6
  refine sW i1 0x1004570#64 13680 (.addSubShift .W64 .ADD (.gpr 23#5) (.gpr 23#5) (.gpr 27#5) .LSR 6)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p1)
    (hne _ (by decide) (by decide)) 23#5
    (fun b => (W1 b).regs.read 23#5 + ((W1 b).regs.read 27#5 >>> 6)) (by decide) (by decide)
    (fun b => exec_addlsr6 _ _ _ _ rfl rfl rfl) (fun W2 i2 p2 l2 w23 o2 _ => ?_)
  -- add x24, x22, x24
  refine sW i2 0x1004574#64 13684 (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 22#5) (.gpr 24#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p2)
    (hne _ (by decide) (by decide)) 24#5
    (fun b => (W2 b).regs.read 22#5 + (W2 b).regs.read 24#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W3 i3 p3 l3 w24 o3 _ => ?_)
  -- add x25, x25, x22
  refine sW i3 0x1004578#64 13688 (.addSubShift .W64 .ADD (.gpr 25#5) (.gpr 25#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p3)
    (hne _ (by decide) (by decide)) 25#5
    (fun b => (W3 b).regs.read 25#5 + (W3 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W4 i4 p4 l4 w25 o4 _ => ?_)
  -- add x28, x19, x22
  refine sW i4 0x100457c#64 13692 (.addSubShift .W64 .ADD (.gpr 28#5) (.gpr 19#5) (.gpr 22#5) .LSL 0)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p4)
    (hne _ (by decide) (by decide)) 28#5
    (fun b => (W4 b).regs.read 19#5 + (W4 b).regs.read 22#5) (by decide) (by decide)
    (fun b => exec_addr _ _ _ _ rfl rfl rfl) (fun W5 i5 p5 l5 w28 o5 _ => ?_)
  -- and x27, x27, #0x3f
  refine sW i5 0x1004580#64 13696 (.logicalImm .W64 .AND (.gpr 27#5) (.gpr 27#5) 0x000000000000003f#64)
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) (pcn p5)
    (hne _ (by decide) (by decide)) 27#5 (fun b => (W5 b).regs.read 27#5 &&& 0x000000000000003f#64)
    (by decide) (by decide) (fun b => exec_and64 _ _ _ _ rfl rfl) (fun W6 i6 p6 l6 w27 o6 _ => ?_)
  -- b 0x100458c
  refine sB i6 0x1004584#64 13700 (.b 0x0000000000000008#64) rfl rfl (by decide) (by decide)
    (by decide) rfl (fun _ _ => rfl) (pcn p6) (hne _ (by decide) (by decide))
    0x0000000000000008#64 (fun b => exec_b _ _) (fun W7 i7 p7 l7 o7 _ => ?_)
  have kW := l7.trans (l6.trans (l5.trans (l4.trans (l3.trans (l2.trans l1)))))
  have mW : ∀ b, (W7 b).mem = (Z2 b).mem := fun b => by
    rw [o7 b, o6 b, o5 b, o4 b, o3 b, o2 b, o1 b]
  have z22 : ∀ b, (Z2 b).regs.read 22#5 = BitVec.ofNat 64 F := fun b => by
    rw [hZ b 22#5 (by decide), e22 b]
  have hpos : pre p c + (o + F) = pre p c + o + F := by omega
  refine hH8 (o + F) W7 (by omega) ⟨?_, pcn p7, hX.last, hX.cL, by omega, by omega, by omega,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, ?_,
    fun b => by rw [mW b, hZ64 b 56 (by omega), o56 b],
    fun b => by rw [mW b, hZ64 b 88 (by omega), o88 b]⟩
  · rw [hpos]
    exact lbZ2.mv i7 mW (fun b => by
      rw [kW.get b 21#5])
  · rw [l7.get b 27#5, w27 b, l5.get b 27#5, l4.get b 27#5, l3.get b 27#5, l2.get b 27#5,
      l1.get b 27#5, hZ b 27#5 (by decide), k4.get b 27#5, e27 b, and3f]
    congr 1; omega
  · rw [l7.get b 28#5, l6.get b 28#5, w28 b, l4.get b 19#5, l3.get b 19#5, l2.get b 19#5,
      l1.get b 19#5, hZ b 19#5 (by decide), e19 b, l4.get b 22#5, l3.get b 22#5, l2.get b 22#5,
      l1.get b 22#5, z22 b, add_add_ofNat]
  · rw [l7.get b 25#5, l6.get b 25#5, l5.get b 25#5, w25 b, l3.get b 25#5, l2.get b 25#5,
      l1.get b 25#5, hZ b 25#5 (by decide), hXU b 25#5 (by decide), hX.x25 b, l3.get b 22#5,
      l2.get b 22#5, l1.get b 22#5, z22 b, add_add_ofNat]
  · rw [l7.get b 24#5, l6.get b 24#5, l5.get b 24#5, l4.get b 24#5, w24 b, l2.get b 22#5,
      l1.get b 22#5, z22 b, l2.get b 24#5, l1.get b 24#5, hZ b 24#5 (by decide),
      hXU b 24#5 (by decide), hX.x24 b, ofNat_add2]
    congr 1; omega
  · rw [l7.get b 9#5, l6.get b 9#5, l5.get b 9#5, l4.get b 9#5, l3.get b 9#5, l2.get b 9#5, w9 b,
      hZ64 b 88 (by omega), o88 b]
  · rw [kW.get b 26#5, hZ b 26#5 (by decide), hXU b 26#5 (by decide), hX.x26 b]
  · have e : ∀ b, (W7 b).regs.read 23#5 =
        (X b).regs.read 23#5 + (BitVec.ofNat 64 r >>> 6) := fun b => by
      rw [l7.get b 23#5, l6.get b 23#5, l5.get b 23#5, l4.get b 23#5, l3.get b 23#5, w23 b,
        l1.get b 23#5, l1.get b 27#5, hZ b 23#5 (by decide), hZ b 27#5 (by decide),
        hXU b 23#5 (by decide), k4.get b 27#5, e27 b, hr]
    rw [e, e, hX.x23]

end

theorem AtH.pos_lt {p : ApiArgs} {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}
    {L c o : Nat} {X : Bool → State} (h : AtH p s E b2 fs K N PRep L c o X) : pre p c + o < ctLen p := by
  have hLN := h.last.lt
  have hcL := h.cL
  have e1 := pre_succ (p := p) (j := c) (by omega)
  have e2 := pre_mono p (show c + 1 ≤ L by omega)
  have e3 := h.last.ends
  have e4 := pre_succ (p := p) (j := L) hLN
  have := h.last.ne
  have := h.o_le
  omega

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} {Q : (Bool → State) → Prop}

/-- One pass from the loop's head: back to the head further on, or out. -/
theorem headStep (hk : KernelOk k) (C : CC k HInv EInv env p s E b2 fs K N PRep) {L c o : Nat}
    (X : Bool → State) (hX : AtH p s E b2 fs K N PRep L c o X)
    (hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q)
    (hZ : ∀ c o Y, AtZ p s E b2 fs K N PRep c o Y → Reach k s Y Q)
    (hH : ∀ c' o' Y, AtH p s E b2 fs K N PRep L c' o' Y →
      (pre p c + o < pre p c' + o' ∨ (pre p c + o = pre p c' + o' ∧ c < c')) → Reach k s Y Q) :
    Reach k s X Q := by
  have hLN := hX.last.lt
  have hcL := hX.cL
  have hcN : c < p.iov.length := by omega
  refine headBlocks hk C X hX (fun o' Y ho' hY => ?_)
  have hol := hY.o_le
  refine h8Step C Y hY (fun W hW => n24Step C W hW (fun V hV => hH (c + 1) 0 V hV ?_) hZ)
    (fun W hW => gather C (fun m e Z hZB => b64Step hk C Z hZB (fun S hS =>
        scatter hk C (fun N hN' => n24Step C N hN' (fun V hV => hH m e V hV ?_) hZ)
          _ _ _ _ _ _ rfl hS))
      (fun g Z hZE => lastStep hk C Z hZE (fun S hS => scatter2 hk C hF _ _ _ _ _ _ rfl hS))
      _ _ _ _ _ W rfl hW)
  · have := pre_succ hcN
    rcases Nat.lt_or_ge (pre p c + o) (pre p (c + 1) + 0) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  · have := hZB.hpos
    exact Or.inl (by omega)

end

/-- The ciphertext loop, to the last chunk or to `calc_tag_post`. -/
theorem headLoop {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep} (C : CC k HInv EInv env p s E b2 fs K N PRep)
    (Q : (Bool → State) → Prop)
    (L c o : Nat) (X : Bool → State) (hX : AtH p s E b2 fs K N PRep L c o X)
    (hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q)
    (hZ : ∀ c o Y, AtZ p s E b2 fs K N PRep c o Y → Reach k s Y Q) :
    Reach k s X Q := by
  have main : ∀ D M c o Y, ctLen p - (pre p c + o) < D → L - c < M →
      AtH p s E b2 fs K N PRep L c o Y → Reach k s Y Q := by
    intro D
    induction D with
    | zero => intro M c o Y h; exact absurd h (Nat.not_lt_zero _)
    | succ D ihD =>
      intro M
      induction M with
      | zero => intro c o Y _ h; exact absurd h (Nat.not_lt_zero _)
      | succ M ihE =>
        intro c o Y hD hE hY
        exact headStep hk C Y hY hF hZ (fun c' o' V hV hpr => by
          have h1 := hV.pos_lt
          have h2 := hY.pos_lt
          have h3 := hV.cL
          rcases hpr with h | ⟨h4, h5⟩
          · exact ihD (L + 1) c' o' V (by omega) (by omega) hV
          · exact ihE c' o' V (by omega) (by omega) hV)
  exact main _ _ c o X (Nat.lt_succ_self _) (Nat.lt_succ_self _) hX

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenCMain
/-!
# q791 generic `static_c`: from `CRYPTO_poly1305_init` (0x100443c) to the static's return

The generic copy of `Q791.OpenC.fromK1`: the AD loop, the scan for the last nonempty iovec, the
ciphertext loop (head blocks, gather/bounce/scatter), the last chunk, then `tagSeg` (the tag,
`CRYPTO_memcmp`, either return) to `StaticOut`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.OpenAsm1 Q791.SealAsm2 Q791.GOpen
  Q791.GOpenAsm1

/-- From 0x100443c (`K1`) both runs reach the static's return. -/
theorem fromK1 {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hErr : ErrOk (kernelProgram k) HInv EInv) {env : HeapEnv} {p : ApiArgs}
    {s E : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N : BitVec 64} {PRep : PolyRep}
    (C : CC k HInv EInv env p s E b2 fs K N PRep) {R : BitVec 64}
    (SP : StaticPre HInv EInv env p s E b2 fs K N R) {Q : (Bool → State) → Prop}
    (hcont : ∀ U, StaticOut HInv EInv env p s E b2 fs R U → Reach k s U Q)
    (X : Bool → State) (hX : K1 p s E b2 fs K N PRep X) :
    Reach k s X Q := by
  have hF : ∀ Y, AtF p s E b2 fs K N PRep Y → Reach k s Y Q :=
    fun Y hY => tagSeg hk hErr C SP hcont Y hY
  have hE : ∀ Y, AtE p s E b2 fs K N PRep Y → Reach k s Y Q :=
    fun Y hY => emptySeg hk C _ Y hY hF
  have hZ : ∀ c o Y, AtZ p s E b2 fs K N PRep c o Y → Reach k s Y Q :=
    fun c o Y hY => finSeg hk C _ c o Y hY hF
  refine adSeg hk C _ X hX (fun Y hY => ?_) hE
  refine scanSeg hk C _ Y hY (fun L Z hZL => ?_) hE
  exact firstSeg hk C _ L Z hZL (fun c o U hU => headLoop hk C _ L c o U hU hF hZ) hZ

end Q791.GOpenC
end

section
-- module Solutions.Q806S.Q791.GOpenC
/-!
# q791 `Q791.GOpen.static_c`: the static's C fallback, generic in the wrapper

From the static's entry `E` (`StaticPre`, `0x100429c`): the static's prologue
(`Q791.GOpenAsm1.gprologueX`), the checks and the dispatch to the C path (`branchC`: more than one
iovec or more than one AD chunk), the key load (`Q791.GOpenAsm1.gen_key`), the Poly1305 key from
`CRYPTO_chacha_20` with the key at `K` and the nonce at `N` (`keyC`, the bytes read at `E`),
`CRYPTO_poly1305_init`, the AD loop, the ciphertext loop, `calc_tag_post`, `CRYPTO_memcmp` (its
condition is `StaticPre.ok`), and either return to `R` (`StaticOut`). The generic copy of
`Q791.OpenC.open_c_chacha`, at any frame size `fs`, key and nonce pointers `K`, `N` and return
address `R` allowed by `StaticPre`.

`CRYPTO_chacha_20`'s contract (`ChachaOk.chacha20`) asks of the key and the nonce only that they
be readable and outside the stack below the callee's `sp` (the key in the wrapper's frame, as for
XChaCha20, is above the static's frame); its output clause needs them disjoint from the output,
which holds for the Poly1305 key block in the static's frame (`StaticPre.kn`: the key and nonce lie
in the wrapper's frame or outside the method's write set).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GOpenC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GOpen Q791.OpenAsm1 Q791.GOpenAsm1
open Q791.OpenErr (RA ne_ra)

set_option maxHeartbeats 4000000 in
theorem static_c {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s T : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (K N R : BitVec 64)
    (htag : p.tag.2 = p.tagLen) (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hmany : ¬ (p.iov.length ≤ 1 ∧ p.adv.length ≤ 1)) :
    StaticSlice k HInv EInv env p s T b2 fs K N R := by
  intro C Q hcont
  have hF := fun b => OpenErr.api_facts hH (C.api b) (C.glue b)
  have fs120 := C.fs120
  have fsle := C.fsle
  have hlo := C.lo
  have h48 := C.h48
  unfold glueStackNeed at hlo
  have hspn : ∀ b, (s b).sp.toNat = b2.toNat + fs := fun b => by
    rw [C.spS b, toNat_add_of _ _ (by omega)]
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← C.spS b] at ha
    obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := hF b
    exact h7 a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htl16, hreg7, h30⟩ := hF false
  have H : AHyp p s T b2 fs := ⟨C.spS, C.ra, C.al, by omega, fs120, fsle, h48, C.envOk,
    fun b a ha => ⟨(hstk b a ha).1, (hstk b a ha).2.1⟩,
    fun b a ha => (gw_facts hH (C.api b) ha).2.2, C.lowS, C.lowT, C.mem, C.os, C.tp⟩
  have hc : 1 < p.iov.length ∨ 1 < p.adv.length := by omega
  obtain ⟨PRep, hP⟩ := ChachaPolyCt.exists_polyOk k hk
  have X : CC k HInv EInv env p s T b2 fs K N PRep := ⟨H, hH, C.api, C.glue, h30, hreg7,
    fun b a ha => (hstk b a ha).2.2, C.ok, C.kn, C.kb, htag, hsmall, htl16, hc, hP⟩
  have hiovb := obuf_bound (C.api false) (oall_of_arrays oiov_arr)
  have hadvb := obuf_bound (C.api false) (oall_of_arrays oad_arr)
  -- the static's prologue
  refine gprologueX s T p.stackLo b2 p.tagLen Q C.good C.il C.pc C.sp C.ra C.al (by omega)
    (by omega) (fun b => by rw [hspn b]; omega)
    (fun b a ha => (C.mem b).isRw (H.stk b a ha).1) (fun a ha => (H.stk false a ha).2) C.a16
    (fun V hm => ?_)
  have hmemV : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := fun b =>
    giov_facts (C.api b) (C.glue b) (by
      rw [C.spS b]
      exact (C.mem b).trans (wrote_mono (hm.m0.fr.mem b) (fun a ha => H.sub ha)))
  have hsa : ∀ b (o : Nat), o + 8 ≤ fs - 96 →
      (V b).mem.read64 (b2 + BitVec.ofNat 64 (96 + o)) =
        (T b).mem.read64 (b2 + BitVec.ofNat 64 (96 + o)) := by
    intro b o ho
    refine read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) x)
      (fun x hx => (hm.m0.fr.mem b).rd x hx) _ (fun i hi => ?_)
    rw [nfk]
    unfold stackBelow
    rw [H.e96, toNat_add_of _ _ (by omega)]
    omega
  -- the checks and the dispatch
  refine branchC p s T b2 fs Q V H hm C.x1 C.x2 C.x4 C.x5 (fun b => by rw [C.x6 b, htag])
    (fun b => by have := hsa b 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact C.a0 b)
    (fun b => by rw [hsa b 8 (by omega)]; exact C.a8 b)
    (by omega) hc (by simp at hiovb; omega) (by simp at hadvb; omega) hmemV hsmall
    (fun W hK => ?_)
  -- the key load
  obtain ⟨hGW, hwW⟩ := gen_key H hm hK
  have ho120 : ∀ b, (W b).mem.read64 (sp3 b2 + BitVec.ofNat 64 120) = p.tag.1 := fun b => by
    rw [hK.mem b]; exact read64_write64_same _ _ _
  have hx0 : ∀ b, (W b).regs.read 0#5 = K := fun b => by
    rw [hK.regs b 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm.x0 b]
    exact C.x0 b
  have hx3 : ∀ b, (W b).regs.read 3#5 = N := fun b => by
    rw [hK.regs b 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm.x3 b]
    exact C.x3 b
  have hx1 : ∀ b, (W b).regs.read 1#5 = p.iovAt := fun b => by
    rw [hK.regs b 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm.m0.x1 b]
    exact C.x1 b
  have hx2 : ∀ b, (W b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hK.regs b 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hm.m0.x2 b]
    exact C.x2 b
  exact keyC hk X _ W hGW hwW hK.pc ho120 hx0 hx1 hx2 hx3 hK.x19 hK.x20
    (fun Y hY => fromK1 hk hErr X C hcont Y hY)

/-- M14 at `ae = .xchacha` from the two generic static slices (`Q791.GOpen.glueOpen_xchacha` with
its stubs replaced by `Q791.GOpenAsm1.static_asm1` and `static_c`). -/
theorem glueOpen_xchacha_q806s_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) :
    CtCallOut (kernelProgram k) (glueOpenAddr .xchacha)
    (fun p s => ApiPre HInv EInv env p (glueOpenShape p) s ∧ p.ae = .xchacha ∧ GluePre p s ∧
      glueOpenOk p s.mem = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueOpenShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueOpenShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok) :=
  Q791.XOpen.glueOpen_xchacha_of_q806s hk hH hErr env
    (fun p s T b2 fs K N R h1 h2 h3 h4 =>
      Q791.GOpenAsm1.static_asm1_q806s hk hH hErr env p s T b2 fs K N R h1 h2 h3 h4)
    (fun p s T b2 fs K N R h1 h2 h3 => static_c hk hH hErr env p s T b2 fs K N R h1 h2 h3)

end Q791.GOpenC
end

theorem solution : type_of% @Q791.GOpenC.glueOpen_xchacha_q806s_oai := @Q791.GOpenC.glueOpen_xchacha_q806s_oai
