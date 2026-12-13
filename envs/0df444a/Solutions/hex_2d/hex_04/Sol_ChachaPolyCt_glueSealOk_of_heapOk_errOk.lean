-- Prove2me | solution 1 for ChachaPolyCt.glueSealOk_of_heapOk_errOk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:25.076522+00:00
-- url     : https://prove2.me/submissions/c32b136f-c82b-4ee1-9f72-f5d5148ff9e0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_3f.hex_1b.Def_Q806S000
import Theorems.hex_34.hex_d8.Thm_ChachaPolyCt_hchachaOk
import Theorems.hex_07.hex_35.Thm_Q789_ctCallOut_of_nruns_q806s
import Theorems.hex_e8.hex_20.Thm_Q791_Assemble_nruns_of_reach_q806s
import Theorems.hex_f3.hex_75.Thm_Q791_Assemble_pair_facts_q806s
import Theorems.hex_25.hex_c4.Thm_Q791_GSeal_Asm1_gseal_asm1N_q806s
import Theorems.hex_65.hex_45.Thm_Q791_GSeal_Asm2_gseal_asm2N_q806s
import Theorems.hex_dd.hex_b0.Thm_Q791_GSealC_gseal_cN_q806s
import Theorems.hex_1b.hex_06.Thm_Q791_SealAsm1_seal_asm1_chacha_q806s
import Theorems.hex_8d.hex_00.Thm_Q791_SealAsm2_seal_asm2_chacha_q806s
import Theorems.hex_b2.hex_2b.Thm_Q791_SealC_seal_c_chacha_q806s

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
-- module Solutions.Q806S.Q789.SealErr
/-!
# q789: `seal_err_chacha`, the loop-free error paths of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue`), take the same branch on
the public `max_out_tag_len < tag_len` or `nonce_len ≠ 12` (`branches`), call `ERR_put_error`
(`reach_call` with `ErrOk.put`), and return through both epilogues (`epilogue`). The stop state's
obligations come from `apiPost_put` and the two `LowEq`s.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem returnSites_seal : returnSites (glueSealAddr .chacha) = [0x1005660#64] := by
  decide +kernel

theorem returnSites_put_mem : (0x1003c24#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

theorem slots_congr {s : State} {b2 : BitVec 64} {tl : Nat} {m m' : Memory}
    (h : Slots s b2 tl m) (hb : b2.toNat + 144 < 2 ^ 64)
    (hm : ∀ a, InRange b2 144 a → m'.read8 a = m.read8 a) : Slots s b2 tl m' := by
  have r : ∀ o : Nat, o + 8 ≤ 144 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 144) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88, h112, h128, h136⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88,
    (r 112 (by omega)).trans h112, (r 128 (by omega)).trans h128, (r 136 (by omega)).trans h136⟩

/-- What the proof uses of `ApiPre`/`GluePre` for the seal method, in one state. -/
theorem api_facts {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s)
    (hG : GluePre p s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 4#5 = BitVec.ofNat 64 p.tag.2 ∧
    s.regs.read 7#5 = BitVec.ofNat 64 p.nonce.2 ∧ p.tag.2 ≤ 2 ^ 48 ∧ p.nonce.2 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 24576 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
    (∀ a, stackBelow p.stackLo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) ∧
    (∀ i, i < 16 → IsReadable s.mem (s.sp + BitVec.ofNat 64 i)) ∧
    IsRw s.mem (p.q + 0x238#64) ∧ ¬ env.others (p.q + 0x238#64) ∧
    (s.mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
    (∀ i : BitVec 5, i.toNat < 8 → ¬ p.sec.regs i) ∧ ¬ p.sec.regs 30 := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, hargs, hbnd, -, -, -, -, -, -, -, -, -, -, hstkarg, hsecreg,
    h30, hstkok, hstkoth⟩ := hA
  obtain ⟨hobj, htl, htl16, -⟩ := hG
  have a0 := hargs.1 0 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a4 := hargs.1 4 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a7 := hargs.1 7 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have btag := hbnd p.tag (by simp [glueSealShape, Shape.all])
  have bnon := hbnd p.nonce (by simp [glueSealShape, Shape.all])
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
  refine ⟨by simpa [glueSealShape] using a0, by simpa [glueSealShape, len64] using a4,
    by simpa [glueSealShape, len64] using a7, by simp at btag; omega, by simp at bnon; omega,
    hstkok.1, hstkok.2.1, fun a ha => ⟨(hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstkoth a ha⟩,
    fun i hi => (hstkarg _ ?_).2, hr.1, hr.2.1, ?_, htl16, fun i hi => hsecreg i (by
      simp [glueSealShape]; omega) (by simp [glueSealShape]), h30⟩
  · show InRange s.sp (8 * ((glueSealShape p).args.length - 8)) _
    simp only [glueSealShape, List.length_cons, List.length_nil]
    have := hstkok.2.1
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  · simpa [ctxTagLenOff] using htl

set_option maxHeartbeats 1000000 in
theorem seal_err_chacha' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, SealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hbad : p.tag.2 < p.tagLen ∨ p.nonce.2 ≠ 12) :
    Reach k s s (SealErrQ HInv EInv env p s) := by
  have hE : ∀ b, EnvOk (s b) := fun b => (hpre b).1
  have hdit : ∀ b, (s b).dit = true := fun b => (hpre b).2.1
  have hra : ∀ b, (s b).regs.read 30 = 0x1005660#64 := by
    intro b
    have h := (hpre b).2.2.2.1
    rw [returnSites_seal] at h
    simpa using h
  have hA : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b) := fun b => (hpre b).2.2.2.2.1
  have hae : p.ae = .chacha := (hpre false).2.2.2.2.2.1
  have hF := fun b => api_facts hH (hA b) (hpre b).2.2.2.2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 144#64 := ⟨_, rfl⟩
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 144 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact lsp.symm.trans e
  have hb2n : b2.toNat + 144 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  have hal : b2.toNat % 16 = 0 := by
    have := (hpre false).2.2.1; omega
  have hlo2 : p.stackLo.toNat + 24432 ≤ b2.toNat := by omega
  have h48 : b2.toNat + 144 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, hdit b⟩
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha
  have hqo := (hF false).2.2.2.2.2.2.2.2.2.2.1
  refine prologue s p.stackLo b2 p.q p.tagLen _ hg hil (fun b => hpc b) hsp hra hal hlo2 h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    (fun b i hi => by
      have := (hF b).2.2.2.2.2.2.2.2.1 i hi
      rwa [hsp b, nfk] at this)
    (fun b => (hF b).1) (fun b => (hF b).2.2.2.2.2.2.2.2.2.1)
    (fun ha => hqo (hstk false _ ha).2.2) (fun b => (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun V hm => ?_)
  refine branches s p.stackLo b2 p.tagLen p.tag.2 p.nonce.2 _ V hm hra (fun b => (hF b).2.1)
    (fun b => (hF b).2.2.1) (by have := (hF false).2.2.2.1; omega)
    (by have := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by have := (hF false).2.2.2.2.1; omega) hbad (fun U reason line hU => ?_)
  -- the call to `ERR_put_error`
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  have sp3n : (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := f3
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.fr.sp b, hsp b, toNat_add_of _ _ h48]; omega
  have hq1 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hU.fr.mem b).perm a, (hU.fr.mem b).vm a,
      (hU.fr.mem b).rd a (fun h => ha (Or.inl (by rw [hsp b]; exact h)))⟩,
     fun a _ => ⟨(hU.fr.mem b).perm a, (hU.fr.mem b).vm a⟩, hU.fr.os b, hU.fr.tp b⟩
  have hreg8 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsec' : ∀ b a, (secP p (b2 + BitVec.ofNat 64 144)).mem a →
      p.sec.mem a ∨ GW p (glueSealShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secP p (b2 + BitVec.ofNat 64 144)).regs i := by
    rintro i hi (h | h)
    · exact hreg8 i (by omega) h
    · omega
  have h30' : ¬ (secP p (b2 + BitVec.ofNat 64 144)).regs 30 := by
    rintro (h | h)
    · exact h30 h
    · exact absurd h.2 (by decide)
  refine reach_call (hErr.put env)
    (putArgs p (secP p (b2 + BitVec.ofNat 64 144)) 30 (reason % 2 ^ 32))
    hU.pc (fun b => (hU.fr.st b).trans (hrun b)) hU.fr.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.fr.st b, hrun b] at h; cases h
    · rw [hU.fr.st b, hrun b] at h; cases h
  · refine ⟨(hU.fr.mem b).envOk (fun a h => (hstk b a h).2.1) (hU.fr.tp b) (hE b),
      (hU.fr.dit b).trans (hdit b), ?_, ?_, errCallPre_of hH hErr (hA b) rfl (hq1 b) (hspU' b) ?_
      (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide), Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hU.fr.sp b]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_put_mem
    · rw [hU.fr.sp b]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hU.x0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hU.x2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hU.fr.sp, hU.fr.sp], by rw [hU.pc, hU.pc],
      by rw [hU.fr.tp, hU.fr.tp]; exact ltp, by rw [hU.fr.fpsr, hU.fr.fpsr]; exact lfpsr,
      by rw [hU.fr.dit, hU.fr.dit]; exact ldit, by rw [hU.fr.excl, hU.fr.excl]; exact lexcl,
      by rw [hU.fr.st, hU.fr.st]; exact lst, by rw [hU.fr.os, hU.fr.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 4 ∨ (5 ≤ i.toNat ∧ i.toNat ≤ 18) ∨
          (19 ≤ i.toNat ∧ i.toNat ≤ 28) ∨ i.toNat = 29 ∨ i.toNat = 30 ∨
          i.toNat = 31) with h | h | h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hU.x0, hU.x0]
        · rw [hU.x1, hU.x1]
        · rw [hU.x2, hU.x2]
        · rw [hU.x3, hU.x3]
        · rw [hU.x4, hU.x4]
      · exact absurd (Or.inr h) hi
      · by_cases h25 : i = 25#5
        · subst h25; rw [hU.fr.x25, hU.fr.x25]
        · rw [hU.fr.keep false i h.1 h.2 h25, hU.fr.keep true i h.1 h.2 h25]
          exact lreg i hs
      · have : i = 29#5 := by bv_omega
        subst this; rw [hU.fr.x29, hU.fr.x29]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hU.x30, hU.x30]
      · have : i = 31#5 := by bv_omega
        subst this; rw [hU.fr.x31, hU.fr.x31]; exact lreg _ hs
    · rw [hU.fr.vregs, hU.fr.vregs]; exact lvlo i hi
    · rw [hU.fr.vregs, hU.fr.vregs]; exact lvhi i hi
    · rw [(hU.fr.mem false).perm, (hU.fr.mem true).perm]; exact lperm a
    · rw [(hU.fr.mem false).vm, (hU.fr.mem true).vm]; exact lvm a
    · rw [(hU.fr.mem false).rd a (fun h => ha (Or.inr h)), (hU.fr.mem true).rd a (fun h => ha (Or.inr h))]
      exact lmem a (fun h => ha (Or.inl h))
  · intro b
    rw [hU.fr.sp b, hsp b, toNat_add_of _ _ h48]; omega
  -- after the put: the two epilogues
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (hA false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (hA false).1).2
  have notfp : ∀ b a, InRange b2 144 a → ¬ HeapCallFp env p.L p.stackLo (U b)
      (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := by
      unfold InRange at ha; unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    obtain ⟨-, hni, hoth⟩ := hstk b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; rw [hU.fr.sp b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  refine epilogue s T p.stackLo b2 p.tagLen _
    (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1, hU.fr.dit b, hdit b]⟩)
    (fun b => by rw [(habi b).2.1]; exact hU.x30 b) (fun b => by rw [(habi b).2.2.1]; exact hU.fr.sp b)
    (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hU.fr.x29 b)
    (fun b => slots_congr (hU.fr.slot b) h48 (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2))
    (fun b a ha => isRw_congr ((hpost b).1.2.2.1 a (Or.inl (hstk b a ha).2.2))
      ((hU.fr.mem b).isRw (hstk b a ha).1)) hsp (fun b => hra b) hal hlo2 h48 (fun S' hFin => ?_)
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hilT b
  have hq2 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (T b) (S' b) := fun b =>
    ⟨fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl⟩,
      hFin.os b, hFin.tp b⟩
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hFin.st b).trans (habi b).1, hFin.pc b, by rw [hFin.sp b],
      fun i h1 h2 => hFin.hi b i h1 (by omega),
      fun i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2, hU.fr.vregs b]⟩
  have hAP := fun b => apiPost_put hH hErr (hA b) (hq1 b) (hspU' b) (hpost b) (hpT b).1 (hq2 b)
    (hret b)
  have hok : glueSealOk p = false := by
    unfold glueSealOk; rw [hae]
    rcases hbad with h | h
    · simp [Nat.not_le.mpr h]
    · simp [nonceLen, h]
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine ⟨hilS, (N, errPush p.Q (errPack 30 (reason % 2 ^ 32))), ?_, fun b => ⟨(hAP b).2.2,
    by rw [hFin.dit b, (hpT b).2.1, hU.fr.dit b], (hAP b).1, (hAP b).2.1 (hpre b).2.2.2.2.2.2.1,
    ?_, fun h => by rw [hok] at h; cases h⟩⟩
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
          rintro ((h | h) | h)
          · exact hs h
          · exact absurd h.2 (by decide)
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

theorem pc_back : (0x1003bd0#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff4#64 : BitVec 64)
    = 0x1003bd0#64 := by decide

/-- The loop, by induction on the number `m` of entries left. -/
theorem sum_loop_aux {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64]) :
    ∀ (m d : Nat) (S : Bool → State), d + m = lens.length → 0 < m → Good S →
    (∀ b, (S b).pc = 0x1003bd0#64) →
    (∀ b, (S b).regs.read 8#5 = BitVec.ofNat 64 (lens.take d).sum) →
    (∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * m)) →
    (∀ b, (S b).regs.read 10#5 = at_ + BitVec.ofNat 64 (24 * d + 16)) →
    (∀ b j (h : j < lens.length), (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h)) →
    (∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1003be0#64 }) Q) →
    Reach k s₀ S Q := by
  intro m
  induction m with
  | zero => intro d S _ h; omega
  | succ m ih =>
  intro d S hdm _ hg hpc hx8 hx9 hx10 hmem hcont
  have hd : d < lens.length := by omega
  have hne : ∀ b (pc : BitVec 64),
      pc ∈ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64] → pc ≠ (s₀ b).regs.read 30 :=
    fun b pc hm h => hra b (h ▸ hm)
  -- ldr x11, [x10], #24
  refine step 0x1003bd0#64 11216 (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 10#5) 0x18#64))
    [.memRead (at_ + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (lens[d]'hd)),
      pc := 0x1003bd0#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) hg hpc (fun b => hne b _ (by simp))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hx10 b]; exact (hmem b d hd).1), hx10 b,
      (hmem b d hd).2, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hg b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hx10 b]) (hmem b d hd).1
  -- subs x9, x9, #0x18
  refine stepA 0x1003bd4#64 11220 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl) (fun b => hne b _ (by simp))
    (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x8, x11, x8
  refine stepA 0x1003bd8#64 11224 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 11#5 + t.regs.read 8#5),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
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
    refine stepA 0x1003bdc#64 11228 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_neg (by decide)]
    refine hcont _ _ (fun b i h8 h9 h10 h11 => ?_) (fun b => ?_)
    · dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]
    · dsimp only
      rw [rd_same, r89, e8 b, show d + 1 = lens.length by omega, List.take_length]
  · refine stepA 0x1003bdc#64 11228 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_pos (decide_eq_true hm)]
    refine ih (d + 1) _ (by omega) (by omega) hg (fun b => pc_back) (fun b => ?_) (fun b => ?_)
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

/-- The loop summing the iovec lengths: from 0x1003bd0 with `x8 = 0`, `x9 = 24 n`,
`x10 = at + 16` (n ≥ 1 entries whose length words, at `at + 24 j + 16`, are readable and hold
`lens`), both runs reach 0x1003be0 with `x8` the sum, memory and all other state unchanged except
`x9`, `x10`, `x11` and the flags. -/
theorem sum_loop {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64])
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x1003bd0#64)
    (hx8 : ∀ b, (S b).regs.read 8#5 = 0#64)
    (hx9 : ∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * lens.length))
    (hx10 : ∀ b, (S b).regs.read 10#5 = at_ + BitVec.ofNat 64 16)
    (hmem : ∀ b j (h : j < lens.length),
      (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hcont : ∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1003be0#64 }) Q) :
    Reach k s₀ S Q :=
  sum_loop_aux at_ lens hlen hra lens.length 0 S (by omega) hpos hg hpc
    (fun b => by rw [hx8 b]; rfl) hx9 (fun b => by rw [hx10 b]) hmem hcont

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


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
theorem branches2 {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (tl tg : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : Mid02 s lo b2 tl V)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hx4 : ∀ b, (s b).regs.read 4#5 = BitVec.ofNat 64 tg)
    (hx7 : ∀ b, (s b).regs.read 7#5 = BitVec.ofNat 64 12)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64) (hok : tl ≤ tg)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 144) a → IsRw (s b).mem a)
    (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 144 < 2 ^ 64)
    (at_ : BitVec 64) (lens : List Nat)
    (hx1 : ∀ b, (s b).regs.read 1#5 = at_)
    (hx2 : ∀ b, (s b).regs.read 2#5 = BitVec.ofNat 64 lens.length)
    (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hmem : ∀ b j (h : j < lens.length),
      (V b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hcont : ∀ U : Bool → State, AtPut2 s lo b2 tl U → Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd,
      pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) hm.m0.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.m0.x4 b, hx4 b, hm.m0.fr.x25 b, hm.m0.pc b]
    try rfl
  have hc : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd
      = true := by
    simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htg,
      Nat.mod_eq_of_lt htl]
    exact decide_eq_true hok
  -- b.cs taken
  refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [if_pos hc]
  -- cmp x7, #12
  refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.m0.x7 b, hx7 b]
  -- b.ne not taken
  refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  have rw' : ∀ b (o n : Nat), o + n ≤ 144 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.m0.fr.mem b).rwN (rwN_frame lo b2 144 o n h hlo h48 (hstk b))
  refine stepLdp 0x1003bb8#64 11192 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96))
    (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96 + 8#64))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => rfl) (fun b => rfl) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show ((V b).regs.read 29#5 + 0x60#64, none) = _
    rw [hm.m0.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- cbz x2 (not taken)
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 lens.length := fun b => by
    rw [hm.x2 b, hx2 b]
  have hn0 : BitVec.ofNat 64 lens.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (show lens.length < 2 ^ 64 by omega)] at this
    change lens.length = 0 at this
    omega
  refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · refine exec_cbz_nz _ _ _ rfl ?_
    show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
    exact hn0
  -- add x9, x2, x2, lsl #1
  refine stepA 0x1003bc0#64 11200 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
  -- mov x8, xzr
  refine stepA 0x1003bc4#64 11204 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movx0 _ _ rfl) ?_
  -- add x10, x1, #0x10
  refine stepA 0x1003bc8#64 11208 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 1#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 1#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- lsl x9, x9, #3
  refine stepA 0x1003bcc#64 11212 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
    (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
  -- the loop
  refine sum_loop at_ lens hlen hpos (fun b => by rw [hra b]; decide)
    (fun b => hm.m0.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) hmem
    (fun R ps hR h8 => ?_)
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx2V b, times24 _ hlen]
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hm.x1 b, hx1 b]
    rfl
  -- registers after the loop, against `V`
  have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
      i ≠ 20#5 → (R b).read i = (V b).regs.read i := by
    intro b i h8 h9 h10 h11 h19 h20
    rw [hR b i h8 h9 h10 h11]
    dsimp only
    simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
      rd_ne _ _ _ _ h20]
  have fr := hm.m0.fr
  refine tail2 s lo b2 tl Q _ lens hra hsum hbig (fun b => rfl) (fun b => h8 b)
    ⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
    fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
    fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_, ?_,
    fun b => fr.mem b, fun b => fr.slot b, ?_⟩ hcont
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    show (R b).read i = _
    rw [hRV b i (n 8#5 (by decide)) (n 9#5 (by decide)) (n 10#5 (by decide)) (n 11#5 (by decide))
      (n 19#5 (by decide)) (n 20#5 (by decide))]
    exact fr.keep b i (by omega) h2 h3
  · intro b
    show (R b).read 25#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x25 b
  · intro b
    show (R b).read 29#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x29 b
  · intro b
    show (R b).read 31#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x31 b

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

variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}

theorem iov_args {s : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s) :
    s.regs.read 1#5 = p.iovAt ∧
      s.regs.read 2#5 = BitVec.ofNat 64 (p.iov.map fun v => v.2.2).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a1 := hargs.1 1 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a2 := hargs.1 2 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  refine ⟨by simpa [glueSealShape] using a1, ?_⟩
  simpa [glueSealShape, len64] using a2

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueSealShape, Shape.all, vecArrays])
  simpa using this

theorem iov_len {s : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s) :
    24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by
  have := iov_bound hA
  simp only [List.length_map]
  omega

theorem iov_pos (hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum) :
    0 < (p.iov.map fun v => v.2.2).length := by
  rcases h : (p.iov.map fun v => v.2.2) with _ | ⟨x, l⟩
  · rw [h] at hbig; simp [callLimit] at hbig
  · have := congrArg List.length h
    simp only [List.length_map, List.length_cons] at this
    simp only [List.length_map]
    omega

theorem iov_sum {s : State} (hG : GluePre p s) : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by
  have h := hG.2.2.2.2.2.1
  unfold sizesValid sizeMax at h
  have := of_decide_eq_true h
  omega

/-- The iovec length words, read from the states after the prologue. -/
theorem iov_facts_V {s V : Bool → State} {b2 : BitVec 64} {tl : Nat}
    (hA : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b)) (hG : ∀ b, GluePre p (s b))
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144) (hm : Mid02 s p.stackLo b2 tl V) :
    ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro b j hj
  have hb := iov_bound (hA b)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA b
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).all := by
    simp [glueSealShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).ins ++ (glueSealShape p).arrays := by
    simp [glueSealShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  have w := hm.m0.fr.mem b
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) x)
      (fun x hx => w.rd x hx) _ (fun i hi => by rw [← hsp b]; exact (hall _ hmemb _ (inb i hi)).2.1)]
    have e := ((hG b).2.2.2.1 j hjl).2.2
    rw [← readLe_read64] at e
    have hlt := ((s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 1000000 in
theorem seal_err2_chacha' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .chacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, SealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (htag : p.tagLen ≤ p.tag.2) (hnonce : p.nonce.2 = 12)
    (hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum) :
    Reach k s s (SealErrQ HInv EInv env p s) := by
  have hE : ∀ b, EnvOk (s b) := fun b => (hpre b).1
  have hdit : ∀ b, (s b).dit = true := fun b => (hpre b).2.1
  have hra : ∀ b, (s b).regs.read 30 = 0x1005660#64 := by
    intro b
    have h := (hpre b).2.2.2.1
    rw [returnSites_seal] at h
    simpa using h
  have hA : ∀ b, ApiPre HInv EInv env p (glueSealShape p) (s b) := fun b => (hpre b).2.2.2.2.1
  have hae : p.ae = .chacha := (hpre false).2.2.2.2.2.1
  have hF := fun b => api_facts hH (hA b) (hpre b).2.2.2.2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 144#64 := ⟨_, rfl⟩
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 144 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 144 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact lsp.symm.trans e
  have hb2n : b2.toNat + 144 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  have hal : b2.toNat % 16 = 0 := by
    have := (hpre false).2.2.1; omega
  have hlo2 : p.stackLo.toNat + 24432 ≤ b2.toNat := by omega
  have h48 : b2.toNat + 144 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, hdit b⟩
  have hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a →
      IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
    intro b a ha; rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha
  have hqo := (hF false).2.2.2.2.2.2.2.2.2.2.1
  refine prologue2 s p.stackLo b2 p.q p.tagLen _ hg hil (fun b => hpc b) hsp hra hal hlo2 h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    (fun b i hi => by
      have := (hF b).2.2.2.2.2.2.2.2.1 i hi
      rwa [hsp b, nfk] at this)
    (fun b => (hF b).1) (fun b => (hF b).2.2.2.2.2.2.2.2.2.1)
    (fun ha => hqo (hstk false _ ha).2.2) (fun b => (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun V hm => ?_)
  have hmemV := iov_facts_V hA (fun b => (hpre b).2.2.2.2.2.2) hsp hm
  refine branches2 s p.stackLo b2 p.tagLen p.tag.2 _ V hm hra (fun b => (hF b).2.1)
    (fun b => by rw [(hF b).2.2.1, hnonce]) (by have := (hF false).2.2.2.1; omega)
    (by have := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1; omega) htag
    (fun b a ha => (hstk b a ha).1) (by omega) h48 p.iovAt (p.iov.map fun v => v.2.2)
    (fun b => (iov_args (hA b)).1) (fun b => (iov_args (hA b)).2) (iov_len (hA false))
    (iov_pos hbig) (fun b j hj => hmemV b j hj) (iov_sum (hpre false).2.2.2.2.2.2) hbig
    (fun U hU => ?_)
  -- the call to `ERR_put_error`
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  have sp3n : (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := f3
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.fr.sp b, hsp b, toNat_add_of _ _ h48]; omega
  have hq1 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hU.fr.mem b).perm a, (hU.fr.mem b).vm a,
      (hU.fr.mem b).rd a (fun h => ha (Or.inl (by rw [hsp b]; exact h)))⟩,
     fun a _ => ⟨(hU.fr.mem b).perm a, (hU.fr.mem b).vm a⟩, hU.fr.os b, hU.fr.tp b⟩
  have hreg8 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsec' : ∀ b a, (secP2 p (b2 + BitVec.ofNat 64 144)).mem a →
      p.sec.mem a ∨ GW p (glueSealShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secP2 p (b2 + BitVec.ofNat 64 144)).regs i := by
    rintro i hi (h | h)
    · exact hreg8 i (by omega) h
    · omega
  have h30' : ¬ (secP2 p (b2 + BitVec.ofNat 64 144)).regs 30 := by
    rintro (h | h)
    · exact h30 h
    · exact absurd h.2 (by decide)
  refine reach_call (hErr.put env)
    (putArgs p (secP2 p (b2 + BitVec.ofNat 64 144)) 30 (117 % 2 ^ 32))
    hU.pc (fun b => (hU.fr.st b).trans (hrun b)) hU.fr.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.fr.st b, hrun b] at h; cases h
    · rw [hU.fr.st b, hrun b] at h; cases h
  · refine ⟨(hU.fr.mem b).envOk (fun a h => (hstk b a h).2.1) (hU.fr.tp b) (hE b),
      (hU.fr.dit b).trans (hdit b), ?_, ?_, errCallPre_of hH hErr (hA b) rfl (hq1 b) (hspU' b) ?_
      (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide), Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hU.fr.sp b]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_put_mem
    · rw [hU.fr.sp b]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hU.x0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hU.x2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      try rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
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
      · exact absurd (Or.inr h) hi
      · by_cases h25 : i = 25#5
        · subst h25; rw [hU.fr.x25, hU.fr.x25]
        · rw [hU.fr.keep false i h.1 h.2 h25, hU.fr.keep true i h.1 h.2 h25]
          exact lreg i hs
      · have : i = 29#5 := by bv_omega
        subst this; rw [hU.fr.x29, hU.fr.x29]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hU.x30, hU.x30]
      · have : i = 31#5 := by bv_omega
        subst this; rw [hU.fr.x31, hU.fr.x31]; exact lreg _ hs
    · rw [hU.fr.vregs, hU.fr.vregs]; exact lvlo i hi
    · rw [hU.fr.vregs, hU.fr.vregs]; exact lvhi i hi
    · rw [(hU.fr.mem false).perm, (hU.fr.mem true).perm]; exact lperm a
    · rw [(hU.fr.mem false).vm, (hU.fr.mem true).vm]; exact lvm a
    · rw [(hU.fr.mem false).rd a (fun h => ha (Or.inr h)), (hU.fr.mem true).rd a (fun h => ha (Or.inr h))]
      exact lmem a (fun h => ha (Or.inl h))
  · intro b
    rw [hU.fr.sp b, hsp b, toNat_add_of _ _ h48]; omega
  -- after the put: the two epilogues
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (hA false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (hA false).1).2
  have notfp : ∀ b a, InRange b2 144 a → ¬ HeapCallFp env p.L p.stackLo (U b)
      (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 144) a := by
      unfold InRange at ha; unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    obtain ⟨-, hni, hoth⟩ := hstk b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; rw [hU.fr.sp b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  refine epilogue s T p.stackLo b2 p.tagLen _
    (fun b => ⟨code_of_loaded (hilT b), (habi b).1, by rw [(hpT b).2.1, hU.fr.dit b, hdit b]⟩)
    (fun b => by rw [(habi b).2.1]; exact hU.x30 b) (fun b => by rw [(habi b).2.2.1]; exact hU.fr.sp b)
    (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hU.fr.x29 b)
    (fun b => slots_congr (hU.fr.slot b) h48 (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2))
    (fun b a ha => isRw_congr ((hpost b).1.2.2.1 a (Or.inl (hstk b a ha).2.2))
      ((hU.fr.mem b).isRw (hstk b a ha).1)) hsp (fun b => hra b) hal hlo2 h48 (fun S' hFin => ?_)
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hilT b
  have hq2 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (T b) (S' b) := fun b =>
    ⟨fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hFin.mem b]; exact ⟨rfl, rfl⟩,
      hFin.os b, hFin.tp b⟩
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hFin.st b).trans (habi b).1, hFin.pc b, by rw [hFin.sp b],
      fun i h1 h2 => hFin.hi b i h1 (by omega),
      fun i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2, hU.fr.vregs b]⟩
  have hAP := fun b => apiPost_put hH hErr (hA b) (hq1 b) (hspU' b) (hpost b) (hpT b).1 (hq2 b)
    (hret b)
  have hok : glueSealOk p = false := by
    unfold glueSealOk; rw [hae]
    simp [Nat.not_lt.mpr hbig]
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine ⟨hilS, (N, errPush p.Q (errPack 30 (117 % 2 ^ 32))), ?_, fun b => ⟨(hAP b).2.2,
    by rw [hFin.dit b, (hpT b).2.1, hU.fr.dit b], (hAP b).1, (hAP b).2.1 (hpre b).2.2.2.2.2.2.1,
    ?_, fun h => by rw [hok] at h; cases h⟩⟩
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
          rintro ((h | h) | h)
          · exact hs h
          · exact absurd h.2 (by decide)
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

end Q789.SealErr2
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

end Q791.OpenErr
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

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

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

theorem r64w32 (m : Memory) (base : BitVec 64) (v : BitVec 32) (o o' : Nat)
    (h : o + 8 ≤ o' ∨ o' + 4 ≤ o) (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write32 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write32_apart _ _ _ _ (apart_nat base o 8 o' 4 h (by omega) (by omega))

/-! ## Conditions -/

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

theorem all_of_ins {x : Buf} (hx : x ∈ (glueSealShape p).ins) : x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem buf_bound (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) : x.1.toNat + x.2 ≤ 2 ^ 48 :=
  hA.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem buf_ns (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    ¬ stackBelow p.stackLo s0.sp a :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx a ha).2.1

theorem buf_rd (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).ins) {a : BitVec 64} (ha : InBuf x a) : IsReadable s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem inBuf_add {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem args_regs (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.regs.read 3#5 = p.tag.1 ∧ s0.regs.read 5#5 = p.cell ∧ s0.regs.read 6#5 = p.nonce.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a3 := hargs.1 3 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a5 := hargs.1 5 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a6 := hargs.1 6 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  exact ⟨by simpa [glueSealShape] using a3, by simpa [glueSealShape] using a5,
    by simpa [glueSealShape] using a6⟩

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hlt := (m.read64 a).isLt
  rw [readLe_read64, h] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem stack_args (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.mem.read64 (s0.sp + BitVec.ofNat 64 0) = p.advAt ∧
      s0.mem.read64 (s0.sp + BitVec.ofNat 64 8) = BitVec.ofNat 64 p.adv.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a0 := hargs.2 0 (by simp [glueSealShape])
  have a1 := hargs.2 1 (by simp [glueSealShape])
  simp only [glueSealShape, len64] at a0 a1
  refine ⟨?_, ?_⟩
  · rw [read64_of_readLe a0]; simp
  · rw [read64_of_readLe a1]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp

theorem nonce_in : p.nonce ∈ (glueSealShape p).ins := by
  simp [glueSealShape]

end

end Q791.SealAsm1
end

section
-- module Solutions.Q806S.Q791.Assemble
/-!
# q791: the ChaCha20 methods' `CtCallOut`s (M13/M14 at `ae = .chacha`)

`Q789.ctCallOut_of_nruns` gives two admissible entry states `s₁ s₂`; the pair
`S b = cond b s₂ s₁` meets every slice's hypotheses, and a case split on public conditions of `p`
picks the slice. Its `Reach k S S Q` (the `sp` side condition being trivial) gives the runs.
-/

open Arm64 ChachaPolyCt

namespace Q791.Assemble

theorem glueSeal_chacha {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) :
    CtCallOut (kernelProgram k) (glueSealAddr .chacha)
    (fun p s => ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = .chacha ∧ GluePre p s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueSealShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueSealShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt (glueSealOk p) ∧
      (glueSealOk p = true → readLe s.mem p.cell 8 = p.tagLen)) := by
  refine Q789.ctCallOut_of_nruns_q806s k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ :=
    pair_facts_q806s (Pre := Q789.SealPre HInv EInv env p) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach_q806s
  by_cases hbad : p.tag.2 < p.tagLen ∨ p.nonce.2 ≠ 12
  · exact Q789.SealErr.seal_err_chacha' hk hH hErr env p _ hpc hrun hil hns hpre hlow hbad
  have htag : p.tagLen ≤ p.tag.2 := by omega
  have hnonce : p.nonce.2 = 12 := by omega
  by_cases hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum
  · exact Q789.SealErr2.seal_err2_chacha' hk hH hErr env p _ hpc hrun hil hns hpre hlow htag
      hnonce hbig
  have hsmall : (p.iov.map fun v => v.2.2).sum < callLimit := Nat.lt_of_not_le hbig
  by_cases h1 : p.iov.length ≤ 1 ∧ p.adv.length ≤ 1
  · exact Q791.SealAsm1.seal_asm1_chacha_q806s hk hH hErr env p _ hpc hrun hil hns hpre hlow htag
      hnonce hsmall h1.1 h1.2
  by_cases h2 : p.iov.length = 2 ∧ p.adv.length ≤ 1
  · exact Q791.SealAsm2.seal_asm2_chacha_q806s hk hH hErr env p _ hpc hrun hil hns hpre hlow htag
      hnonce hsmall h2.1 h2.2
  exact Q791.SealC.seal_c_chacha_q806s hk hH hErr env p _ hpc hrun hil hns hpre hlow htag hnonce
    hsmall (by omega)

end Q791.Assemble
end

section
-- module Solutions.Q806S.Q791.GSealBase
/-!
# q791 generic seal framework: the static `chacha20_poly1305_sealv` from its own entry

Both seal methods (`aead_chacha20_poly1305_sealv` at 0x1003b04 and
`aead_xchacha20_poly1305_sealv` at 0x1004878) call the same static `chacha20_poly1305_sealv`
(0x1003b64). The ChaCha20 slices are written from the ChaCha20 method's entry; here the static's
paths are stated ONCE from the static's entry `T`, generic in the caller's frame:

* `s` — the method's entry pair (kept for `ApiPre`, `GW`, the secrets and the final `apiSecOut`);
* `T` — the static's entry pair (pc 0x1003b64), `b2` its frame base (`(T b).sp = b2 + 96`),
  `fs` the distance from `b2` to the method's entry `sp` (144 for ChaCha20, 272 for XChaCha20);
* `K` (`x0`), `N` (`x6`), `nl` (`x7`): the key pointer, the nonce pointer and the nonce length
  the static is given; `R` (`x30`): its return address.

`StaticPre` is what holds at `T`; `StaticOut … ok w V` is what holds at the static's return `R`
(continuation-passing: a static path proves `Reach k s T Q` from
`∀ w V, StaticOut … ok w V → Reach k s V Q`). `StaticOut` carries the method's final obligations
in a form independent of the wrapper's epilogue: `post` gives `ApiPost`/`ObjKept`/`EnvKept` for any
state that agrees with `V` in memory, OS state and thread pointer and returns from the method
(`AbiReturn`), `low` the low equivalence at the method's output secrets with `x1`–`x30` secret
(the wrapper restores `x19`–`x30` from its frame), `top` the wrapper's frame `[T.sp, s.sp)`
untouched.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}
  {prog : Program}

theorem StaticPre.h48 (G : StaticPre HInv EInv env p s T b2 fs K N R nl) :
    b2.toNat + fs ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, -⟩ :=
    G.api false
  have h1 := hstkok.2.1
  have e := G.sp0 false
  have := G.fs2
  have hb : b2.toNat + fs < 2 ^ 64 ∨ 2 ^ 64 ≤ b2.toNat + fs := by omega
  rcases hb with hb | hb
  · rw [e, toNat_add_of _ _ hb] at h1; exact h1
  · exfalso
    have := G.lo
    have : (s false).sp.toNat = (b2.toNat + fs) % 2 ^ 64 := by
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := fs) (by omega)]
    have := b2.isLt
    have := hstkok.1
    simp only [glueSealShape, glueStackNeed] at this
    omega

theorem StaticPre.spn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (s b).sp.toNat = b2.toNat + fs := by
  have := G.h48; rw [G.sp0 b, toNat_add_of _ _ (by omega)]

theorem StaticPre.tspn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (T b).sp.toNat = b2.toNat + 96 := by
  have := G.h48; have := G.fs1; rw [G.sp b, toNat_add_of _ _ (by omega)]

/-- The stack below the method's entry `sp`, at the static's entry: writable, off the image, in
`others`. -/
theorem StaticPre.stk (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) {a : BitVec 64}
    (ha : stackBelow p.stackLo (s b).sp a) :
    IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, hstk⟩ :=
    G.api b
  exact ⟨(G.mem b).isRw (hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstk a ha⟩

/-- The static's own region (below its entry `sp`) lies in the method's. -/
theorem StaticPre.below (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    stackBelow p.stackLo (s b).sp a := by
  have := G.h48; have := G.fs1
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)] at ha
  rw [G.spn b]; omega

/-- `Quiet` from the method's entry to a state written only below the static's entry `sp`. -/
theorem StaticPre.quiet (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) {X : State}
    (hw : Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (T b).mem X.mem)
    (hos : X.os = (T b).os) (htp : X.tpidrEl0 = (T b).tpidrEl0) :
    Quiet (GW p (glueSealShape p) (s b)) (s b) X :=
  ⟨fun a ha => ⟨(hw.perm a).trans ((G.mem b).perm a), (hw.vm a).trans ((G.mem b).vm a),
      (hw.rd a (fun h => ha (Or.inl (G.below b h)))).trans ((G.mem b).rd a (fun h => ha (Or.inl h)))⟩,
    fun a _ => ⟨(hw.perm a).trans ((G.mem b).perm a), (hw.vm a).trans ((G.mem b).vm a)⟩,
    hos.trans (G.os b), htp.trans (G.tp b)⟩

theorem StaticPre.envOkAt (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) {X : State}
    (hw : Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 96)) (T b).mem X.mem)
    (htp : X.tpidrEl0 = (T b).tpidrEl0) : EnvOk X :=
  envOk_of (G.envOk b) (htp.trans (G.tp b)) (fun _ _ h => hw.isRw ((G.mem b).isRw h))
    (fun a ha => (hw.rd a (fun h => (G.stk b (G.below b h)).2.1 (inImage_of_inVmlock ha))).trans
      ((G.mem b).rd a (fun h => (G.stk b h).2.1 (inImage_of_inVmlock ha))))

end

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.GSealErrPre
/-!
# q791 generic seal: the static's prologue and its first two checks, from the static's entry

```
0x1003b64  stp  x29, x30, [sp, #-96]!
0x1003b68  sub  x9, sp, #0x360
0x1003b6c  stp  x28, x27, [sp, #16]
0x1003b70  mov  x29, sp
0x1003b74  stp  x26, x25 / x24, x23 / x22, x21 / x20, x19 at sp + 32 .. 80
0x1003b84  and  sp, x9, #~0x3f
0x1003b88  ldr  x25, [x29, #112]          (the tag length, the third stack argument)
0x1003b8c  cmp  x4, x25; b.cs 0x1003bb0    (max_out_tag_len < tag_len: put(103, 124))
0x1003bb0  cmp  x7, #12; b.ne 0x1003c08    (nonce_len ≠ 12: put(121, 128))
```

A copy of `Q789.SealErr.prologue`'s second half and of `Q789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

theorem gslots_congr {T : State} {b2 : BitVec 64} {m m' : Memory}
    (h : GSlots T b2 m) (hb : b2.toNat + 96 < 2 ^ 64)
    (hm : ∀ a, InRange b2 96 a → m'.read8 a = m.read8 a) : GSlots T b2 m' := by
  have r : ∀ o : Nat, o + 8 ≤ 96 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 96) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gprologue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good T) (hil : ∀ b, ImageLoaded (T b))
    (hpc : ∀ b, (T b).pc = 0x1003b64#64) (hsp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → ¬ InImage a)
    (h112 : ∀ b, RwN (T b).mem (b2 + BitVec.ofNat 64 112) 8)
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
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have w3 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (T b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => by
      show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hsp b]; exact al 96 rfl (by omega))
    (fun b => by rw [e0]; exact rw' b 0 8 (by omega))
    (fun b => by rw [e0, nf8]; exact rw' b 8 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((T b).regs.read 29#5) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 ((T b).regs.read 30#5) (ins 8 (by omega)) (rw' b 8 8 (by omega))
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
    (b2 + BitVec.ofNat 64 16) (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((T b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((T b).regs.read 27#5) (ins (16 + 8) (by omega))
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
    (b2 + BitVec.ofNat 64 32) (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((T b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((T b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((T b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((T b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((T b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((T b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((T b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((T b).regs.read 19#5) (ins (80 + 8) (by omega))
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
      have := hspo b; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (h112 b))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64]
    exact htl b
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i hi
    have n : ∀ j : BitVec 5, 7 < j.toNat → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 25#5 (by decide), n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.GSealErrBr
/-!
# q791 generic seal: the static's first two checks (tag buffer, nonce length) to `ERR_put_error`

A copy of `Q789.SealErr.branches` from `GMid0` (relative to the static's entry `T`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 300000 in
theorem gbranches {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl tg nl : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : GMid0 T lo b2 tl V)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hx4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 tg)
    (hx7 : ∀ b, (T b).regs.read 7#5 = BitVec.ofNat 64 nl)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64) (hnl : nl < 2 ^ 64) (hbad : tg < tl ∨ nl ≠ 12)
    (hcont : ∀ (U : Bool → State) (reason line : Nat), GAtPut T lo b2 tl reason line U →
      Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd, pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.lo8 b 4#5 (by decide), hx4 b, hm.fr.x25 b, hm.pc b]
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
    · rw [exec_cmpi _ _ _ rfl, hm.lo8 b 7#5 (by decide), hx7 b]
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
      have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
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
      have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
        rintro j hj rfl; omega
      simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
        n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
      exact hm.fr.keep b i h1 h2 h3
    all_goals intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · exact hm.fr.x25 b
    · exact hm.fr.x29 b
    · exact hm.fr.x31 b
    all_goals simp only [BitVec.reduceAdd, BitVec.reduceSetWidth]

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.GSealErrPost
/-!
# q791 generic seal: `ERR_put_error` and the static's epilogue, to `StaticOut`

```
0x1003c20  bl   ERR_put_error
0x1003c24  mov  w0, wzr
0x1003c28  mov  sp, x29
0x1003c2c  ldp  x20, x19 / x22, x21 / x24, x23 / x26, x25 / x28, x27 at sp + 80 .. 16
0x1003c40  ldp  x29, x30, [sp], #96
0x1003c44  ret
```

`gput_out`: from the call `bl ERR_put_error` on any of the static's error paths (`GAtPut`), the
put in lockstep (`reach_call` with `ErrOk.put`), the static's epilogue (`gepilogue`), and the
`StaticOut` at its return with verdict `false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's epilogue after `ERR_put_error` returned (0x1003c24 → `ret`). -/
theorem gepilogue {k : State → State} (s T P : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgP : Good P) (hpcP : ∀ b, (P b).pc = 0x1003c24#64)
    (hx29 : ∀ b, (P b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T b) b2 (P b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (P b).mem a)
    (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hcont : ∀ V, GFin T P V → Reach k s V Q) :
    Reach k s P Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (P b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 96 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [toNat_add_of _ _ (by omega)]; have := hspo b; omega
  -- mov w0, wzr
  refine stepA 0x1003c24#64 11300 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP hpcP (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP (fun b => by show (P b).pc + 4#64 = _; rw [hpcP b]; rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP
    (fun b => by show (P b).pc + 4#64 + 4#64 = _; rw [hpcP b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun b => (hspT b).symm, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

set_option maxHeartbeats 2000000 in
/-- From the call `bl ERR_put_error` on a static error path to the static's return. -/
theorem gput_out {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s T : Bool → State} {b2 : BitVec 64} {fs : Nat}
    {K N R : BitVec 64} {nl : Nat} (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    (reason line : Nat) (U : Bool → State)
    (hU : GAtPut T p.stackLo b2 p.tagLen reason line U) (Q : (Bool → State) → Prop)
    (hcont : ∀ w V, StaticOut HInv EInv env p s T false w V → Reach k s V Q) :
    Reach k s U Q := by
  have h48 := G.h48
  have hfs1 := G.fs1
  have hfs2 := G.fs2
  have hlo2 := G.lo
  have hal := G.al
  have hspn := G.spn
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  have sp3n : (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := f3
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.fr.sp b, hspn b]; omega
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hU.fr.sp b, hspn b]; omega
  have hq1 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (s b) (U b) := fun b =>
    G.quiet b (hU.fr.mem b) (hU.fr.os b) (hU.fr.tp b)
  have hF := fun b => api_facts hH (G.api b) (G.glue b)
  have hreg8 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsec' : ∀ b a, (putSec p (s false).sp).mem a →
      p.sec.mem a ∨ GW p (glueSealShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [G.sp0 b, ← G.sp0 false]; exact h))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (putSec p (s false).sp).regs i := by
    rintro i hi (h | h)
    · exact hreg8 i (by omega) h
    · omega
  have h30' : ¬ (putSec p (s false).sp).regs 30 := by
    rintro (h | h)
    · exact h30 h
    · exact absurd h.2 (by decide)
  have hrun : ∀ b, (U b).status = .Running := fun b => (hU.fr.st b).trans (G.good b).2.1
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    G.low
  refine reach_call (hErr.put env)
    (putArgs p (putSec p (s false).sp) 30 (reason % 2 ^ 32))
    hU.pc hrun hU.fr.il ?_ (fun b => ?_) ?_ hspU
    (fun b w s' h => h.1.1.1) (fun P N hcs hilP hlP hpP => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hrun b] at h; cases h
    · rw [hrun b] at h; cases h
  · refine ⟨G.envOkAt b (hU.fr.mem b) (hU.fr.tp b), (hU.fr.dit b).trans (G.good b).2.2, ?_, ?_,
      errCallPre_of hH hErr (G.api b) rfl (hq1 b) (hspU' b) ?_ (hsec' b) h30' 30 _, ?_, ?_,
      (show (30 : Nat) < 2 ^ 32 by decide), Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hU.fr.sp b]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_put_mem
    · rw [hU.fr.sp b]; unfold errStackNeed; omega
    · rw [show (U b).regs.read 0 = (U b).regs.read 0#5 from rfl, hU.x0 b]; rfl
    · rw [show (U b).regs.read 2 = (U b).regs.read 2#5 from rfl, hU.x2 b]
      apply BitVec.eq_of_toNat_eq
      simp only [putArgs, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]
  · -- low equivalence at the call
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hU.fr.sp, hU.fr.sp], by rw [hU.pc, hU.pc],
      by rw [hU.fr.tp, hU.fr.tp]; exact ltp, by rw [hU.fr.fpsr, hU.fr.fpsr]; exact lfpsr,
      by rw [hU.fr.dit, hU.fr.dit]; exact ldit, by rw [hU.fr.excl, hU.fr.excl]; exact lexcl,
      by rw [hU.fr.st, hU.fr.st]; exact lst, by rw [hU.fr.os, hU.fr.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      have hT : ¬ (staticSec p (s false).sp).regs i := by
        rintro (h | h)
        · exact hs h
        · exact hi (Or.inr ⟨by omega, by omega⟩)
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
      · exact absurd (Or.inr h) hi
      · by_cases h25 : i = 25#5
        · subst h25; rw [hU.fr.x25, hU.fr.x25]
        · rw [hU.fr.keep false i h.1 h.2 h25, hU.fr.keep true i h.1 h.2 h25]
          exact lreg i hT
      · have : i = 29#5 := by bv_omega
        subst this; rw [hU.fr.x29, hU.fr.x29]
      · have : i = 30#5 := by bv_omega
        subst this; rw [hU.x30, hU.x30]
      · have : i = 31#5 := by bv_omega
        subst this; rw [hU.fr.x31, hU.fr.x31]; exact lreg _ hT
    · rw [hU.fr.vregs, hU.fr.vregs]; exact lvlo i hi
    · rw [(hU.fr.mem false).perm, (hU.fr.mem true).perm]; exact lperm a
    · rw [(hU.fr.mem false).vm, (hU.fr.mem true).vm]; exact lvm a
    · have nb : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a :=
        fun h => ha (Or.inr (G.below false h))
      rw [(hU.fr.mem false).rd a nb, (hU.fr.mem true).rd a nb]
      exact lmem a ha
  -- after the put: the static's epilogue
  have hpost := fun b => (hpP b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (G.api false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (G.api false).1).2
  have notfp : ∀ b a, (U b).sp.toNat ≤ a.toNat → a.toNat < (s b).sp.toNat →
      ¬ HeapCallFp env p.L p.stackLo (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a h1 h2
    have hst : stackBelow p.stackLo (s b).sp a := ⟨by rw [hU.fr.sp b] at h1; omega, h2⟩
    obtain ⟨-, hni, hoth⟩ := G.stk b hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  have frm : ∀ b a, InRange b2 96 a → (U b).sp.toNat ≤ a.toNat ∧ a.toNat < (s b).sp.toNat := by
    intro b a ha
    unfold InRange at ha
    rw [hU.fr.sp b, hspn b]; omega
  refine gepilogue s T P p.stackLo b2 _
    (fun b => ⟨code_of_loaded (hilP b), (habi b).1, by
      rw [(hpP b).2.1, hU.fr.dit b]; exact (G.good b).2.2⟩)
    (fun b => by rw [(habi b).2.1]; exact hU.x30 b)
    (fun b => by rw [(habi b).2.2.2.1 29#5 (by decide) (by decide)]; exact hU.fr.x29 b)
    (fun b => gslots_congr (hU.fr.slot b) (by omega)
      (fun a ha => ((hpost b).1.2.1 a (notfp b a (frm b a ha).1 (frm b a ha).2)).2.2))
    (fun b a ha => isRw_congr ((hpost b).1.2.2.1 a (Or.inl (G.stk b (G.below b ha)).2.2))
      ((hU.fr.mem b).isRw (G.stk b (G.below b ha)).1)) G.sp
    (fun b => by rw [hspn b]; omega) G.ra hal (by omega) (by omega) (fun V hFin => ?_)
  have hilV : ∀ b, ImageLoaded (V b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hilP b
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlP
  refine hcont (N, errPush p.Q (errPack 30 (reason % 2 ^ 32))) V
    ⟨fun b => ⟨code_of_loaded (hilV b), (hFin.st b).trans (habi b).1, by
      rw [hFin.dit b, (hpP b).2.1, hU.fr.dit b]; exact (G.good b).2.2⟩,
    hilV, hFin.pc, hFin.sp, hFin.hi, fun b => by rw [hFin.x0 b]; rfl,
    fun b i h1 h2 => by rw [hFin.vregs b, (habi b).2.2.2.2 i h1 h2, hU.fr.vregs b],
    ?_, ?_, ?_, fun h => absurd h (by decide)⟩
  · -- low equivalence at the static's return
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact lsp,
      by rw [hFin.pc, hFin.pc, G.x30, G.x30], by rw [hFin.tp, hFin.tp]; exact ttp,
      by rw [hFin.fpsr, hFin.fpsr]; exact tfpsr, by rw [hFin.dit, hFin.dit]; exact tdit,
      by rw [hFin.excl, hFin.excl]; exact texcl, by rw [hFin.st, hFin.st]; exact tst,
      by rw [hFin.os, hFin.os]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [hFin.x0, hFin.x0]
      have h31 : i = 31#5 := by
        have : ¬ (1 ≤ i.toNat ∧ i.toNat ≤ 30) := fun h => hi (Or.inr h)
        have : i.toNat ≠ 0 := fun h => h0 (by bv_omega)
        bv_omega
      subst h31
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
      rintro (((h | h) | h))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl h)))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U false).sp a := h
        unfold stackBelow at h' ⊢
        have := hspU' false
        omega
  · -- the wrapper's frame is untouched
    intro b a h1 h2
    have hU1 : (U b).sp.toNat ≤ a.toNat := by
      rw [G.tspn b] at h1; rw [hU.fr.sp b]; omega
    have nb : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
      unfold stackBelow; rw [toNat_add_of _ _ (by omega)]; rw [G.tspn b] at h1; omega
    have hf := (hpost b).1.2.1 a (notfp b a hU1 h2)
    rw [hFin.mem b]
    exact ⟨hf.2.2.trans ((hU.fr.mem b).rd a nb), hf.1.trans ((hU.fr.mem b).perm a),
      hf.2.1.trans ((hU.fr.mem b).vm a)⟩
  · -- the method's postcondition, for any return state agreeing with `V`
    intro b X hXm hXo hXt hret
    have hq2 : Quiet (GW p (glueSealShape p) (s b)) (P b) X :=
      ⟨fun a _ => by rw [hXm, hFin.mem b]; exact ⟨rfl, rfl, rfl⟩,
        fun a _ => by rw [hXm, hFin.mem b]; exact ⟨rfl, rfl⟩,
        by rw [hXo, hFin.os b], by rw [hXt, hFin.tp b]⟩
    have hAP := apiPost_put hH hErr (G.api b) (hq1 b) (hspU' b) (hpost b) (hpP b).1 hq2 hret
    exact ⟨hAP.1, hAP.2.1 (G.glue b).1, hAP.2.2⟩

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.GSealErr
/-!
# q791 generic seal: the static's first two error paths, from its entry to its return

`gseal_err_tag`: from `StaticPre` at the static's entry, when `max_out_tag_len < tag_len` or
`nonce_len ≠ 12` (the latter never happens for XChaCha20, whose wrapper passes 12), both runs run
the static's prologue (`gprologue`), take the same branch (`gbranches`), call `ERR_put_error` and
return through the static's epilogue (`gput_out`), reaching `StaticOut … false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- Bytes of the caller's frame between the static's frame and the method's entry `sp` are
writable at the static's entry. -/
theorem StaticPre.rwTop (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    (o n : Nat) (h : o + n ≤ fs) : RwN (T b).mem (b2 + BitVec.ofNat 64 o) n := by
  have := G.h48; have := G.lo
  exact rwN_frame p.stackLo b2 fs o n h (by omega) (by omega)
    (fun a ha => (G.stk b (by rw [G.sp0 b]; exact ha)).1)

theorem StaticPre.rwLow (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    IsRw (T b).mem a := (G.stk b (G.below b ha)).1

theorem StaticPre.offImage (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : ¬ InImage a :=
  (G.stk false (G.below false ha)).2.1

end

set_option maxHeartbeats 1000000 in
theorem gseal_err_tag {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s T : Bool → State} {b2 : BitVec 64} {fs : Nat}
    {K N R : BitVec 64} {nl : Nat} (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    (hbad : p.tag.2 < p.tagLen ∨ nl ≠ 12) (Q : (Bool → State) → Prop)
    (hcont : ∀ w V, StaticOut HInv EInv env p s T false w V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := G.h48
  have hfs1 := G.fs1
  have hlo2 := G.lo
  have hF := api_facts hH (G.api false) (G.glue false)
  refine gprologue s T p.stackLo b2 p.tagLen Q G.good G.il G.pc G.sp G.ra G.al (by omega)
    (by omega) (fun b => by rw [G.spn b]; omega) (fun b a ha => G.rwLow b ha)
    (fun a ha => G.offImage ha) (fun b => G.rwTop b 112 8 (by omega)) G.a16 (fun V hm => ?_)
  refine gbranches s T p.stackLo b2 p.tagLen p.tag.2 nl Q V hm G.ra G.x4 G.x7
    (by have := hF.2.2.2.1; omega) (by have := hF.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by have := G.nlb; omega) hbad (fun U reason line hU => ?_)
  exact gput_out hH hErr G reason line U hU Q hcont

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.GSealAsm1Tail
/-!
# q791 generic seal, assembly-kernel path: the tag copy, `*out_tag_len`, the static's epilogue
(0x10041d4 → `ret` 0x1003c44)

Generic copy of `SealAsm1Tail` (`fin0`, `tailSeg`), and `gepilogue1`: `GSeal.gepilogue` from
0x1003c28 (no `mov w0, wzr`), keeping `x0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's epilogue from 0x1003c28 to `ret`, keeping `x0`. -/
theorem gepilogue1 {k : State → State} (s T P : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgP : Good P) (hpcP : ∀ b, (P b).pc = 0x1003c28#64)
    (hx29 : ∀ b, (P b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T b) b2 (P b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (P b).mem a)
    (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hcont : ∀ V, GFin1 T P V → Reach k s V Q) :
    Reach k s P Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (P b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 96 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [toNat_add_of _ _ (by omega)]; have := hspo b; omega
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP hpcP (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP
    (fun b => by show (P b).pc + 4#64 = _; rw [hpcP b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun b => (hspT b).symm, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q806S.Q791.GSealErr2
/-!
# q791 generic seal: the "too large" error path, from the static's entry to its return

A copy of `Q789.SealErr2.branches2`/`tail2` from `GMid0` (relative to the static's entry `T`):
both checks of `gseal_err_tag` pass, `ldp x19, x20, [x29, #96]`, the iovec length loop
(`Q789.SealErr2.sum_loop`, reused), `cmp x8, #0x3fffffffc0; b.cc` not taken, and
`ERR_put_error(30, 0, 117, file, 140)`; then `gput_out`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.GSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
/-- From 0x1003be0 (after the loop, `x8` the sum, at least `2^38 - 64`) to `bl ERR_put_error`. -/
theorem gtail2 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop) (W : Bool → State) (lens : List Nat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hpcT : ∀ b, (W b).pc = 0x1003be0#64)
    (h8 : ∀ b, (W b).regs.read 8#5 = BitVec.ofNat 64 lens.sum)
    (fr : GFr T lo b2 tl W)
    (hcont : ∀ U : Bool → State, GAtPut T lo b2 tl 117 140 U → Reach k s U Q) :
    Reach k s W Q := by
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


attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 1000000 in
theorem gbranches2 {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl tg : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (hm : GMid0 T lo b2 tl V)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hx4 : ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 tg)
    (hx7 : ∀ b, (T b).regs.read 7#5 = BitVec.ofNat 64 12)
    (htg : tg < 2 ^ 64) (htl : tl < 2 ^ 64) (hok : tl ≤ tg)
    (hrwT : ∀ b (o n : Nat), o + n ≤ 120 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n)
    (at_ : BitVec 64) (lens : List Nat)
    (hx1 : ∀ b, (T b).regs.read 1#5 = at_)
    (hx2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 lens.length)
    (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hmem : ∀ b j (h : j < lens.length),
      (V b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hsum : lens.sum < 2 ^ 64) (hbig : callLimit ≤ lens.sum)
    (hcont : ∀ U : Bool → State, GAtPut T lo b2 tl 117 140 U → Reach k s U Q) :
    Reach k s V Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd,
      pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.lo8 b 4#5 (by decide), hx4 b, hm.fr.x25 b, hm.pc b]
    try rfl
  have hc : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 tg) (~~~(BitVec.ofNat 64 tl)) true).snd
      = true := by
    simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htg,
      Nat.mod_eq_of_lt htl]
    exact decide_eq_true hok
  -- b.cs taken
  refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [if_pos hc]
  -- cmp x7, #12
  refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.lo8 b 7#5 (by decide), hx7 b]
  -- b.ne not taken
  refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  have rw' : ∀ b (o n : Nat), o + n ≤ 120 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN (hrwT b o n h)
  refine stepLdp 0x1003bb8#64 11192 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96))
    (fun b => (V b).mem.read64 (b2 + BitVec.ofNat 64 96 + 8#64))
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => rfl) (fun b => rfl) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show ((V b).regs.read 29#5 + 0x60#64, none) = _
    rw [hm.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- cbz x2 (not taken)
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 lens.length := fun b => by
    rw [hm.lo8 b 2#5 (by decide), hx2 b]
  have hn0 : BitVec.ofNat 64 lens.length ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (show lens.length < 2 ^ 64 by omega)] at this
    change lens.length = 0 at this
    omega
  refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · refine exec_cbz_nz _ _ _ rfl ?_
    show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
    exact hn0
  -- add x9, x2, x2, lsl #1
  refine stepA 0x1003bc0#64 11200 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
  -- mov x8, xzr
  refine stepA 0x1003bc4#64 11204 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movx0 _ _ rfl) ?_
  -- add x10, x1, #0x10
  refine stepA 0x1003bc8#64 11208 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 1#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 1#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- lsl x9, x9, #3
  refine stepA 0x1003bcc#64 11212 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
    (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
  -- the loop
  refine sum_loop at_ lens hlen hpos (fun b => by rw [hra b]; decide)
    (fun b => hm.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) hmem
    (fun R ps hR h8 => ?_)
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx2V b, times24 _ hlen]
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hm.lo8 b 1#5 (by decide), hx1 b]
    rfl
  -- registers after the loop, against `V`
  have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
      i ≠ 20#5 → (R b).read i = (V b).regs.read i := by
    intro b i h8 h9 h10 h11 h19 h20
    rw [hR b i h8 h9 h10 h11]
    dsimp only
    simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
      rd_ne _ _ _ _ h20]
  have fr := hm.fr
  refine gtail2 s T lo b2 tl Q _ lens hra hsum hbig (fun b => rfl) (fun b => h8 b)
    ⟨fun b => fr.good b, fun b => fr.il b, fun b => fr.sp b,
    fun b => fr.st b, fun b => fr.dit b, fun b => fr.tp b, fun b => fr.fpsr b,
    fun b => fr.excl b, fun b => fr.os b, fun b => fr.vregs b, ?_, ?_, ?_,
    fun b => fr.mem b, fun b => fr.slot b, ?_⟩ hcont
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    show (R b).read i = _
    rw [hRV b i (n 8#5 (by decide)) (n 9#5 (by decide)) (n 10#5 (by decide)) (n 11#5 (by decide))
      (n 19#5 (by decide)) (n 20#5 (by decide))]
    exact fr.keep b i (by omega) h2 h3
  · intro b
    show (R b).read 25#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x25 b
  · intro b
    show (R b).read 29#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x29 b
  · intro b
    show (R b).read 31#5 = _
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact fr.x31 b


section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- The iovec length words, read from a state after the static's prologue. -/
theorem StaticPre.iovFacts (G : StaticPre HInv EInv env p s T b2 fs K N R nl) {tl : Nat}
    {V : Bool → State} (hm : GMid0 T p.stackLo b2 tl V) :
    ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro b j hj
  have hA := G.api b
  have hb := iov_bound hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).all := by
    simp [glueSealShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).ins ++ (glueSealShape p).arrays := by
    simp [glueSealShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  have w := (G.mem b).trans (Q791.SealAsm1.Wrote.mono (hm.fr.mem b) (fun a h => G.below b h))
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (s b).sp x)
      (fun x hx => w.rd x hx) _ (fun i hi => (hall _ hmemb _ (inb i hi)).2.1)]
    have e := ((G.glue b).2.2.2.1 j hjl).2.2
    rw [← readLe_read64] at e
    have hlt := ((s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

end

set_option maxHeartbeats 1000000 in
theorem gseal_err2 {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s T : Bool → State} {b2 : BitVec 64} {fs : Nat}
    {K N R : BitVec 64} {nl : Nat} (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    (htag : p.tagLen ≤ p.tag.2) (hnl : nl = 12)
    (hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum) (Q : (Bool → State) → Prop)
    (hcont : ∀ w V, StaticOut HInv EInv env p s T false w V → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := G.h48
  have hfs1 := G.fs1
  have hlo2 := G.lo
  have hF := api_facts hH (G.api false) (G.glue false)
  refine gprologue s T p.stackLo b2 p.tagLen Q G.good G.il G.pc G.sp G.ra G.al (by omega)
    (by omega) (fun b => by rw [G.spn b]; omega) (fun b a ha => G.rwLow b ha)
    (fun a ha => G.offImage ha) (fun b => G.rwTop b 112 8 (by omega)) G.a16 (fun V hm => ?_)
  refine gbranches2 s T p.stackLo b2 p.tagLen p.tag.2 Q V hm G.ra G.x4
    (fun b => by rw [G.x7 b, hnl]) (by have := hF.2.2.2.1; omega)
    (by have := hF.2.2.2.2.2.2.2.2.2.2.2.2.1; omega) htag
    (fun b o n h => G.rwTop b o n (by omega)) p.iovAt (p.iov.map fun v => v.2.2)
    G.x1 (fun b => by rw [G.x2 b, List.length_map]) (iov_len (G.api false))
    (iov_pos hbig) (G.iovFacts hm) (iov_sum (G.glue false)) hbig (fun U hU => ?_)
  exact gput_out hH hErr G 117 140 U hU Q hcont

end Q791.GSeal
end

section
-- module Solutions.Q806S.Q791.XSealPro
/-!
# q791 XChaCha20 seal: the wrapper's prologue and the nonce-length branch

```
0x1004878  sub  sp, sp, #0xb0
0x100487c  cmp  x7, #0x18
0x1004880  stp  x29, x30, [sp, #0x50]
0x1004884  add  x29, sp, #0x50
0x1004888  str  x27, [sp, #0x60]
0x100488c  stp  x26, x25, [sp, #0x70]
0x1004890  stp  x24, x23, [sp, #0x80]
0x1004894  stp  x22, x21, [sp, #0x90]
0x1004898  stp  x20, x19, [sp, #0xa0]
0x100489c  b.ne 0x1004910
0x1004910  nop; adr x3, 0x10002c6; mov w0, #30; mov w1, wzr; mov w2, #121; mov w4, #244
0x1004928  bl   ERR_put_error
```

`b2` is the static's frame base: the method's entry `sp` is `b2 + 272`, the wrapper's `sp` after
`sub sp, sp, #0xb0` is `b2 + 96`, its saved registers lie at `b2 + 176` … `b2 + 272`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr

theorem xwslots_congr {s : State} {b2 : BitVec 64} {m m' : Memory}
    (h : XWSlots s b2 m) (hb : b2.toNat + 272 < 2 ^ 64)
    (hm : ∀ a, InRange (b2 + BitVec.ofNat 64 96) 176 a → m'.read8 a = m.read8 a) :
    XWSlots s b2 m' := by
  have r : ∀ o : Nat, 96 ≤ o → o + 8 ≤ 272 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o h1 h2
    refine read64_congr (P := InRange (b2 + BitVec.ofNat 64 96) 176) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(r 176 (by omega) (by omega)).trans h1, (r 184 (by omega) (by omega)).trans h2,
    (r 192 (by omega) (by omega)).trans h3, (r 208 (by omega) (by omega)).trans h4,
    (r 216 (by omega) (by omega)).trans h5, (r 224 (by omega) (by omega)).trans h6,
    (r 232 (by omega) (by omega)).trans h7, (r 240 (by omega) (by omega)).trans h8,
    (r 248 (by omega) (by omega)).trans h9, (r 256 (by omega) (by omega)).trans h10,
    (r 264 (by omega) (by omega)).trans h11⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem xprologue {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (nl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1004878#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hx7 : ∀ b, (s b).regs.read 7#5 = BitVec.ofNat 64 nl)
    (hcont : ∀ U : Bool → State, XPro s lo b2 nl 0x100489c#64 U → Reach k s U Q) :
    Reach k s s Q := by
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 272 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 272 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 272 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 272)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 272 o 8 h hlo h48
  have al96 : ((b2 + BitVec.ofNat 64 96) &&& 0xf#64 == 0#64) = true :=
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 272 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- sub sp, sp, #0xb0
  refine stepA 0x1004878#64 14456 (.addSubImm .W64 .SUB .sp .sp 0x0b0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x0b0#12).zeroExtend 64 = BitVec.ofNat 64 176 from rfl]
    congr 1; bv_omega
  -- cmp x7, #0x18
  refine stepA 0x100487c#64 14460 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x018#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 nl)
      (~~~((0x018#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl]; dsimp only; rw [hx7 b]
  -- stp x29, x30, [sp, #0x50]
  refine stepStp 0x1004880#64 14464 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x50#64)
    (b2 + BitVec.ofNat 64 176) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b)
    (fun b => by show (s b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 176 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 184 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 176 (by omega))
    (rw' b 176 8 (by omega))).then64 ((s b).regs.read 30#5) (ins 184 (by omega))
    (rw' b 184 8 (by omega))
  -- add x29, sp, #0x50
  refine stepA 0x1004884#64 14468 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x050#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 176), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x050#12).zeroExtend 64 = BitVec.ofNat 64 80 from rfl, nfk]
  -- str x27, [sp, #0x60]
  refine stepStr 0x1004888#64 14472 .X64 (.gpr 27#5) (.Offset .sp 0x60#64)
    (b2 + BitVec.ofNat 64 192) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl) (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 96, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 192 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((s b).regs.read 27#5) (ins 192 (by omega))
    (rw' b 192 8 (by omega))
  -- stp x26, x25, [sp, #0x70]
  refine stepStp 0x100488c#64 14476 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 0x70#64)
    (b2 + BitVec.ofNat 64 208) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 112, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 208 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 216 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).regs.read 26#5) (ins 208 (by omega))
    (rw' b 208 8 (by omega))).then64 ((s b).regs.read 25#5) (ins 216 (by omega))
    (rw' b 216 8 (by omega))
  -- stp x24, x23, [sp, #0x80]
  refine stepStp 0x1004890#64 14480 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x80#64)
    (b2 + BitVec.ofNat 64 224) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 128, none) = _; rw [nfk])
    (fun b => (w3 b).rwN (rw' b 224 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN (rw' b 232 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((s b).regs.read 24#5) (ins 224 (by omega))
    (rw' b 224 8 (by omega))).then64 ((s b).regs.read 23#5) (ins 232 (by omega))
    (rw' b 232 8 (by omega))
  -- stp x22, x21, [sp, #0x90]
  refine stepStp 0x1004894#64 14484 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x90#64)
    (b2 + BitVec.ofNat 64 240) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 144, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 240 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b 248 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 22#5) (ins 240 (by omega))
    (rw' b 240 8 (by omega))).then64 ((s b).regs.read 21#5) (ins 248 (by omega))
    (rw' b 248 8 (by omega))
  -- stp x20, x19, [sp, #0xa0]
  refine stepStp 0x1004898#64 14488 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0xa0#64)
    (b2 + BitVec.ofNat 64 256) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 160, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 256 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b 264 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 20#5) (ins 256 (by omega))
    (rw' b 256 8 (by omega))).then64 ((s b).regs.read 19#5) (ins 264 (by omega))
    (rw' b 264 8 (by omega))
  refine hcont _ ⟨fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hil b) (w6 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun b i hi => rd_ne _ _ _ _ hi, fun b => rd_same _ _ _, fun _ => rfl, w6, fun b => ?_⟩
  constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]

/-- `nl ≠ 24`: the flags of `cmp x7, #0x18` select `b.ne`. -/
theorem ne24_true' (nl : Nat) (hnl : nl < 2 ^ 64) (h : nl ≠ 24) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 nl) (~~~((0x018#12).zeroExtend 64)) true).snd
      = true := by
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
  exact ne_of_lt64 _ _ hnl (by decide) h

theorem eq24_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 24) (~~~((0x018#12).zeroExtend 64)) true).snd
      = false := by
  decide

set_option maxHeartbeats 1000000 in
/-- `nl = 24`: `b.ne` falls through to 0x10048a0. -/
theorem xpro_eq {k : State → State} {s : Bool → State} {lo b2 : BitVec 64}
    {Q : (Bool → State) → Prop} {U : Bool → State} (hU : XPro s lo b2 24 0x100489c#64 U)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hcont : ∀ V : Bool → State, XPro s lo b2 24 0x10048a0#64 V → Reach k s V Q) :
    Reach k s U Q := by
  refine stepA 0x100489c#64 14492 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good hU.pc (fun b => by rw [hra b]; decide) (fun b => ?_) ?_
  · rw [exec_bcond, hU.flags b, eq24_false]; rfl
  exact hcont _ ⟨hU.good, hU.il, fun b => by show (U b).pc + 4#64 = _; rw [hU.pc b]; rfl,
    hU.sp, hU.st, hU.dit, hU.tp, hU.fpsr, hU.excl, hU.os, hU.vregs, hU.regs, hU.x29, hU.flags,
    hU.mem, hU.slot⟩

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealJoin
/-!
# q791 XChaCha20 seal: from the join 0x1004930 to the method's return, and the stop obligations

```
0x1004930  ldp  x20, x19, [sp, #0xa0]
0x1004934  ldr  x27, [sp, #0x60]
0x1004938  ldp  x22, x21, [sp, #0x90]
0x100493c  ldp  x24, x23, [sp, #0x80]
0x1004940  ldp  x26, x25, [sp, #0x70]
0x1004944  ldp  x29, x30, [sp, #0x50]
0x1004948  add  sp, sp, #0xb0
0x100494c  ret
```

Both paths of the method reach 0x1004930 with `w0` set: the static's return (`b 0x1004930` at
0x100490c) and the nonce-length error (`mov w0, wzr` at 0x100492c). `WOut` is what they bring;
`xjoin` runs the epilogue and discharges `Q789.SealErrQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem xepilogue {k : State → State} (s V : Bool → State) (b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgV : Good V) (hpcV : ∀ b, (V b).pc = 0x1004930#64)
    (hspV : ∀ b, (V b).sp = b2 + BitVec.ofNat 64 96)
    (h28 : ∀ b, (V b).regs.read 28#5 = (s b).regs.read 28#5)
    (hsl : ∀ b, XWSlots (s b) b2 (V b).mem)
    (rw' : ∀ b (o : Nat), 176 ≤ o → o + 8 ≤ 272 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) 8)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hQ : ∀ S', XFin s V S' → Q S') :
    Reach k s V Q := by
  have al : ∀ b, ((V b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hspV b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 272 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- ldp x20, x19, [sp, #0xa0]
  refine stepLdp 0x1004930#64 14640 20#5 19#5 (.Offset .sp 0xa0#64) (b2 + BitVec.ofNat 64 256)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV hpcV (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 160, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 256 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 264 (by omega) (by omega))
    (fun b => (hsl b).o256) (fun b => by rw [nf8]; exact (hsl b).o264) ?_
  -- ldr x27, [sp, #0x60]
  refine stepLdrR 0x1004934#64 14644 27#5 (.Offset .sp 0x60#64) (b2 + BitVec.ofNat 64 192)
    (fun b => (s b).regs.read 27#5) rfl rfl (by decide) (by decide) rfl hgV (fun _ => rfl)
    (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 96, none) = _; rw [hspV b, nfk])
    (fun b => canRead_rw (rw' b 192 (by omega) (by omega))) (fun b => (hsl b).o192) ?_
  refine stepLdp 0x1004938#64 14648 22#5 21#5 (.Offset .sp 0x90#64) (b2 + BitVec.ofNat 64 240)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 144, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 240 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 248 (by omega) (by omega))
    (fun b => (hsl b).o240) (fun b => by rw [nf8]; exact (hsl b).o248) ?_
  refine stepLdp 0x100493c#64 14652 24#5 23#5 (.Offset .sp 0x80#64) (b2 + BitVec.ofNat 64 224)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 128, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 224 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 232 (by omega) (by omega))
    (fun b => (hsl b).o224) (fun b => by rw [nf8]; exact (hsl b).o232) ?_
  refine stepLdp 0x1004940#64 14656 26#5 25#5 (.Offset .sp 0x70#64) (b2 + BitVec.ofNat 64 208)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 112, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 208 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 216 (by omega) (by omega))
    (fun b => (hsl b).o208) (fun b => by rw [nf8]; exact (hsl b).o216) ?_
  refine stepLdp 0x1004944#64 14660 29#5 30#5 (.Offset .sp 0x50#64) (b2 + BitVec.ofNat 64 176)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 80, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 176 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 184 (by omega) (by omega))
    (fun b => (hsl b).o176) (fun b => by rw [nf8]; exact (hsl b).o184) ?_
  -- add sp, sp, #0xb0
  refine stepA 0x1004948#64 14664 (.addSubImm .W64 .ADD .sp .sp 0x0b0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 272, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgV (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 272 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [hspV b, show (0x0b0#12).zeroExtend 64 = BitVec.ofNat 64 176 from rfl, nfk]
  -- ret
  refine stepA 0x100494c#64 14668 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgV (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine Reach.done (fun b => Or.inl ⟨(hgV b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte, h28]

set_option maxHeartbeats 1000000 in
/-- From the join to the stop obligations of the XChaCha20 seal method. -/
theorem xjoin {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s V : Bool → State} {b2 : BitVec 64} {ok : Bool} {w : Live × List (BitVec 32)}
    (hV : WOut HInv EInv env p s b2 ok w V)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hdit : ∀ b, (s b).dit = true) (hlow : LowEq p.sec (s false) (s true))
    (hok : ok = glueSealOk p) :
    Reach k s V (SealErrQ HInv EInv env p s) := by
  refine xepilogue s V b2 _ hV.good hV.pc hV.sp hV.x28 hV.slot hV.rw hsp hra hal h48
    (fun S' hF => ?_)
  have hilS : ∀ b, ImageLoaded (S' b) := fun b => by
    unfold ImageLoaded; rw [hF.mem b]; exact hV.il b
  have hret : ∀ b, AbiReturn (s b) (S' b) := fun b =>
    ⟨(hF.st b).trans (hV.good b).2.1, hF.pc b, hF.sp b,
      fun i h1 h2 => hF.hi b i h1 (by omega),
      fun i h1 h2 => by rw [hF.vregs b]; exact hV.v8 b i h1 h2⟩
  have hP := fun b => hV.post b (S' b) (hF.mem b) (hF.os b) (hF.tp b) (hret b)
  obtain ⟨lreg, -, -, -, -, -, -, lsp, -, -, -, -, -, -, -⟩ := hlow
  obtain ⟨vreg, vvlo, -, -, vperm, vvm, vmem, -, -, vtp, vfpsr, vdit, vexcl, vst, vos⟩ := hV.low
  refine ⟨hilS, w, ?_, fun b => ⟨(hP b).2.2, by rw [hF.dit b, (hV.good b).2.2, hdit b], (hP b).1,
    (hP b).2.1, ?_, fun h => by rw [hF.mem b]; exact hV.cell (hok ▸ h) b⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hF.sp, hF.sp]; exact lsp,
      by rw [hF.pc, hF.pc]; exact (hra false).trans (hra true).symm,
      by rw [hF.tp, hF.tp]; exact vtp, by rw [hF.fpsr, hF.fpsr]; exact vfpsr,
      by rw [hF.dit, hF.dit]; exact vdit, by rw [hF.excl, hF.excl]; exact vexcl,
      by rw [hF.st, hF.st]; exact vst, by rw [hF.os, hF.os]; exact vos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [hF.x0, hF.x0, hV.x0, hV.x0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
        with h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [hF.hi false i h.1 h.2, hF.hi true i h.1 h.2]; exact lreg i hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [hF.x31, hF.x31]
        exact vreg _ (by
          rintro (h | h)
          · exact hs h
          · exact absurd h.2 (by decide))
    · rw [hF.vregs, hF.vregs]; exact vvlo i hi
    · rw [hF.mem, hF.mem]; exact vperm a
    · rw [hF.mem, hF.mem]; exact vvm a
    · rw [hF.mem, hF.mem]
      refine vmem a ?_
      rintro (h | h | h | h)
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inl h))
      · exact ha (Or.inr (Or.inr (Or.inl h)))
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, hF.x0 b, hV.x0 b, ← hok]
    cases ok <;> rfl

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealErrN
/-!
# q791 XChaCha20 seal, nonce-length error path (`xseal_err_nonce`)

From the prologue (`xprologue`) the two runs take `b.ne 0x1004910` on the public `nonce_len ≠ 24`,
set up `ERR_put_error(30, 0, 121, file, 244)`, call it at 0x1004928 (`reach_call` with
`ErrOk.put`), set `w0 = 0` at 0x100492c and reach the join 0x1004930 (`WOut`), from which `xjoin`
returns. The verdict `glueSealOk` is false for a nonce that is not 24 bytes long. A copy of
`Q791.XOpenErr.xopen_err_nonce` with the seal frame (176 bytes, `x27` saved) and the join.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

set_option maxHeartbeats 4000000 in
/-- `nl ≠ 24`: `b.ne` to 0x1004910 and the put's arguments. -/
theorem xpro_ne {k : State → State} {s : Bool → State} {lo b2 : BitVec 64} {nl : Nat}
    {Q : (Bool → State) → Prop} {U : Bool → State} (hU : XPro s lo b2 nl 0x100489c#64 U)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64) (hnl : nl < 2 ^ 64) (hbad : nl ≠ 24)
    (hcont : ∀ V : Bool → State, XNPut s lo b2 V → Reach k s V Q) :
    Reach k s U Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  refine stepA 0x100489c#64 14492 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := 0x1004910#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good hU.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond, hU.flags b, ne24_true' nl hnl hbad, if_pos rfl, hU.pc b]; rfl
  refine stepA 0x1004910#64 14608 (.nop)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_nop _) ?_
  refine stepA 0x1004914#64 14612 (.adr false (.gpr 3#5) 0xffffffffffffb9b2#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffb9b2#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_adr _ _ _ rfl) ?_
  refine stepA 0x1004918#64 14616 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x100491c#64 14620 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  refine stepA 0x1004920#64 14624 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x79#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x79#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004924#64 14628 (.moveWide .W32 .MOVZ (.gpr 4#5) 0xf4#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0xf4#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine stepA 0x1004928#64 14632 (.bl 0x610#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x610#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨hU.good, hU.il, hU.sp, hU.st, hU.dit, hU.tp, hU.fpsr, hU.excl, hU.os, hU.vregs,
    ?_, ?_, ?_, hU.mem, hU.slot, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i h1 h2
    have n : ∀ j : BitVec 5, (j.toNat < 5 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    dsimp only
    simp only [rd_write, n 30#5 (by decide), n 4#5 (by decide), n 2#5 (by decide),
      n 1#5 (by decide), n 0#5 (by decide), n 3#5 (by decide), ↓reduceIte]
    exact hU.regs b i (n 29#5 (by decide))
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hU.x29 b
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hU.regs b _ (by decide)
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first | rfl | decide

theorem returnSites_put_xn : (0x100492c#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

theorem returnSites_xseal : returnSites (glueSealAddr .xchacha) = [0x1005660#64] := by
  decide +kernel

theorem ra_xseal {x : BitVec 64} (h : x ∈ returnSites (glueSealAddr .xchacha)) :
    x = 0x1005660#64 := by
  rw [returnSites_xseal] at h
  simpa using h

theorem xhyp {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} (hH : HeapOk prog HInv)
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b)) (hlow : LowEq p.sec (s false) (s true)) :
    XHyp HInv EInv env p s ((s false).sp - 272#64) := by
  have hF := fun b => api_facts hH (hpre b).2.2.2.2.1 (hpre b).2.2.2.2.2.2
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 272#64 := ⟨_, rfl⟩
  rw [← hb2]
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 272 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact hlow.2.2.2.2.2.2.2.1.symm.trans e
  have hb2n : b2.toNat + 272 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  refine ⟨fun b => (hpre b).1, fun b => (hpre b).2.1, fun b => ra_xseal (hpre b).2.2.2.1,
    fun b => (hpre b).2.2.2.2.1, (hpre false).2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2, hsp,
    by have := (hpre false).2.2.1; omega, by omega, by omega, fun b a ha => ?_⟩
  rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha

/-- A nonce that is not 24 bytes long: the XChaCha20 verdict is false. -/
theorem xglueSealOk_false {p : ApiArgs} (hae : p.ae = .xchacha) (hbad : p.nonce.2 ≠ 24) :
    glueSealOk p = false := by
  unfold glueSealOk; rw [hae]; simp [nonceLen, hbad]

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealSet
/-!
# q791 XChaCha20 seal: from the fall-through 0x10048a0 to `bl CRYPTO_hchacha20`

```
0x10048a0  mov  x19, x0
0x10048a4  ldp  x26, x25, [x29, #0x60]     ; the stack arguments (AD array, AD count)
0x10048a8  sub  x0, x29, #0x20             ; the subkey buffer sp + 0x30
0x10048ac  mov  x20, x1
0x10048b0  add  x1, x19, #0x8              ; the context's key
0x10048b4  mov  x21, x2
0x10048b8  mov  x2, x6                     ; the 24-byte nonce
0x10048bc  mov  x22, x5
0x10048c0  mov  x23, x4
0x10048c4  mov  x24, x3
0x10048c8  mov  x27, x6
0x10048cc  bl   CRYPTO_hchacha20
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem exec_subi' (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

set_option maxHeartbeats 4000000 in
theorem xsetup {k : State → State} {s : Bool → State} {lo b2 q : BitVec 64}
    {Q : (Bool → State) → Prop} {U : Bool → State} (hU : XPro s lo b2 24 0x10048a0#64 U)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64) (h48 : b2.toNat + 272 + 16 < 2 ^ 64)
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (272 + i)))
    (hcont : ∀ V : Bool → State, XH s lo b2 q V → Reach k s V Q) :
    Reach k s U Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hU.good
  -- mov x19, x0
  refine stepA 0x10048a0#64 14496 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := 0x10048a4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg hU.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_movr _ _ _ rfl rfl, hU.pc b]; rfl
  -- ldp x26, x25, [x29, #0x60]
  have rd1 : ∀ b (o : Nat), o + 8 ≤ 16 →
      (U b).mem.canRead (b2 + BitVec.ofNat 64 (272 + o)) 8 = true := by
    intro b o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨(hU.mem b).perm _, (hU.mem b).vm _⟩ (hargs b _ (by omega))
  have rv : ∀ b (o : Nat), o + 8 ≤ 16 → (U b).mem.read64 (b2 + BitVec.ofNat 64 (272 + o)) =
      (s b).mem.read64 (b2 + BitVec.ofNat 64 (272 + o)) := by
    intro b o ho
    refine read64_congr (P := fun x => ¬ stackBelow lo (b2 + BitVec.ofNat 64 272) x)
      (fun x hx => (hU.mem b).rd x hx) _ (fun i hi => ?_)
    unfold stackBelow
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  refine stepLdpR 0x10048a4#64 14500 26#5 25#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 272)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    rfl rfl (by decide) (by decide) rfl rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b 8 (by omega)) (fun b => rv b 0 (by omega))
    (fun b => by rw [nf8]; exact rv b 8 (by omega)) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    rw [hU.x29 b]
    show (b2 + BitVec.ofNat 64 176 + BitVec.ofNat 64 96, none) = _
    rw [nfk]
  -- sub x0, x29, #0x20
  refine stepA 0x10048a8#64 14504 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hU.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  refine stepA 0x10048ac#64 14508 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048b0#64 14512 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 19#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA 0x10048b4#64 14516 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048b8#64 14520 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048bc#64 14524 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c0#64 14528 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c4#64 14532 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 24#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c8#64 14536 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 27#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048cc#64 14540 (.bl 0x14c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x14c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  have r : ∀ b (i : BitVec 5), i ≠ 29#5 → (U b).regs.read i = (s b).regs.read i := hU.regs
  refine hcont _ ⟨hg, hU.il, fun _ => rfl, hU.sp, hU.st, hU.dit, hU.tp, hU.fpsr, hU.excl, hU.os,
    hU.vregs, hU.mem, hU.slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first
    | rfl
    | exact r b _ (by decide)
    | exact (r b _ (by decide)).trans (hq0 b)
    | (rw [r b _ (by decide), hq0 b]; rfl)
    | exact hU.x29 b

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealHC
/-!
# q791 XChaCha20 seal: the call `CRYPTO_hchacha20(sp + 0x30, ctx + 8, nonce)` in lockstep

`ChachaPolyCt.hchachaOk` (M10, a `PlainCall`) taken with every memory byte, every register but
`x0`–`x2` and `x30`, the flags and the SIMD registers secret (`SealAsm1.callSec`). Its
preconditions: the subkey buffer `[b2 + 144, b2 + 176)` lies in the stack below the method's entry
`sp` (writable, off the image), the key (the context's bytes 8–40) and the nonce's first 16 bytes
are readable and outside that stack (`not_gw_ctx`, `buf_ns`), so the three buffers are disjoint.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

theorem returnSites_hchacha : (0x10048d0#64 : BitVec 64) ∈ returnSites hchachaAddr := by
  decide +kernel

theorem xwslots_congr2 {s : State} {b2 : BitVec 64} {m m' : Memory}
    (h : XWSlots s b2 m) (hb : b2.toNat + 272 < 2 ^ 64)
    (hm : ∀ a, InRange (b2 + BitVec.ofNat 64 176) 96 a → m'.read8 a = m.read8 a) :
    XWSlots s b2 m' := by
  have r : ∀ o : Nat, 176 ≤ o → o + 8 ≤ 272 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o h1 h2
    refine read64_congr (P := InRange (b2 + BitVec.ofNat 64 176) 96) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(r 176 (by omega) (by omega)).trans h1, (r 184 (by omega) (by omega)).trans h2,
    (r 192 (by omega) (by omega)).trans h3, (r 208 (by omega) (by omega)).trans h4,
    (r 216 (by omega) (by omega)).trans h5, (r 224 (by omega) (by omega)).trans h6,
    (r 232 (by omega) (by omega)).trans h7, (r 240 (by omega) (by omega)).trans h8,
    (r 248 (by omega) (by omega)).trans h9, (r 256 (by omega) (by omega)).trans h10,
    (r 264 (by omega) (by omega)).trans h11⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

/-- The context's bytes are read-write. -/
theorem ctxObj_rw (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s0)
    (hG : GluePre p s0) {a : BitVec 64} (hin : CtxObj p.q a) : IsRw s0.mem a := by
  obtain ⟨hHI, -⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  exact (((hH.live _ _ _ _ _ _ _ hHI).2 e he).2 _ (hine _ hin)).1

theorem ctx_q48 (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s0)
    (hG : GluePre p s0) : p.q.toNat < 2 ^ 48 := by
  obtain ⟨hHI, -⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2 e he
  have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
  have := hlive.1
  unfold InRange at *
  omega

/-- A byte of the key `(q + 8, 32)` is a byte of the context. -/
theorem key_ctx (hq0 : p.q ≠ 0#64) (hq : p.q.toNat < 2 ^ 48) {a : BitVec 64}
    (ha : InBuf (p.q + 8#64, 32) a) : CtxObj p.q a := by
  refine ⟨hq0, ?_⟩
  unfold InBuf InRange at ha
  rw [show (p.q + 8#64) = p.q + BitVec.ofNat 64 8 from rfl, toNat_add_of _ _ (by omega)] at ha
  unfold InRange ctxSize
  simp only at ha
  omega

end

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealHCall
/-!
# q791 XChaCha20 seal: `CRYPTO_hchacha20`'s precondition and the lockstep call (`xhcall`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {b2 : BitVec 64}

set_option maxHeartbeats 2000000 in
theorem xh_pre (hH : HeapOk (kernelProgram k) HInv) (X : XHyp HInv EInv env p s b2)
    (hn24 : p.nonce.2 = 24) {U : Bool → State} (hU : XH s p.stackLo b2 p.q U) (b : Bool) :
    PlainPre (hArgs p b2).sec (hArgs p b2).stackLo (hShape (hArgs p b2)) (U b) ∧
      BufDisjoint ((hArgs p b2).arg.out, 32) ((hArgs p b2).arg.key, 32) ∧
      BufDisjoint ((hArgs p b2).arg.out, 32) ((hArgs p b2).arg.nonce, 16) := by
  have hA := X.api b
  have hG := X.glue b
  have hq48 := ctx_q48 hH hA hG
  have hq0 : p.q ≠ 0#64 := hG.1.1
  have hlo := X.lo
  have h48 := X.h48
  have hx6 := (args_regs hA).2.2
  have hnb := buf_bound hA (all_of_ins (nonce_in (p := p)))
  -- the three buffers
  have hout : ∀ a, InBuf (b2 + BitVec.ofNat 64 144, 32) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a ∧
        ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
    intro a ha
    unfold InBuf InRange at ha
    simp only at ha
    rw [toNat_add_of _ _ (by omega)] at ha
    unfold stackBelow
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  have hkey : ∀ a, InBuf (p.q + 8#64, 32) a → IsReadable (s b).mem a ∧
      ¬ stackBelow p.stackLo (s b).sp a := by
    intro a ha
    have hc := key_ctx hq0 hq48 ha
    exact ⟨isReadable_of_rw (ctxObj_rw hH hA hG hc),
      fun h => not_gw_ctx hH hA hG.1 hc (Or.inl h)⟩
  have hnon : ∀ a, InBuf (p.nonce.1, 16) a → IsReadable (s b).mem a ∧
      ¬ stackBelow p.stackLo (s b).sp a := by
    intro a ha
    have ha' : InBuf p.nonce a := by
      unfold InBuf InRange at ha ⊢; simp only at ha; omega
    exact ⟨buf_rd hA nonce_in ha', buf_ns hA (all_of_ins nonce_in) ha'⟩
  have hsb : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a →
      stackBelow p.stackLo (s b).sp a := by
    intro a ha
    unfold stackBelow at ha ⊢
    rw [X.sp b, toNat_add_of _ _ (by omega)]
    rw [toNat_add_of _ _ (by omega)] at ha
    omega
  have hsb2 : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a →
      stackBelow p.stackLo (s b).sp a := fun a ha => by rw [X.sp b]; exact ha
  refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [hShape, hArgs]; omega)⟩, by simp [hShape],
    by simp [hShape], by simp [hShape], fun i hi h => ?_, ?_, fun x hx => ?_, fun x hx a ha => ?_,
    fun x hx a ha => ?_, fun x hx a ha h => ?_, fun x hx a ha hf => ?_, ?_⟩, ?_, ?_⟩
  · simp only [hShape, hArgs, List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hU.x0 b
    · exact hU.x1 b
    · exact (hU.x2 b).trans (hx6)
  · simp only [hShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl hi)
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [hShape, hArgs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨show (32 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (p.q + BitVec.ofNat 64 8).toNat + 32 ≤ 2 ^ 64
      rw [toNat_add_of _ _ (by omega)]; omega
    · refine ⟨show (16 : Nat) < 2 ^ 64 by decide, by simp only; omega⟩
    · refine ⟨show (32 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (b2 + BitVec.ofNat 64 144).toNat + 32 ≤ 2 ^ 64
      rw [toNat_add_of _ _ (by omega)]; omega
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact isReadable_congr ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩ (hkey a ha).1
    · exact isReadable_congr ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩ (hnon a ha).1
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact (hU.mem b).isRw (X.stk b a (hout a ha).1).1
  · rw [hU.sp b] at h
    simp only [hShape, hArgs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hkey a ha).2 (hsb a h)
    · exact (hnon a ha).2 (hsb a h)
    · exact (hout a ha).2 h
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact (X.stk b a (hout a ha).1).2.1 (frozen_image hf)
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · show p.stackLo.toNat + 256 ≤ (U b).sp.toNat
      rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · show (U b).sp.toNat ≤ 2 ^ 48
      rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · have ha' : stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a := by
        have : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by rw [← hU.sp b]; exact ha
        unfold stackBelow at this ⊢
        rw [toNat_add_of _ _ (by omega)] at this ⊢
        omega
      exact ⟨(hU.mem b).isRw (X.stk b a ha').1, (X.stk b a ha').2.1⟩
  · intro a ho hk
    exact (hkey a hk).2 (hsb2 a (hout a ho).1)
  · intro a ho hk
    exact (hnon a hk).2 (hsb2 a (hout a ho).1)

end

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealHCall2
/-!
# q791 XChaCha20 seal: `bl CRYPTO_hchacha20` stepped over in lockstep (`xhcall`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

set_option maxHeartbeats 2000000 in
theorem xhcall {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {b2 : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (X : XHyp HInv EInv env p s b2)
    (hlow : LowEq p.sec (s false) (s true)) (hn24 : p.nonce.2 = 24)
    {U : Bool → State} (hU : XH s p.stackLo b2 p.q U)
    (hcont : ∀ Y : Bool → State, XR p s b2 Y → Reach k s Y Q) :
    Reach k s U Q := by
  have hlo := X.lo
  have h48 := X.h48
  have hx6 := fun b => (args_regs (X.api b)).2.2
  have hrunU : ∀ b, (U b).status = .Running := fun b => (hU.good b).2.1
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hfp : ∀ b a, (PlainOut (hShape (hArgs p b2)) a ∨ stackBelow p.stackLo (U b).sp a) →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a ∧
        ¬ InRange (b2 + BitVec.ofNat 64 176) 96 a := by
    intro b a h
    unfold stackBelow InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    rcases h with ⟨x, hx, ha⟩ | h
    · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      unfold InBuf InRange at ha
      simp only at ha
      rw [toNat_add_of _ _ (by omega)] at ha
      omega
    · unfold stackBelow at h
      rw [hU.sp b, toNat_add_of _ _ (by omega)] at h
      omega
  refine reach_call (ChachaPolyCt.hchachaOk k hk) (hArgs p b2) hU.pc hrunU hU.il ?_
    (fun b => ?_) ?_ ?_ (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hrunU b] at h; cases h
    · rw [hrunU b] at h; cases h
  · obtain ⟨h1, h2, h3⟩ := xh_pre hH X hn24 hU b
    refine ⟨(hU.mem b).envOk (fun a h => (X.stk b a h).2.1) (hU.tp b) (X.envOk b),
      (hU.dit b).trans (X.dit b), ?_, ?_, h1, h2, h3⟩
    · rw [hU.sp b, toNat_add_of _ _ (by omega)]; have := X.al; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_hchacha
  · refine lowEq_callSec prH (fun _ => False) hlow (fun b a => (hU.mem b).perm a)
      (fun b a => (hU.mem b).vm a) hU.os hU.tp (by rw [hU.fpsr, hU.fpsr]; exact lfpsr)
      (by rw [hU.excl, hU.excl]; exact lexcl)
      (fun h => by
        show (U false).regs.read 31#5 = (U true).regs.read 31#5
        rw [hU.x31, hU.x31]; exact lreg _ h)
      (by rw [hU.sp, hU.sp]) (by rw [hU.pc, hU.pc]) (by rw [hU.dit, hU.dit]; exact ldit)
      (by rw [hU.st, hU.st]; exact lst) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl
      · rw [hU.x0, hU.x0]
      · rw [hU.x1, hU.x1]
      · rw [hU.x2, hU.x2, hx6, hx6]
    · show (U false).regs.read 30#5 = (U true).regs.read 30#5
      rw [hU.x30, hU.x30]
  · intro b
    rw [hU.sp b, X.sp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have hpp := fun b => (hpT b).2.2.1
  have habi := fun b => (hpp b).1
  obtain ⟨treg, -, -, -, -, -, -, -, -, -, tfpsr, -, texcl, -, -⟩ := hlT
  have hk19 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U b).regs.read i := fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (habi b).1,
      (hpT b).2.1.trans ((hU.dit b).trans (X.dit b))⟩, hilT,
    fun b => (habi b).2.1.trans (hU.x30 b), fun b => (habi b).2.2.1.trans (hU.sp b),
    fun b => (hpp b).2.2.2.2.1.trans (hU.tp b), fun b => (hpp b).2.2.2.1.trans (hU.os b),
    tfpsr, texcl, fun h => treg 31#5 ?_, fun b i h1 h2 => ?_, fun b => ?_, fun b => ?_,
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x19 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x20 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x21 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x22 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x23 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x24 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x25 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x26 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x27 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x28 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x29 b)⟩
  · rintro ((⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩)
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rw [(habi b).2.2.2.2 i h1 h2, hU.vregs b]
  · exact ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hU.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hU.mem b).vm x),
      fun x hx => ((hpp b).2.1 x (fun h => hx (hfp b x h).1)).2.2.trans ((hU.mem b).rd x hx)⟩
  · have := X.h48
    exact xwslots_congr2 (hU.slot b) (by omega)
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp b x h).2 hx)).2.2)

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealArgs
/-!
# q791 XChaCha20 seal: from `CRYPTO_hchacha20`'s return to the static's entry

```
0x10048d0  ldr  x8, [x27, #0x10]          ; nonce[16..24)
0x10048d4  ldrb w9, [x19, #0x238]         ; the context's tag length
0x10048d8  sub  x0, x29, #0x20            ; the subkey (sp + 0x30 = b2 + 144)
0x10048dc  add  x6, sp, #0x24             ; the 12-byte nonce (b2 + 132)
0x10048e0  mov  x1, x20;  mov x2, x21;  mov x3, x24;  mov x4, x23;  mov x5, x22
0x10048f4  mov  w7, #0xc
0x10048f8  str  wzr, [sp, #0x24]
0x10048fc  stur x8, [sp, #0x28]
0x1004900  stp  x25, x9, [sp, #0x8]
0x1004904  str  x26, [sp]
0x1004908  bl   chacha20_poly1305_sealv   ; return 0x100490c
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

theorem exec_movr' (s : State) (d m : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) (hv : s.regs.read m = v) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_movr _ _ _ hd hm, hv]

theorem pc_static : (0x1004904#64 + 4#64 + 0xfffffffffffff25c#64 : BitVec 64) = 0x1003b64#64 := by
  decide

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs1 {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XR p s b2 Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hn6 : ∀ b, (s b).regs.read 6#5 = p.nonce.1)
    (hnr : ∀ b, (Y b).mem.canRead (p.nonce.1 + 0x10#64) 8 = true)
    (hqrw : ∀ b, IsRw (Y b).mem (p.q + 0x238#64))
    (htl : ∀ b, ((Y b).mem.read8 (p.q + 0x238#64)).toNat = tl)
    (hcont : ∀ Z : Bool → State, XZ p s b2 tl Z → Reach k s Z Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  -- ldr x8, [x27, #0x10]
  refine stepLdrR 0x10048d0#64 14544 8#5 (.Offset (.gpr 27#5) 0x10#64) (p.nonce.1 + 0x10#64)
    (fun b => (Y b).mem.read64 (p.nonce.1 + 0x10#64)) rfl rfl (by decide) (by decide) rfl hg hY.pc
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) hnr (fun _ => rfl) ?_
  · show ((Y b).regs.read 27#5 + 0x10#64, none) = _
    rw [hY.x27 b, hn6 b]
  -- ldrb w9, [x19, #0x238]
  refine stepLdr 0x10048d4#64 14548 .W32 .B8 9#5 (.Offset (.gpr 19#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hY.x19 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using hqrw b
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((Y b).mem.read8 (p.q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- sub x0, x29, #0x20
  refine stepA 0x10048d8#64 14552 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hY.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  -- add x6, sp, #0x24
  refine stepA 0x10048dc#64 14556 (.addSubImm .W64 .ADD (.gpr 6#5) .sp 0x024#12 false)
    (fun _ t => { t with regs := t.regs.write 6#5 (b2 + BitVec.ofNat 64 132), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [hY.sp b, show (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 from rfl, nfk]
  refine stepA 0x10048e0#64 14560 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 1#5 ((Y b).regs.read 20#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e4#64 14564 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 2#5 ((Y b).regs.read 21#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e8#64 14568 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 3#5 ((Y b).regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048ec#64 14572 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 23#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 4#5 ((Y b).regs.read 23#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f0#64 14576 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 22#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 5#5 ((Y b).regs.read 22#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f4#64 14580 (.moveWide .W32 .MOVZ (.gpr 7#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 7#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine hcont _ ⟨hg, hY.il, fun _ => rfl, hY.sp, hY.tp, hY.os, hY.fpsr, hY.excl, fun h => ?_,
    fun b i h1 h2 => hY.v8 b i h1 h2, hY.mem, hY.slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first
    | rfl
    | exact hY.x19 b
    | exact hY.x20 b
    | exact hY.x21 b
    | exact hY.x22 b
    | exact hY.x23 b
    | exact hY.x24 b
    | exact hY.x25 b
    | exact hY.x26 b
    | exact hY.x27 b
    | exact hY.x28 b
    | exact hY.x29 b

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs2 {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XZ p s b2 tl Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hcont : ∀ T : Bool → State, XA p s b2 tl T → Reach k s T Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  have rw' : ∀ b (o n : Nat), o + n ≤ 272 → RwN (Y b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hY.mem b).rwN (rwN_frame p.stackLo b2 272 o n h hlo h48 (hstk b))
  have ins : ∀ (o n : Nat), o + n ≤ 272 →
      InSet (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (b2 + BitVec.ofNat 64 o) n :=
    fun o n h => inSet_frame p.stackLo b2 272 o n h hlo h48
  have al : ∀ b, ((Y b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hY.sp b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  -- str wzr, [sp, #0x24]
  refine stepStr 0x10048f8#64 14584 .W32 .xzr (.Offset .sp 0x24#64)
    (b2 + BitVec.ofNat 64 132) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hg hY.pc (hne _ (by decide)) al
    (fun b => ?_) (fun b => rw' b 132 4 (by omega)) (fun _ => rfl) ?_
  · show ((Y b).sp + 0x24#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 36, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w1 := fun b => Q791.SealAsm1.Wrote.then32 ((0#64 : BitVec 64).truncate 32)
    (Wrote.refl (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (Y b).mem)
    (ins 132 4 (by omega)) (rw' b 132 4 (by omega))
  -- stur x8, [sp, #0x28]
  refine stepStr 0x10048fc#64 14588 .X64 (.gpr 8#5) (.UnscaledOffset .sp 0x28#64)
    (b2 + BitVec.ofNat 64 136) (fun b => (Y b).regs.read 8#5)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w1 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w1 b).rwN (rw' b 136 8 (by omega)))
    (fun b => rfl)
    ?_
  · show ((Y b).sp + 0x28#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 40, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((Y b).regs.read 8#5) (ins 136 8 (by omega))
    (rw' b 136 8 (by omega))
  -- stp x25, x9, [sp, #0x8]
  refine stepStp 0x1004900#64 14592 (.gpr 25#5) (.gpr 9#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w2 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w2 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by
      exact hY.x25 b)
    (fun b => hY.x9 b)
    ?_
  · show ((Y b).sp + 0x8#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk]
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (ins 104 8 (by omega)) (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl)
    (ins 112 8 (by omega)) (rw' b 112 8 (by omega))
  -- str x26, [sp]
  refine stepStr 0x1004904#64 14596 .X64 (.gpr 26#5) (.Offset .sp 0x0#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w3 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w3 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by
      exact hY.x26 b)
    ?_
  · show ((Y b).sp + 0x0#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w4 := fun b => (w3 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (ins 96 8 (by omega)) (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1004908#64 14600 (.bl 0xfffffffffffff25c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffff25c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hY.il b) (w4 b) hstkI, fun _ => pc_static, hY.sp, hY.tp, hY.os,
    hY.fpsr, hY.excl, fun h => ?_, fun b i h1 h2 => hY.v8 b i h1 h2,
    fun b => (hY.mem b).trans (w4 b), fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  · have hs := hY.slot b
    constructor <;> simp (disch := omega) only [r64w64, r64w32]
    all_goals first
      | exact hs.o176
      | exact hs.o184
      | exact hs.o192
      | exact hs.o208
      | exact hs.o216
      | exact hs.o224
      | exact hs.o232
      | exact hs.o240
      | exact hs.o248
      | exact hs.o256
      | exact hs.o264
  all_goals intro b
  all_goals first
    | (simp (disch := omega) only [r64w64, read64_write64_same])
    | (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first
    | rfl
    | exact hY.x19 b | exact hY.x20 b | exact hY.x21 b | exact hY.x22 b | exact hY.x23 b
    | exact hY.x24 b | exact hY.x25 b | exact hY.x26 b | exact hY.x27 b | exact hY.x28 b
    | exact hY.x29 b
    | exact hY.x0 b
    | exact hY.x1 b
    | exact hY.x2 b
    | exact hY.x3 b
    | exact hY.x4 b
    | exact hY.x5 b
    | exact hY.x6 b
    | exact hY.x7 b


theorem xargs {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XR p s b2 Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hn6 : ∀ b, (s b).regs.read 6#5 = p.nonce.1)
    (hnr : ∀ b, (Y b).mem.canRead (p.nonce.1 + 0x10#64) 8 = true)
    (hqrw : ∀ b, IsRw (Y b).mem (p.q + 0x238#64))
    (htl : ∀ b, ((Y b).mem.read8 (p.q + 0x238#64)).toNat = tl)
    (hcont : ∀ T : Bool → State, XA p s b2 tl T → Reach k s T Q) :
    Reach k s Y Q :=
  xargs1 hY hra hn6 hnr hqrw htl fun Z hZ => xargs2 hZ hra hal hlo h48 hstk hstkI hcont

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealSP
/-!
# q791 XChaCha20 seal: the static's entry satisfies `GSeal.StaticPre`

`xstaticPre`: from `XA` (the facts at 0x1003b64 after the wrapper's prologue, the HChaCha20 call
and the argument stores) to `StaticPre … s T b2 272 (b2 + 144) (b2 + 132) 0x100490c 12`. The
subkey `[b2 + 144, b2 + 176)` and the nonce `[b2 + 132, b2 + 144)` lie in the wrapper's frame.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

theorem args_regs12 {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s0 : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.regs.read 1#5 = p.iovAt ∧ s0.regs.read 2#5 = BitVec.ofNat 64 p.iov.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a1 := hargs.1 1 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a2 := hargs.1 2 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  exact ⟨by simpa [glueSealShape] using a1, by simpa [glueSealShape, len64] using a2⟩

set_option maxHeartbeats 4000000 in
theorem xstaticPre {prog : Program}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s T : Bool → State} {b2 : BitVec 64} (hH : HeapOk prog HInv)
    (X : XHyp HInv EInv env p s b2) (hlow : LowEq p.sec (s false) (s true))
    (hT : XA p s b2 p.tagLen T) :
    StaticPre HInv EInv env p s T b2 272 (b2 + BitVec.ofNat 64 144) (b2 + BitVec.ofNat 64 132)
      0x100490c#64 12 := by
  have hF := fun b => api_facts hH (X.api b) (X.glue b)
  have hlo := X.lo
  have h48 := X.h48
  have hA12 := fun b => args_regs12 (X.api b)
  have hA356 := fun b => args_regs (X.api b)
  have hsa := fun b => stack_args (X.api b)
  have ha0 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 272) = p.advAt := fun b => by
    have := (hsa b).1; rw [X.sp b, nfk] at this; exact this
  have ha8 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 280) = BitVec.ofNat 64 p.adv.length :=
    fun b => by have := (hsa b).2; rw [X.sp b, nfk] at this; exact this
  have hpub8 : ∀ i : BitVec 5, i.toNat < 8 → ¬ p.sec.regs i := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hin : ∀ (o i : Nat), 96 ≤ o → o + i < 272 →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      InRange (b2 + BitVec.ofNat 64 96) (272 - 96) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o i h1 h2
    unfold stackBelow InRange
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega),
      toNat_add_of _ _ (by omega)]
    omega
  have hgT := hT.good
  refine ⟨X.envOk, X.dit, X.api, X.glue, X.ra, hlow, X.sp, by decide, by decide, X.al, X.lo,
    hT.good, hT.il, hT.pc, hT.sp, fun b => by rw [X.sp b]; exact hT.mem b, hT.os, hT.tp, hT.v8,
    hT.x0, fun b => (hT.x1 b).trans (hA12 b).1, fun b => (hT.x2 b).trans (hA12 b).2,
    fun b => (hT.x3 b).trans (hA356 b).1, fun b => (hT.x4 b).trans (hF b).2.1,
    fun b => (hT.x5 b).trans (hA356 b).2.1, hT.x6, hT.x7, hT.x30,
    fun b => (hT.a0 b).trans (ha0 b), fun b => (hT.a8 b).trans (ha8 b), hT.a16, ?_, by decide,
    fun b i hi => ?_, fun b i hi => Or.inr (hin 144 i (by omega) (by omega)).2,
    fun b i hi => ?_, fun b i hi => Or.inr (hin 132 i (by omega) (by omega)).2⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hT.sp, hT.sp], by rw [hT.pc, hT.pc],
      by rw [hT.tp, hT.tp]; exact ltp, hT.fpsr, by rw [(hgT false).2.2, (hgT true).2.2], hT.excl,
      by rw [(hgT false).2.1, (hgT true).2.1], by rw [hT.os, hT.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 7 ∨ (8 ≤ i.toNat ∧ i.toNat ≤ 18) ∨
          (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31) with h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 := by
          bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hT.x0, hT.x0]
        · rw [hT.x1, hT.x1]; exact lreg _ hs
        · rw [hT.x2, hT.x2]; exact lreg _ hs
        · rw [hT.x3, hT.x3]; exact lreg _ hs
        · rw [hT.x4, hT.x4]; exact lreg _ hs
        · rw [hT.x5, hT.x5]; exact lreg _ hs
        · rw [hT.x6, hT.x6]
        · rw [hT.x7, hT.x7]
      · exact absurd (Or.inr h) hi
      · have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
            i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hT.x19, hT.x19]
        · rw [hT.x20, hT.x20]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x21, hT.x21]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x22, hT.x22]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x23, hT.x23]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x24, hT.x24]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x25, hT.x25, ha8, ha8]
        · rw [hT.x26, hT.x26, ha0, ha0]
        · rw [hT.x27, hT.x27]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x28, hT.x28]; exact lreg _ hs
        · rw [hT.x29, hT.x29]
        · rw [hT.x30, hT.x30]
      · have : i = 31#5 := by bv_omega
        subst this
        exact hT.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hT.v8 false i h8.1 h8.2, hT.v8 true i h8.1 h8.2]
      exact lvlo i hs
    · rw [(hT.mem false).perm, (hT.mem true).perm]; exact lperm a
    · rw [(hT.mem false).vm, (hT.mem true).vm]; exact lvm a
    · have hns : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a := fun h =>
        ha (Or.inr (by rw [X.sp false]; exact h))
      rw [(hT.mem false).rd a hns, (hT.mem true).rd a hns]
      exact lmem a (fun h => ha (Or.inl h))
  · exact isReadable_of_rw ((hT.mem b).isRw (X.stk b _ (hin 144 i (by omega) (by omega)).1).1)
  · exact isReadable_of_rw ((hT.mem b).isRw (X.stk b _ (hin 132 i (by omega) (by omega)).1).1)

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealStatic
/-!
# q791 XChaCha20 seal: assembling the method from a path of the static (`xseal_of_static`)

For `nonce_len = 24`: the prologue (`xprologue`, `xpro_eq`), the setup (`xsetup`), the HChaCha20
call (`xhcall`), the argument stores (`xargs`) give the static's entry in `GSeal.StaticPre … s T b2
272 (b2 + 144) (b2 + 132) 0x100490c 12` (`xstaticPre`). Any static path (`hstatic`) then brings the
runs to its return 0x100490c in `GSeal.StaticOut … (glueSealOk p) w V`; `b 0x1004930` reaches the
join (`WOut`) and `xjoin` returns from the method with `Q789.SealErrQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

theorem lowEq_pc {S : Secrets} {X Y : State} (h : LowEq S X Y) (c : BitVec 64) :
    LowEq S { X with pc := c } { Y with pc := c } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h10, h11, h12, h13, h14, h15⟩

set_option maxHeartbeats 4000000 in
/-- The XChaCha20 seal method with `nonce_len = 24`, from any path of the static. -/
theorem xseal_of_static {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true)) (hnonce : p.nonce.2 = 24)
    (hstatic : ∀ (T : Bool → State) (b2 : BitVec 64) (Q : (Bool → State) → Prop),
      StaticPre HInv EInv env p s T b2 272 (b2 + BitVec.ofNat 64 144) (b2 + BitVec.ofNat 64 132)
        0x100490c#64 12 →
      (∀ w V, StaticOut HInv EInv env p s T (glueSealOk p) w V → Reach k s V Q) →
      Reach k s T Q) :
    Reach k s s (SealErrQ HInv EInv env p s) := by
  have X := xhyp hH hpre hlow
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 272#64 := ⟨_, rfl⟩
  rw [← hb2] at X
  have hF := fun b => api_facts hH (X.api b) (X.glue b)
  have hlo := X.lo
  have h48' := X.h48
  have h48 : b2.toNat + 272 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, X.dit b⟩
  have hstk := X.stk
  refine xprologue s p.stackLo b2 24 _ hg hil (fun b => hpc b) X.sp X.ra X.al (by omega) h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    (fun b => by rw [(hF b).2.2.1, hnonce]) (fun U hP => ?_)
  refine xpro_eq hP X.ra (fun U hU => ?_)
  refine xsetup hU X.ra (by omega) (fun b => (hF b).1) (fun b i hi => ?_) (fun V hV => ?_)
  · have := (hF b).2.2.2.2.2.2.2.2.1 i hi
    rwa [X.sp b, nfk] at this
  refine xhcall hk hH X hlow hnonce hV (fun Y hY => ?_)
  have hqA : ∀ b, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) (p.q + 0x238#64) :=
    fun b h => (hF b).2.2.2.2.2.2.2.2.2.2.1 (hstk b _ h).2.2
  refine xargs (tl := p.tagLen) hY X.ra X.al (by omega) h48 (fun b a ha => (hstk b a ha).1)
    (fun a ha => (hstk false a ha).2.1) (fun b => (args_regs (X.api b)).2.2)
    (fun b => canRead_r fun i hi => ?_) (fun b => (hY.mem b).isRw (hF b).2.2.2.2.2.2.2.2.2.1)
    (fun b => by rw [(hY.mem b).rd _ (hqA b)]; exact (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun T hT => ?_)
  · have hnb := buf_bound (X.api b) (all_of_ins (nonce_in (p := p)))
    rw [show p.nonce.1 + 0x10#64 + BitVec.ofNat 64 i = p.nonce.1 + BitVec.ofNat 64 (16 + i) by
      rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        BitVec.ofNat_add]]
    exact isReadable_congr ⟨(hY.mem b).perm _, (hY.mem b).vm _⟩
      (buf_rd (X.api b) nonce_in (inBuf_add hnb (by omega)))
  refine hstatic T b2 _ (xstaticPre hH X hlow hT) (fun w V hO => ?_)
  -- b 0x1004930
  refine stepA 0x100490c#64 14604 (.b 0x24#64)
    (fun _ t => { t with pc := 0x1004930#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hO.good (fun b => (hO.pc b).trans (hT.x30 b)) (fun b => by rw [X.ra b]; decide)
    (fun b => by rw [exec_b, hO.pc b, hT.x30 b]; rfl) ?_
  have hspT : ∀ b, (T b).sp.toNat = b2.toNat + 96 := fun b => by
    rw [hT.sp b, toNat_add_of _ _ (by omega)]
  have hsps : ∀ b, (s b).sp.toNat = b2.toNat + 272 := fun b => by
    rw [X.sp b, toNat_add_of _ _ (by omega)]
  refine xjoin (ok := glueSealOk p) (w := w)
    ⟨fun b => hO.good b, hO.il, fun _ => rfl, fun b => (hO.sp b).trans (hT.sp b), hO.x0,
      fun b => (hO.hi b 28#5 (by decide) (by decide)).trans (hT.x28 b), fun b => ?_,
      fun b o h1 h2 => ?_, fun b i h1 h2 => (hO.v8 b i h1 h2).trans (hT.v8 b i h1 h2),
      lowEq_pc hO.low _, fun b Y hm ho ht hr => hO.post b Y hm ho ht hr, hO.cell⟩
    X.sp X.ra X.al h48 X.dit hlow rfl
  · refine xwslots_congr2 (hT.slot b) h48 (fun a ha => (hO.top b a ?_ ?_).1)
    · unfold InRange at ha; rw [toNat_add_of _ _ (by omega)] at ha; rw [hspT b]; omega
    · unfold InRange at ha; rw [toNat_add_of _ _ (by omega)] at ha; rw [hsps b]; omega
  · intro i hi
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)
        (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      unfold stackBelow; rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ h48]; omega
    have ht : (T b).sp.toNat ≤ (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat ∧
        (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (s b).sp.toNat := by
      rw [hspT b, hsps b, nfk, toNat_add_of _ _ (by omega)]; omega
    have := hO.top b _ ht.1 ht.2
    exact isRw_congr ⟨this.2.1, this.2.2⟩ ((hT.mem b).isRw (hstk b _ hst).1)

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealAsm1
/-!
# q791: the XChaCha20 seal method's assembly-kernel success path (at most one iovec and AD chunk)

`xseal_asm1'`: `nonce_len = 24`, the tag fits, the total length is below `callLimit`, at most one
iovec and at most one AD chunk — `xseal_of_static` with the generic static path
`GSeal.Asm1.gseal_asm1N`. The wrapper passes the derived nonce at `N = b2 + 132` (in its own
frame, below `2 ^ 48`), so `gseal_asm1N`'s extra hypothesis `N.toNat + 12 ≤ 2 ^ 64` holds.
-/

open Arm64 ChachaPolyCt

namespace Q791.XSeal

open Q789 Q791.GSeal

theorem xseal_asm1' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 24) (htag : p.tagLen ≤ p.tag.2)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have hae : p.ae = .xchacha := (hpre false).2.2.2.2.2.1
  have hok : glueSealOk p = true := by
    unfold glueSealOk; rw [hae]; simp [htag, hnonce, hsmall, nonceLen]
  refine xseal_of_static hk hH env p s hpc hrun hil hpre hlow hnonce (fun T b2 Q G hcont => ?_)
  have h48 := G.h48
  refine Asm1.gseal_asm1N_q806s hk hH hErr G ?_ htag hsmall hiov hadv Q
    (fun w V hO => hcont w V (hok ▸ hO))
  rw [Q789.SealErr.toNat_add_of _ _ (by omega)]
  omega

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealAsm2
/-!
# q791: the XChaCha20 seal method's assembly-kernel success path, two iovecs

`xseal_asm2'`: `nonce_len = 24`, the tag fits, the total length is below `callLimit`, exactly two
iovecs and at most one AD chunk — `xseal_of_static` with the generic static path
`GSeal.Asm2.gseal_asm2N`. The wrapper passes the derived nonce at `N = b2 + 132` and the subkey at
`K = b2 + 144` (both in its own frame, below `2 ^ 48`), so `gseal_asm2N`'s extra hypotheses
`N.toNat + 12 ≤ 2 ^ 64` and `K.toNat + 32 ≤ 2 ^ 64` hold. The static passes both to
`CRYPTO_chacha_20` for the second iovec; `ChachaOk` accepts them there (they lie above the static's
stack pointer, outside the stack the call may use).
-/

open Arm64 ChachaPolyCt

namespace Q791.XSeal

open Q789 Q791.GSeal

theorem xseal_asm2' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 24) (htag : p.tagLen ≤ p.tag.2)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length = 2) (hadv : p.adv.length ≤ 1) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have hae : p.ae = .xchacha := (hpre false).2.2.2.2.2.1
  have hok : glueSealOk p = true := by
    unfold glueSealOk; rw [hae]; simp [htag, hnonce, hsmall, nonceLen]
  refine xseal_of_static hk hH env p s hpc hrun hil hpre hlow hnonce (fun T b2 Q G hcont => ?_)
  have h48 := G.h48
  refine Asm2.gseal_asm2N_q806s hk hH hErr G ?_ ?_ htag hsmall hiov hadv Q
    (fun w V hO => hcont w V (hok ▸ hO))
  · rw [Q789.SealErr.toNat_add_of _ _ (by omega)]
    omega
  · rw [Q789.SealErr.toNat_add_of _ _ (by omega)]
    omega

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealC
/-!
# q791: the XChaCha20 seal method's C fallback success path

`xseal_c'`: `nonce_len = 24`, the tag fits, the total length is below `callLimit`, more than two
iovecs or more than one AD chunk — `xseal_of_static` with the generic static path
`GSealC.gseal_cN`. The wrapper passes the derived nonce at `N = b2 + 132` and the subkey at
`K = b2 + 144` (both in its own frame, below `2 ^ 48`), so `gseal_cN`'s extra hypotheses
`N.toNat + 12 ≤ 2 ^ 64` and `K.toNat + 32 ≤ 2 ^ 64` hold. The static passes both to
`CRYPTO_chacha_20` (the Poly1305 key block and every chunk); `ChachaOk` accepts them there (they
lie above the static's stack pointer, outside the stack the call may use).
-/

open Arm64 ChachaPolyCt

namespace Q791.XSeal

open Q789 Q791.GSeal

theorem xseal_c' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 24) (htag : p.tagLen ≤ p.tag.2)
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hc : 2 < p.iov.length ∨ 1 < p.adv.length) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have hae : p.ae = .xchacha := (hpre false).2.2.2.2.2.1
  have hok : glueSealOk p = true := by
    unfold glueSealOk; rw [hae]; simp [htag, hnonce, hsmall, nonceLen]
  refine xseal_of_static hk hH env p s hpc hrun hil hpre hlow hnonce (fun T b2 Q G hcont => ?_)
  have h48 := G.h48
  refine Q791.GSealC.gseal_cN_q806s hk hH hErr G ?_ ?_ htag hsmall hc Q
    (fun w V hO => hcont w V (hok ▸ hO))
  · rw [Q789.SealErr.toNat_add_of _ _ (by omega)]
    omega
  · rw [Q789.SealErr.toNat_add_of _ _ (by omega)]
    omega

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealErrNonce
/-!
# q791: `xseal_err_nonce`, the nonce-length error path of the XChaCha20 seal method

`xprologue`, `xpro_ne`, the put (`reach_call` with `ErrOk.put`, as in
`Q791.XOpenErr.xopen_err_nonce`), `mov w0, wzr` to the join (`WOut`), `xjoin`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.XSeal

open Q789 Q789.SealErr Q789.SealErr2 Q791.OpenErr Q791.GSeal Q791.SealAsm1

set_option maxHeartbeats 2000000 in
theorem xseal_err_nonce' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hbad : p.nonce.2 ≠ 24) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have X := xhyp hH hpre hlow
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 272#64 := ⟨_, rfl⟩
  rw [← hb2] at X
  have hF := fun b => api_facts hH (X.api b) (X.glue b)
  have hok : glueSealOk p = false := xglueSealOk_false X.ae hbad
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hsp := X.sp
  have hlo2 := X.lo
  have h48' := X.h48
  have h48 : b2.toNat + 272 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, X.dit b⟩
  have hstk := X.stk
  have hal := X.al
  refine xprologue s p.stackLo b2 p.nonce.2 _ hg hil (fun b => hpc b) hsp X.ra X.al (by omega) h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1) (fun b => (hF b).2.2.1)
    (fun U hP => ?_)
  refine xpro_ne hP X.ra (by have := (hF false).2.2.2.2.1; omega) hbad (fun U hU => ?_)
  have hspU' : ∀ b, (U b).sp.toNat ≤ (s b).sp.toNat := fun b => by
    rw [hU.sp b, hsp b, toNat_add_of _ _ h48, toNat_add_of _ _ (by omega)]; omega
  have hq1 : ∀ b, Quiet (GW p (glueSealShape p) (s b)) (s b) (U b) := fun b =>
    ⟨fun a ha => ⟨(hU.mem b).perm a, (hU.mem b).vm a,
      (hU.mem b).rd a (fun h => ha (Or.inl (by rw [hsp b]; exact h)))⟩,
     fun a _ => ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩, hU.os b, hU.tp b⟩
  have hreg7 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsec' : ∀ b a, (secN p (b2 + BitVec.ofNat 64 272)).mem a →
      p.sec.mem a ∨ GW p (glueSealShape p) (s b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp b]; exact h))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secN p (b2 + BitVec.ofNat 64 272)).regs i :=
    fun i hi h => hreg7 i (by omega) h
  have h30' : ¬ (secN p (b2 + BitVec.ofNat 64 272)).regs 30 := h30
  refine reach_call (hErr.put env)
    (putArgs p (secN p (b2 + BitVec.ofNat 64 272)) 30 (121 % 2 ^ 32))
    hU.pc (fun b => (hU.st b).trans (hrun b)) hU.il ?_ (fun b => ?_) ?_ ?_
    (fun b w s' h => h.1.1.1) (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hU.st b, hrun b] at h; cases h
    · rw [hU.st b, hrun b] at h; cases h
  · refine ⟨(hU.mem b).envOk (fun a h => (hstk b a h).2.1) (hU.tp b) (X.envOk b),
      (hU.dit b).trans (X.dit b), ?_, ?_, errCallPre_of hH hErr (X.api b) rfl (hq1 b) (hspU' b) ?_
      (hsec' b) h30' 30 _, ?_, ?_, (show (30 : Nat) < 2 ^ 32 by decide), Nat.mod_lt _ (by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
    · rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_put_xn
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
  -- after the put: `mov w0, wzr`, then the join
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have hOL := (X.api false).2.2.1
  have hlive := (hH.live _ _ _ _ _ _ _ (X.api false).1).2
  have hstkT : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a →
      ¬ stackBelow p.stackLo (U b).sp a → ¬ HeapCallFp env p.L p.stackLo (U b)
        (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a hst hnU
    obtain ⟨-, hni, hoth⟩ := hstk b a hst
    rintro (⟨-, h, -⟩ | h | h | h | h | ⟨e, he, hin⟩)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · exact hnU h
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · exact ((hlive e (hOL e he)).2 a hin).2.1 hoth
  have notfp : ∀ b a, InRange (b2 + BitVec.ofNat 64 96) 176 a → ¬ HeapCallFp env p.L p.stackLo
      (U b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha
    unfold InRange at ha
    rw [toNat_add_of _ _ (by omega)] at ha
    refine hstkT b a ?_ ?_
    · unfold stackBelow; rw [toNat_add_of _ _ h48]; omega
    · unfold stackBelow; rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
  have hgT : Good T := fun b => ⟨code_of_loaded (hilT b), (habi b).1,
    by rw [(hpT b).2.1, hU.dit b, X.dit b]⟩
  refine stepA 0x100492c#64 14636 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgT (fun b => by rw [(habi b).2.1]; exact hU.x30 b) (fun b => by rw [X.ra b]; decide)
    (fun b => exec_movwzr _ _ rfl) ?_
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine xjoin (ok := false) (w := (N, errPush p.Q (errPack 30 (121 % 2 ^ 32))))
    ⟨hgT, hilT, fun b => ?_, fun b => (habi b).2.2.1.trans (hU.sp b), fun b => rd_same _ _ _,
      fun b => ?_, fun b => ?_, fun b o h1 h2 => ?_, fun b i h1 h2 => ?_, ?_, fun b Y hXm hXo hXt hXr => ?_,
      fun h => absurd h (by decide)⟩ hsp X.ra X.al h48 X.dit hlow hok.symm
  · show (T b).pc + 4#64 = _
    rw [(habi b).2.1, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b]; rfl
  · show ((T b).regs.write 0#5 0#64).read 28#5 = _
    rw [rd_ne _ _ _ _ (by decide), (habi b).2.2.2.1 28#5 (by decide) (by decide)]
    exact hU.keep b _ (by decide) (by decide)
  · exact xwslots_congr (hU.slot b) h48 (fun a ha => ((hpost b).1.2.1 a (notfp b a ha)).2.2)
  · intro i hi
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) (b2 + BitVec.ofNat 64 o +
        BitVec.ofNat 64 i) := by
      unfold stackBelow; rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ h48]; omega
    exact isRw_congr ((hpost b).1.2.2.1 _ (Or.inl (hstk b _ hst).2.2))
      ((hU.mem b).isRw (hstk b _ hst).1)
  · show (((T b).vregs.read i).extractLsb' 0 64) = _
    rw [(habi b).2.2.2.2 i h1 h2, hU.vregs b]
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => tperm a, fun a => tvm a, fun a ha => ?_, tsp, by
        show (T false).pc + 4#64 = (T true).pc + 4#64; rw [tpc], ttp, tfpsr, tdit, texcl, tst, tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; show ((T false).regs.write 0#5 0#64).read 0#5 = ((T true).regs.write 0#5 0#64).read 0#5
        rw [rd_same, rd_same]
      rcases (by omega : i.toNat ≤ 30 ∨ i.toNat = 31) with h | h
      · have : i.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
        exact absurd (Or.inr ⟨by omega, h⟩) hi
      · have : i = 31#5 := by bv_omega
        subst this
        show ((T false).regs.write 0#5 0#64).read 31#5 = ((T true).regs.write 0#5 0#64).read 31#5
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]
        exact treg _ (by
          rintro (h | h)
          · exact hs h
          · exact absurd h.1 (by decide))
    · exact tvlo i hi
    · refine tmem a ?_
      rintro (((h | h) | h))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl (by rw [hsp false]; exact h))))
      · refine ha (Or.inr (Or.inr (Or.inl ?_)))
        have h' : stackBelow p.stackLo (U false).sp a := h
        unfold stackBelow at h' ⊢
        have := hspU' false
        omega
  · have hq2 : Quiet (GW p (glueSealShape p) (s b)) (T b) Y :=
      ⟨fun a _ => by rw [hXm]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hXm]; exact ⟨rfl, rfl⟩,
        hXo, hXt⟩
    have hAP := apiPost_put hH hErr (X.api b) (hq1 b) (hspU' b) (hpost b) (hpT b).1 hq2 hXr
    exact ⟨hAP.1, hAP.2.1 (X.glue b).1, hAP.2.2⟩

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.XSealErr
/-!
# q791: the XChaCha20 seal method's error paths

* `xseal_err_nonce'` (`XSealErrNonce.lean`): `nonce_len ≠ 24`, the wrapper's own error;
* `xseal_err_tag'`: `nonce_len = 24`, `max_out_tag_len < tag_len` — `xseal_of_static` with the
  generic static path `GSeal.gseal_err_tag`;
* `xseal_err2'`: `nonce_len = 24`, the tag fits, total length at least `callLimit` —
  `xseal_of_static` with `GSeal.gseal_err2`.
-/

open Arm64 ChachaPolyCt

namespace Q791.XSeal

open Q789 Q791.GSeal

theorem xseal_err_tag' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 24) (hbad : p.tag.2 < p.tagLen) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have hok : glueSealOk p = false := by
    unfold glueSealOk; simp [Nat.not_le.mpr hbad]
  refine xseal_of_static hk hH env p s hpc hrun hil hpre hlow hnonce (fun T b2 Q G hcont => ?_)
  exact gseal_err_tag hH hErr G (Or.inl hbad) Q (fun w V hO => hcont w V (hok ▸ hO))

theorem xseal_err2' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b)) (hns : ∀ b, ¬ CallStop (s b) (s b))
    (hpre : ∀ b, Q791.XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true))
    (hnonce : p.nonce.2 = 24) (htag : p.tagLen ≤ p.tag.2)
    (hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum) :
    Q789.Reach k s s (Q789.SealErrQ HInv EInv env p s) := by
  have hok : glueSealOk p = false := by
    unfold glueSealOk; simp [Nat.not_lt.mpr hbig]
  refine xseal_of_static hk hH env p s hpc hrun hil hpre hlow hnonce (fun T b2 Q G hcont => ?_)
  exact gseal_err2 hH hErr G htag rfl hbig Q (fun w V hO => hcont w V (hok ▸ hO))

end Q791.XSeal
end

section
-- module Solutions.Q806S.Q791.M13
/-!
# q791: M13 `glueSealOk_of_heapOk_errOk`, from the ChaCha20 and XChaCha20 halves

`glueSeal_xchacha`: M13's contract at `ae = .xchacha` (`glueSealAddr .xchacha = 0x1004878`), by
`Q789.ctCallOut_of_nruns` and a case split on public conditions of `p`, as
`Q791.Assemble.glueSeal_chacha`: `nonce_len ≠ 24` (the wrapper's own error,
`XSeal.xseal_err_nonce'`), the tag too short (`xseal_err_tag'`), the total too large
(`xseal_err2'`), at most one iovec and AD chunk (`xseal_asm1'`), two iovecs and at most one AD
chunk (`xseal_asm2'`), else the C fallback (`xseal_c'`).
-/

open Arm64 ChachaPolyCt

namespace Q791.M13

open Q791.Assemble

theorem glueSeal_xchacha {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (env : HeapEnv) :
    CtCallOut (kernelProgram k) (glueSealAddr .xchacha)
    (fun p s => ApiPre HInv EInv env p (glueSealShape p) s ∧ p.ae = .xchacha ∧ GluePre p s)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (glueSealShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (glueSealShape p) [] w s₀ s ∧ ObjKept p.q s₀ s ∧
      retInt s = boolInt (glueSealOk p) ∧
      (glueSealOk p = true → readLe s.mem p.cell 8 = p.tagLen)) := by
  refine Q789.ctCallOut_of_nruns_q806s k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ :=
    pair_facts_q806s (Pre := Q791.XSealPre HInv EInv env p) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach_q806s
  by_cases hbad : p.nonce.2 ≠ 24
  · exact Q791.XSeal.xseal_err_nonce' hk hH hErr env p _ hpc hrun hil hns hpre hlow hbad
  have hnonce : p.nonce.2 = 24 := by omega
  by_cases htag' : p.tag.2 < p.tagLen
  · exact Q791.XSeal.xseal_err_tag' hk hH hErr env p _ hpc hrun hil hns hpre hlow hnonce htag'
  have htag : p.tagLen ≤ p.tag.2 := by omega
  by_cases hbig : callLimit ≤ (p.iov.map fun v => v.2.2).sum
  · exact Q791.XSeal.xseal_err2' hk hH hErr env p _ hpc hrun hil hns hpre hlow hnonce htag hbig
  have hsmall : (p.iov.map fun v => v.2.2).sum < callLimit := Nat.lt_of_not_le hbig
  by_cases h1 : p.iov.length ≤ 1 ∧ p.adv.length ≤ 1
  · exact Q791.XSeal.xseal_asm1' hk hH hErr env p _ hpc hrun hil hns hpre hlow hnonce htag
      hsmall h1.1 h1.2
  by_cases h2 : p.iov.length = 2 ∧ p.adv.length ≤ 1
  · exact Q791.XSeal.xseal_asm2' hk hH hErr env p _ hpc hrun hil hns hpre hlow hnonce htag
      hsmall h2.1 h2.2
  exact Q791.XSeal.xseal_c' hk hH hErr env p _ hpc hrun hil hns hpre hlow hnonce htag hsmall
    (by omega)

theorem glueSealOk_of_heapOk_errOk :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      GlueSealOk (kernelProgram k) HInv EInv := by
  intro k hk HInv EInv hH hErr env ae
  cases ae with
  | chacha => exact Q791.Assemble.glueSeal_chacha hk hH hErr env
  | xchacha => exact glueSeal_xchacha hk hH hErr env

end Q791.M13
end

theorem solution : type_of% @Q791.M13.glueSealOk_of_heapOk_errOk := @Q791.M13.glueSealOk_of_heapOk_errOk
