-- Prove2me | solution 1 for Q791.Ctx.ctx_cleanup_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:28.650047+00:00
-- url     : https://prove2.me/submissions/5e07824b-6e08-426a-8c89-a62711f4a6bb

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_99.hex_f3.Thm_Q789_SealErr_Wrote_refl_q806x
import Theorems.hex_53.hex_17.Thm_Q789_SealErr_Wrote_rwN_q806x
import Theorems.hex_62.hex_2e.Thm_Q789_SealErr_Wrote_then64_q806x
import Theorems.hex_00.hex_87.Thm_Q789_SealErr_aligned_of_q806x
import Theorems.hex_e7.hex_8e.Thm_Q789_SealErr_code_wrote_q806x
import Theorems.hex_34.hex_68.Thm_Q789_SealErr_exec_addfromsp_q806x
import Theorems.hex_c2.hex_34.Thm_Q789_SealErr_rd_write_q806x
import Theorems.hex_8e.hex_fb.Thm_Q789_SealErr_toNat_add_of_q806x
import Theorems.hex_40.hex_46.Thm_Q789_code_of_loaded_q806x
import Theorems.hex_72.hex_a5.Thm_Q789_stepA_q806x
import Theorems.hex_f1.hex_26.Thm_Q789_stepStpPre_q806x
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

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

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

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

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
-- module Solutions.Q806X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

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

namespace Q789

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

end Q789

/-! ## The environment (`EnvOk`) along a frame -/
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

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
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
-- module Solutions.Q806X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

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

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

end Q789.SealErr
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

/-- `x0 = ctx` and it is public, for a call whose first argument is the context. -/
theorem x0_ctx (hA : ApiPre HInv EInv env p sh s) (hargs : sh.args.head? = some p.q)
    (hfree : sh.free = []) : s.regs.read 0#5 = p.q ∧ ¬ p.sec.regs 0#5 := by
  obtain ⟨_, ⟨ha, _⟩, hreg, _⟩ := apiPre_parts hA
  cases hsa : sh.args with
  | nil => rw [hsa] at hargs; cases hargs
  | cons x xs =>
    rw [hsa] at hargs ha hreg
    cases hargs
    refine ⟨ha 0 (by simp) (by omega) (by rw [hfree]; simp), hreg 0#5 ?_ (by rw [hfree]; simp)⟩
    simp only [List.length_cons]; show 0 < min 8 (xs.length + 1); omega

theorem read64_ctx {c : Ctx} (h : CtxHolds CInv env p c s) : s.mem.read64 p.q = aeadWord p := by
  obtain ⟨⟨_, _, hz, hl⟩, hae, _, hze⟩ := h
  unfold aeadWord
  cases hp : p.zeroed
  · rw [hp] at hze; rw [(hl hze).1, hae]; rfl
  · rw [hp] at hze; rw [hz hze]; rfl

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxObjW
/-!
# M16: runs that also write the context object, and tail calls

`GWO p sh s₀`: the write set of an API function that may write its context object (stack below
the entry `sp`, outputs, cells, and `CtxObj p.q`). `apiPost_quietO` is `Q789.apiPost_quiet` for
it. `reach_tail`: a tail call (`b f` with the entry `sp` and `x30`) whose callee meets a
`CtCallOut` contract ends the caller's run at the callee's stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

theorem gwo_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {a : BitVec 64} (ha : GWO p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  rcases ha with hg | hc
  · exact gw_facts hH hpre hg
  obtain ⟨_, e, he, heO, hine⟩ := hobj
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hae := (hlive.2 e he).2 a (hine a hc)
  refine ⟨Or.inr ⟨e, he, hine a hc⟩, ?_, hae.2.2⟩
  rintro ⟨f, hf, hinf⟩
  have hne : e ≠ f := fun h => heO (h ▸ hf)
  rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
  · exact h a (hine a hc) hinf
  · exact h a hinf (hine a hc)

theorem heapCallFp_of_gwo {a : BitVec 64} (ha : GWO p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact heapCallFp_of_gw h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Own steps and leaf calls that write the stack, the outputs, the cells and the object. -/
theorem apiPost_quietO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s : State}
    (hq : Quiet (GWO p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  have hF := fun {a} (h : GWO p sh s₀ a) => gwo_facts hH hpre hobj h
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    ⟨htp, fun a _ => hpk a trivial, fun a ha => (hmf a (fun hg =>
      (hF hg).2.2 (frozen_image ha))).2.2⟩⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gwo hg))
  · have hfr : HeapFrame env p.L s₀ s := by
      refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
      · intro a hL ho _
        by_cases hg : GWO p sh s₀ a
        · rcases (hF hg).1 with h | h
          · exact absurd h ho
          · exact absurd h hL
        · exact (hmf a hg).2.2
      · show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos]
    have := hH.frame _ _ _ _ _ _ _ _ hHI hfr
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have hfr : ErrFrame p.O s₀ s := by
      refine ⟨fun a ha => ?_, htp⟩
      have hng : ¬ GWO p sh s₀ a := by
        intro hg
        obtain ⟨_, hnO, hni⟩ := hF hg
        rcases ha with hs | hl
        · exact hni (errStatic_image hs)
        · exact hnO hl
      exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩
    have := hErr.frame _ _ _ _ _ hEI hfr
    simpa using this

end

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

theorem regFin_lowEq {s S' : Bool → State} {W : BitVec 64 → Prop} {sec : Secrets}
    {M : BitVec 64 → Prop} (F : RegFin s S' W) (hlow : LowEq sec (s false) (s true))
    (h30 : ¬ sec.regs 30#5) (hWM : ∀ a, W a → M a) :
    LowEq (Secrets.afterCall sec (fun i => i = 0#5) M) (S' false) (S' true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hi => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : i = 0#5 ∨ 19 ≤ i.toNat := by
      by_cases h0 : i = 0#5
      · exact Or.inl h0
      · exact Or.inr (Nat.le_of_not_lt (fun hlt => hi (Or.inr ⟨by omega, h0⟩)))
    rw [F.keep false i hk, F.keep true i hk]
    exact lreg i (fun h => hi (Or.inl h))
  · rw [F.vregs, F.vregs]; exact lvlo i (fun h => hi (Or.inl h))
  · exact absurd trivial hi
  · exact absurd trivial hi
  · rw [(F.wrote false).perm, (F.wrote true).perm]; exact lperm a
  · rw [(F.wrote false).vm, (F.wrote true).vm]; exact lvm a
  · have hW : ¬ W a := fun h => ha (Or.inr (hWM a h))
    rw [(F.wrote false).rd a hW, (F.wrote true).rd a hW]
    exact lmem a (fun h => ha (Or.inl h))
  · rw [F.sp, F.sp]; exact lsp
  · rw [F.pc, F.pc]; exact lreg 30#5 h30
  · rw [F.tp, F.tp]; exact ltp
  · rw [F.fpsr, F.fpsr]; exact lfpsr
  · rw [F.dit, F.dit]; exact ldit
  · rw [F.excl, F.excl]; exact lexcl
  · rw [F.st, F.st]; exact lst
  · rw [F.os, F.os]; exact los

theorem regFin_abi {s S' : Bool → State} {W : BitVec 64 → Prop} (F : RegFin s S' W) (b : Bool)
    (hrun : (s b).status = .Running) : AbiReturn (s b) (S' b) :=
  ⟨by rw [F.st, hrun], F.pc b, F.sp b, fun i h1 _ => F.keep b i (Or.inr h1),
    fun i _ _ => by rw [F.vregs]⟩

theorem regFin_quiet {s S' : Bool → State} {W W' : BitVec 64 → Prop} (F : RegFin s S' W)
    (hW : ∀ a, W a → W' a) (b : Bool) : Quiet W' (s b) (S' b) :=
  ⟨fun a ha => ⟨(F.wrote b).perm a, (F.wrote b).vm a, (F.wrote b).rd a (fun h => ha (hW a h))⟩,
    fun a _ => ⟨(F.wrote b).perm a, (F.wrote b).vm a⟩, F.os b, F.tp b⟩

theorem regFin_loaded {s S' : Bool → State} {W : BitVec 64 → Prop} (F : RegFin s S' W)
    (hW : ∀ a, W a → ¬ InImage a) (hil : ∀ b, ImageLoaded (s b)) (b : Bool) :
    ImageLoaded (S' b) :=
  imageLoaded_wrote (hil b) (F.wrote b) hW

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

theorem returnSites_ctxCleanup : returnSites ctxCleanupAddr = [0x10023d4#64] := by decide +kernel

theorem exec_blr' (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.blr (.gpr n)) s
      = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.regs.read n } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC, hn]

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

/-- `aead->cleanup` of both static `EVP_AEAD`s. -/
theorem cleanup_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 0x18#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      0x1003b00#64 := by
  cases ae
  · exact ⟨0x338, by omega, by decide, by decide⟩
  · exact ⟨0x380, by omega, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
theorem ctx_cleanup_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxCleanupAddr
      (fun p s => ApiPre HInv EInv env p (ctxOnlyShape p) s ∧ ObjOk p ∧
        ∃ c, CtxHolds Q791.Ctx.CInv env p c s)
      (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (ctxOnlyShape p) (fun _ => False) s₀)
      (fun p w s₀ s => ApiPost HInv EInv env p (ctxOnlyShape p) [] w s₀ s) := by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxCleanupAddr ∧
    (ApiPre HInv EInv env p (ctxOnlyShape p) s ∧ ObjOk p ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s)) h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply nruns_of_reach
  have hg : Good (pair s₁ s₂) := fun b => ⟨code_of_loaded_q806x (hil b), hrun b, (hpre b).2.1⟩
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x10023d4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxCleanup] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have hx0 := fun b => x0_ctx (hA b) rfl rfl
  have hc := fun b => (hpre b).2.2.2.2.2.2
  obtain ⟨c0, hc0⟩ := hc false
  have h0 := hc0.1.1
  have hb := hc0.1.2.1
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  obtain ⟨-, e, he, heO, hine⟩ := hobj
  have hobj : ObjOk p := ⟨h0, e, he, heO, hine⟩
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun b a ha => ((hlive b).2 e he).2 a (hine a ha)
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow
  -- the stack: `B = sp - 32`
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 32 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsp : ∀ b, (pair s₁ s₂ b).sp = B + 32#64 := by
    intro b
    have e0 : (pair s₁ s₂ false).sp = B + 32#64 := by subst hB; bv_omega
    cases b
    · exact e0
    · exact lsp.symm.trans e0
  have hlo : p.stackLo.toNat + 32736 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  -- the write set
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a
  have hWimg : ∀ a, W a → ¬ InImage a := by
    rintro a (h | h)
    · exact env.others_offImage a (hstk false a h)
    · exact (hobjF false a h).2.2
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hsep : B.toNat + 32 ≤ p.q.toNat ∨ p.q.toNat + 576 ≤ B.toNat := by
    rcases Nat.lt_or_ge (B.toNat + 31) p.q.toNat with h | h
    · exact Or.inl (by omega)
    rcases Nat.lt_or_ge B.toNat (p.q.toNat + 576) with h' | h'
    · exfalso
      rcases Nat.lt_or_ge B.toNat p.q.toNat with h'' | h''
      · -- `q` lies in the frame
        have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp p.q := by
          unfold stackBelow; omega
        exact (hobjF false p.q ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1
          (hstk false _ hq)
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp B := by
          unfold stackBelow; omega
        exact (hobjF false B ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1 (hstk false _ hq)
    · exact Or.inr h'
  have hQ : ∀ S', RegFin (pair s₁ s₂) S' W →
      (∀ b, ImageLoaded (S' b)) ∧ ∃ w : Live × List (BitVec 32),
        LowEq (apiSecOut p (ctxOnlyShape p) (fun _ => False) (pair s₁ s₂ false))
          (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          ApiPost HInv EInv env p (ctxOnlyShape p) [] w (pair s₁ s₂ b) (S' b) := by
    intro S' F
    refine ⟨regFin_loaded F hWimg hil, ([], p.Q),
      regFin_lowEq F ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl,
        lst, los⟩ h30s (fun a h => ?_), fun b => ?_⟩
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have hWG : ∀ a, W a → GWO p (ctxOnlyShape p) (pair s₁ s₂ b) a := by
        rintro a (h | h)
        · left; left
          rw [show (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp by rw [hsp b, hsp false]]
          exact h
        · exact Or.inr h
      obtain ⟨hpost, hek⟩ := apiPost_quietO hH hErr (hA b) hobj (regFin_quiet F hWG b)
        (regFin_abi F b (hrun b))
      exact ⟨hek, F.dit b, hpost⟩
  -- ldr x8, [x0]
  refine stepLdr 0x1005340#64 0x4340 .W64 .X64 8#5 (.Offset (.gpr 0#5) 0#64) p.q
    (fun _ => aeadWord p) (by rfl) rfl (by omega) (by omega) rfl hg hpc
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp), (hx0 b).1,
      BitVec.add_zero]
  · exact rwN_sub (obj_rw hH (hA b) hobj h0 hb) 0 8 (by unfold ctxSize; omega) |> fun h => by
      simpa using h
  · obtain ⟨c, h⟩ := hc b
    exact read64_ctx h
  cases hz : p.zeroed
  rotate_left
  · -- a cleared context: `cbz` taken, `ret`
    have hw0 : aeadWord p = 0#64 := by unfold aeadWord; rw [hz]; rfl
    refine stepA_q806x 0x1005344#64 0x4344 (.cbz .W64 false (.gpr 8#5) 0x28#64)
      (fun _ t => { t with pc := t.pc + 0x28#64 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl) ?_ (fun b => rfl)
      (fun b => hra b _ (by decide)) (fun b => exec_cbz_z' _ _ _ rfl (by
        simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hw0])) ?_
    · exact fun b => ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩
    refine stepA_q806x 0x100536c#64 0x436c (.ret (.gpr 30#5))
      (fun _ t => { t with pc := t.regs.read 30#5 })
      (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩) (fun b => rfl)
      (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
    refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, ?_, rfl⟩) (hQ _ ⟨fun b => Wrote.refl_q806x _ _,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun b => ?_, fun b i hi => ?_⟩)
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rfl
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    · have : i ≠ 8#5 := by rintro rfl; rcases hi with h | h <;> simp at h
      simp only [rd_write_q806x, this, ↓reduceIte]
  -- a live context
  have hw0 : aeadWord p = aeadAddr p.ae := by unfold aeadWord; rw [hz]; rfl
  have hne : aeadAddr p.ae ≠ 0#64 := by cases p.ae <;> decide
  refine stepA_q806x 0x1005344#64 0x4344 (.cbz .W64 false (.gpr 8#5) 0x28#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hw0]; exact hne)) ?_
  -- stp x29, x30, [sp, #-32]!
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have eB : B + 32#64 + 0xffffffffffffffe0#64 = B + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre_q806x 0x1005348#64 0x4348 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64
    (B + 32#64) (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨(hg b).1, (hg b).2.1, (hg b).2.2⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => hsp b)
    (fun b => spAligned_of' (by show (pair s₁ s₂ b).sp.toNat % 16 = 0; exact (hpre b).2.2.1))
    ?_ ?_ ?_ ?_ ?_
    (by rw [eB, toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by omega)]; omega)
  · intro b; rw [eB]; exact hrwS b 0 8 (by omega)
  · intro b
    rw [eB, show B + BitVec.ofNat 64 0 + 8#64 = B + BitVec.ofNat 64 8 from (by bv_omega)]
    exact hrwS b 8 8 (by omega)
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  have eB' : B + 32#64 + 0xffffffffffffffe0#64 = B := by bv_omega
  rw [eB']
  have hInS : ∀ o, o + 8 ≤ 32 → InSet W (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inl (hstkB (o + i) (by omega))
  have hInQ : InSet W p.q 8 := fun i hi => Or.inr (ctxObj_add h0 hb (by unfold ctxSize; omega))
  have hrwQ : ∀ b, RwN (pair s₁ s₂ b).mem p.q 8 := fun b =>
    rwN_sub (obj_rw hH (hA b) hobj h0 hb) 0 8 (by unfold ctxSize; omega) |> fun h => by
      simpa using h
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  have i0 : InSet W B 8 := by simpa using hInS 0 (by omega)
  have i8 : InSet W (B + 8#64) 8 := hInS 8 (by omega)
  have i16 : InSet W (B + 0x10#64) 8 := hInS 16 (by omega)
  have wr1 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)) := fun b =>
    ((Wrote.refl_q806x W _).then64_q806x _ i0 (r0 b)).then64_q806x _ i8 (r8 b)
  have wr2 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      ((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64) ((pair s₁ s₂ b).regs.read 19#5)) :=
    fun b => (wr1 b).then64_q806x _ i16 (r16 b)
  have wr3 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
          ((pair s₁ s₂ b).regs.read 19#5)).write64 p.q 0#64) :=
    fun b => (wr2 b).then64_q806x _ hInQ (hrwQ b)
  have hdit := fun b => (hpre b).2.1
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
  -- ldr x8, [x8, #24]
  obtain ⟨ir, hir, hear, hval⟩ := cleanup_slot p.ae
  refine stepLdrR 0x100534c#64 0x434c .W64 .X64 8#5 (.Offset (.gpr 8#5) 0x18#64)
    (0x1000000#64 + BitVec.ofNat 64 ir) (fun _ => 0x1003b00#64) (by rfl) rfl (by omega) (by omega)
    rfl (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hw0, hear]
  · exact rodata_canRead (imageLoaded_wrote (hil b) (wr1 b) hWimg) ir 8 hir
  · show Mem.read64 _ _ = _
    rw [rodata_read64 (imageLoaded_wrote (hil b) (wr1 b) hWimg) ir hir, hval]
  -- str x19, [sp, #16]
  refine stepStr_q806x 0x1005350#64 0x4350 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (wr1 b).rwN_q806x (r16 b))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1005354#64 0x4354 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- mov x19, x0
  refine stepA_q806x 0x1005358#64 0x4358 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- blr x8
  refine stepA_q806x 0x100535c#64 0x435c (.blr (.gpr 8#5))
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.regs.read 8#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_blr' _ _ rfl) ?_
  -- 0x1003b00: ret
  refine stepA_q806x 0x1003b00#64 0x2b00 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  -- str xzr, [x19]
  refine stepStr_q806x 0x1005360#64 0x4360 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.q
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => (wr2 b).rwN_q806x (hrwQ b)) (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (hx0 b).1, BitVec.add_zero]
  -- the read-backs
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  have aq16 : Apart (B + 0x10#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq0 : Apart B 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq8 : Apart (B + 8#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have a016 : Apart B 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a816 : Apart (B + 8#64) 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a08 : Apart B 8 (B + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  -- ldr x19, [sp, #16]
  refine stepLdr 0x1005364#64 0x4364 .W64 .X64 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (wr3 b).rwN_q806x (r16 b)) (fun b => ?_) ?_
  · simp only [ldVal, Mem.readSized, Mem.writeSized]
    rw [read64_write64_apart _ _ _ _ aq16, read64_write64_same]
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x1005368#64 0x4368 29#5 30#5 0x20#64 B
    (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => alB)
    (fun b => (wr3 b).rwN_q806x (r0 b)) (fun b => (wr3 b).rwN_q806x (r8 b)) (fun b => ?_) (fun b => ?_) ?_
    (fun b => by rw [hsp b]; exact Nat.le_refl _)
  · simp only [Mem.writeSized]
    rw [read64_write64_apart _ _ _ _ aq0, read64_write64_apart _ _ _ _ a016,
      read64_write64_apart _ _ _ _ a08, read64_write64_same]
  · simp only [Mem.writeSized]
    rw [read64_write64_apart _ _ _ _ aq8, read64_write64_apart _ _ _ _ a816,
      read64_write64_same]
  -- ret
  refine stepA_q806x 0x100536c#64 0x436c (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine Reach.done (fun b => Or.inl ⟨(hg b).2.1, ?_, ?_⟩) (hQ _ ⟨fun b => wr3 b,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => ?_, fun b => ?_, fun b i hi => ?_⟩)
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
  · show B + 0x20#64 = _; rw [hsp b]
  · show B + 0x20#64 = _; rw [hsp b]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
  · rcases hi with rfl | hi
    · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
    · have n8 : i ≠ 8#5 := by rintro rfl; simp at hi
      by_cases e19 : i = 19#5
      · subst e19; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
      by_cases e29 : i = 29#5
      · subst e29; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
      by_cases e30 : i = 30#5
      · subst e30; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
      simp only [rd_write_q806x, n8, e19, e29, e30, ↓reduceIte]

end Q791.Ctx
end

theorem solution : type_of% @Q791.Ctx.ctx_cleanup_q806x_oai := @Q791.Ctx.ctx_cleanup_q806x_oai
