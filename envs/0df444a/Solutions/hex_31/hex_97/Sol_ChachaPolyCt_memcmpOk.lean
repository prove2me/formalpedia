-- Prove2me | solution 1 for ChachaPolyCt.memcmpOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T19:43:15.4705+00:00
-- url     : https://prove2.me/submissions/83c8ec56-3146-46ac-8145-bae733f311a6

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide

section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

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

end Q772
end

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

/-! ## `frame` and `bound` -/


end Q772

namespace Q772

end Q772
end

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

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- `StaysNested`'s stop: a return, a stack pointer above the entry one, or a pc in `main`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to the call's stop that is also a run to `NStop`. -/
def Runs (k : State → State) (t s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (CallStop t) s s' tr ∧ RunTo (kernelProgram k) (NStop t) s s' tr

/-- Given that the current stack pointers are at most the entry ones, both runs reach `Q`. -/
def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ tr S', (∀ b, Runs k (s₀ b) (S b) (S' b) tr) ∧ Clean tr ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨[], S, fun b => ⟨.here (hs b), .here (Or.inl (hs b))⟩,
    fun _ h => (List.not_mem_nil h).elim, h⟩

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both conjuncts of `CtCallOut` from lockstep runs that are also runs to `NStop`. -/
theorem ctCall_of_runs (k : State → State) {entry : BitVec 64}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Runs k s₁ s₁ s₁' tr₁ ∧ Runs k s₂ s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry CallStop Pre secIn secOut Post ∧
    ∀ p s, s.pc = entry → s.status = .Running → ImageLoaded s → ¬ CallStop s s → Pre p s →
      StaysNested (kernelProgram k) s := by
  refine ⟨ctRun_of_runs k (fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_), ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, r1.1, r2.1, rest⟩
  · intro p s h1 h2 h3 h5 h7 v tr hv
    obtain ⟨s', -, tr', -, r1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    obtain ⟨e1, e2⟩ := runTo_det k r1.1 hv
    subst e1; subst e2
    exact r1.2

end Q772
end

section
/-!
# q794: leaf contracts on the session-13 bundles

`plainCall_of_runs`: a leaf contract (`PlainCall`) from lockstep runs of the two entry states, with
the session-12 hypothesis shape (no `EnvOk` at entry) and postcondition (no `EnvKept`). `EnvKept`
follows from `PlainPre` at entry and `PlainPost` at the stop: the thread pointer and every permission
are kept, and the bytes a leaf call may write (its outputs and the stack below `sp`) are no
`FrozenStatic` byte (outputs by `PlainPre`, the stack because it is off the image).
-/

open Arm64 ChachaPolyCt

namespace Q794

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InThreadDesc, InErrno, InImage,
    InVmlock, vmlockAddr,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

/-- `EnvKept` of a leaf call. -/
theorem envKept_of_plain {sec : Secrets} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (hpre : PlainPre sec lo sh s₀) (hpost : PlainPost lo sh s₀ s) : EnvKept s₀ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfz, hst⟩ := hpre
  obtain ⟨-, hfr, hpk, -, htp, -⟩ := hpost
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => (hfr a ?_).2.2⟩
  rintro (⟨y, hy, hx⟩ | hx)
  · exact hfz y hy a hx ha
  · exact (hst.2.2 a hx).2 (frozen_img a ha)

/-- A leaf contract from lockstep runs, in the session-12 shape. -/
theorem plainCall_of_runs (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ →
      ImageLoaded s₂ → ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₁ ∧ pre p s₁)) →
      (s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₂ ∧ pre p s₂)) →
      LowEq p.sec s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Q772.Runs k s₁ s₁ s₁' tr₁ ∧ Q772.Runs k s₂ s₂ s₂' tr₂ ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ _w : Unit, LowEq (secOut p s₁) s₁' s₂' ∧
          (s₁'.dit = s₁.dit ∧ (PlainPost p.stackLo (sh p) s₁ s₁' ∧ post p s₁ s₁')) ∧
          (s₂'.dit = s₂.dit ∧ (PlainPost p.stackLo (sh p) s₂ s₂' ∧ post p s₂ s₂'))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by
  unfold PlainCall CtCall
  refine Q772.ctCall_of_runs k ?_
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨-, a7⟩ := h7
  obtain ⟨-, a8⟩ := h8
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl, ⟨d1, q1⟩, ⟨d2, q2⟩⟩ :=
    H p s₁ s₂ h1 h2 h3 h4 h5 h6 a7 a8 h9
  exact ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl,
    ⟨envKept_of_plain a7.2.2.2.1 q1.1, d1, q1⟩, ⟨envKept_of_plain a8.2.2.2.1 q2.1, d2, q2⟩⟩

end Q794
end

section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- A DIT-covered instruction without effects of its own, the next states given. -/
theorem stepI (pcv : BitVec 64) (o : Nat) (i : Instr) (T : Bool → State)
    (hdec : decode (word o) = some i) (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ S Q :=
  stepA pcv o i (fun b _ => T b) hdec ha ho h4 hi hcov hbase hg hpc hra hx h hspf

theorem canRead1 {m : Memory} {a : BitVec 64} (h : IsReadable m a) : m.canRead a 1 = true := by
  obtain ⟨⟨p, hp, hr⟩, hm⟩ := h
  unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
  rw [hp]
  simp [Mem.allPerm, Mem.allMetaReadable, hr, hm]

/-- `ldrb w_d, [x_n], #off`. -/
theorem stepLdrbPost (pcv : BitVec 64) (o : Nat) (d n : BitVec 5) (off : BitVec 64)
    (ea : BitVec 64) (T : Bool → State)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)))
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (S b).regs.read n = ea) (hr : ∀ b, IsReadable (S b).mem ea)
    (hT : ∀ b, T b = { S b with
      regs := ((S b).regs.write n (ea + off)).write d (((S b).mem.read8 ea).zeroExtend 64),
      pc := pcv + 4#64 })
    (h : Reach k s₀ T Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ S Q := by
  have hrd : ∀ b, (S b).readReg64 (.gpr n) = ea := by
    intro b; simp [CpuState.readReg64, hn, hea b]
  have hev : ∀ b, evalAddrMode (S b) (.PostIndex (.gpr n) off) = (ea, some (.gpr n, ea + off)) := by
    intro b; simp only [evalAddrMode, hrd b]
  have hal : ∀ b, checkAddrSPAligned (S b) (.PostIndex (.gpr n) off) = true := fun _ => rfl
  have hn' : n ≠ 31#5 := by simpa using hn
  have hd' : d ≠ 31#5 := by simpa using hd
  refine step pcv o _ [.memRead ea 1] (fun b _ => T b) hdec ha ho h4 (by simp) hg hpc hra
    (fun b => ?_) (fun b => ?_) (clean_read _ _) h (fun b hb => by rw [hT b]; exact hb)
  · have hc : (S b).mem.canRead ea 1 = true := canRead1 (hr b)
    simp only [execInstPure, execLdr, hal b, hev b, MemWidth.bytes, hc, Bool.not_true,
      Bool.false_eq_true, if_false]
    rw [hT b, ← hpc b]
    have hv : (S b).mem.readSized .B8 false ea = ((S b).mem.read8 ea).zeroExtend 64 := rfl
    have e : ((((S b).mem.read8 ea).zeroExtend 64).truncate 32).zeroExtend 64
        = ((S b).mem.read8 ea).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have := ((S b).mem.read8 ea).isLt
      omega
    simp only [hv, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, e,
      Bool.false_eq_true, if_false]
  · have hc : (S b).mem.canRead ea 1 = true := canRead1 (hr b)
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hev b, hc, MemWidth.bytes, Bool.not_true, Bool.false_eq_true, if_false]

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

theorem read_write (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

theorem Fr.upd {E T : State} (h : Fr E T) (r : RegFile) (pc : BitVec 64) (ps : PState)
    (hr : ∀ j : BitVec 5, 18 < j.toNat → r.read j = T.regs.read j) :
    Fr E { T with regs := r, pc := pc, pstate := ps } :=
  ⟨fun j hj => (hr j hj).trans (h.regs j hj), h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit,
    h.excl, h.os⟩

theorem Fr.pc {E T : State} (h : Fr E T) (pc : BitVec 64) (ps : PState) :
    Fr E { T with pc := pc, pstate := ps } :=
  ⟨h.regs, h.sp, h.vregs, h.status, h.tp, h.fpsr, h.dit, h.excl, h.os⟩

theorem ne31 : (0#5 == (31#5 : BitVec 5)) = false ∧ (8#5 == (31#5 : BitVec 5)) = false ∧
    (9#5 == (31#5 : BitVec 5)) = false := ⟨rfl, rfl, rfl⟩

theorem hi_write (rf : RegFile) (i : BitVec 5) (v : BitVec 64) (j : BitVec 5) (hj : 18 < j.toNat)
    (hi : i.toNat ≤ 18) : (rf.write i v).read j = rf.read j := by
  rw [read_write, if_neg (by rintro rfl; omega)]

end Q772

namespace Q772

/-- The closing step of a leaf call that writes no memory. -/
theorem close_pure {sec : Secrets} {stackLo : BitVec 64} {sh : PlainShape} {pubRet : BitVec 5 → Prop}
    {E T : Bool → State} (hl : LowEq sec (E false) (E true)) (ra : BitVec 64)
    (hra : ∀ b, (E b).regs.read 30 = ra) (hrun : ∀ b, (E b).status = .Running)
    (hf : ∀ b, Fr (E b) (T b)) (hm : ∀ b, (T b).mem = (E b).mem) (hpc : ∀ b, (T b).pc = ra)
    (hpub : ∀ i : BitVec 5, i.toNat ≤ 18 → pubRet i → (T false).regs.read i = (T true).regs.read i) :
    LowEq (plainSecOut sec stackLo sh pubRet (E false)) (T false) (T true) ∧
      ∀ b, PlainPost stackLo sh (E b) (T b) ∧ (T b).dit = (E b).dit := by
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hl
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ⟨?_, (hf b).dit⟩⟩
  · simp only [plainSecOut, Secrets.afterCall] at hi
    by_cases h18 : i.toNat ≤ 18
    · have hp : pubRet i := Classical.byContradiction fun h => hi (Or.inr ⟨h18, h⟩)
      exact hpub i h18 hp
    · rw [(hf false).regs i (by omega), (hf true).regs i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [plainSecOut, Secrets.afterCall] at hi
    rw [(hf false).vregs, (hf true).vregs]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [hm, hm]; exact lperm a
  · rw [hm, hm]; exact lvm a
  · rw [hm, hm]; exact lmem a (fun h => ha (Or.inl h))
  · rw [(hf false).sp, (hf true).sp]; exact lsp
  · rw [hpc, hpc]
  · rw [(hf false).tp, (hf true).tp]; exact ltp
  · rw [(hf false).fpsr, (hf true).fpsr]; exact lfpsr
  · rw [(hf false).dit, (hf true).dit]; exact ldit
  · rw [(hf false).excl, (hf true).excl]; exact lexcl
  · rw [(hf false).status, (hf true).status]; exact lst
  · rw [(hf false).os, (hf true).os]; exact los
  · refine ⟨⟨(hf b).status.trans (hrun b), by rw [hpc, hra], (hf b).sp,
        fun i h _ => (hf b).regs i (by omega), fun i _ _ => by rw [(hf b).vregs]⟩,
      fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hm]; exact ⟨rfl, rfl⟩,
      (hf b).os, (hf b).tp, (hf b).dit⟩

end Q772
end

section
/-!
# q772: `CRYPTO_memcmp` (M7)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {S : Bool → State} {Q : (Bool → State) → Prop}

def zx (v : BitVec 8) : BitVec 64 := v.zeroExtend 64

/-- The OR of the differences of the first `i` bytes at `a` and `b`. -/
def acc (m : Memory) (a b : BitVec 64) : Nat → BitVec 8
  | 0 => 0
  | i + 1 => (m.read8 (b + BitVec.ofNat 64 i) ^^^ m.read8 (a + BitVec.ofNat 64 i)) ||| acc m a b i

theorem acc_eq_zero (m : Memory) (a b : BitVec 64) (n : Nat) :
    acc m a b n = 0 ↔ ∀ j < n, m.read8 (a + BitVec.ofNat 64 j) = m.read8 (b + BitVec.ofNat 64 j) := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have hor : ∀ x y : BitVec 8, x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y; exact BitVec.or_eq_zero_iff
    have hxor : ∀ x y : BitVec 8, x ^^^ y = 0 ↔ y = x := by
      intro x y; exact BitVec.xor_eq_zero_iff.trans eq_comm
    simp only [acc, hor, hxor, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact h2 j h
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun j hj => h j (by omega)⟩

theorem sub1 (x : BitVec 64) :
    (AddWithCarry64 x (~~~(1#64)) true).1 = x - 1#64 ∧
      (AddWithCarry64 x (~~~(1#64)) true).2.z = decide (x - 1#64 = 0#64) := by
  have e : (AddWithCarry64 x (~~~(1#64)) true).1 = x - 1#64 := by
    unfold AddWithCarry64
    apply BitVec.eq_of_toNat_eq
    simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  refine ⟨e, ?_⟩
  have : (AddWithCarry64 x (~~~(1#64)) true).2.z = ((AddWithCarry64 x (~~~(1#64)) true).1 == 0#64) := rfl
  rw [this, e]
  by_cases h : x - 1#64 = 0#64 <;> simp [h]

/-- The loop invariant after `i` bytes. -/
structure Loop (E T : State) (a b : BitVec 64) (n i : Nat) : Prop where
  fr : Fr E T
  mem : T.mem = E.mem
  pc : T.pc = 0x10061f4#64
  x0 : T.regs.read 0#5 = a + BitVec.ofNat 64 i
  x1 : T.regs.read 1#5 = b + BitVec.ofNat 64 i
  x2 : T.regs.read 2#5 = BitVec.ofNat 64 (n - i)
  x8 : T.regs.read 8#5 = zx (acc E.mem a b i)

/-- The state at the return. -/
structure Done (E T : State) (a b : BitVec 64) (n : Nat) : Prop where
  fr : Fr E T
  mem : T.mem = E.mem
  pc : T.pc = 0x100481c#64
  x0 : T.regs.read 0#5 = zx (acc E.mem a b n)

theorem w32_zx (v : BitVec 8) : ((zx v).truncate 32).zeroExtend 64 = zx v := by
  apply BitVec.eq_of_toNat_eq
  simp only [zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem w32_and (v : BitVec 8) :
    ((((zx v).truncate 32).zeroExtend 64 &&& 0x000000ff000000ff#64).truncate 32).zeroExtend 64 = zx v := by
  apply BitVec.eq_of_toNat_eq
  simp only [zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  have := v.isLt
  have e : v.toNat % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = v.toNat := by omega
  rw [e]
  have h : v.toNat &&& (1095216660735 % 2 ^ 64) = v.toNat := by
    rw [show (1095216660735 % 2 ^ 64 : Nat) = (2 ^ 8 - 1) ||| (255 * 2 ^ 32) from by decide,
      Nat.and_or_distrib_left, Nat.and_two_pow_sub_one_eq_mod]
    have z : v.toNat &&& (255 * 2 ^ 32) = 0 := by
      rw [show (255 * 2 ^ 32 : Nat) = 255 <<< 32 from by decide]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hi : 32 ≤ i
      · have : v.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
          calc v.toNat < 2 ^ 8 := by omega
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
      · simp [hi]
    rw [z, Nat.or_zero]; omega
  rw [h]; omega

theorem dbl (x : BitVec 64) (h : x.toNat < 2 ^ 32) :
    ((((x.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem zx_lt (v : BitVec 8) : (zx v).toNat < 2 ^ 32 := by
  have := v.isLt
  simp only [zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem zx_xor (u v : BitVec 8) : zx u ^^^ zx v = zx (u ^^^ v) := by
  unfold zx; exact (BitVec.setWidth_xor ..).symm

theorem zx_or (u v : BitVec 8) : zx u ||| zx v = zx (u ||| v) := by
  unfold zx; exact (BitVec.setWidth_or ..).symm

theorem dbl_xor (u v : BitVec 8) :
    ((((zx u ^^^ zx v).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 = zx (u ^^^ v) := by
  rw [zx_xor]; exact dbl _ (zx_lt _)

theorem dbl_or (u v : BitVec 8) :
    ((((zx u ||| zx v).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 = zx (u ||| v) := by
  rw [zx_or]; exact dbl _ (zx_lt _)

theorem w32_and' (v : BitVec 8) :
    ((zx v &&& 0x000000ff000000ff#64).truncate 32).zeroExtend 64 = zx v := by
  have := w32_and v
  rwa [show ((zx v).truncate 32).zeroExtend 64 = zx v from w32_zx v] at this

theorem shift0 (v : BitVec 8) : shiftVal .W32 (zx v) .LSL 0 = zx v := by
  have : shiftVal .W32 (zx v) .LSL 0 = (((zx v).truncate 32).zeroExtend 64) := by
    simp [shiftVal, shift32]
  rw [this, w32_zx]

theorem loop (E : Bool → State) (a b : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    (hra : ∀ w, (E w).regs.read 30 = 0x100481c#64)
    (hA : ∀ w j, j < n → IsReadable (E w).mem (a + BitVec.ofNat 64 j))
    (hB : ∀ w j, j < n → IsReadable (E w).mem (b + BitVec.ofNat 64 j))
    (hcode : ∀ w, Code (E w).mem) (hrun : ∀ w, (E w).status = .Running)
    (hdit : ∀ w, (E w).dit = true)
    (hQ : ∀ T, (∀ w, Done (E w) (T w) a b n) → Q T) :
    ∀ m i (S : Bool → State), m + i = n → 0 < m → (∀ w, Loop (E w) (S w) a b n i) →
      Reach k E S Q := by
  intro m
  induction m with
  | zero => intro i S _ h; omega
  | succ m ih =>
    intro i S hmi _ hS
    have hin : i < n := by omega
    have good : ∀ T : Bool → State, (∀ w, Fr (E w) (T w)) → (∀ w, (T w).mem = (E w).mem) → Good T := by
      intro T hf hm w
      exact ⟨hm w ▸ hcode w, (hf w).status.trans (hrun w), (hf w).dit.trans (hdit w)⟩
    have ra : ∀ pc : BitVec 64, pc ≠ 0x100481c#64 → ∀ w, pc ≠ (E w).regs.read 30 := by
      intro pc h w; rw [hra w]; exact h
    have g0 := good S (fun w => (hS w).fr) (fun w => (hS w).mem)
    -- ldrb w9, [x0], #1
    obtain ⟨T1, hT1⟩ : ∃ T1 : Bool → State, T1 = fun w => { S w with
        regs := ((S w).regs.write 0#5 (a + BitVec.ofNat 64 i + 1#64)).write 9#5
          (zx ((E w).mem.read8 (a + BitVec.ofNat 64 i))),
        pc := 0x10061f4#64 + 4#64 } := ⟨_, rfl⟩
    refine stepLdrbPost 0x10061f4#64 0x51f4 9#5 0#5 1#64 (a + BitVec.ofNat 64 i) T1 rfl g0
      (fun w => (hS w).pc) (ra _ (by decide)) rfl rfl (fun w => (hS w).x0)
      (fun w => (hS w).mem ▸ hA w i hin) (fun w => by rw [hT1, (hS w).mem]; rfl) ?_
    have f1 : ∀ w, Fr (E w) (T1 w) := fun w => by
      rw [hT1]; exact (hS w).fr.upd _ _ (S w).pstate (fun j hj => by rw [hi_write _ _ _ _ hj (by decide), hi_write _ _ _ _ hj (by decide)])
    have m1 : ∀ w, (T1 w).mem = (E w).mem := fun w => by rw [hT1]; exact (hS w).mem
    -- subs x2, x2, #1
    obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun w => { T1 w with
        regs := (T1 w).regs.write 2#5 (BitVec.ofNat 64 (n - i) - 1#64),
        pstate := (AddWithCarry64 (BitVec.ofNat 64 (n - i)) (~~~(1#64)) true).2,
        pc := 0x10061f8#64 + 4#64 } := ⟨_, rfl⟩
    have p1 : ∀ w, (T1 w).pc = 0x10061f8#64 := fun w => by rw [hT1]; rfl
    have x2_1 : ∀ w, (T1 w).regs.read 2#5 = BitVec.ofNat 64 (n - i) := fun w => by
      rw [hT1]
      show ((((S w).regs.write 0#5 _).write 9#5 _).read 2#5) = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide)]
      exact (hS w).x2
    refine stepI 0x10061f8#64 0x51f8 (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false) T2 rfl
      (good T1 f1 m1) p1 (ra _ (by decide)) (fun w => ?_) ?_
    · have hr : (T1 w).readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 (n - i) := by
        show (T1 w).regs.read 2#5 = _
        exact x2_1 w
      rw [hT2]
      simp only [execInstPure, execAddSubImm, hr, evalAddSub, CpuState.writeReg,
        CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, Bool.false_eq_true, if_false,
        if_true]
      rw [show BitVec.zeroExtend 64 (1#12) = (1#64) from rfl, (sub1 _).1, p1 w]
      rfl
    have f2 : ∀ w, Fr (E w) (T2 w) := fun w => by
      rw [hT2]; exact (f1 w).upd _ _ _ (fun j hj => hi_write _ _ _ _ hj (by decide))
    have m2 : ∀ w, (T2 w).mem = (E w).mem := fun w => by rw [hT2]; exact m1 w
    have p2 : ∀ w, (T2 w).pc = 0x10061fc#64 := fun w => by rw [hT2]; rfl
    -- ldrb w10, [x1], #1
    obtain ⟨T3, hT3⟩ : ∃ T3 : Bool → State, T3 = fun w => { T2 w with
        regs := ((T2 w).regs.write 1#5 (b + BitVec.ofNat 64 i + 1#64)).write 10#5
          (zx ((E w).mem.read8 (b + BitVec.ofNat 64 i))),
        pc := 0x10061fc#64 + 4#64 } := ⟨_, rfl⟩
    have x1_2 : ∀ w, (T2 w).regs.read 1#5 = b + BitVec.ofNat 64 i := fun w => by
      rw [hT2]
      show ((T1 w).regs.write 2#5 _).read 1#5 = _
      rw [read_write, if_neg (by decide), hT1]
      show (((S w).regs.write 0#5 _).write 9#5 _).read 1#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide)]
      exact (hS w).x1
    refine stepLdrbPost 0x10061fc#64 0x51fc 10#5 1#5 1#64 (b + BitVec.ofNat 64 i) T3 rfl
      (good T2 f2 m2) p2 (ra _ (by decide)) rfl rfl x1_2 (fun w => m2 w ▸ hB w i hin)
      (fun w => by rw [hT3, m2 w]; rfl) ?_
    have f3 : ∀ w, Fr (E w) (T3 w) := fun w => by
      rw [hT3]; exact (f2 w).upd _ _ (T2 w).pstate (fun j hj => by rw [hi_write _ _ _ _ hj (by decide), hi_write _ _ _ _ hj (by decide)])
    have m3 : ∀ w, (T3 w).mem = (E w).mem := fun w => by rw [hT3]; exact m2 w
    have p3 : ∀ w, (T3 w).pc = 0x1006200#64 := fun w => by rw [hT3]; rfl
    -- eor w9, w10, w9
    obtain ⟨T4, hT4⟩ : ∃ T4 : Bool → State, T4 = fun w => { T3 w with
        regs := (T3 w).regs.write 9#5
          (zx ((E w).mem.read8 (b + BitVec.ofNat 64 i) ^^^ (E w).mem.read8 (a + BitVec.ofNat 64 i))),
        pc := 0x1006200#64 + 4#64 } := ⟨_, rfl⟩
    have x9_3 : ∀ w, (T3 w).regs.read 9#5 = zx ((E w).mem.read8 (a + BitVec.ofNat 64 i)) := fun w => by
      rw [hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 9#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide), hT2]
      show ((T1 w).regs.write 2#5 _).read 9#5 = _
      rw [read_write, if_neg (by decide), hT1]
      show (((S w).regs.write 0#5 _).write 9#5 _).read 9#5 = _
      rw [read_write, if_pos rfl]
    have x10_3 : ∀ w, (T3 w).regs.read 10#5 = zx ((E w).mem.read8 (b + BitVec.ofNat 64 i)) := fun w => by
      rw [hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 10#5 = _
      rw [read_write, if_pos rfl]
    refine stepI 0x1006200#64 0x5200
      (.logicalShift .W32 .EOR (.gpr 9#5) (.gpr 10#5) (.gpr 9#5) .LSL 0) T4 rfl
      (good T3 f3 m3) p3 (ra _ (by decide)) (fun w => ?_) ?_
    · have h10 : (T3 w).readReg .W32 (.gpr 10#5) = (zx ((E w).mem.read8 (b + BitVec.ofNat 64 i))) := by
        show (((T3 w).regs.read 10#5).truncate 32).zeroExtend 64 = _
        rw [x10_3 w]; exact w32_zx _
      have h9 : (T3 w).readReg .W32 (.gpr 9#5) = (zx ((E w).mem.read8 (a + BitVec.ofNat 64 i))) := by
        show (((T3 w).regs.read 9#5).truncate 32).zeroExtend 64 = _
        rw [x9_3 w]; exact w32_zx _
      rw [hT4]
      simp only [execInstPure, execLogicalShift, h10, h9, evalLogical, CpuState.writeReg,
        CpuState.writeReg64, CpuState.advancePC, Bool.false_eq_true, if_false]
      rw [show shiftVal .W32 (zx ((E w).mem.read8 (a + BitVec.ofNat 64 i))) .LSL 0
        = zx ((E w).mem.read8 (a + BitVec.ofNat 64 i)) from by
          exact shift0 _]
      rw [p3 w]
      simp only [ne31.2.2, Bool.false_eq_true, if_false]
      rw [show ((((zx ((E w).mem.read8 (b + BitVec.ofNat 64 i)) ^^^
          zx ((E w).mem.read8 (a + BitVec.ofNat 64 i))).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64
          = zx ((E w).mem.read8 (b + BitVec.ofNat 64 i) ^^^ (E w).mem.read8 (a + BitVec.ofNat 64 i))
          from dbl_xor _ _]
    have f4 : ∀ w, Fr (E w) (T4 w) := fun w => by
      rw [hT4]; exact (f3 w).upd _ _ (T3 w).pstate (fun j hj => hi_write _ _ _ _ hj (by decide))
    have m4 : ∀ w, (T4 w).mem = (E w).mem := fun w => by rw [hT4]; exact m3 w
    have p4 : ∀ w, (T4 w).pc = 0x1006204#64 := fun w => by rw [hT4]; rfl
    -- orr w8, w9, w8
    obtain ⟨T5, hT5⟩ : ∃ T5 : Bool → State, T5 = fun w => { T4 w with
        regs := (T4 w).regs.write 8#5 (zx (acc (E w).mem a b (i + 1))),
        pc := 0x1006204#64 + 4#64 } := ⟨_, rfl⟩
    have x9_4 : ∀ w, (T4 w).regs.read 9#5 =
        zx ((E w).mem.read8 (b + BitVec.ofNat 64 i) ^^^ (E w).mem.read8 (a + BitVec.ofNat 64 i)) :=
      fun w => by
        rw [hT4]
        show ((T3 w).regs.write 9#5 _).read 9#5 = _
        rw [read_write, if_pos rfl]
    have x8_4 : ∀ w, (T4 w).regs.read 8#5 = zx (acc (E w).mem a b i) := fun w => by
      rw [hT4]
      show ((T3 w).regs.write 9#5 _).read 8#5 = _
      rw [read_write, if_neg (by decide), hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 8#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide), hT2]
      show ((T1 w).regs.write 2#5 _).read 8#5 = _
      rw [read_write, if_neg (by decide), hT1]
      show (((S w).regs.write 0#5 _).write 9#5 _).read 8#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide)]
      exact (hS w).x8
    refine stepI 0x1006204#64 0x5204
      (.logicalShift .W32 .ORR (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0) T5 rfl
      (good T4 f4 m4) p4 (ra _ (by decide)) (fun w => ?_) ?_
    · have h9 : (T4 w).readReg .W32 (.gpr 9#5) = zx ((E w).mem.read8 (b + BitVec.ofNat 64 i) ^^^
          (E w).mem.read8 (a + BitVec.ofNat 64 i)) := by
        show (((T4 w).regs.read 9#5).truncate 32).zeroExtend 64 = _
        rw [x9_4 w]; exact w32_zx _
      have h8 : (T4 w).readReg .W32 (.gpr 8#5) = zx (acc (E w).mem a b i) := by
        show (((T4 w).regs.read 8#5).truncate 32).zeroExtend 64 = _
        rw [x8_4 w]; exact w32_zx _
      rw [hT5]
      simp only [execInstPure, execLogicalShift, h9, h8, evalLogical, CpuState.writeReg,
        CpuState.writeReg64, CpuState.advancePC, Bool.false_eq_true, if_false]
      rw [show shiftVal .W32 (zx (acc (E w).mem a b i)) .LSL 0 = zx (acc (E w).mem a b i) from by
          exact shift0 _]
      rw [p4 w]
      simp only [ne31.2.1, Bool.false_eq_true, if_false]
      rw [show ((((zx ((E w).mem.read8 (b + BitVec.ofNat 64 i) ^^^ (E w).mem.read8 (a + BitVec.ofNat 64 i)) |||
          zx (acc (E w).mem a b i)).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64
          = zx (acc (E w).mem a b (i + 1)) from dbl_or _ _]
    have f5 : ∀ w, Fr (E w) (T5 w) := fun w => by
      rw [hT5]; exact (f4 w).upd _ _ (T4 w).pstate (fun j hj => hi_write _ _ _ _ hj (by decide))
    have m5 : ∀ w, (T5 w).mem = (E w).mem := fun w => by rw [hT5]; exact m4 w
    have p5 : ∀ w, (T5 w).pc = 0x1006208#64 := fun w => by rw [hT5]; rfl
    have ps5 : ∀ w, (T5 w).pstate = (AddWithCarry64 (BitVec.ofNat 64 (n - i)) (~~~(1#64)) true).2 :=
      fun w => by rw [hT5, hT4, hT3, hT2]
    have x2_5 : ∀ w, (T5 w).regs.read 2#5 = BitVec.ofNat 64 (n - (i + 1)) := fun w => by
      rw [hT5]
      show ((T4 w).regs.write 8#5 _).read 2#5 = _
      rw [read_write, if_neg (by decide), hT4]
      show ((T3 w).regs.write 9#5 _).read 2#5 = _
      rw [read_write, if_neg (by decide), hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 2#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide), hT2]
      show ((T1 w).regs.write 2#5 _).read 2#5 = _
      rw [read_write, if_pos rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have x0_5 : ∀ w, (T5 w).regs.read 0#5 = a + BitVec.ofNat 64 (i + 1) := fun w => by
      rw [hT5]
      show ((T4 w).regs.write 8#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), hT4]
      show ((T3 w).regs.write 9#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), read_write, if_neg (by decide), hT2]
      show ((T1 w).regs.write 2#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), hT1]
      show (((S w).regs.write 0#5 _).write 9#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), read_write, if_pos rfl, BitVec.ofNat_add, BitVec.add_assoc]
    have x1_5 : ∀ w, (T5 w).regs.read 1#5 = b + BitVec.ofNat 64 (i + 1) := fun w => by
      rw [hT5]
      show ((T4 w).regs.write 8#5 _).read 1#5 = _
      rw [read_write, if_neg (by decide), hT4]
      show ((T3 w).regs.write 9#5 _).read 1#5 = _
      rw [read_write, if_neg (by decide), hT3]
      show (((T2 w).regs.write 1#5 _).write 10#5 _).read 1#5 = _
      rw [read_write, if_neg (by decide), read_write, if_pos rfl, BitVec.ofNat_add, BitVec.add_assoc]
    have x8_5 : ∀ w, (T5 w).regs.read 8#5 = zx (acc (E w).mem a b (i + 1)) := fun w => by
      rw [hT5]
      show ((T4 w).regs.write 8#5 _).read 8#5 = _
      rw [read_write, if_pos rfl]
    have hz : (AddWithCarry64 (BitVec.ofNat 64 (n - i)) (~~~(1#64)) true).2.z
        = decide (m = 0) := by
      rw [(sub1 _).2]
      refine decide_eq_decide.mpr ?_
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      · intro h
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    -- b.ne
    by_cases hm : m = 0
    · obtain ⟨T6, hT6⟩ : ∃ T6 : Bool → State, T6 = fun w => { T5 w with pc := 0x100620c#64 } := ⟨_, rfl⟩
      refine stepI 0x1006208#64 0x5208 (.bCond .NE 0xffffffffffffffec#64) T6 rfl
        (good T5 f5 m5) p5 (ra _ (by decide)) (fun w => ?_) ?_
      · have hc : ConditionHolds .NE (T5 w).pstate = false := by
          show (!(T5 w).pstate.z) = false
          rw [ps5 w, hz]; simp [hm]
        rw [hT6]
        simp only [execInstPure, hc, Bool.false_eq_true, if_false, CpuState.advancePC, p5 w]
        rfl
      have f6 : ∀ w, Fr (E w) (T6 w) := fun w => by
        rw [hT6]; exact (f5 w).pc _ (T5 w).pstate
      have m6 : ∀ w, (T6 w).mem = (E w).mem := fun w => by rw [hT6]; exact m5 w
      have p6 : ∀ w, (T6 w).pc = 0x100620c#64 := fun w => by rw [hT6]
      have x8_6 : ∀ w, (T6 w).regs.read 8#5 = zx (acc (E w).mem a b n) := fun w => by
        rw [hT6]
        have : i + 1 = n := by omega
        rw [← this]; exact x8_5 w
      -- and w0, w8, #0xff
      obtain ⟨T7, hT7⟩ : ∃ T7 : Bool → State, T7 = fun w => { T6 w with
          regs := (T6 w).regs.write 0#5 (zx (acc (E w).mem a b n)),
          pc := 0x100620c#64 + 4#64 } := ⟨_, rfl⟩
      refine stepI 0x100620c#64 0x520c
        (.logicalImm .W32 .AND (.gpr 0#5) (.gpr 8#5) 0x000000ff000000ff#64) T7 rfl
        (good T6 f6 m6) p6 (ra _ (by decide)) (fun w => ?_) ?_
      · have h8 : (T6 w).readReg .W32 (.gpr 8#5) = zx (acc (E w).mem a b n) := by
          show (((T6 w).regs.read 8#5).truncate 32).zeroExtend 64 = _
          rw [x8_6 w]; exact w32_zx _
        rw [hT7]
        simp only [execInstPure, execLogicalImm, h8, evalLogical, CpuState.writeReg,
          CpuState.writeReg64, CpuState.advancePC, Bool.false_eq_true, if_false]
        rw [p6 w, show (((zx (acc (E w).mem a b n)) &&& 0x000000ff000000ff#64).truncate 32).zeroExtend 64
            = zx (acc (E w).mem a b n) from w32_and' _]
        simp only [ne31.1, Bool.false_eq_true, if_false]
        rw [show (((zx (acc (E w).mem a b n)).truncate 32).zeroExtend 64) = zx (acc (E w).mem a b n)
          from w32_zx _]
      have f7 : ∀ w, Fr (E w) (T7 w) := fun w => by
        rw [hT7]; exact (f6 w).upd _ _ (T6 w).pstate (fun j hj => hi_write _ _ _ _ hj (by decide))
      have m7 : ∀ w, (T7 w).mem = (E w).mem := fun w => by rw [hT7]; exact m6 w
      have p7 : ∀ w, (T7 w).pc = 0x1006210#64 := fun w => by rw [hT7]; rfl
      -- ret
      obtain ⟨T8, hT8⟩ : ∃ T8 : Bool → State, T8 = fun w => { T7 w with pc := 0x100481c#64 } := ⟨_, rfl⟩
      refine stepI 0x1006210#64 0x5210 (.ret (.gpr 30#5)) T8 rfl (good T7 f7 m7) p7
        (ra _ (by decide)) (fun w => ?_) ?_
      · have h30 : (T7 w).readReg64 (.gpr 30#5) = 0x100481c#64 := by
          show (T7 w).regs.read 30#5 = _
          rw [(f7 w).regs 30#5 (by decide)]; exact hra w
        rw [hT8]
        simp only [execInstPure, h30, CpuState.setPC]
      have f8 : ∀ w, Fr (E w) (T8 w) := fun w => by
        rw [hT8]; exact (f7 w).pc _ (T7 w).pstate
      refine Reach.done (fun w => Or.inl ⟨(f8 w).status.trans (hrun w), ?_, (f8 w).sp⟩) (hQ _ fun w => ?_)
      · rw [hT8, hra w]
      · refine ⟨f8 w, by rw [hT8]; exact m7 w, by rw [hT8], ?_⟩
        rw [hT8]
        show (T7 w).regs.read 0#5 = _
        rw [hT7]
        show ((T6 w).regs.write 0#5 _).read 0#5 = _
        rw [read_write, if_pos rfl]
    · obtain ⟨T6, hT6⟩ : ∃ T6 : Bool → State, T6 = fun w => { T5 w with pc := 0x10061f4#64 } := ⟨_, rfl⟩
      refine stepI 0x1006208#64 0x5208 (.bCond .NE 0xffffffffffffffec#64) T6 rfl
        (good T5 f5 m5) p5 (ra _ (by decide)) (fun w => ?_) ?_
      · have hc : ConditionHolds .NE (T5 w).pstate = true := by
          show (!(T5 w).pstate.z) = true
          rw [ps5 w, hz]; simp [hm]
        rw [hT6]
        simp only [execInstPure, hc, if_true, CpuState.setPC, p5 w]
        rfl
      refine ih (i + 1) T6 (by omega) (by omega) (fun w => ?_)
      have f6 : Fr (E w) (T6 w) := by rw [hT6]; exact (f5 w).pc _ (T5 w).pstate
      refine ⟨f6, by rw [hT6]; exact m5 w, by rw [hT6], ?_, ?_, ?_, ?_⟩
      all_goals rw [hT6]
      · exact x0_5 w
      · exact x1_5 w
      · exact x2_5 w
      · exact x8_5 w

end Q772

namespace Q772

theorem returnSites_memcmp : returnSites cryptoMemcmpAddr = [0x100481c#64] := by decide +kernel

theorem readBytes_eq_iff (m : Memory) (a b : BitVec 64) (n : Nat) :
    readBytes m a n = readBytes m b n ↔
      ∀ j < n, m.read8 (a + BitVec.ofNat 64 j) = m.read8 (b + BitVec.ofNat 64 j) := by
  unfold readBytes
  rw [List.map_inj_left]
  simp [List.mem_range]

theorem memcmpOk (k : State → State) : MemcmpOk (kernelProgram k) := by
  unfold MemcmpOk
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, ⟨hpre1, -⟩⟩ := h1
  obtain ⟨hdit2, -, hra2, ⟨hpre2, -⟩⟩ := h2
  rw [returnSites_memcmp, List.mem_singleton] at hra1 hra2
  obtain ⟨E, hE⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hE]; rfl
  have E2 : E true = s2 := by rw [hE]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hcode : ∀ b, Code (E b).mem := @both (fun s => Code s.mem) (code_of_loaded hi1) (code_of_loaded hi2)
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hrun : ∀ b, (E b).status = .Running := @both (fun s => s.status = .Running) hrun1 hrun2
  have hdit : ∀ b, (E b).dit = true := @both (fun s => s.dit = true) hdit1 hdit2
  have hra : ∀ b, (E b).regs.read 30 = 0x100481c#64 := @both (fun s => s.regs.read 30 = 0x100481c#64) hra1 hra2
  have hpc2 : s2.pc = cryptoMemcmpAddr := by
    have := hlow.2.2.2.2.2.2.2.2.1; rw [← this]; exact hpc1
  have hpc : ∀ b, (E b).pc = 0x10061ec#64 := @both (fun s => s.pc = 0x10061ec#64) hpc1 hpc2
  have args : ∀ s : State, PlainPre p.sec p.stackLo (cmpShape p) s →
      s.regs.read 0#5 = p.arg.a ∧ s.regs.read 1#5 = p.arg.b ∧ s.regs.read 2#5 = len64 p.arg.n ∧
      p.arg.n < 2 ^ 64 ∧ (∀ j, j < p.arg.n → IsReadable s.mem (p.arg.a + BitVec.ofNat 64 j)) ∧
      (∀ j, j < p.arg.n → IsReadable s.mem (p.arg.b + BitVec.ofNat 64 j)) := by
    intro s h
    obtain ⟨ha, -, -, -, -, -, hb, hrd, -, -, -, -⟩ := h
    have x : ∀ i : Nat, (hi : i < 3) → s.regs.read (BitVec.ofNat 5 i) = (cmpShape p).args[i]'hi :=
      fun i hi => ha.1 i hi (by omega)
    have hbn := hb (p.arg.a, p.arg.n) (by simp [cmpShape])
    have hbm := hb (p.arg.b, p.arg.n) (by simp [cmpShape])
    refine ⟨x 0 (by omega), x 1 (by omega), x 2 (by omega), hbn.1, fun j hj => ?_, fun j hj => ?_⟩
    · refine hrd (p.arg.a, p.arg.n) (by simp [cmpShape]) _ ?_
      have h2 : p.arg.a.toNat + p.arg.n ≤ 2 ^ 64 := hbn.2
      show p.arg.a.toNat ≤ _ ∧ _ < p.arg.a.toNat + p.arg.n
      rw [toNat_add_of _ _ (by omega)]
      omega
    · refine hrd (p.arg.b, p.arg.n) (by simp [cmpShape]) _ ?_
      have h2 : p.arg.b.toNat + p.arg.n ≤ 2 ^ 64 := hbm.2
      show p.arg.b.toNat ≤ _ ∧ _ < p.arg.b.toNat + p.arg.n
      rw [toNat_add_of _ _ (by omega)]
      omega
  obtain ⟨h0a, h1a, h2a, hn, hA1, hB1⟩ := args s1 hpre1
  obtain ⟨h0b, h1b, h2b, -, hA2, hB2⟩ := args s2 hpre2
  have h0 : ∀ b, (E b).regs.read 0#5 = p.arg.a := @both (fun s => s.regs.read 0#5 = p.arg.a) h0a h0b
  have h1 : ∀ b, (E b).regs.read 1#5 = p.arg.b := @both (fun s => s.regs.read 1#5 = p.arg.b) h1a h1b
  have h2' : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 p.arg.n := @both (fun s => s.regs.read 2#5 = BitVec.ofNat 64 p.arg.n) h2a h2b
  have hA : ∀ b j, j < p.arg.n → IsReadable (E b).mem (p.arg.a + BitVec.ofNat 64 j) :=
    fun b => by
      cases b
      · rw [E1]; exact hA1
      · rw [E2]; exact hA2
  have hB : ∀ b j, j < p.arg.n → IsReadable (E b).mem (p.arg.b + BitVec.ofNat 64 j) :=
    fun b => by
      cases b
      · rw [E1]; exact hB1
      · rw [E2]; exact hB2
  have ra : ∀ pc : BitVec 64, pc ≠ 0x100481c#64 → ∀ w, pc ≠ (E w).regs.read 30 := by
    intro pc h w; rw [hra w]; exact h
  -- the run
  have main : Reach k E E (fun T => (∀ w, Fr (E w) (T w)) ∧ (∀ w, (T w).mem = (E w).mem) ∧
      (∀ w, (T w).pc = 0x100481c#64) ∧ (∀ w, retInt (T w) = 0#32 ↔
        readBytes (E w).mem p.arg.a p.arg.n = readBytes (E w).mem p.arg.b p.arg.n)) := by
    have gE : Good E := fun w => ⟨hcode w, hrun w, hdit w⟩
    by_cases hz : p.arg.n = 0
    · obtain ⟨T1, hT1⟩ : ∃ T1 : Bool → State, T1 = fun w => { E w with pc := 0x1006214#64 } := ⟨_, rfl⟩
      refine stepI 0x10061ec#64 0x51ec (.cbz .W64 false (.gpr 2#5) 0x28#64) T1 rfl gE hpc
        (ra _ (by decide)) (fun w => ?_) ?_
      · have : (E w).readReg .W64 (.gpr 2#5) = 0#64 := by
          show (E w).regs.read 2#5 = _
          rw [h2' w, hz]
        rw [hT1]
        simp only [execInstPure, this, Bool.false_eq_true, if_false, CpuState.setPC, hpc w]
        rfl
      have f1 : ∀ w, Fr (E w) (T1 w) := fun w => by
        rw [hT1]; exact (Fr.rfl' _).pc _ (E w).pstate
      have g1 : Good T1 := fun w => by rw [hT1]; exact gE w
      obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun w => { T1 w with
          regs := (T1 w).regs.write 0#5 0#64, pc := 0x1006218#64 } := ⟨_, rfl⟩
      refine stepI 0x1006214#64 0x5214 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) T2 rfl
        g1 (fun w => by rw [hT1]) (ra _ (by decide)) (fun w => ?_) ?_
      · rw [hT2, hT1]
        simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
          evalLogical, shiftVal, shift32]
      have f2 : ∀ w, Fr (E w) (T2 w) := fun w => by
        rw [hT2]; exact (f1 w).upd _ _ (T1 w).pstate (fun j hj => hi_write _ _ _ _ hj (by decide))
      have g2 : Good T2 := fun w => by rw [hT2]; exact g1 w
      obtain ⟨T3, hT3⟩ : ∃ T3 : Bool → State, T3 = fun w => { T2 w with pc := 0x100481c#64 } := ⟨_, rfl⟩
      refine stepI 0x1006218#64 0x5218 (.ret (.gpr 30#5)) T3 rfl g2 (fun w => by rw [hT2])
        (ra _ (by decide)) (fun w => ?_) ?_
      · have h30 : (T2 w).readReg64 (.gpr 30#5) = 0x100481c#64 := by
          show (T2 w).regs.read 30#5 = _
          rw [(f2 w).regs 30#5 (by decide)]; exact hra w
        rw [hT3]
        simp only [execInstPure, h30, CpuState.setPC]
      have f3 : ∀ w, Fr (E w) (T3 w) := fun w => by rw [hT3]; exact (f2 w).pc _ (T2 w).pstate
      have m3 : ∀ w, (T3 w).mem = (E w).mem := fun w => by rw [hT3, hT2, hT1]
      refine Reach.done (fun w => Or.inl ⟨(f3 w).status.trans (hrun w), by rw [hT3, hra w], (f3 w).sp⟩)
        ⟨f3, m3, fun w => by rw [hT3], fun w => ?_⟩
      have r0 : (T3 w).regs.read 0#5 = 0#64 := by
        rw [hT3]; show (T2 w).regs.read 0#5 = _; rw [hT2]
        show ((T1 w).regs.write 0#5 _).read 0#5 = _
        rw [read_write, if_pos rfl]
      rw [hz]
      refine iff_of_true ?_ rfl
      show ((T3 w).regs.read 0).setWidth 32 = 0#32
      rw [show (0 : BitVec 5) = 0#5 from rfl, r0]; rfl
    · obtain ⟨T1, hT1⟩ : ∃ T1 : Bool → State, T1 = fun w => { E w with pc := 0x10061f0#64 } := ⟨_, rfl⟩
      refine stepI 0x10061ec#64 0x51ec (.cbz .W64 false (.gpr 2#5) 0x28#64) T1 rfl gE hpc
        (ra _ (by decide)) (fun w => ?_) ?_
      · have : (E w).readReg .W64 (.gpr 2#5) = BitVec.ofNat 64 p.arg.n := h2' w
        have e : (BitVec.ofNat 64 p.arg.n == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        rw [hT1]
        simp only [execInstPure, this, e, Bool.false_eq_true, if_false, CpuState.advancePC, hpc w]
        rfl
      have f1 : ∀ w, Fr (E w) (T1 w) := fun w => by rw [hT1]; exact (Fr.rfl' _).pc _ (E w).pstate
      have g1 : Good T1 := fun w => by rw [hT1]; exact gE w
      obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun w => { T1 w with
          regs := (T1 w).regs.write 8#5 0#64, pc := 0x10061f4#64 } := ⟨_, rfl⟩
      refine stepI 0x10061f0#64 0x51f0 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) T2 rfl
        g1 (fun w => by rw [hT1]) (ra _ (by decide)) (fun w => ?_) ?_
      · rw [hT2, hT1]
        simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
          evalLogical, shiftVal, shift32]
      have f2 : ∀ w, Fr (E w) (T2 w) := fun w => by
        rw [hT2]; exact (f1 w).upd _ _ (T1 w).pstate (fun j hj => hi_write _ _ _ _ hj (by decide))
      have L : ∀ w, Loop (E w) (T2 w) p.arg.a p.arg.b p.arg.n 0 := fun w => by
        have rd : ∀ j : BitVec 5, j ≠ 8#5 → (T2 w).regs.read j = (E w).regs.read j := fun j hj => by
          rw [hT2]; show ((T1 w).regs.write 8#5 _).read j = _
          rw [read_write, if_neg hj, hT1]
        refine ⟨f2 w, by rw [hT2, hT1], by rw [hT2], ?_, ?_, ?_, ?_⟩
        · rw [rd _ (by decide), h0 w]; simp
        · rw [rd _ (by decide), h1 w]; simp
        · rw [rd _ (by decide), h2' w]; rfl
        · rw [hT2]; show ((T1 w).regs.write 8#5 _).read 8#5 = _
          rw [read_write, if_pos rfl]; rfl
      refine loop E p.arg.a p.arg.b p.arg.n hn hra hA hB hcode hrun hdit (fun T hD => ?_)
        p.arg.n 0 T2 (by omega) (by omega) L
      refine ⟨fun w => (hD w).fr, fun w => (hD w).mem, fun w => (hD w).pc, fun w => ?_⟩
      have r : retInt (T w) = (zx (acc (E w).mem p.arg.a p.arg.b p.arg.n)).setWidth 32 := by
        show ((T w).regs.read 0).setWidth 32 = _
        rw [show (0 : BitVec 5) = 0#5 from rfl, (hD w).x0]
      rw [r, readBytes_eq_iff, ← acc_eq_zero]
      unfold zx
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.zero_mod] at this ⊢
        rw [show BitVec.toNat (0 : BitVec 8) = 0 from rfl]
        have := (acc (E w).mem p.arg.a p.arg.b p.arg.n).isLt
        omega
      · intro h; rw [h]; rfl
  obtain ⟨tr, T, hr, hcl, hf, hm, hp, hpost⟩ := main (fun _ => Nat.le_refl _)
  have c := close_pure (sec := p.sec) (stackLo := p.stackLo) (sh := cmpShape p)
    (pubRet := fun _ => False) (E := E) (T := T) (by rw [E1, E2]; exact hlow) _ hra hrun hf hm hp
    (fun _ _ h => h.elim)
  have r1 := hr false
  have r2 := hr true
  rw [E1] at r1 c
  rw [E2] at r2
  have img : ∀ w, ImageLoaded (T w) := fun w => by
    have h : ImageLoaded (E w) := @both (fun s => ImageLoaded s) hi1 hi2 w
    unfold ImageLoaded at h ⊢
    rw [hm w]; exact h
  refine ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false, img true,
    (), c.1, ?_, ?_⟩
  · refine ⟨by rw [← E1]; exact (c.2 false).2, ?_⟩
    have := c.2 false
    rw [E1] at this
    exact ⟨this.1, by rw [← E1]; exact hpost false⟩
  · refine ⟨by rw [← E2]; exact (c.2 true).2, ?_⟩
    have := c.2 true
    rw [E2] at this
    exact ⟨this.1, by rw [← E2]; exact hpost true⟩

end Q772
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → MemcmpOk (kernelProgram k) :=
  fun k _ => Q772.memcmpOk k
