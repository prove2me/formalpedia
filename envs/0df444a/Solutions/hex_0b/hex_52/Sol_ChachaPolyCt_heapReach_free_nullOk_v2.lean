-- Prove2me | solution 1 for ChachaPolyCt.heapReach_free_nullOk_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T02:26:01.856348+00:00
-- url     : https://prove2.me/submissions/3a0ca730-d5d1-4235-8c24-41936dc44501

import Std.Tactic.BVDecide
import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

section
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
end

section
section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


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

/-! ## What a leaf call keeps -/

end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q805: `free(NULL)` (`ChachaPolyCt.heapReach_free_nullOk_v2`)

`free` at `0x100b318` is `b __libc_free`; `__libc_free` starts with `cbz x0, …` to a `ret`.
Three instructions, the same in both runs, no memory access: the return state is the entry
state with `pc := x30`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q805

theorem lowEq_mono' {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  obtain ⟨a, b, c, d, e, f, g, rest⟩ := h
  exact ⟨fun i hi => a i (fun x => hi (m.1 i x)), fun i hi => b i (fun x => hi (m.2.1 i x)),
    fun i hi => c i (fun x => hi (m.2.2.1 i x)), fun hi => d (fun x => hi (m.2.2.2.1 x)), e, f,
    fun x hx => g x (fun y => hx (m.2.2.2.2 x y)), rest⟩

theorem sub_heapSecOut (p : HeapArgs) (s : State) : Secrets.Sub p.sec (heapSecOut p s) :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ _ => trivial, fun _ => trivial,
    fun _ h => Or.inl h⟩

/-- `LowEq` survives setting both program counters to their (equal) return addresses. -/
theorem lowEq_ret {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h30 : s₁.regs.read 30 = s₂.regs.read 30) :
    LowEq S { s₁ with pc := s₁.regs.read 30 } { s₂ with pc := s₂.regs.read 30 } := by
  obtain ⟨a, b, c, d, e, f, g, hsp, _, rest⟩ := h
  exact ⟨a, b, c, d, e, f, g, hsp, h30, rest⟩

theorem freeSites_all :
    (returnSites freeAddr).all (fun r => decide (r.toNat < 0x1007000)) = true := by
  decide +kernel

theorem freeSites_lt : ∀ r ∈ returnSites freeAddr, r.toNat < 0x1007000 := by
  intro r hr
  have := List.all_eq_true.mp freeSites_all r hr
  simpa using this

theorem free_nullOk (k : State → State) :
    HeapFreeNullOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  intro env
  unfold CtCall
  refine ctCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hev1, hdit1, hsp1, hra1, hpre1, hx1⟩ := h1
  obtain ⟨hev2, hdit2, hsp2, hra2, hpre2, hx2⟩ := h2
  let E : Bool → State := fun b => bif b then s2 else s1
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · exact a
    · exact c
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hpc2 : s2.pc = freeAddr := by
    have := hlow.2.2.2.2.2.2.2.2.1; rw [← this]; exact hpc1
  have hpc : ∀ b, (E b).pc = 0x100b318#64 := @both (fun s => s.pc = 0x100b318#64) hpc1 hpc2
  have hrun : ∀ b, (E b).status = .Running := @both (fun s => s.status = .Running) hrun1 hrun2
  have gE : Good E := @both (fun s => Code s.mem ∧ s.status = .Running ∧ s.dit = true)
    ⟨code_of_loaded hi1, hrun1, hdit1⟩ ⟨code_of_loaded hi2, hrun2, hdit2⟩
  have hx0 : ∀ b, (E b).regs.read 0 = 0#64 := @both (fun s => s.regs.read 0 = 0#64) hx1 hx2
  have hra : ∀ b, ((E b).regs.read 30).toNat < 0x1007000 :=
    @both (fun s => (s.regs.read 30).toNat < 0x1007000) (freeSites_lt _ hra1) (freeSites_lt _ hra2)
  have ra : ∀ pcv : BitVec 64, 0x1007000 ≤ pcv.toNat → ∀ b, pcv ≠ (E b).regs.read 30 := by
    intro pcv h b e; have := hra b; rw [← e] at this; omega
  -- b __libc_free
  obtain ⟨T1, hT1⟩ : ∃ T1 : Bool → State, T1 = fun b => { E b with pc := 0x100b7d0#64 } := ⟨_, rfl⟩
  have main : Reach k E E (fun T => ∀ b, T b = { E b with pc := (E b).regs.read 30 }) := by
    refine stepI 0x100b318#64 0xa318 (.b 0x4b8#64) T1 rfl gE hpc (ra _ (by decide))
      (fun b => ?_) ?_
    · rw [hT1]; simp only [execInstPure, hpc b, CpuState.setPC]; rfl
    have g1 : Good T1 := fun b => by rw [hT1]; exact gE b
    -- cbz x0, 0x100bb28
    obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun b => { E b with pc := 0x100bb28#64 } :=
      ⟨_, rfl⟩
    refine stepI 0x100b7d0#64 0xa7d0 (.cbz .W64 false (.gpr 0#5) 0x358#64) T2 rfl g1
      (fun b => by rw [hT1]) (ra _ (by decide)) (fun b => ?_) ?_
    · have : (T1 b).readReg .W64 (.gpr 0#5) = 0#64 := by
        rw [hT1]; show (E b).regs.read 0#5 = _; exact hx0 b
      rw [hT2]
      simp only [execInstPure, this, Bool.false_eq_true, if_false, CpuState.setPC]
      rw [hT1]
      rfl
    have g2 : Good T2 := fun b => by rw [hT2]; exact gE b
    -- ret
    obtain ⟨T3, hT3⟩ : ∃ T3 : Bool → State, T3 = fun b => { E b with pc := (E b).regs.read 30 } :=
      ⟨_, rfl⟩
    refine stepI 0x100bb28#64 0xab28 (.ret (.gpr 30#5)) T3 rfl g2 (fun b => by rw [hT2])
      (ra _ (by decide)) (fun b => ?_) ?_
    · have h30 : (T2 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := by
        rw [hT2]; rfl
      rw [hT3]
      simp only [execInstPure, h30, CpuState.setPC]
      rw [hT2]
    refine Reach.done (fun b => Or.inl ⟨?_, ?_, ?_⟩) (fun b => by rw [hT3])
    · rw [hT3]; exact hrun b
    · rw [hT3]
    · rw [hT3]
  obtain ⟨tr, T, hr, hcl, hT⟩ := main (fun _ => Nat.le_refl _)
  have h30 : s1.regs.read 30 = s2.regs.read 30 := hlow.1 30 hpre1.2.2.2.1
  have post : ∀ b, (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) →
      HeapCallPre (HeapReach_v2 (kernelProgram k)) env p (E b) →
      EnvKept (E b) (T b) ∧ (T b).dit = (E b).dit ∧
        (HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) (E b) (T b) ∧
          HeapReach_v2 (kernelProgram k) env p.L p.R p.b p.n p.t (T b)) := by
    intro b _ hq
    rw [hT b]
    refine ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl,
      ⟨⟨hrun b, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      HeapReach_v2.frame hq.1 ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  have pre : ∀ b, HeapCallPre (HeapReach_v2 (kernelProgram k)) env p (E b) :=
    @both (fun s => HeapCallPre (HeapReach_v2 (kernelProgram k)) env p s) hpre1 hpre2
  refine ⟨T false, T true, tr, tr, hr false, hr true, ctTraceEquiv_of_clean hcl, ?_, ?_, (), ?_,
    post false hpre1.2.1 (pre false), post true hpre1.2.1 (pre true)⟩
  · rw [hT false]; exact hi1
  · rw [hT true]; exact hi2
  · rw [hT false, hT true]
    exact lowEq_ret (lowEq_mono' hlow (sub_heapSecOut p s1)) h30

end Q805

end
end

section
section
open Arm64 ChachaPolyCt

theorem ChachaPolyCt.heapReach_free_nullOk_dev :
    ∀ k, KernelOk k → HeapFreeNullOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) :=
  fun k _ => Q805.free_nullOk k

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapFreeNullOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  apply ChachaPolyCt.heapReach_free_nullOk_dev <;> assumption

end
