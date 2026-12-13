-- Prove2me | solution 1 for ChachaPolyCt.kernelSealOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T19:43:17.053871+00:00
-- url     : https://prove2.me/submissions/c5d2c1e5-772a-4634-8909-f307ac33ca2a

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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

theorem inRange_add (x : BitVec 64) (n i : Nat) (h : x.toNat + n < 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of x i (by omega)]
  omega

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]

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

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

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



/-- `x` is not among the `n` bytes at `a`. -/
def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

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

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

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

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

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

/-- `stp` of two doublewords, without write-back. -/
theorem stepStp (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h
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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h (fun b hb => hspf b hb)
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
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (sp + off).toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h (fun b hb => hspf b hb)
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
# q794 seal kernel: register-only instruction shapes, abstractly

Each shape changes only registers, vector registers, flags and the program counter; a GPR shape
writes only its destination. Nothing is said about the values: the seal contract is relational
and every value these instructions compute is data.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- `t` is `s` after register-only work writing at most the GPRs `D`. -/
structure Pure (D : List (BitVec 5)) (s t : State) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  status : t.status = s.status
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails
  os : t.os = s.os
  regs : ∀ j, j ∉ D → t.regs.read j = s.regs.read j

theorem Pure.refl (D : List (BitVec 5)) (s : State) : Pure D s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Pure.trans {D D' : List (BitVec 5)} {s t u : State} (h : Pure D s t) (g : Pure D' t u) :
    Pure (D ++ D') s u :=
  ⟨g.mem.trans h.mem, g.sp.trans h.sp, g.status.trans h.status, g.dit.trans h.dit, g.tp.trans h.tp,
    g.fpsr.trans h.fpsr, g.excl.trans h.excl, g.os.trans h.os,
    fun j hj => (g.regs j (fun h' => hj (List.mem_append_right _ h'))).trans
      (h.regs j (fun h' => hj (List.mem_append_left _ h')))⟩

theorem pure_v (s : State) (d : BitVec 5) (x : BitVec 128) (D : List (BitVec 5)) :
    Pure D s ((s.writeVReg128 d x).advancePC) ∧ ((s.writeVReg128 d x).advancePC).pc = s.pc + 4#64 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

theorem pure_nop (s : State) (D : List (BitVec 5)) :
    Pure D s s.advancePC ∧ s.advancePC.pc = s.pc + 4#64 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

theorem rd_wr (s : State) (w : Width) (d j : BitVec 5) (x : BitVec 64) (h : j ∉ [d]) :
    (s.writeReg w (.gpr d) x).regs.read j = s.regs.read j := by
  have hj : j ≠ d := by simpa using h
  simp only [CpuState.writeReg, CpuState.writeReg64]
  split <;> simp [RegFile.read, RegFile.write, hj]

def wrF (s : State) (w : Width) (rd : Reg) (x : BitVec 64) (o : Option PState) : State :=
  match o with
  | some ps => (s.writeReg w rd x).setPState ps
  | none => s.writeReg w rd x

theorem pure_g (s : State) (w : Width) (d : BitVec 5) (x : BitVec 64) (o : Option PState) :
    Pure [d] s (wrF s w (.gpr d) x o).advancePC ∧ (wrF s w (.gpr d) x o).advancePC.pc = s.pc + 4#64 := by
  cases o <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rd_wr s w d j x h⟩, rfl⟩

theorem pure_z (s : State) (w : Width) (x : BitVec 64) (o : Option PState) :
    Pure [] s (wrF s w .xzr x o).advancePC ∧ (wrF s w .xzr x o).advancePC.pc = s.pc + 4#64 := by
  cases o <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rfl⟩, rfl⟩

theorem pure_zr (s : State) (w : Width) (d : BitVec 5) (x : BitVec 64) :
    Pure [d] s (s.writeReg w (Reg.fromZRBits d) x).advancePC ∧
      (s.writeReg w (Reg.fromZRBits d) x).advancePC.pc = s.pc + 4#64 := by
  unfold Reg.fromZRBits
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rfl⟩, rfl⟩
  · exact pure_g s w d x none

/-- The register-only instruction shapes of the seal kernel. -/
inductive Op where
  | vadd (d n m : BitVec 5)
  | vsub (d n m : BitVec 5)
  | veor (d n m : BitVec 5)
  | vand (d n m : BitVec 5)
  | vorr (d n m : BitVec 5)
  | ushr20 (d n : BitVec 5)
  | sli12 (d n : BitVec 5)
  | ushr25 (d n : BitVec 5)
  | sli7 (d n : BitVec 5)
  | rev32 (d n : BitVec 5)
  | vnot (d n : BitVec 5)
  | tbl (d n m : BitVec 5)
  | zip1s (d n m : BitVec 5)
  | zip2s (d n m : BitVec 5)
  | zip1d (d n m : BitVec 5)
  | zip2d (d n m : BitVec 5)
  | ext (d n m : BitVec 5) (imm : BitVec 4)
  | dup (d n : BitVec 5)
  | ins (d n : BitVec 5) (imm5 : BitVec 5)
  | nop
  | umov0 (d n : BitVec 5)
  | umov1 (d n : BitVec 5)
  | umovb (d n : BitVec 5)
  | adds (d n m : BitVec 5)
  | add (d n m : BitVec 5)
  | sub (d n m : BitVec 5)
  | mul (d n m : BitVec 5)
  | umulh (d n m : BitVec 5)
  | adc (d n m : BitVec 5)
  | adcz (d n : BitVec 5)
  | adcs (d n m : BitVec 5)
  | sbcs (d n m : BitVec 5)
  | andi (d n : BitVec 5) (mask : BitVec 64)
  | orrz (d : BitVec 5) (mask : BitVec 64)
  | extr (d n m : BitVec 5) (lsb : Nat)
  | ubfm (d n : BitVec 5) (immr imms : Nat)
  | movz (d : BitVec 5) (imm : BitVec 16)
  | mov (d m : BitVec 5)
  | csel (d n m : BitVec 5) (c : CondCode)
  | neg (d m : BitVec 5)
  | subi (d n : BitVec 5) (imm : BitVec 12)
  | subsi (d n : BitVec 5) (imm : BitVec 12)
  | addsi (d n : BitVec 5) (imm : BitVec 12)
  | cmpi (n : BitVec 5) (imm : BitVec 12)
  | cmp (n m : BitVec 5)

def Op.instr : Op → Instr
  | .vadd d n m => .simdThreeSame true false 2#2 m 0x10#5 n d
  | .vsub d n m => .simdThreeSame true true 2#2 m 0x10#5 n d
  | .veor d n m => .simdThreeSame true true 0#2 m 3#5 n d
  | .vand d n m => .simdThreeSame true false 0#2 m 3#5 n d
  | .vorr d n m => .simdThreeSame true false 2#2 m 3#5 n d
  | .ushr20 d n => .simdImmShift true true 5#4 4#3 0#5 n d
  | .sli12 d n => .simdImmShift true true 5#4 4#3 0xa#5 n d
  | .ushr25 d n => .simdImmShift true true 4#4 7#3 0#5 n d
  | .sli7 d n => .simdImmShift true true 4#4 7#3 0xa#5 n d
  | .rev32 d n => .simdTwoRegMisc true true 1#2 0#5 n d
  | .vnot d n => .simdTwoRegMisc true true 0#2 5#5 n d
  | .tbl d n m => .simdTbl true m 0#2 false n d
  | .zip1s d n m => .simdPermute true 2#2 m 3#3 n d
  | .zip2s d n m => .simdPermute true 2#2 m 7#3 n d
  | .zip1d d n m => .simdPermute true 3#2 m 3#3 n d
  | .zip2d d n m => .simdPermute true 3#2 m 7#3 n d
  | .ext d n m imm => .simdExt true m imm n d
  | .dup d n => .simdInsDup true false 4#5 1#4 n d
  | .ins d n imm5 => .simdInsDup true false imm5 3#4 n d
  | .nop => .nop
  | .umov0 d n => .simdInsDup true false 8#5 7#4 n d
  | .umov1 d n => .simdInsDup true false 0x18#5 7#4 n d
  | .umovb d n => .simdInsDup false false 1#5 7#4 n d
  | .adds d n m => .addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .add d n m => .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .sub d n m => .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .mul d n m => .dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr
  | .umulh d n m => .dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr
  | .adc d n m => .addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr m)
  | .adcz d n => .addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr
  | .adcs d n m => .addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr m)
  | .sbcs d n m => .addSubCarry .W64 .SUBS (.gpr d) (.gpr n) (.gpr m)
  | .andi d n mask => .logicalImm .W64 .AND (.gpr d) (.gpr n) mask
  | .orrz d mask => .logicalImm .W64 .ORR (.gpr d) .xzr mask
  | .extr d n m lsb => .extr .W64 (.gpr d) (.gpr n) (.gpr m) lsb
  | .ubfm d n immr imms => .bitfield .W64 .UBFM (.gpr d) (.gpr n) immr imms
  | .movz d imm => .moveWide .W64 .MOVZ (.gpr d) imm 0
  | .mov d m => .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0
  | .csel d n m c => .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c
  | .neg d m => .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0
  | .subi d n imm => .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false
  | .subsi d n imm => .addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false
  | .addsi d n imm => .addSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false
  | .cmpi n imm => .addSubImm .W64 .SUBS .xzr (.gpr n) imm false
  | .cmp n m => .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0

/-- The GPRs a shape may write. -/
def Op.dst : Op → List (BitVec 5)
  | .umov0 d _ | .umov1 d _ | .umovb d _ | .adds d _ _ | .add d _ _ | .sub d _ _ | .mul d _ _
  | .umulh d _ _ | .adc d _ _ | .adcz d _ | .adcs d _ _ | .sbcs d _ _ | .andi d _ _ | .orrz d _
  | .extr d _ _ _ | .ubfm d _ _ _ | .movz d _ | .mov d _ | .csel d _ _ _ | .neg d _ | .subi d _ _
  | .subsi d _ _ | .addsi d _ _ => [d]
  | _ => []

def Op.ok : Op → Bool
  | .ins _ _ imm5 => imm5.extractLsb' 0 4 != 0#4
  | _ => true

theorem op_exec (op : Op) (hok : op.ok = true) (s : State) :
    Pure op.dst s (execInstPure op.instr s) ∧ (execInstPure op.instr s).pc = s.pc + 4#64 := by
  cases op
  case ins d n imm5 =>
    have h : (imm5.extractLsb' 0 4 == 0#4) = false := by simpa [Op.ok] using hok
    simp (config := { decide := true }) only [Op.instr, Op.dst, execInstPure, h, if_true, if_false,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
      Bool.or_false, Bool.false_or, Bool.false_eq_true]
    exact pure_v _ _ _ _
  all_goals
    simp (config := { decide := true }) only [Op.instr, Op.dst, execInstPure, execAddSubShift,
      execAddSubCarry, execDataProc3, execLogicalImm, execLogicalShift, execBitfield, execMoveWide,
      execCondSelect, execAddSubImm, if_true, if_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or,
      Bool.false_eq_true]
  all_goals first
    | exact pure_v _ _ _ _
    | exact pure_nop _ _
    | exact pure_zr _ _ _ _
    | exact pure_g _ _ _ _ none
    | (generalize evalAddSub _ _ _ _ _ = p; obtain ⟨r, o⟩ := p; first
        | exact pure_g s .W64 _ r o | exact pure_z s .W64 r o)
    | (generalize evalLogical _ _ _ _ _ = p; obtain ⟨r, o⟩ := p; first
        | exact pure_g s .W64 _ r o | exact pure_z s .W64 r o)

theorem op_eff (op : Op) : isDitCovered op.instr = true ∧
    (∀ s s' : State, instEffectsBase s s' op.instr = []) ∧ op.instr ≠ .system false 0#16 := by
  cases op <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

end Q794S
end

section
/-!
# q794 seal kernel: running blocks of register-only instructions in lockstep
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The address of file offset `o` of the code segment. -/
abbrev pcOf (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

/-- Both runs return to the kernel's only call site. -/
def RA (s₀ : Bool → State) : Prop := ∀ b, (s₀ b).regs.read 30 = 0x10040ec#64

/-- The helper and the seal kernel: offsets `[0x5900, 0x6bc0)`. -/
def InK (o : Nat) : Prop := 0x5900 ≤ o ∧ o + 4 ≤ 0x6bc0 ∧ o % 4 = 0

theorem inK_ho {o : Nat} (h : InK o) : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) :=
  ⟨by have := h.2.1; omega, Or.inr (by have := h.1; omega)⟩

theorem inK_ra {o : Nat} (hR : RA s₀) (h : InK o) : ∀ b, pcOf o ≠ (s₀ b).regs.read 30 := by
  intro b e
  rw [hR b] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat] at this
  have h1 := h.1; have h2 := h.2.1
  simp at this
  omega

theorem pcOf_add (o n : Nat) : pcOf o + BitVec.ofNat 64 n = pcOf (o + n) := by
  rw [pcOf, pcOf, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pcOf_add4 (o : Nat) : pcOf o + 4#64 = pcOf (o + 4) := pcOf_add o 4

theorem good_pure {S T : Bool → State} {D : Bool → List (BitVec 5)} (hg : Good S)
    (h : ∀ b, Pure (D b) (S b) (T b)) : Good T := fun b =>
  ⟨(h b).mem ▸ (hg b).1, (h b).status.trans (hg b).2.1, (h b).dit.trans (hg b).2.2⟩

/-- One instruction, the next states given. -/
theorem kx (hR : RA s₀) (o : Nat) (hk : InK o) (i : Instr) (eff : List Effect) {S : Bool → State}
    (T : Bool → State) (hdec : decode (word o) = some i) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hx : ∀ b, execInstPure i (S b) = T b) (he : ∀ b, instEffects (S b) (T b) i = eff)
    (hc : Clean eff)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach k s₀ T Q) : Reach k s₀ S Q :=
  step (pcOf o) o i eff (fun b _ => T b) hdec rfl (inK_ho hk) hk.2.2 hi hg hpc (inK_ra hR hk) hx he
    hc h hsp

/-- One register-only instruction without effects, the next states given. -/
theorem kxp (hR : RA s₀) (o : Nat) (hk : InK o) (i : Instr) {S : Bool → State}
    (T : Bool → State) (hdec : decode (word o) = some i)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach k s₀ T Q)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) : Reach k s₀ S Q := by
  refine kx hR o hk i [] T hdec hi hg hpc hx (fun b => ?_) clean_nil hsp h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-- A block of register-only instructions: the continuation is asked for every outcome. -/
theorem kblk (hR : RA s₀) (l : List Op) (hok : l.all Op.ok = true) (o : Nat)
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x6bc0) (h4 : o % 4 = 0)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T : Bool → State, (∀ b, Pure (l.flatMap Op.dst) (S b) (T b)) →
      (∀ b, (T b).pc = pcOf (o + 4 * l.length)) →
      (∀ b, T b = l.foldl (fun s op => execInstPure op.instr s) (S b)) → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  induction l generalizing o S with
  | nil => exact h S (fun b => Pure.refl _ _) (fun b => by simpa using hpc b) (fun b => rfl)
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_eff op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hr' : 0x5900 ≤ o ∧ o + 4 * (l.length + 1) ≤ 0x6bc0 := by
      simpa only [List.length_cons] using hr
    have hk : InK o := ⟨hr.1, by omega, h4⟩
    have ex := fun b => op_exec op hok.1 (S b)
    refine kxp hR o hk op.instr (fun b => execInstPure op.instr (S b)) (by simpa using d0) hg hpc
      (fun b => rfl) (fun b hb => by rw [(ex b).1.sp]; exact hb) ?_ c.2.2 c.1 c.2.1
    refine ih hok.2 (o + 4) (fun n hn => ?_) (by omega) (by omega)
      (good_pure hg (fun b => (ex b).1)) (fun b => by rw [(ex b).2, hpc b, pcOf_add4]) ?_
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · intro T hT hTpc hTe
      refine h T (fun b => ?_) ?_ (fun b => hTe b)
      rotate_left
      · intro b
        rw [hTpc b, List.length_cons, show o + 4 + 4 * l.length = o + 4 * (l.length + 1) by omega]
      have := ((ex b).1).trans (hT b)
      simpa [List.flatMap_cons] using this

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q794S
end

section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

end Q772

namespace Q772

end Q772
end

section
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The parts of the machine state the Poly1305 code changes (besides the program counter). -/
structure Vw where
  r : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  m : Memory
  v : BitVec 5 → BitVec 128

def setR (V : Vw) (d : BitVec 5) (x : BitVec 64) : Vw :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.v⟩
def setM (V : Vw) (m : Memory) : Vw := ⟨V.r, V.sp, V.ps, m, V.v⟩
def setVr (V : Vw) (d : BitVec 5) (x : BitVec 128) : Vw :=
  ⟨V.r, V.sp, V.ps, V.m, fun i => if i = d then x else V.v i⟩

def set (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = d then x else r i

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

include hm

omit hn

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

@[simp] theorem setR_r (V : Vw) (d x) : (setR V d x).r = set V.r d x := rfl
@[simp] theorem setR_m (V : Vw) (d x) : (setR V d x).m = V.m := rfl
@[simp] theorem setR_v (V : Vw) (d x) : (setR V d x).v = V.v := rfl
@[simp] theorem setR_sp (V : Vw) (d x) : (setR V d x).sp = V.sp := rfl
@[simp] theorem setM_r (V : Vw) (m) : (setM V m).r = V.r := rfl
@[simp] theorem setM_m (V : Vw) (m) : (setM V m).m = m := rfl
@[simp] theorem setM_v (V : Vw) (m) : (setM V m).v = V.v := rfl
@[simp] theorem setM_sp (V : Vw) (m) : (setM V m).sp = V.sp := rfl
@[simp] theorem setVr_r (V : Vw) (d x) : (setVr V d x).r = V.r := rfl
@[simp] theorem setVr_m (V : Vw) (d x) : (setVr V d x).m = V.m := rfl

end Q772.Poly
end

section
/-!
# q772 Poly1305: straight-line runs of register instructions

`sem i V` is what the semantics itself does to the registers, `sp` and flags for a register
instruction `i`; `kblk` runs a whole list of them in one step.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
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

theorem got_img : ∀ a, InGot a → InImage a := fun a h => frozen_img a (Or.inl h)

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun a h => Or.inl h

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
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

end Q772
end

section
open Arm64 ChachaPolyCt
namespace Q772

end Q772
end

section
open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

end Q772
end

section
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


def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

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


end Q772
end

section
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

/-- The image stays loaded: only writable bytes outside the GOT change. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InGot x)
    (hf : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      ¬ A (r.start + BitVec.ofNat 64 i)) : ImageLoaded s' := by
  have mr : ∀ x, s.mem.metaReadable x = true → s'.mem.metaReadable x = true := by
    intro x hx
    have hp := w.perm x
    have hv := w.vm x
    unfold Mem.metaReadable at hx ⊢
    unfold Mem.perm at hp
    unfold Mem.vmMeta at hv
    rcases h1 : s.mem.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      rcases h2 : s'.mem.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
      rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
    simp only [] at hx
    rw [hv]; exact hx
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, mr _ b, (w.rd _ (hf r hr hfr i hi)).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

end Q772
end

section
/-!
# q772 Poly1305: the closing step shared by the three contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

def Foot (sh : PlainShape) (stackLo sp : BitVec 64) (a : BitVec 64) : Prop :=
  PlainOut sh a ∨ stackBelow stackLo sp a

end Q772.Poly
end

section
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

section
variable (m : Memory) (B : BitVec 64) (j o : Nat)

end

/-! ## Word values -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

end

end Q772.Poly
end

section
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the five masked limbs of `init` are the clamped `r` (copied from q679) -/

namespace Q772.Poly

open Poly1305Boringssl

end Q772.Poly
end

section
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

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

end Q772.Poly
end

section
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

/-! ## Instructions -/

/-! ## Memory -/

/-! ## The loop -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setSp (V : Vw) (x : BitVec 64) : Vw := ⟨V.r, x, V.ps, V.m, V.v⟩

@[simp] theorem setSp_r (V : Vw) (x : BitVec 64) : (setSp V x).r = V.r := rfl
@[simp] theorem setSp_sp (V : Vw) (x : BitVec 64) : (setSp V x).sp = x := rfl
@[simp] theorem setSp_m (V : Vw) (x : BitVec 64) : (setSp V x).m = V.m := rfl
@[simp] theorem setSp_v (V : Vw) (x : BitVec 64) : (setSp V x).v = V.v := rfl

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
/-!
# q772 Poly1305: more step lemmas (byte loads and stores, `ldr x`, pre/post-indexed pairs, `bl`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
end

section
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setPs (V : Vw) (x : PState) : Vw := ⟨V.r, V.sp, x, V.m, V.v⟩

@[simp] theorem setPs_r (V : Vw) (x : PState) : (setPs V x).r = V.r := rfl
@[simp] theorem setPs_sp (V : Vw) (x : PState) : (setPs V x).sp = V.sp := rfl
@[simp] theorem setPs_m (V : Vw) (x : PState) : (setPs V x).m = V.m := rfl
@[simp] theorem setPs_v (V : Vw) (x : PState) : (setPs V x).v = V.v := rfl
@[simp] theorem setPs_ps (V : Vw) (x : PState) : (setPs V x).ps = x := rfl

/-- The flags of `cmp a, b`. -/
def cmpf (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem cmpf_c (a b : BitVec 64) : (cmpf a b).c = decide (b.toNat ≤ a.toNat) := by
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = a.toNat + (2 ^ 64 - b.toNat) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    have := a.isLt
    have := b.isLt
    omega
  show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65))).msb = _
  rw [BitVec.msb_eq_decide, e]
  have := a.isLt
  have := b.isLt
  rw [decide_eq_decide]
  omega

theorem cmpf_z (a b : BitVec 64) : (cmpf a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub_res, beq_eq_decide, decide_eq_decide]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

/-! ## Copies into the buffer -/

section
variable {m0 m : Memory} {B src : BitVec 64} {u c i : Nat}

end

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
/-! # q794 seal: condition flags of `cmp`/`subs` on small (nonnegative) operands -/

open Arm64 ChachaPolyCt Q772 Q772.Poly

namespace Q794S

theorem cmpf_nv (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (cmpf a b).v = false ∧ (cmpf a b).n = decide (a.toNat < b.toNat) := by
  have hs : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65)).toNat
      = (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by
    have mb : (~~~b).msb = true := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_not]; simp; omega
    have ma : a.msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp only [if_true, BitVec.toNat_add, BitVec.toNat_signExtend, mb, ma, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat, Bool.false_eq_true, if_false]
    omega
  have hr : ((AddWithCarry64 a (~~~b) true).1).toNat = (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 := by
    rw [sub_res, BitVec.toNat_sub]; omega
  have hr' : (AddWithCarry64 a (~~~b) true).1.msb = decide (a.toNat < b.toNat) := by
    rw [BitVec.msb_eq_decide, hr]
    by_cases h : a.toNat < b.toNat
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  refine ⟨?_, hr'⟩
  show ((((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65))).msb != (AddWithCarry64 a (~~~b) true).1.msb) = false
  rw [hr', BitVec.msb_eq_decide, hs]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true]
    have : 2 ^ (65 - 1) ≤ (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by omega
    simp only [this, decide_true]; rfl
  · simp only [h, decide_false]
    have : ¬ 2 ^ (65 - 1) ≤ (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by omega
    simp only [this, decide_false]; rfl

theorem cond_ge (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .GE (cmpf a b) = decide (b.toNat ≤ a.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem cond_lt (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .LT (cmpf a b) = decide (a.toNat < b.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n]
  by_cases h : a.toNat < b.toNat <;> simp [h]

theorem cond_gt (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmpf a b) = decide (b.toNat < a.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n, cmpf_z]
  by_cases h : a.toNat < b.toNat
  · have : a ≠ b := fun e => by subst e; omega
    simp [h, this]; omega
  · by_cases e : a = b
    · subst e; simp
    · have : a.toNat ≠ b.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      simp [h, e]; omega

theorem cond_le (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .LE (cmpf a b) = decide (a.toNat ≤ b.toNat) := by
  have := cond_gt a b ha hb
  simp only [ConditionHolds] at this ⊢
  rw [this]
  by_cases h : b.toNat < a.toNat <;> simp [h] <;> omega

theorem cond_hi (a b : BitVec 64) :
    ConditionHolds .HI (cmpf a b) = decide (b.toNat < a.toNat) := by
  simp only [ConditionHolds, cmpf_c, cmpf_z]
  by_cases e : a = b
  · subst e; simp
  · have : a.toNat ≠ b.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    by_cases h : b.toNat ≤ a.toNat <;> simp [h, e] <;> omega

theorem toNat_imm (k : Nat) (hk : k < 4096) : ((BitVec.ofNat 12 k).zeroExtend 64).toNat = k := by
  simp [BitVec.toNat_setWidth]; omega

theorem toNat_ofNat_lt (v : Nat) (hv : v < 2 ^ 63) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; omega

theorem lt_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .LT (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (v < k) := by
  rw [cond_lt _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem le_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .LE (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (v ≤ k) := by
  rw [cond_le _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem gt_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .GT (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k < v) := by
  rw [cond_gt _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem ge_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .GE (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k ≤ v) := by
  rw [cond_ge _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem hi_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .HI (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k < v) := by
  rw [cond_hi, toNat_ofNat_lt v hv, toNat_imm k hk]

theorem ofNat_subk (j k : Nat) (hk : k < 4096) (h : k ≤ j) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_imm k hk]
  omega

theorem add_ofNat2 (a : BitVec 64) (x i : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (x + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem inbuf_add (x : BitVec 64) (len w i : Nat) (hb : x.toNat + len ≤ 2 ^ 64) (h : w + i < len) :
    InBuf (x, len) (x + BitVec.ofNat 64 w + BitVec.ofNat 64 i) := by
  rw [add_ofNat2]
  unfold InBuf InRange
  simp only
  rw [Q772.toNat_add_of x _ (by omega)]
  omega

end Q794S
end

section
/-!
# q794 seal kernel: the invariant after the prologue

`Pub`: the public parameters (shared by both runs). `Env`: fixed facts about one run's entry state
`E` and its memory `M1` right after the prologue. `InvB`: what holds at every later step of that
run until the tag store: only the output buffer changed since `M1`, `sp` is the frame's, `x19`-`x28`
and the environment registers are the entry ones.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

structure Pub where
  out : BitVec 64
  inp : BitVec 64
  n : Nat
  ad : BitVec 64
  adLen : Nat
  data : BitVec 64
  ex : BitVec 64
  exLen : Nat
  sp0 : BitVec 64

/-- A byte of the output buffer. -/
def OutB (P : Pub) (a : BitVec 64) : Prop := InBuf (P.out, P.n) a

/-- A byte of the 80-byte frame. -/
def Frame (P : Pub) (a : BitVec 64) : Prop := InRange (P.sp0 - 80#64) 80 a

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
  have hlt := (m.read64 a).isLt
  rw [readLe_read64, h] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Fixed facts of one run. `A` is the call's footprint (outputs and the stack below `sp0`). -/
structure Env (P : Pub) (A : BitVec 64 → Prop) (E : State) (M1 : Memory) : Prop where
  code : Code E.mem
  aRw : ∀ a, A a → IsRw E.mem a
  outA : ∀ a, OutB P a → A a
  dataA : ∀ a, InBuf (P.data, 64) a → A a
  frameA : ∀ a, Frame P a → A a
  w1 : Wrote (Frame P) E.mem M1
  rdInp : ∀ a, InBuf (P.inp, P.n) a → IsReadable E.mem a
  rdAd : ∀ a, InBuf (P.ad, P.adLen) a → IsReadable E.mem a
  rdEx : ∀ a, InBuf (P.ex, P.exLen) a → IsReadable E.mem a
  rdRo : ∀ i, i < 64 → IsReadable E.mem (0x1000400#64 + BitVec.ofNat 64 i)
  bOut : P.out.toNat + P.n ≤ 2 ^ 64
  bInp : P.inp.toNat + P.n ≤ 2 ^ 64
  bAd : P.ad.toNat + P.adLen ≤ 2 ^ 64
  bEx : P.ex.toNat + P.exLen ≤ 2 ^ 64
  bData : P.data.toNat + 64 ≤ 2 ^ 64
  nLt : P.n + P.exLen < 2 ^ 38 - 64
  adLt : P.adLen < 2 ^ 63
  spLo : 1024 ≤ P.sp0.toNat
  spHi : P.sp0.toNat ≤ 2 ^ 48
  spAl : P.sp0.toNat % 16 = 0
  dataNotOut : ∀ a, InBuf (P.data, 64) a → ¬ OutB P a
  dataNotFrame : ∀ a, InBuf (P.data, 64) a → ¬ Frame P a
  outNotFrame : ∀ a, OutB P a → ¬ Frame P a
  exAt : readLe E.mem (P.data + 48#64) 8 = P.ex.toNat
  exLenAt : readLe E.mem (P.data + 56#64) 8 = P.exLen
  status : E.status = .Running
  dit : E.dit = true
  spE : E.sp = P.sp0

/-- Every step after the prologue. -/
structure InvB (P : Pub) (E : State) (M1 : Memory) (s : State) : Prop where
  status : s.status = .Running
  dit : s.dit = true
  tp : s.tpidrEl0 = E.tpidrEl0
  fpsr : s.fpsr = E.fpsr
  excl : s.exclFails = E.exclFails
  os : s.os = E.os
  sp : s.sp = P.sp0 - 80#64
  w2 : Wrote (OutB P) M1 s.mem
  hi : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → s.regs.read i = E.regs.read i

/-- Both runs. -/
structure Ctx where
  P : Pub
  A : BitVec 64 → Prop
  E : Bool → State
  M1 : Bool → Memory
  env : ∀ b, Env P A (E b) (M1 b)
  ra : RA E

def I (C : Ctx) (S : Bool → State) : Prop := ∀ b, InvB C.P (C.E b) (C.M1 b) (S b)

/-- The registers a block may write without breaking `InvB`. -/
def Scratch (D : List (BitVec 5)) : Prop := ∀ j ∈ D, j.toNat < 19 ∨ j.toNat = 29 ∨ j.toNat = 30

instance (D : List (BitVec 5)) : Decidable (Scratch D) := by unfold Scratch; infer_instance

section
variable {P : Pub} {A : BitVec 64 → Prop} {E : State} {M1 : Memory} {s t : State}

theorem InvB.wrote (hE : Env P A E M1) (h : InvB P E M1 s) : Wrote A E.mem s.mem :=
  (hE.w1.mono hE.frameA).trans (h.w2.mono hE.outA)

theorem InvB.readable (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64}
    (ha : IsReadable E.mem a) : IsReadable s.mem a :=
  readable_congr ((h.wrote hE).perm a) ((h.wrote hE).vm a) ha

theorem InvB.rw (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64}
    (ha : IsRw E.mem a) : IsRw s.mem a := (h.wrote hE).isRw ha

theorem InvB.canRead (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64} {n : Nat}
    (ha : ∀ i, i < n → IsReadable E.mem (a + BitVec.ofNat 64 i)) : s.mem.canRead a n = true :=
  Poly.canRead_of n a fun i hi => h.readable hE (ha i hi)

theorem InvB.rwN (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64} {n : Nat}
    (ha : ∀ i, i < n → A (a + BitVec.ofNat 64 i)) : RwN s.mem a n :=
  fun i hi => h.rw hE (hE.aRw _ (ha i hi))

theorem InvB.code (hE : Env P A E M1) (h : InvB P E M1 s) : Code s.mem := by
  intro i hi
  obtain ⟨hp, hr⟩ := hE.code i hi
  have w := h.wrote hE
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ (fun ha => ?_), hr]
  have := (hE.aRw _ ha).1
  rw [hp] at this
  cases this

theorem InvB.of_pure (h : InvB P E M1 s) {D : List (BitVec 5)} (hp : Pure D s t) (hD : Scratch D) :
    InvB P E M1 t := by
  refine ⟨hp.status.trans h.status, hp.dit.trans h.dit, hp.tp.trans h.tp, hp.fpsr.trans h.fpsr,
    hp.excl.trans h.excl, hp.os.trans h.os, hp.sp.trans h.sp, hp.mem ▸ h.w2, fun i h1 h2 h3 => ?_⟩
  rw [hp.regs i (fun hi => by have := hD i hi; omega)]
  exact h.hi i h1 h2 h3

end

theorem I.good {C : Ctx} {S : Bool → State} (h : I C S) : Good S := fun b =>
  ⟨(h b).code (C.env b), (h b).status, (h b).dit⟩

theorem I.of_pure {C : Ctx} {S T : Bool → State} (h : I C S) {D : List (BitVec 5)}
    (hp : ∀ b, Pure D (S b) (T b)) (hD : Scratch D) : I C T := fun b => (h b).of_pure (hp b) hD

theorem sp80 {P : Pub} (h : 1024 ≤ P.sp0.toNat) : (P.sp0 - 80#64).toNat = P.sp0.toNat - 80 := by
  rw [BitVec.toNat_sub]; simp; omega

theorem I.sp_le {C : Ctx} {S T : Bool → State} (hT : I C T) :
    ∀ b, (S b).sp.toNat ≤ (C.E b).sp.toNat → (T b).sp.toNat ≤ (C.E b).sp.toNat := by
  intro b _
  rw [(hT b).sp, (C.env b).spE, sp80 (C.env b).spLo]
  omega

end Q794S
end

section
/-!
# q794 seal kernel: steps under the invariant (blocks, exact register values, branches)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-! ## Exact values of the public-register instructions -/

section
variable (s : State)

theorem rr (j : BitVec 5) (h : j ≠ 31#5) : s.readReg .W64 (.gpr j) = s.regs.read j := by
  simp [CpuState.readReg, CpuState.readReg64, h]

theorem wr_same (d : BitVec 5) (x : BitVec 64) (h : d ≠ 31#5) :
    (s.writeReg .W64 (.gpr d) x).regs.read d = x := by
  simp [CpuState.writeReg, CpuState.writeReg64, h, RegFile.read, RegFile.write]

theorem v_subi (d n : BitVec 5) (i : BitVec 12) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    (execInstPure (Op.subi d n i).instr s).regs.read d = s.regs.read n - i.zeroExtend 64 := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, Poly.subc64, ite_true, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_subsi (d n : BitVec 5) (i : BitVec 12) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    (execInstPure (Op.subsi d n i).instr s).regs.read d = s.regs.read n - i.zeroExtend 64 ∧
    (execInstPure (Op.subsi d n i).instr s).pstate = Poly.cmpf (s.regs.read n) (i.zeroExtend 64) := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, if_true, Poly.cmpf, ite_true, CpuState.advancePC, CpuState.setPState]
  exact ⟨by rw [wr_same _ d _ hd, Poly.subc64], trivial⟩

theorem v_cmpi (n : BitVec 5) (i : BitVec 12) (hn : n ≠ 31#5) :
    (execInstPure (Op.cmpi n i).instr s).pstate = Poly.cmpf (s.regs.read n) (i.zeroExtend 64) := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, if_true, Poly.cmpf]
  rfl

theorem v_cmp (n m : BitVec 5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.cmp n m).instr s).pstate = Poly.cmpf (s.regs.read n) (s.regs.read m) := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, if_true, Poly.cmpf]
  rfl

theorem v_movz (d : BitVec 5) (i : BitVec 16) (hd : d ≠ 31#5) :
    (execInstPure (Op.movz d i).instr s).regs.read d = i.zeroExtend 64 := by
  simp only [Op.instr, execInstPure, execMoveWide, CpuState.advancePC]
  rw [wr_same _ d _ hd]
  exact BitVec.shiftLeft_zero _

theorem v_mov (d m : BitVec 5) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.mov d m).instr s).regs.read d = s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  have z : s.readReg .W64 .xzr = 0#64 := rfl
  simp only [Op.instr, execInstPure, execLogicalShift, evalLogical, rr s m hm, e, z,
    BitVec.zero_or, CpuState.advancePC]
  exact wr_same _ d _ hd

theorem v_add (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.add d n m).instr s).regs.read d = s.regs.read n + s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, Poly.addc64, ite_false, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_sub (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.sub d n m).instr s).regs.read d = s.regs.read n - s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, if_true, Poly.subc64, ite_true, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_csel (d n m : BitVec 5) (c : CondCode) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.csel d n m c).instr s).regs.read d =
      if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m := by
  simp only [Op.instr, execInstPure, execCondSelect, rr s n hn, rr s m hm, CpuState.advancePC]
  split <;> exact wr_same _ d _ hd

end

/-! ## Steps under the invariant -/

instance (o : Nat) : Decidable (InK o) := by unfold InK; infer_instance

/-- Decode check of a block, by `decide +kernel`. -/
def DecOk (o : Nat) (l : List Op) : Prop :=
  (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)

instance (o : Nat) (l : List Op) : Decidable (DecOk o l) := by unfold DecOk; infer_instance

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem cblk (l : List Op) (o : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure (l.flatMap Op.dst) (S b) (T b)) →
      (∀ b, (T b).pc = pcOf (o + 4 * l.length)) →
      (∀ b, T b = l.foldl (fun s op => execInstPure op.instr s) (S b)) → Reach k C.E T Q)
    (hok : l.all Op.ok = true := by decide) (hdl : DecOk o l := by decide +kernel)
    (hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x6bc0 := by decide) (h4 : o % 4 = 0 := by decide)
    (hD : Scratch (l.flatMap Op.dst) := by decide) :
    Reach k C.E S Q :=
  kblk C.ra l hok o (dec_ops o l hdl) hr h4 hI.good hpc
    (fun T hp hpc' he => h T (hI.of_pure hp hD) hp hpc' he)

/-- One register instruction, its result given. -/
theorem cop (op : Op) (o : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure op.dst (S b) (T b)) → (∀ b, (T b).pc = pcOf (o + 4)) →
      (∀ b, T b = execInstPure op.instr (S b)) → Reach k C.E T Q)
    (hok : op.ok = true := by decide) (hdl : decode (word o) = some op.instr := by decide +kernel)
    (hk : InK o := by decide) (hD : Scratch op.dst := by decide) :
    Reach k C.E S Q := by
  have ex := fun b => op_exec op hok (S b)
  have c := op_eff op
  refine kxp C.ra o hk op.instr (fun b => execInstPure op.instr (S b)) hdl hI.good hpc (fun b => rfl)
    (I.sp_le (hI.of_pure (fun b => (ex b).1) hD)) ?_ c.2.2 c.1 c.2.1
  exact h _ (hI.of_pure (fun b => (ex b).1) hD) (fun b => (ex b).1)
    (fun b => by rw [(ex b).2, hpc b, pcOf_add4]) (fun b => rfl)

theorem pure_setPC (s : State) (D : List (BitVec 5)) (x : BitVec 64) : Pure D s (s.setPC x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A branch to `tgt` (taken `b.cond`, `b`, `cbz`): the continuation. -/
abbrev BrK (k : State → State) (C : Ctx) (S : Bool → State) (D : List (BitVec 5)) (tgt : Nat)
    (Q : (Bool → State) → Prop) : Prop :=
  ∀ T, I C T → (∀ b, Pure D (S b) (T b)) → (∀ b, (T b).pstate = (S b).pstate) →
    (∀ b, (T b).pc = pcOf tgt) → Reach k C.E T Q

theorem cjump (o tgt : Nat) (i : Instr) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hx : ∀ b, execInstPure i (S b) = (S b).setPC (pcOf tgt))
    (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some i) (hk : InK o)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) : Reach k C.E S Q := by
  have hT : I C (fun b => (S b).setPC (pcOf tgt)) := hI.of_pure (fun b => pure_setPC _ [] _) (by decide)
  exact kxp C.ra o hk i _ hdl hI.good hpc hx (I.sp_le hT)
    (h _ hT (fun b => pure_setPC _ _ _) (fun b => rfl) (fun b => rfl)) hi hcov hbase

theorem cbt (o tgt : Nat) (c : CondCode) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hc : ∀ b, ConditionHolds c (S b).pstate = true)
    (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.bCond c off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q :=
  cjump o tgt _ hI hpc (fun b => by simp only [execInstPure, hc b, if_true, hpc b, ht]) h hdl hk
    (by simp) rfl (fun _ _ => rfl)

theorem cbn (o : Nat) (c : CondCode) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hc : ∀ b, ConditionHolds c (S b).pstate = false)
    (h : BrK k C S [] (o + 4) Q)
    (hdl : decode (word o) = some (.bCond c off) := by decide +kernel) (hk : InK o := by decide) :
    Reach k C.E S Q :=
  cjump o (o + 4) _ hI hpc (fun b => by
    simp only [execInstPure, hc b, Bool.false_eq_true, if_false, CpuState.advancePC, hpc b,
      pcOf_add4]; rfl) h hdl hk (by simp) rfl (fun _ _ => rfl)

theorem cb (o tgt : Nat) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.b off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q :=
  cjump o tgt _ hI hpc (fun b => by simp only [execInstPure, hpc b, ht]) h hdl hk
    (by simp) rfl (fun _ _ => rfl)

/-- `cbz`/`cbnz` taken (`cbz` iff `nz = false`). -/
theorem ccbt (o tgt : Nat) (nz : Bool) (n : BitVec 5) (off : BitVec 64) (v : BitVec 64) {S : Bool → State}
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hv : ∀ b, (S b).regs.read n = v) (hz : (v == 0#64) = !nz) (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.cbz .W64 nz (.gpr n) off) := by decide +kernel)
    (hk : InK o := by decide) (ht : pcOf o + off = pcOf tgt := by decide)
    (hn : n ≠ 31#5 := by decide) : Reach k C.E S Q := by
  refine cjump o tgt _ hI hpc (fun b => ?_) h hdl hk (by simp) rfl (fun _ _ => rfl)
  have e : (S b).readReg .W64 (.gpr n) = v := (rr (S b) n hn).trans (hv b)
  cases nz
  · simp only [execInstPure, e, hz, Bool.not_false, if_true, hpc b, ht]; simp
  · simp only [execInstPure, e, hz, Bool.not_true, if_true, hpc b, ht]; simp

theorem ccbn (o : Nat) (nz : Bool) (n : BitVec 5) (off : BitVec 64) (v : BitVec 64) {S : Bool → State}
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hv : ∀ b, (S b).regs.read n = v) (hz : (v == 0#64) = nz) (h : BrK k C S [] (o + 4) Q)
    (hdl : decode (word o) = some (.cbz .W64 nz (.gpr n) off) := by decide +kernel)
    (hk : InK o := by decide) (hn : n ≠ 31#5 := by decide) : Reach k C.E S Q := by
  refine cjump o (o + 4) _ hI hpc (fun b => ?_) h hdl hk (by simp) rfl (fun _ _ => rfl)
  have e : (S b).readReg .W64 (.gpr n) = v := (rr (S b) n hn).trans (hv b)
  cases nz
  · simp only [execInstPure, e, hz, Bool.false_eq_true, if_false, CpuState.advancePC, hpc b,
      pcOf_add4]; rfl
  · simp only [execInstPure, e, hz, bne_self_eq_false, Bool.false_eq_true, if_false,
      CpuState.advancePC, hpc b, pcOf_add4]; rfl

/-- `bl`: `x30` gets the return address. -/
theorem cbl (o tgt : Nat) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure [30#5] (S b) (T b)) → (∀ b, (T b).regs.read 30 = pcOf (o + 4)) →
      (∀ b, (T b).pc = pcOf tgt) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.bl off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q := by
  let T := fun b => ((S b).writeReg64 Reg.lr (pcOf (o + 4))).setPC (pcOf tgt)
  have hp : ∀ b, Pure [30#5] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ 30#5 := by simpa using hj
      simp [T, CpuState.setPC, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write, this]⟩
  have hT : I C T := hI.of_pure hp (by decide)
  refine kxp C.ra o hk _ T hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => rfl)) (by simp) rfl (fun _ _ => rfl)
  · simp only [execInstPure, hpc b, ht, pcOf_add4, T]
  · simp [T, CpuState.setPC, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write]

/-- `ret` to a known address `r` (not the caller's: inside the kernel). -/
theorem cret (o : Nat) (r : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hr : ∀ b, (S b).regs.read 30 = r)
    (h : ∀ T, I C T → (∀ b, Pure [] (S b) (T b)) → (∀ b, (T b).pc = r) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ret (.gpr 30#5)) := by decide +kernel) (hk : InK o := by decide) :
    Reach k C.E S Q := by
  have hT : I C (fun b => (S b).setPC r) := hI.of_pure (fun b => pure_setPC _ [] _) (by decide)
  refine kxp C.ra o hk _ _ hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h _ hT (fun b => pure_setPC _ _ _) (fun b => rfl)) (by simp) rfl (fun _ _ => rfl)
  simp only [execInstPure, CpuState.readReg64]
  exact congrArg _ (hr b)

end

end Q794S
end

section
/-! # q794 seal kernel: the register-only blocks (generated by gen/code.py) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q794S

def p5914 : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p5914_dec : DecOk 0x5914 p5914 := by decide +kernel
theorem p5914_len : 0x5914 + 4 * p5914.length = 0x5988 := rfl

def p5994 : List Op := [.veor 20#5 20#5 20#5]
theorem p5994_dec : DecOk 0x5994 p5994 := by decide +kernel
theorem p5994_len : 0x5994 + 4 * p5994.length = 0x5998 := rfl

def p599c : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p599c_dec : DecOk 0x599c p599c := by decide +kernel
theorem p599c_len : 0x599c + 4 * p599c.length = 0x59a0 := rfl

def p59a4 : List Op := [.ins 20#5 11#5 1#5]
theorem p59a4_dec : DecOk 0x59a4 p59a4 := by decide +kernel
theorem p59a4_len : 0x59a4 + 4 * p59a4.length = 0x59a8 := rfl

def p59b0 : List Op := [.umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p59b0_dec : DecOk 0x59b0 p59b0 := by decide +kernel
theorem p59b0_len : 0x59b0 + 4 * p59b0.length = 0x5a2c := rfl

def p5a58 : List Op := [.nop]
theorem p5a58_dec : DecOk 0x5a58 p5a58 := by decide +kernel
theorem p5a58_len : 0x5a58 + 4 * p5a58.length = 0x5a5c := rfl

def p5a68 : List Op := [.movz 15#5 1#16, .movz 8#5 0#16, .movz 9#5 0#16, .movz 10#5 0#16]
theorem p5a68_dec : DecOk 0x5a68 p5a68 := by decide +kernel
theorem p5a68_len : 0x5a68 + 4 * p5a68.length = 0x5a78 := rfl

def p5a7c : List Op := [.add 12#5 12#5 2#5, .ins 31#5 4#5 8#5, .ins 31#5 12#5 24#5]
theorem p5a7c_dec : DecOk 0x5a7c p5a7c := by decide +kernel
theorem p5a7c_len : 0x5a7c + 4 * p5a7c.length = 0x5a88 := rfl

def p5a94 : List Op := [.vorr 4#5 24#5 24#5]
theorem p5a94_dec : DecOk 0x5a94 p5a94 := by decide +kernel
theorem p5a94_len : 0x5a94 + 4 * p5a94.length = 0x5a98 := rfl

def p5a9c : List Op := [.vorr 9#5 28#5 28#5]
theorem p5a9c_dec : DecOk 0x5a9c p5a9c := by decide +kernel
theorem p5a9c_len : 0x5a9c + 4 * p5a9c.length = 0x5aa0 := rfl

def p5aa4 : List Op := [.vorr 14#5 29#5 29#5]
theorem p5aa4_dec : DecOk 0x5aa4 p5aa4 := by decide +kernel
theorem p5aa4_len : 0x5aa4 + 4 * p5aa4.length = 0x5aa8 := rfl

def p5aac : List Op := [.vadd 15#5 15#5 25#5, .vorr 19#5 30#5 30#5]
theorem p5aac_dec : DecOk 0x5aac p5aac := by decide +kernel
theorem p5aac_len : 0x5aac + 4 * p5aac.length = 0x5ab4 := rfl

def p5abc : List Op := [.nop]
theorem p5abc_dec : DecOk 0x5abc p5abc := by decide +kernel
theorem p5abc_len : 0x5abc + 4 * p5abc.length = 0x5ac0 := rfl

def p5ac0 : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 9#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 18#5 18#5, .rev32 19#5 19#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .veor 8#5 8#5 13#5, .veor 9#5 9#5 14#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 9#5, .sli12 8#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .vadd 3#5 3#5 7#5, .vadd 4#5 4#5 8#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 18#5 18#5 26#5, .tbl 19#5 19#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 14#5, .ushr25 9#5 8#5, .sli7 9#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 9#5 9#5 9#5 4#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 12#4, .vadd 0#5 0#5 6#5, .vadd 1#5 1#5 7#5, .vadd 2#5 2#5 8#5, .vadd 3#5 3#5 5#5, .vadd 4#5 4#5 9#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .rev32 18#5 18#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 19#5 19#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 10#5, .veor 5#5 5#5 11#5, .veor 9#5 9#5 14#5, .ushr20 20#5 6#5, .sli12 20#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 5#5, .sli12 8#5 5#5, .ushr20 5#5 9#5, .sli12 5#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 5#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .tbl 18#5 18#5 26#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 19#5 19#5 26#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 12#5, .veor 6#5 6#5 13#5, .veor 7#5 7#5 10#5, .veor 8#5 8#5 11#5, .veor 5#5 5#5 14#5, .ushr25 9#5 5#5, .sli7 9#5 5#5, .ushr25 5#5 8#5, .sli7 5#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 20#5, .sli7 6#5 20#5, .ext 9#5 9#5 9#5 12#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 4#4]
theorem p5ac0_dec : DecOk 0x5ac0 p5ac0 := by decide +kernel
theorem p5ac0_len : 0x5ac0 + 4 * p5ac0.length = 0x5d08 := rfl

def p5d10 : List Op := [.vadd 15#5 15#5 25#5, .movz 11#5 4#16, .dup 20#5 11#5, .vadd 25#5 25#5 20#5, .zip1s 20#5 0#5 1#5, .zip2s 21#5 0#5 1#5, .zip1s 22#5 2#5 3#5, .zip2s 23#5 2#5 3#5, .zip1d 0#5 20#5 22#5, .zip2d 1#5 20#5 22#5, .zip1d 2#5 21#5 23#5, .zip2d 3#5 21#5 23#5, .zip1s 20#5 5#5 6#5, .zip2s 21#5 5#5 6#5, .zip1s 22#5 7#5 8#5, .zip2s 23#5 7#5 8#5, .zip1d 5#5 20#5 22#5, .zip2d 6#5 20#5 22#5, .zip1d 7#5 21#5 23#5, .zip2d 8#5 21#5 23#5, .zip1s 20#5 10#5 11#5, .zip2s 21#5 10#5 11#5, .zip1s 22#5 12#5 13#5, .zip2s 23#5 12#5 13#5, .zip1d 10#5 20#5 22#5, .zip2d 11#5 20#5 22#5, .zip1d 12#5 21#5 23#5, .zip2d 13#5 21#5 23#5, .zip1s 20#5 15#5 16#5, .zip2s 21#5 15#5 16#5, .zip1s 22#5 17#5 18#5, .zip2s 23#5 17#5 18#5, .zip1d 15#5 20#5 22#5, .zip2d 16#5 20#5 22#5, .zip1d 17#5 21#5 23#5, .zip2d 18#5 21#5 23#5, .vadd 4#5 4#5 24#5, .vadd 9#5 9#5 28#5, .vand 4#5 4#5 27#5, .vadd 0#5 0#5 24#5, .vadd 5#5 5#5 28#5, .vadd 10#5 10#5 29#5, .vadd 15#5 15#5 30#5, .vadd 1#5 1#5 24#5, .vadd 6#5 6#5 28#5, .vadd 11#5 11#5 29#5, .vadd 16#5 16#5 30#5, .vadd 2#5 2#5 24#5, .vadd 7#5 7#5 28#5, .vadd 12#5 12#5 29#5, .vadd 17#5 17#5 30#5, .vadd 3#5 3#5 24#5, .vadd 8#5 8#5 28#5, .vadd 13#5 13#5 29#5, .vadd 18#5 18#5 30#5, .umov0 16#5 4#5, .umov1 17#5 4#5, .vorr 27#5 9#5 9#5]
theorem p5d10_dec : DecOk 0x5d10 p5d10 := by decide +kernel
theorem p5d10_len : 0x5d10 + 4 * p5d10.length = 0x5df8 := rfl

def p5e0c : List Op := [.veor 20#5 20#5 0#5, .veor 21#5 21#5 5#5, .veor 22#5 22#5 10#5, .veor 23#5 23#5 15#5]

def p5e24 : List Op := [.veor 20#5 20#5 1#5, .veor 21#5 21#5 6#5, .veor 22#5 22#5 11#5, .veor 23#5 23#5 16#5]

def p5e3c : List Op := [.veor 20#5 20#5 2#5, .veor 21#5 21#5 7#5, .veor 22#5 22#5 12#5, .veor 23#5 23#5 17#5]

def p5e54 : List Op := [.veor 20#5 20#5 3#5, .veor 21#5 21#5 8#5, .veor 22#5 22#5 13#5, .veor 23#5 23#5 18#5]

def p5e74 : List Op := [.nop]
theorem p5e74_dec : DecOk 0x5e74 p5e74 := by decide +kernel
theorem p5e74_len : 0x5e74 + 4 * p5e74.length = 0x5e78 := rfl

def p5e80 : List Op := [.vorr 4#5 24#5 24#5]
theorem p5e80_dec : DecOk 0x5e80 p5e80 := by decide +kernel
theorem p5e80_len : 0x5e80 + 4 * p5e80.length = 0x5e84 := rfl

def p5e88 : List Op := [.vorr 9#5 28#5 28#5]
theorem p5e88_dec : DecOk 0x5e88 p5e88 := by decide +kernel
theorem p5e88_len : 0x5e88 + 4 * p5e88.length = 0x5e8c := rfl

def p5e90 : List Op := [.vorr 14#5 29#5 29#5]
theorem p5e90_dec : DecOk 0x5e90 p5e90 := by decide +kernel
theorem p5e90_len : 0x5e90 + 4 * p5e90.length = 0x5e94 := rfl

def p5e98 : List Op := [.vadd 15#5 15#5 25#5, .vorr 19#5 30#5 30#5, .veor 20#5 20#5 20#5, .vnot 21#5 20#5, .vsub 21#5 25#5 21#5, .ext 20#5 21#5 20#5 12#4, .vadd 19#5 19#5 20#5]
theorem p5e98_dec : DecOk 0x5e98 p5e98 := by decide +kernel
theorem p5e98_len : 0x5e98 + 4 * p5e98.length = 0x5eb4 := rfl

def p5eb8 : List Op := [.nop, .nop]
theorem p5eb8_dec : DecOk 0x5eb8 p5eb8 := by decide +kernel
theorem p5eb8_len : 0x5eb8 + 4 * p5eb8.length = 0x5ec0 := rfl

def p5ec0 : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 9#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 18#5 18#5, .rev32 19#5 19#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .veor 8#5 8#5 13#5, .veor 9#5 9#5 14#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 9#5, .sli12 8#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .vadd 3#5 3#5 7#5, .vadd 4#5 4#5 8#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 18#5 18#5 26#5, .tbl 19#5 19#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 14#5, .ushr25 9#5 8#5, .sli7 9#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 9#5 9#5 9#5 4#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 12#4]
theorem p5ec0_dec : DecOk 0x5ec0 p5ec0 := by decide +kernel
theorem p5ec0_len : 0x5ec0 + 4 * p5ec0.length = 0x5fe4 := rfl

def p5fe8 : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .vadd 0#5 0#5 6#5, .vadd 1#5 1#5 7#5, .vadd 2#5 2#5 8#5, .vadd 3#5 3#5 5#5, .vadd 4#5 4#5 9#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .rev32 18#5 18#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 19#5 19#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 10#5, .veor 5#5 5#5 11#5, .veor 9#5 9#5 14#5, .ushr20 20#5 6#5, .sli12 20#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 5#5, .sli12 8#5 5#5, .ushr20 5#5 9#5, .sli12 5#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 5#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .tbl 18#5 18#5 26#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 19#5 19#5 26#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 12#5, .veor 6#5 6#5 13#5, .veor 7#5 7#5 10#5, .veor 8#5 8#5 11#5, .veor 5#5 5#5 14#5, .ushr25 9#5 5#5, .sli7 9#5 5#5, .ushr25 5#5 8#5, .sli7 5#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 20#5, .sli7 6#5 20#5, .ext 9#5 9#5 9#5 12#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 4#4]
theorem p5fe8_dec : DecOk 0x5fe8 p5fe8 := by decide +kernel
theorem p5fe8_len : 0x5fe8 + 4 * p5fe8.length = 0x6180 := rfl

def p618c : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p618c_dec : DecOk 0x618c p618c := by decide +kernel
theorem p618c_len : 0x618c + 4 * p618c.length = 0x6200 := rfl

def p6208 : List Op := [.veor 20#5 20#5 20#5, .vnot 21#5 20#5, .vsub 21#5 25#5 21#5, .ext 20#5 21#5 20#5 12#4, .vadd 19#5 19#5 20#5, .vadd 15#5 15#5 25#5, .movz 11#5 5#16, .dup 20#5 11#5, .vadd 25#5 25#5 20#5, .zip1s 20#5 0#5 1#5, .zip2s 21#5 0#5 1#5, .zip1s 22#5 2#5 3#5, .zip2s 23#5 2#5 3#5, .zip1d 0#5 20#5 22#5, .zip2d 1#5 20#5 22#5, .zip1d 2#5 21#5 23#5, .zip2d 3#5 21#5 23#5, .zip1s 20#5 5#5 6#5, .zip2s 21#5 5#5 6#5, .zip1s 22#5 7#5 8#5, .zip2s 23#5 7#5 8#5, .zip1d 5#5 20#5 22#5, .zip2d 6#5 20#5 22#5, .zip1d 7#5 21#5 23#5, .zip2d 8#5 21#5 23#5, .zip1s 20#5 10#5 11#5, .zip2s 21#5 10#5 11#5, .zip1s 22#5 12#5 13#5, .zip2s 23#5 12#5 13#5, .zip1d 10#5 20#5 22#5, .zip2d 11#5 20#5 22#5, .zip1d 12#5 21#5 23#5, .zip2d 13#5 21#5 23#5, .zip1s 20#5 15#5 16#5, .zip2s 21#5 15#5 16#5, .zip1s 22#5 17#5 18#5, .zip2s 23#5 17#5 18#5, .zip1d 15#5 20#5 22#5, .zip2d 16#5 20#5 22#5, .zip1d 17#5 21#5 23#5, .zip2d 18#5 21#5 23#5, .vadd 0#5 0#5 24#5, .vadd 5#5 5#5 28#5, .vadd 10#5 10#5 29#5, .vadd 15#5 15#5 30#5, .vadd 1#5 1#5 24#5, .vadd 6#5 6#5 28#5, .vadd 11#5 11#5 29#5, .vadd 16#5 16#5 30#5, .vadd 2#5 2#5 24#5, .vadd 7#5 7#5 28#5, .vadd 12#5 12#5 29#5, .vadd 17#5 17#5 30#5, .vadd 3#5 3#5 24#5, .vadd 8#5 8#5 28#5, .vadd 13#5 13#5 29#5, .vadd 18#5 18#5 30#5, .vadd 4#5 4#5 24#5, .vadd 9#5 9#5 28#5, .vadd 14#5 14#5 29#5, .vadd 19#5 19#5 30#5]
theorem p6208_dec : DecOk 0x6208 p6208 := by decide +kernel
theorem p6208_len : 0x6208 + 4 * p6208.length = 0x62fc := rfl

def p6308 : List Op := [.veor 20#5 20#5 0#5, .veor 21#5 21#5 5#5, .veor 22#5 22#5 10#5, .veor 23#5 23#5 15#5]

def p6320 : List Op := [.veor 20#5 20#5 1#5, .veor 21#5 21#5 6#5, .veor 22#5 22#5 11#5, .veor 23#5 23#5 16#5]

def p6338 : List Op := [.veor 20#5 20#5 2#5, .veor 21#5 21#5 7#5, .veor 22#5 22#5 12#5, .veor 23#5 23#5 17#5]

def p6350 : List Op := [.veor 20#5 20#5 3#5, .veor 21#5 21#5 8#5, .veor 22#5 22#5 13#5, .veor 23#5 23#5 18#5]

def p6368 : List Op := [.veor 20#5 20#5 4#5, .veor 21#5 21#5 9#5, .veor 22#5 22#5 14#5, .veor 23#5 23#5 19#5]

def p6398 : List Op := [.veor 20#5 20#5 0#5, .veor 21#5 21#5 5#5, .veor 22#5 22#5 10#5, .veor 23#5 23#5 15#5, .umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .umov0 11#5 21#5, .umov1 12#5 21#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .umov0 11#5 22#5, .umov1 12#5 22#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .umov0 11#5 23#5, .umov1 12#5 23#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p6398_dec : DecOk 0x6398 p6398 := by decide +kernel
theorem p6398_len : 0x6398 + 4 * p6398.length = 0x6598 := rfl

def p65a0 : List Op := [.vorr 0#5 1#5 1#5, .vorr 5#5 6#5 6#5, .vorr 10#5 11#5 11#5, .vorr 15#5 16#5 16#5, .vorr 1#5 2#5 2#5, .vorr 6#5 7#5 7#5, .vorr 11#5 12#5 12#5, .vorr 16#5 17#5 17#5, .vorr 2#5 3#5 3#5, .vorr 7#5 8#5 8#5, .vorr 12#5 13#5 13#5, .vorr 17#5 18#5 18#5, .vorr 3#5 4#5 4#5, .vorr 8#5 9#5 9#5, .vorr 13#5 14#5 14#5, .vorr 18#5 19#5 19#5]
theorem p65a0_dec : DecOk 0x65a0 p65a0 := by decide +kernel
theorem p65a0_len : 0x65a0 + 4 * p65a0.length = 0x65e0 := rfl

def p65f4 : List Op := [.veor 20#5 20#5 0#5, .umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p65f4_dec : DecOk 0x65f4 p65f4 := by decide +kernel
theorem p65f4_len : 0x65f4 + 4 * p65f4.length = 0x6674 := rfl

def p667c : List Op := [.vorr 0#5 5#5 5#5, .vorr 5#5 10#5 10#5, .vorr 10#5 15#5 15#5]
theorem p667c_dec : DecOk 0x667c p667c := by decide +kernel
theorem p667c_len : 0x667c + 4 * p667c.length = 0x6688 := rfl

def p6690 : List Op := [.veor 20#5 20#5 20#5, .veor 21#5 21#5 21#5, .vnot 22#5 20#5]
theorem p6690_dec : DecOk 0x6690 p6690 := by decide +kernel
theorem p6690_len : 0x6690 + 4 * p6690.length = 0x669c := rfl

def p66c4 : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p66c4_dec : DecOk 0x66c4 p66c4 := by decide +kernel
theorem p66c4_len : 0x66c4 + 4 * p66c4.length = 0x66c8 := rfl

def p66cc : List Op := [.ins 20#5 11#5 1#5]
theorem p66cc_dec : DecOk 0x66cc p66cc := by decide +kernel
theorem p66cc_len : 0x66cc + 4 * p66cc.length = 0x66d0 := rfl

def p66dc : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p66dc_dec : DecOk 0x66dc p66dc := by decide +kernel
theorem p66dc_len : 0x66dc + 4 * p66dc.length = 0x66e0 := rfl

def p66e4 : List Op := [.ins 20#5 11#5 1#5, .ext 21#5 22#5 21#5 15#4]
theorem p66e4_dec : DecOk 0x66e4 p66e4 := by decide +kernel
theorem p66e4_len : 0x66e4 + 4 * p66e4.length = 0x66ec := rfl

def p66f4 : List Op := [.vand 0#5 0#5 21#5, .veor 20#5 20#5 0#5, .vorr 21#5 20#5 20#5]
theorem p66f4_dec : DecOk 0x66f4 p66f4 := by decide +kernel
theorem p66f4_len : 0x66f4 + 4 * p66f4.length = 0x6700 := rfl

def p6700 : List Op := [.umovb 11#5 20#5]
theorem p6700_dec : DecOk 0x6700 p6700 := by decide +kernel
theorem p6700_len : 0x6700 + 4 * p6700.length = 0x6704 := rfl

def p6708 : List Op := [.ext 20#5 20#5 20#5 1#4]
theorem p6708_dec : DecOk 0x6708 p6708 := by decide +kernel
theorem p6708_len : 0x6708 + 4 * p6708.length = 0x670c := rfl

def p6714 : List Op := [.umov0 11#5 21#5, .umov1 12#5 21#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p6714_dec : DecOk 0x6714 p6714 := by decide +kernel
theorem p6714_len : 0x6714 + 4 * p6714.length = 0x6790 := rfl

def p67a0 : List Op := [.umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p67a0_dec : DecOk 0x67a0 p67a0 := by decide +kernel
theorem p67a0_len : 0x67a0 + 4 * p67a0.length = 0x681c := rfl

def p6828 : List Op := [.veor 20#5 20#5 20#5]
theorem p6828_dec : DecOk 0x6828 p6828 := by decide +kernel
theorem p6828_len : 0x6828 + 4 * p6828.length = 0x682c := rfl

def p6830 : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p6830_dec : DecOk 0x6830 p6830 := by decide +kernel
theorem p6830_len : 0x6830 + 4 * p6830.length = 0x6834 := rfl

def p6838 : List Op := [.ins 20#5 11#5 1#5]
theorem p6838_dec : DecOk 0x6838 p6838 := by decide +kernel
theorem p6838_len : 0x6838 + 4 * p6838.length = 0x683c := rfl

def p6844 : List Op := [.umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p6844_dec : DecOk 0x6844 p6844 := by decide +kernel
theorem p6844_len : 0x6844 + 4 * p6844.length = 0x68c0 := rfl

def p68c0 : List Op := [.umov0 11#5 31#5, .umov1 12#5 31#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .neg 12#5 15#5, .orrz 13#5 0x0000000000000003#64, .addsi 11#5 8#5 5#12, .sbcs 12#5 9#5 12#5, .sbcs 13#5 10#5 13#5, .csel 8#5 11#5 8#5 .CS, .csel 9#5 12#5 9#5 .CS, .csel 10#5 13#5 10#5 .CS, .umov0 11#5 27#5, .umov1 12#5 27#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5]
theorem p68c0_dec : DecOk 0x68c0 p68c0 := by decide +kernel
theorem p68c0_len : 0x68c0 + 4 * p68c0.length = 0x6970 := rfl

def p698c : List Op := [.veor 25#5 25#5 25#5, .movz 11#5 1#16, .ins 25#5 11#5 4#5, .vorr 0#5 24#5 24#5, .vorr 1#5 24#5 24#5, .vorr 2#5 24#5 24#5, .vorr 5#5 28#5 28#5, .vorr 6#5 28#5 28#5, .vorr 7#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 11#5 29#5 29#5, .vorr 12#5 29#5 29#5, .vorr 17#5 30#5 30#5, .vadd 15#5 17#5 25#5, .vadd 16#5 15#5 25#5]
theorem p698c_dec : DecOk 0x698c p698c := by decide +kernel
theorem p698c_len : 0x698c + 4 * p698c.length = 0x69c8 := rfl

def p69cc : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 6#5 6#5 6#5 4#4, .ext 7#5 7#5 7#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 12#4, .ext 16#5 16#5 16#5 12#4, .ext 17#5 17#5 17#5 12#4, .vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 6#5 6#5 6#5 12#4, .ext 7#5 7#5 7#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 4#4, .ext 16#5 16#5 16#5 4#4, .ext 17#5 17#5 17#5 4#4]
theorem p69cc_dec : DecOk 0x69cc p69cc := by decide +kernel
theorem p69cc_len : 0x69cc + 4 * p69cc.length = 0x6b64 := rfl

def p6b6c : List Op := [.vadd 0#5 0#5 24#5, .vadd 1#5 1#5 24#5, .vadd 2#5 2#5 24#5, .vadd 5#5 5#5 28#5, .vadd 6#5 6#5 28#5, .vadd 7#5 7#5 28#5, .vadd 10#5 10#5 29#5, .vadd 11#5 11#5 29#5, .vadd 30#5 30#5 25#5, .vadd 15#5 15#5 30#5, .vadd 30#5 30#5 25#5, .vadd 16#5 16#5 30#5, .vand 2#5 2#5 27#5, .umov0 16#5 2#5, .umov1 17#5 2#5, .vorr 27#5 7#5 7#5]
theorem p6b6c_dec : DecOk 0x6b6c p6b6c := by decide +kernel
theorem p6b6c_len : 0x6b6c + 4 * p6b6c.length = 0x6bac := rfl

end Q794S
end

section
/-!
# q794 seal kernel: loads and stores under the invariant
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- Only registers outside `D` are kept (the memory may have changed). -/
def Keep (D : List (BitVec 5)) (s t : State) : Prop := ∀ j, j ∉ D → t.regs.read j = s.regs.read j

theorem Pure.keep {D : List (BitVec 5)} {s t : State} (h : Pure D s t) : Keep D s t := h.regs

theorem Keep.trans {D D' : List (BitVec 5)} {s t u : State} (h : Keep D s t) (g : Keep D' t u) :
    Keep (D ++ D') s u := fun j hj => by
  rw [g j (fun h' => hj (List.mem_append_right _ h')), h j (fun h' => hj (List.mem_append_left _ h'))]

theorem simdLoadRegs_eq (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      ∃ X, simdLoadRegs sz m k vt ea s = { s with vregs := X } := by
  intro k
  induction k with
  | zero => intro vt ea s; exact ⟨s.vregs, rfl⟩
  | succ k ih =>
    intro vt ea s
    obtain ⟨X, hX⟩ := ih (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact ⟨X, by rw [simdLoadRegs, hX]; rfl⟩

theorem wrote_store (A : BitVec 64 → Prop) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      (∀ i, i < 16 * k → A (ea + BitVec.ofNat 64 i)) → RwN m ea (16 * k) →
      Wrote A m (simdStoreRegs .Q128 rd k vt ea m) := by
  intro k
  induction k with
  | zero => intro vt ea m _ _; exact Wrote.refl A m
  | succ k ih =>
    intro vt ea m hA hR
    have w0 : Wrote A m (m.write64 ea ((rd vt).extractLsb' 0 64)) :=
      Wrote.w64 _ (fun i hi => hA i (by omega)) (fun i hi => hR i (by omega))
    have h8 : ∀ i, i < 8 → A (ea + 8#64 + BitVec.ofNat 64 i) ∧ IsRw m (ea + 8#64 + BitVec.ofNat 64 i) :=
      fun i hi => by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
          rw [BitVec.ofNat_add]]
        exact ⟨hA _ (by omega), hR _ (by omega)⟩
    have w1 : Wrote A m ((m.write64 ea ((rd vt).extractLsb' 0 64)).write64 (ea + 8#64)
        ((rd vt).extractLsb' 64 64)) :=
      w0.trans (Wrote.w64 _ (fun i hi => (h8 i hi).1) (fun i hi => w0.isRw (h8 i hi).2))
    have e16 : ea + BitVec.ofNat 64 (SimdMemSize.Q128).bytes = ea + 16#64 := rfl
    have hA' : ∀ i, i < 16 * k → A (ea + 16#64 + BitVec.ofNat 64 i) := fun i hi => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
        rw [BitVec.ofNat_add]]
      exact hA _ (by omega)
    have hR' : RwN m (ea + 16#64) (16 * k) := fun i hi => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
        rw [BitVec.ofNat_add]]
      exact hR _ (by omega)
    rw [simdStoreRegs, e16]
    exact w1.trans (ih (vt + 1#5) (ea + 16#64) _ hA' (w1.rwN hR'))

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k` of `nregs` quadwords. -/
theorem cld1 (o nregs : Nat) (sz : BitVec 2) (rn vt rm : BitVec 5) (post : Bool) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hrd : ∀ b, ∀ i, i < nregs * 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [rn] (S b) (T b)) →
      (∀ b, (T b).regs.read rn = if post then ea + BitVec.ofNat 64 (nregs * 16) else ea) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLdSt1Multi true true sz nregs (.gpr rn) post rm vt) := by
      decide +kernel)
    (hrm : rm = 31#5 ∨ post = false := by decide) (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by
    simp [CpuState.readReg64, hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea (nregs * 16) = true := fun b =>
    (hI b).canRead (C.env b) (hrd b)
  let T := fun b => (if post then ({ S b with vregs := (simdLoadRegs .Q128 (S b).mem nregs vt ea (S b)).vregs }.writeReg64 (.gpr rn) (ea + BitVec.ofNat 64 (nregs * 16))).advancePC
    else ({ S b with vregs := (simdLoadRegs .Q128 (S b).mem nregs vt ea (S b)).vregs }).advancePC)
  have hx : ∀ b, execInstPure (.simdLdSt1Multi true true sz nregs (.gpr rn) post rm vt) (S b) = T b := by
    intro b
    obtain ⟨X, hX⟩ := simdLoadRegs_eq .Q128 (S b).mem nregs vt ea (S b)
    simp only [execInstPure, checkRegSPAligned, e b, SimdMemSize.ofQ, if_true, SimdMemSize.bytes,
      cr b, Bool.not_true, Bool.false_eq_true, if_false, T, hX]
    cases post
    · rfl
    · rcases hrm with hrm | hrm
      · subst hrm; simp
      · cases hrm
  have hp : ∀ b, Pure [rn] (S b) (T b) := fun b => by
    cases post
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
      have : j ≠ rn := by simpa using hj
      simp [T, CpuState.writeReg64, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea (nregs * 16)] T hdl (by simp) hI.good hpc hx (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, SimdMemSize.ofQ, SimdMemSize.bytes, cr b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · cases post
    · simp [T, CpuState.advancePC, hea b]
    · simp [T, CpuState.advancePC, CpuState.writeReg64, hn, RegFile.read, RegFile.write]
  · cases post <;> simp [T, CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

end

/-- `Pure` without the memory. -/
structure PureR (D : List (BitVec 5)) (s t : State) : Prop where
  sp : t.sp = s.sp
  status : t.status = s.status
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails
  os : t.os = s.os
  regs : ∀ j, j ∉ D → t.regs.read j = s.regs.read j

theorem InvB.of_pureR {P : Pub} {E : State} {M1 : Memory} {s t : State} (h : InvB P E M1 s)
    {D : List (BitVec 5)} (hp : PureR D s t) (hD : Scratch D) (hw : Wrote (OutB P) s.mem t.mem) :
    InvB P E M1 t := by
  refine ⟨hp.status.trans h.status, hp.dit.trans h.dit, hp.tp.trans h.tp, hp.fpsr.trans h.fpsr,
    hp.excl.trans h.excl, hp.os.trans h.os, hp.sp.trans h.sp, h.w2.trans hw, fun i h1 h2 h3 => ?_⟩
  rw [hp.regs i (fun hi => by have := hD i hi; omega)]
  exact h.hi i h1 h2 h3

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem rd64 (s : State) (j : BitVec 5) (h : j ≠ 31#5) : s.readReg64 (.gpr j) = s.regs.read j := by
  simp [CpuState.readReg64, h]

/-- `st1 {vt..}, [xn], #16k` of `nregs` quadwords into the output. -/
theorem cst1 (o nregs : Nat) (sz : BitVec 2) (rn vt : BitVec 5) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hout : ∀ i, i < nregs * 16 → OutB C.P (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Keep [rn] (S b) (T b)) →
      (∀ b, (T b).regs.read rn = ea + BitVec.ofNat 64 (nregs * 16)) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLdSt1Multi false true sz nregs (.gpr rn) true 31#5 vt) := by
      decide +kernel)
    (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have rw' : ∀ b, RwN (S b).mem ea (nregs * 16) := fun b =>
    (hI b).rwN (C.env b) (fun i hi => (C.env b).outA _ (hout i hi))
  have cw : ∀ b, (S b).mem.canWrite ea (nregs * 16) = true := fun b => canWrite_rw (rw' b)
  let T := fun b => execInstPure (.simdLdSt1Multi false true sz nregs (.gpr rn) true 31#5 vt) (S b)
  have hx : ∀ b, T b = (((S b).setMem (simdStoreRegs .Q128 (S b).readVReg128 nregs vt ea (S b).mem)).writeReg64
      (.gpr rn) (ea + BitVec.ofNat 64 (nregs * 16))).advancePC := fun b => by
    simp only [T, execInstPure, checkRegSPAligned, e b, SimdMemSize.ofQ, if_true, SimdMemSize.bytes,
      cw b, Bool.not_true, Bool.false_eq_true, if_false, beq_self_eq_true]
  have hp : ∀ b, PureR [rn] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    have : j ≠ rn := by simpa using hj
    simp [CpuState.writeReg64, CpuState.setMem, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hw : ∀ b, Wrote (OutB C.P) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact wrote_store _ _ nregs vt ea _ (fun i hi => hout i (by omega))
      (fun i hi => rw' b i (by omega))
  have hT : I C T := fun b => (hI b).of_pureR (hp b) hD (hw b)
  refine kx C.ra o hk _ [.memWrite ea (nregs * 16)] T hdl (by simp) hI.good hpc (fun b => rfl)
    (fun b => ?_) (clean_write _ _) (I.sp_le hT) (h T hT (fun b => (hp b).regs) (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, SimdMemSize.ofQ, SimdMemSize.bytes, cw b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hn, RegFile.read, RegFile.write]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hpc b, pcOf_add4]

/-- `ld4r {vt..}, [xn]` / `ld4r {vt..}, [xn], #16` of words. -/
theorem mw2 : MemWidth.ofBits 2#2 = .W32 := rfl

theorem cld4r (o : Nat) (rn vt rm : BitVec 5) (post : Bool) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hrd : ∀ b, ∀ i, i < 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [rn] (S b) (T b)) →
      (∀ b, (T b).regs.read rn = if post then ea + 16#64 else ea) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLd4r true 2#2 (.gpr rn) post rm vt) := by decide +kernel)
    (hrm : rm = 31#5 ∨ post = false := by decide) (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea 16 = true := fun b => (hI b).canRead (C.env b) (hrd b)
  let T := fun b => execInstPure (.simdLd4r true 2#2 (.gpr rn) post rm vt) (S b)
  have hx : ∀ b, ∃ X, T b = if post then (({ S b with vregs := X }).writeReg64 (.gpr rn) (ea + 16#64)).advancePC
      else ({ S b with vregs := X }).advancePC := fun b => by
    simp only [T, execInstPure, checkRegSPAligned, e b, mw2, MemWidth.bytes, show 4 * 4 = 16 from rfl, cr b,
      Bool.not_true, Bool.false_eq_true, if_false]
    cases post
    · exact ⟨_, rfl⟩
    · rcases hrm with hrm | hrm
      · subst hrm; exact ⟨_, rfl⟩
      · cases hrm
  have hp : ∀ b, Pure [rn] (S b) (T b) := fun b => by
    obtain ⟨X, hX⟩ := hx b
    rw [hX]
    cases post
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
      have : j ≠ rn := by simpa using hj
      simp [CpuState.writeReg64, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 16] T hdl (by simp) hI.good hpc (fun b => rfl) (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, mw2, MemWidth.bytes, show 4 * 4 = 16 from rfl, cr b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · obtain ⟨X, hX⟩ := hx b
    rw [hX]
    cases post
    · simp [CpuState.advancePC, hea b]
    · simp [CpuState.advancePC, CpuState.writeReg64, hn, RegFile.read, RegFile.write]
  · obtain ⟨X, hX⟩ := hx b
    rw [hX]
    cases post <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

theorem canRead_split {m : Memory} {ea : BitVec 64} (h : ∀ i, i < 16 → IsReadable m (ea + BitVec.ofNat 64 i)) :
    m.canRead ea 8 = true ∧ m.canRead (ea + 8#64) 8 = true :=
  ⟨Poly.canRead_of 8 ea fun i hi => h i (by omega), Poly.canRead_of 8 _ fun i hi => by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
      rw [BitVec.ofNat_add]]
    exact h _ (by omega)⟩

/-- `ldp xd1, xd2, [xn], #off` (`d1`, `d2`, `n` distinct). -/
theorem cldp_post (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n = ea)
    (hrd : ∀ b, ∀ i, i < 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [n, d1, d2] (S b) (T b)) →
      (∀ b, (T b).regs.read n = ea + off) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide)
    (hn : n ≠ 31#5 := by decide) (h1 : d1 ≠ 31#5 := by decide) (h2 : d2 ≠ 31#5 := by decide)
    (h1n : d1 ≠ n := by decide) (h2n : d2 ≠ n := by decide)
    (hD : Scratch [n, d1, d2] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr := fun b => canRead_split ((fun b => fun i hi => (hI b).readable (C.env b) (hrd b i hi)) b)
  let T := fun b => execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = ((((S b).writeReg64 (.gpr n) (ea + off)).writeReg .W64 (.gpr d1)
      ((S b).mem.readSized .X64 false ea)).writeReg .W64 (.gpr d2)
      ((S b).mem.readSized .X64 false (ea + 8#64))).advancePC := fun b => by
    simp only [T, execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, if_false]
  have hp : ∀ b, Pure [n, d1, d2] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    simp [CpuState.writeReg, CpuState.writeReg64, hn, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, hj.1, hj.2.1, hj.2.2.1]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 8, .memRead (ea + 8#64) 8] T hdl (by simp) hI.good hpc
    (fun b => rfl) (fun b => ?_) (clean_read2 _ _ _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b, pairMemWidth,
      MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, hn, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, h1n.symm, h2n.symm]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `ldp xd1, xd2, [xn, #off]` (`d1`, `d2` distinct). -/
theorem cldp_off (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n + off = ea)
    (hrd : ∀ b, ∀ i, i < 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [d1, d2] (S b) (T b)) →
      (∀ b, (T b).regs.read d1 = (S b).mem.read64 ea) →
      (∀ b, (T b).regs.read d2 = (S b).mem.read64 (ea + 8#64)) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide)
    (hn : n ≠ 31#5 := by decide) (h1 : d1 ≠ 31#5 := by decide) (h2 : d2 ≠ 31#5 := by decide)
    (h12 : d1 ≠ d2 := by decide)
    (hD : Scratch [d1, d2] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) + off = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr := fun b => canRead_split ((fun b => fun i hi => (hI b).readable (C.env b) (hrd b i hi)) b)
  let T := fun b => execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)) (S b)
  have hx : ∀ b, T b = (((S b).writeReg .W64 (.gpr d1)
      ((S b).mem.readSized .X64 false ea)).writeReg .W64 (.gpr d2)
      ((S b).mem.readSized .X64 false (ea + 8#64))).advancePC := fun b => by
    simp only [T, execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, if_false]
  have hp : ∀ b, Pure [d1, d2] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    simp [CpuState.writeReg, CpuState.writeReg64, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, hj.1, hj.2.1]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 8, .memRead (ea + 8#64) 8] T hdl (by simp) hI.good hpc
    (fun b => rfl) (fun b => ?_) (clean_read2 _ _ _ _) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b, pairMemWidth,
      MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, h12, Mem.readSized]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, Mem.readSized]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `ldr` without write-back. -/
theorem cldr (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hrd : ∀ b, ∀ i, i < sz.bytes → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [d] (S b) (T b)) → (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldr w sz false (.gpr d) addr) := by decide +kernel)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true := by intro; rfl)
    (hk : InK o := by decide) (hd : (d == 31#5) = false := by decide)
    (hD : Scratch [d] := by decide) : Reach k C.E S Q := by
  have cr : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => (hI b).canRead (C.env b) (hrd b)
  let T := fun b => ({ S b with regs := (S b).regs.write d (ldVal w ((S b).mem.readSized sz false ea)), pc := (S b).pc + 4#64 } : State)
  have hp : ∀ b, Pure [d] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ d := by simpa using hj
      simp [T, RegFile.read, RegFile.write, this]⟩
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea sz.bytes] T hdl (by simp) hI.good hpc
    (fun b => exec_ldr (S b) w sz d addr ea _ hd (hal b) (hea b) (cr b) rfl) (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_))
  · exact eff_ldr _ _ w sz _ addr ea (hI b).dit (hal b) (by rw [hea b]) (cr b)
  · simp [T, hpc b, pcOf_add4]

/-- `ldrb wd, [xn, #off]!`. -/
theorem cldrb_pre (o : Nat) (d n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n + off = ea)
    (hrd : ∀ b, IsReadable (C.E b).mem ea)
    (h : ∀ T, I C T → (∀ b, Pure [n, d] (S b) (T b)) → (∀ b, (T b).regs.read n = ea) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide) (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (hdn : d ≠ n := by decide) (hD : Scratch [n, d] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) + off = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea 1 = true := fun b =>
    (hI b).canRead (C.env b) (fun i hi => by
      rw [show i = 0 by omega]; simpa using hrd b)
  let T := fun b => execInstPure (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = (((S b).writeReg64 (.gpr n) ea).writeReg .W32 (.gpr d)
      ((S b).mem.readSized .B8 false ea)).advancePC := fun b => by
    simp only [T, execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, cr b, Bool.not_true, Bool.false_eq_true, if_false]
  have hp : ∀ b, Pure [n, d] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    simp [CpuState.writeReg, CpuState.writeReg64, hn, hd, CpuState.advancePC, RegFile.read,
      RegFile.write, hj.1, hj.2.1]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 1] T hdl (by simp) hI.good hpc
    (fun b => rfl) (fun b => ?_) (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b,
      MemWidth.bytes, cr b, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, hn, hd, CpuState.advancePC, RegFile.read,
      RegFile.write, hdn.symm]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `strb wt, [xn], #1` into the output. -/
theorem cstrb_post (o : Nat) (t n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n = ea) (hout : OutB C.P ea)
    (h : ∀ T, I C T → (∀ b, Keep [n] (S b) (T b)) → (∀ b, (T b).regs.read n = ea + off) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide) (hn : n ≠ 31#5 := by decide)
    (hD : Scratch [n] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have rw1 : ∀ b, RwN (S b).mem ea 1 := fun b =>
    (hI b).rwN (C.env b) (fun i hi => (C.env b).outA _ (by rw [show i = 0 by omega]; simpa using hout))
  have cw : ∀ b, (S b).mem.canWrite ea 1 = true := fun b => canWrite_rw (rw1 b)
  let T := fun b => execInstPure (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = (((S b).setMem ((S b).mem.writeSized .B8 ea ((S b).readReg64 (.gpr t)))).writeReg64
      (.gpr n) (ea + off)).advancePC := fun b => by
    simp only [T, execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, cw b, Bool.not_true, Bool.false_eq_true, if_false]
  have hp : ∀ b, PureR [n] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    have : j ≠ n := by simpa using hj
    simp [CpuState.writeReg64, CpuState.setMem, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hw : ∀ b, Wrote (OutB C.P) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact Wrote.w8 _ hout (by simpa using rw1 b 0 (by omega))
  have hT : I C T := fun b => (hI b).of_pureR (hp b) hD (hw b)
  refine kx C.ra o hk _ [.memWrite ea 1] T hdl (by simp) hI.good hpc (fun b => rfl)
    (fun b => ?_) (clean_write _ _) (I.sp_le hT) (h T hT (fun b => (hp b).regs) (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b,
      MemWidth.bytes, cw b, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hn, RegFile.read, RegFile.write]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hpc b, pcOf_add4]

end

end Q794S
end

section
/-!
# q794 seal kernel: the AD hash helper `chacha20_poly1305_helpers` (`0x1006900`)

Entered by `bl` with `x3` the AD, `x4` its length; returns to `x30`, having written only
`x3`, `x4`, `x8`-`x14` (and vector registers and flags).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- The registers the helper writes. -/
def HK : List (BitVec 5) := [3#5, 4#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]

theorem Keep.mono {D D' : List (BitVec 5)} {s t : State} (h : Keep D s t) (hs : ∀ j ∈ D, j ∈ D') :
    Keep D' s t := fun j hj => h j (fun h' => hj (hs j h'))

/-- Chain a first part writing `D ⊆ K` with the rest writing `K`. -/
theorem Keep.then {D K : List (BitVec 5)} {s t u : State} (h : Keep D s t) (g : Keep K t u)
    (hs : ∀ j ∈ D, j ∈ K := by decide) : Keep K s u :=
  (h.trans g).mono (fun j hj => by
    rcases List.mem_append.mp hj with h | h
    · exact hs j h
    · exact h)

theorem ofNat_sub1 (j : Nat) (hj : 1 ≤ j) (h : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (1#12).zeroExtend 64 = BitVec.ofNat 64 (j - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp
  omega

theorem ofNat_sub16 (j : Nat) (hj : 16 ≤ j) (h : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (16#12).zeroExtend 64 = BitVec.ofNat 64 (j - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp
  omega

theorem toNat_small (j : Nat) (h : j < 2 ^ 63) : (BitVec.ofNat 64 j).toNat = j := by
  rw [BitVec.toNat_ofNat]; omega

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem pure_trans3 {D1 D2 D3 : List (BitVec 5)} {s t u v : State} (h1 : Pure D1 s t) (h2 : Pure D2 t u)
    (h3 : Pure D3 u v) : Pure (D1 ++ D2 ++ D3) s v := (h1.trans h2).trans h3

/-- One pass of the byte loop body (`0x100699c`-`0x10069a8`), up to the `b.ge`. -/
theorem hbody (r a : BitVec 64) (j : Nat) (hj : j < 2 ^ 63)
    (hrd : ∀ b, IsReadable (C.E b).mem (a + BitVec.ofNat 64 j))
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x599c)
    (h3 : ∀ b, (S b).regs.read 3 = a) (h4 : ∀ b, (S b).regs.read 4 = BitVec.ofNat 64 j)
    (h30 : ∀ b, (S b).regs.read 30 = r)
    (h : ∀ T, I C T → (∀ b, Keep [11#5, 4#5] (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x59ac) →
      (∀ b, (T b).regs.read 3 = a) → (∀ b, (T b).regs.read 4 = BitVec.ofNat 64 j - (1#12).zeroExtend 64) →
      (∀ b, (T b).regs.read 30 = r) →
      (∀ b, (T b).pstate = Poly.cmpf (BitVec.ofNat 64 j) ((1#12).zeroExtend 64)) → Reach k C.E T Q) :
    Reach k C.E S Q := by
  refine cblk p599c 0x599c hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p599c_dec)
  rw [p599c_len] at hpc1
  refine cldr 0x59a0 .W32 .B8 11#5 (.RegOffset (.gpr 3#5) (.gpr 4#5) .UXTX 0) (a + BitVec.ofNat 64 j)
    hI1 hpc1 (fun b => ?_) (fun b i hi => ?_) (fun T2 hI2 hp2 hpc2 => ?_)
  · have e3 : (T1 b).regs.read 3 = a := ((hp1 b).regs 3 (by decide)).trans (h3 b)
    have e4 : (T1 b).regs.read 4 = BitVec.ofNat 64 j := ((hp1 b).regs 4 (by decide)).trans (h4 b)
    simp only [evalAddrMode, extendVal, CpuState.readReg64]
    simp
    exact congrArg₂ (· + ·) e3 e4
  · simp only [MemWidth.bytes] at hi
    rw [show i = 0 by omega]; simpa using hrd b
  refine cblk p59a4 0x59a4 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p59a4_dec)
  rw [p59a4_len] at hpc3
  refine cop (.subsi 4#5 4#5 1#12) 0x59a8 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have hp := fun b => pure_trans3 ((hp1 b).trans (hp2 b)) (hp3 b) (hp4 b)
  have v4 := fun b => v_subsi (T3 b) 4#5 4#5 1#12 (by decide) (by decide)
  have e4 : ∀ b, (T3 b).regs.read 4 = BitVec.ofNat 64 j := fun b =>
    (((hp1 b).trans (hp2 b)).trans (hp3 b)).regs 4 (by decide) |>.trans (h4 b)
  refine h T4 hI4 (fun b => (hp b).keep.mono (by decide)) hpc4 (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_)
  · exact ((hp b).regs 3 (by decide)).trans (h3 b)
  · rw [he4 b]; exact (v4 b).1.trans (congrArg (· - _) (e4 b))
  · exact ((hp b).regs 30 (by decide)).trans (h30 b)
  · rw [he4 b]; exact (v4 b).2.trans (congrArg (Poly.cmpf · _) (e4 b))

/-- The byte loop (`0x100699c`): `x4 = j` counts down the remaining `j + 1` bytes. -/
theorem hbyte (r a : BitVec 64) (L : Nat) (hL : L < 16)
    (hrd : ∀ b, ∀ i, i < L → IsReadable (C.E b).mem (a + BitVec.ofNat 64 i)) :
    ∀ j, j < L → ∀ {S : Bool → State}, I C S → (∀ b, (S b).pc = pcOf 0x599c) →
      (∀ b, (S b).regs.read 3 = a) → (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 j) →
      (∀ b, (S b).regs.read 30 = r) →
      (∀ T, I C T → (∀ b, Keep HK (S b) (T b)) → (∀ b, (T b).pc = r) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  intro j
  induction j with
  | zero =>
    intro hj S hI hpc h3 h4 h30 h
    refine hbody r a 0 (by omega) (fun b => hrd b 0 hj) hI hpc h3 h4 h30
      (fun T4 hI4 hk4 hpc4 e3 e4 e30 eps => ?_)
    refine cbn 0x59ac .GE 0xfffffffffffffff0#64 hI4 hpc4 (fun b => by rw [eps b]; decide) (fun T5 hI5 hp5 _ hpc5 => ?_)
    refine cblk p59b0 0x59b0 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p59b0_dec)
    rw [p59b0_len] at hpc6
    refine cret 0x5a2c r hI6 hpc6 (fun b => ?_) (fun T7 hI7 hp7 hpc7 => ?_)
    · exact ((hp5 b).trans (hp6 b)).regs 30 (by decide) |>.trans (e30 b)
    · refine h T7 hI7 (fun b => (hk4 b).then ((((hp5 b).trans (hp6 b)).trans (hp7 b)).keep.mono
        (by decide))) hpc7
  | succ j ih =>
    intro hj S hI hpc h3 h4 h30 h
    refine hbody r a (j + 1) (by omega) (fun b => hrd b _ hj) hI hpc h3 h4 h30
      (fun T4 hI4 hk4 hpc4 e3 e4 e30 eps => ?_)
    have ge : ∀ b, ConditionHolds .GE (T4 b).pstate = true := fun b => by
      rw [eps b, cond_ge _ _ (by rw [toNat_small _ (by omega)]; omega) (by decide)]
      simp [toNat_small _ (show j + 1 < 2 ^ 63 by omega)]
    refine cbt 0x59ac 0x599c .GE 0xfffffffffffffff0#64 hI4 hpc4 ge (fun T5 hI5 hp5 _ hpc5 => ?_)
    refine ih (by omega) hI5 hpc5 (fun b => ((hp5 b).regs 3 (by decide)).trans (e3 b))
      (fun b => ?_) (fun b => ((hp5 b).regs 30 (by decide)).trans (e30 b))
      (fun T hT hkT hpcT => h T hT (fun b => ((hk4 b).then ((hp5 b).keep.then (hkT b)))) hpcT)
    rw [(hp5 b).regs 4 (by decide), e4 b, ofNat_sub1 _ (by omega) (by omega)]
    rfl

theorem add_add_ofNat (a : BitVec 64) (x i : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (x + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The helper, entered at `0x1006900` with `x3 = a` and `x4 = L`. -/
theorem helper (r : BitVec 64) : ∀ (L : Nat) (a : BitVec 64) {S : Bool → State}, I C S →
    (∀ b, (S b).pc = pcOf 0x5900) → (∀ b, (S b).regs.read 3 = a) →
    (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 L) → (∀ b, (S b).regs.read 30 = r) →
    (∀ b, ∀ i, i < L → IsReadable (C.E b).mem (a + BitVec.ofNat 64 i)) → L < 2 ^ 63 →
    (∀ T, I C T → (∀ b, Keep HK (S b) (T b)) → (∀ b, (T b).pc = r) → Reach k C.E T Q) →
    Reach k C.E S Q := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a S hI hpc h3 h4 h30 hrd hL h
  by_cases hz : L = 0
  · subst hz
    refine ccbn 0x5900 true 4#5 8#64 _ hI hpc h4 (by decide) (fun T1 hI1 hp1 _ hpc1 => ?_)
    refine cret 0x5904 r hI1 hpc1 (fun b => ((hp1 b).regs 30 (by decide)).trans (h30 b))
      (fun T2 hI2 hp2 hpc2 => h T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).keep.mono (by decide)) hpc2)
  have hL0 : (BitVec.ofNat 64 L == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro e; have := congrArg BitVec.toNat e; rw [toNat_small _ hL] at this; simp at this; omega
  refine ccbt 0x5900 0x5908 true 4#5 8#64 _ hI hpc h4 hL0
    (fun T1 hI1 hp1 _ hpc1 => ?_)
  have e4 : ∀ b, (T1 b).regs.read 4#5 = BitVec.ofNat 64 L := fun b => ((hp1 b).regs 4 (by decide)).trans (h4 b)
  refine cop (.cmpi 4#5 16#12) 0x5908 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have ps2 : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 L) ((16#12).zeroExtend 64) := fun b => by
    rw [he2 b]; exact (v_cmpi _ 4#5 16#12 (by decide)).trans (congrArg (Poly.cmpf · _) (e4 b))
  have p12 := fun b => (hp1 b).trans (hp2 b)
  by_cases h16 : L < 16
  · have lt : ∀ b, ConditionHolds .LT (T2 b).pstate = true := fun b => by
      rw [ps2 b, cond_lt _ _ (by rw [toNat_small _ hL]; omega) (by decide)]
      simp [toNat_small _ hL]; omega
    refine cbt 0x590c 0x5990 .LT 0x84#64 hI2 hpc2 lt (fun T3 hI3 hp3 _ hpc3 => ?_)
    have p13 := fun b => (p12 b).trans (hp3 b)
    refine ccbn 0x5990 false 4#5 0x9c#64 _ hI3 hpc3 (fun b => ((p13 b).regs 4 (by decide)).trans (h4 b))
      hL0 (fun T4 hI4 hp4 _ hpc4 => ?_)
    refine cblk p5994 0x5994 hI4 hpc4 (fun T5 hI5 hp5 hpc5 _ => ?_) (hdl := p5994_dec)
    rw [p5994_len] at hpc5
    refine cop (.subi 4#5 4#5 1#12) 0x5998 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
    have p15 := fun b => ((p13 b).trans (hp4 b)).trans (hp5 b)
    have p16 := fun b => (p15 b).trans (hp6 b)
    refine hbyte r a L h16 hrd (L - 1) (by omega) hI6 hpc6
      (fun b => ((p16 b).regs 3 (by decide)).trans (h3 b)) (fun b => ?_)
      (fun b => ((p16 b).regs 30 (by decide)).trans (h30 b))
      (fun T hT hkT hpcT => h T hT (fun b => (p16 b).keep.then (hkT b)) hpcT)
    rw [he6 b]
    refine (v_subi _ 4#5 4#5 1#12 (by decide) (by decide)).trans ?_
    rw [show (T5 b).regs.read 4#5 = BitVec.ofNat 64 L from ((p15 b).regs 4 (by decide)).trans (h4 b),
      ofNat_sub1 _ (by omega) (by omega)]
  · have lt : ∀ b, ConditionHolds .LT (T2 b).pstate = false := fun b => by
      rw [ps2 b, cond_lt _ _ (by rw [toNat_small _ hL]; omega) (by decide)]
      simp [toNat_small _ hL]; omega
    refine cbn 0x590c .LT 0x84#64 hI2 hpc2 lt (fun T3 hI3 hp3 _ hpc3 => ?_)
    have p13 := fun b => (p12 b).trans (hp3 b)
    refine cldp_post 0x5910 11#5 12#5 3#5 0x10#64 a hI3 hpc3
      (fun b => ((p13 b).regs 3 (by decide)).trans (h3 b)) (fun b i hi => hrd b i (by omega))
      (fun T4 hI4 hp4 e34 hpc4 => ?_)
    refine cblk p5914 0x5914 hI4 hpc4 (fun T5 hI5 hp5 hpc5 _ => ?_) (hdl := p5914_dec)
    rw [p5914_len] at hpc5
    refine cop (.subi 4#5 4#5 16#12) 0x5988 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
    refine cb 0x598c 0x5900 0xffffffffffffff74#64 hI6 hpc6 (fun T7 hI7 hp7 _ hpc7 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    have p15 := fun b => (p14 b).trans (hp5 b)
    have p57 := fun b => (hp5 b).trans ((hp6 b).trans (hp7 b))
    have p17 := fun b => (p15 b).trans ((hp6 b).trans (hp7 b))
    refine ih (L - 16) (by omega) (a + 0x10#64) hI7 hpc7
      (fun b => ((p57 b).regs 3 (by decide)).trans (e34 b)) (fun b => ?_)
      (fun b => ((p17 b).regs 30 (by decide)).trans (h30 b))
      (fun b i hi => ?_) (by omega)
      (fun T hT hkT hpcT => h T hT (fun b => (p17 b).keep.then (hkT b)) hpcT)
    · rw [(hp7 b).regs 4 (by decide), he6 b]
      refine (v_subi _ 4#5 4#5 16#12 (by decide) (by decide)).trans ?_
      rw [show (T5 b).regs.read 4#5 = BitVec.ofNat 64 L from ((p15 b).regs 4 (by decide)).trans (h4 b),
        ofNat_sub16 _ (by omega) (by omega)]
    · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
      exact hrd b _ (by omega)

end

end Q794S
end

section
/-!
# q794 seal kernel: the prologue (`0x1006a40`-`0x1006a54`)

`stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; ...; stp d14, d15, [sp, #64]`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem apartF (F : BitVec 64) (o o' : Nat) (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o + 8 < 2 ^ 32) (ho' : o' + 8 < 2 ^ 32) :
    Apart (F + BitVec.ofNat 64 o) 8 (F + BitVec.ofNat 64 o') 8 := by
  intro i hi
  unfold Off
  have e : F + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (F + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The frame contents after the prologue: `vals j` at `F + 8 j`, for `j < c`. -/
def FrameAt (m : Memory) (F : BitVec 64) (vals : Nat → BitVec 64) (c : Nat) : Prop :=
  ∀ j, j < c → m.read64 (F + BitVec.ofNat 64 (8 * j)) = vals j

theorem frameAt_push {m : Memory} {F : BitVec 64} {vals : Nat → BitVec 64} {c : Nat}
    (h : FrameAt m F vals c) (hc : c < 10) (v : BitVec 64) (hv : vals c = v) :
    FrameAt (m.write64 (F + BitVec.ofNat 64 (8 * c)) v) F vals (c + 1) := by
  intro j hj
  by_cases e : j = c
  · subst e; rw [read64_write64_same, hv]
  · rw [read64_write64_apart _ _ _ _ (apartF F (8 * j) (8 * c) (by omega) (by omega) (by omega))]
    exact h j (by omega)

theorem wrote_push {m0 m : Memory} {F : BitVec 64} (w : Wrote (InRange F 80) m0 m)
    (hrw : ∀ i, i < 80 → IsRw m0 (F + BitVec.ofNat 64 i)) (hF : F.toNat + 80 < 2 ^ 64)
    (c : Nat) (hc : c < 10) (v : BitVec 64) :
    Wrote (InRange F 80) m0 (m.write64 (F + BitVec.ofNat 64 (8 * c)) v) := by
  refine w.trans (Wrote.w64 v (fun i hi => ?_) (fun i hi => w.isRw ?_))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add F 80 _ (by omega) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrw _ (by omega)

def stpDMem (s : State) (ea : BitVec 64) (vt1 vt2 : BitVec 5) : Memory :=
  (s.mem.write64 ea ((s.vregs.read vt1).truncate 64)).write64 (ea + 8#64) ((s.vregs.read vt2).truncate 64)

/-- `stp dt1, dt2, [sp, #off]`. -/
theorem exec_stpD (s : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stpSimd .D64 vt1 vt2 (.Offset .sp off)) s =
      { s with mem := stpDMem s ea vt1 vt2, pc := s.pc + 4#64 } := by
  simp only [execInstPure, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, SimdMemSize.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  rfl

theorem eff_stpD (s s' : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stpSimd .D64 vt1 vt2 (.Offset .sp off)) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode, CpuState.readReg64,
    hea, SimdMemSize.bytes, canWrite_rw hw1, canWrite_rw hw2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, if_false]

/-- The values the prologue saves: `x29`, `x30`, then the low halves of `v8`-`v15`. -/
def frameVals (E : State) (j : Nat) : BitVec 64 :=
  if j = 0 then E.regs.read 29 else if j = 1 then E.regs.read 30
  else (E.vregs.read (BitVec.ofNat 5 (j + 6))).truncate 64

/-- During the prologue: `c` words of the frame saved. -/
structure PS (c : Nat) (E S : State) : Prop where
  sp : S.sp = E.sp - 80#64
  regs : ∀ i : BitVec 5, i ≠ 29#5 → S.regs.read i = E.regs.read i
  vregs : S.vregs = E.vregs
  status : S.status = E.status
  dit : S.dit = E.dit
  tp : S.tpidrEl0 = E.tpidrEl0
  fpsr : S.fpsr = E.fpsr
  excl : S.exclFails = E.exclFails
  os : S.os = E.os
  w : Wrote (InRange (E.sp - 80#64) 80) E.mem S.mem
  fr : FrameAt S.mem (E.sp - 80#64) (frameVals E) c

/-- What the prologue leaves. -/
abbrev ProOut (E S : State) : Prop := PS 10 E S

theorem fadd (F : BitVec 64) (c : Nat) : F + BitVec.ofNat 64 (8 * c) + 8#64 = F + BitVec.ofNat 64 (8 * (c + 1)) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * c) + 8#64 = BitVec.ofNat 64 (8 * (c + 1)) by
    rw [show 8 * (c + 1) = 8 * c + 8 by omega, BitVec.ofNat_add]]

/-- `s` with memory `m` and program counter `p`. -/
def withMP (s : State) (m : Memory) (p : BitVec 64) : State := { s with mem := m, pc := p }

section
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- One `stp dN, dN+1, [sp, #8c]` of the prologue, as a frame push. -/
theorem pro_stpD {E S : Bool → State} (hR : RA E) (o c : Nat) (vt : BitVec 5) (F : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * c)))))
    (hk : InK o) (hc : c + 1 < 10)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o) (hsp : ∀ b, (S b).sp = F) (hal : F.toNat % 16 = 0)
    (hspE : ∀ b, F.toNat ≤ (E b).sp.toNat)
    (hF : F.toNat + 80 < 2 ^ 64) (hc2 : 2 ≤ c)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (S b).mem (F + BitVec.ofNat 64 i))
    (h : Reach k E (fun b => withMP (S b) (stpDMem (S b) (F + BitVec.ofNat 64 (8 * c)) vt (vt + 1#5))
      (pcOf (o + 4))) Q) : Reach k E S Q := by
  have hea : ∀ b, (S b).sp + BitVec.ofNat 64 (8 * c) = F + BitVec.ofNat 64 (8 * c) := fun b => by
    rw [hsp b]
  have hal' : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [hsp b]; simpa using (Poly.align_iff F).mpr hal
  have w1 : ∀ b, RwN (S b).mem (F + BitVec.ofNat 64 (8 * c)) 8 := fun b i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrw b _ (by omega)
  have w2 : ∀ b, RwN (S b).mem (F + BitVec.ofNat 64 (8 * c) + 8#64) 8 := fun b i hi => by
    rw [fadd, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrw b _ (by omega)
  refine kx hR o hk _ _ _ hdec (by simp) hg hpc
    (fun b => (exec_stpD (S b) vt (vt + 1#5) _ _ (hal' b) (hea b) (w1 b) (w2 b)).trans (by rw [hpc b, pcOf_add4]; rfl))
    (fun b => eff_stpD _ _ vt (vt + 1#5) _ _ (hg b).2.2 (hal' b) (hea b) (w1 b) (w2 b))
    (clean_write2 _ _ _ _) (fun b _ => by simp only [withMP]; rw [hsp b]; exact hspE b) h

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : Code m' := by
  intro i hi
  obtain ⟨hp, hr⟩ := hc i hi
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ (fun ha => ?_), hr]
  have := (hA _ ha).1
  rw [hp] at this
  cases this

def withRP (s : State) (r : RegFile) (p : BitVec 64) : State := { s with regs := r, pc := p }

theorem frameAt_zero (m : Memory) (F : BitVec 64) (v : Nat → BitVec 64) : FrameAt m F v 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem exec_movsp (s : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) s =
      withRP s (s.regs.write 29#5 s.sp) (s.pc + 4#64) := by
  have r : s.readReg .W64 .sp = s.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, Poly.addc64]
  simp [CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, withRP]

theorem PS.good {c : Nat} {E S : State} (h : PS c E S) (hc : Code E.mem)
    (hst : E.status = .Running) (hd : E.dit = true)
    (hrw : ∀ i, i < 80 → IsRw E.mem (E.sp - 80#64 + BitVec.ofNat 64 i)) (hF : (E.sp - 80#64).toNat + 80 < 2 ^ 64) :
    Code S.mem ∧ S.status = .Running ∧ S.dit = true :=
  ⟨code_wrote hc h.w (fun a ha => by
      have : a = E.sp - 80#64 + BitVec.ofNat 64 (a.toNat - (E.sp - 80#64).toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_of _ _ (by unfold InRange at ha; omega)]
        unfold InRange at ha; omega
      rw [this]; exact hrw _ (by unfold InRange at ha; omega)),
    h.status.trans hst, h.dit.trans hd⟩

/-- `mov x29, sp`. -/
theorem pro_mov {E S : Bool → State} (hR : RA E) (hg : Good S)
    (hpc : ∀ b, (S b).pc = pcOf 0x5a44) (hS : ∀ b, PS 2 (E b) (S b))
    (h : ∀ T, (∀ b, (T b).pc = pcOf 0x5a48) → (∀ b, PS 2 (E b) (T b)) → Reach k E T Q) :
    Reach k E S Q := by
  refine kxp hR 0x5a44 (by decide) (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) (fun b => withRP (S b) ((S b).regs.write 29#5 (S b).sp) (pcOf 0x5a48))
    (by decide +kernel) hg hpc (fun b => by rw [exec_movsp, hpc b, pcOf_add4]) (fun b h => h)
    (h _ (fun b => rfl) (fun b => ?_)) (by simp) rfl (fun _ _ => rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hS b
  refine ⟨a1, fun i hi => ?_, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  simp only [withRP, RegFile.read, RegFile.write, hi, if_false]
  exact a2 i hi

/-- `stp dN, dN+1, [sp, #8c]`. -/
theorem pro_stp {E S : Bool → State} (hR : RA E) (o c : Nat) (vt : BitVec 5) (hc : c + 1 < 10) (hc2 : 2 ≤ c)
    (hdec : decode (word o) = some (.stpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * c)))))
    (hk : InK o) (hv1 : BitVec.ofNat 5 (c + 6) = vt) (hv2 : BitVec.ofNat 5 (c + 1 + 6) = vt + 1#5)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o) (hS : ∀ b, PS c (E b) (S b))
    (sp0 : BitVec 64) (hsp : ∀ b, (E b).sp = sp0) (hal : (sp0 - 80#64).toNat % 16 = 0)
    (hlo : 80 ≤ sp0.toNat)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i))
    (h : ∀ T, (∀ b, (T b).pc = pcOf (o + 4)) → (∀ b, PS (c + 2) (E b) (T b)) → Reach k E T Q) :
    Reach k E S Q := by
  have hsp0 := sp0.isLt
  have hFn : (sp0 - 80#64).toNat = sp0.toNat - 80 := by rw [BitVec.toNat_sub]; simp; omega
  have hEF : ∀ b, (E b).sp - 80#64 = sp0 - 80#64 := fun b => by rw [hsp b]
  refine pro_stpD hR o c vt (sp0 - 80#64) hdec hk hc hg hpc (fun b => by rw [(hS b).sp, hEF b]) hal
    (fun b => by rw [hsp b, hFn]; omega) (by omega) hc2
    (fun b i hi => (hS b).w.isRw (hrw b i hi)) (h _ (fun b => rfl) (fun b => ?_))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hS b
  rw [hEF b] at a10 a11
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, ?_⟩
  · show Wrote _ _ (stpDMem (S b) _ vt (vt + 1#5))
    rw [hEF b]
    unfold stpDMem
    rw [fadd]
    exact wrote_push (wrote_push a10 (hrw b) (by omega) c (by omega) _) (hrw b) (by omega) (c + 1) hc _
  · show FrameAt (stpDMem (S b) _ vt (vt + 1#5)) _ _ _
    rw [hEF b]
    unfold stpDMem
    rw [fadd]
    refine frameAt_push (frameAt_push a11 (by omega) _ ?_) hc _ ?_
    · rw [a3]; unfold frameVals; rw [if_neg (by omega), if_neg (by omega), hv1]
    · rw [a3]; unfold frameVals; rw [if_neg (by omega), if_neg (by omega), hv2]

/-- The prologue. -/
theorem pro {E : Bool → State} (hR : RA E) (sp0 : BitVec 64)
    (hpc : ∀ b, (E b).pc = pcOf 0x5a40) (hg : Good E) (hsp : ∀ b, (E b).sp = sp0)
    (hal : sp0.toNat % 16 = 0) (hlo : 80 ≤ sp0.toNat)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i))
    (h : ∀ S, (∀ b, (S b).pc = pcOf 0x5a58) → (∀ b, ProOut (E b) (S b)) → Reach k E S Q) :
    Reach k E E Q := by
  obtain ⟨F, hFd⟩ : ∃ F, F = sp0 - 80#64 := ⟨_, rfl⟩
  have hFn : F.toNat = sp0.toNat - 80 := by rw [hFd, BitVec.toNat_sub]; simp; omega
  have eF : sp0 + 0xffffffffffffffb0#64 = F + BitVec.ofNat 64 (8 * 0) := by rw [hFd]; bv_omega
  have eF1 : sp0 + 0xffffffffffffffb0#64 + 8#64 = F + BitVec.ofNat 64 (8 * 1) := by rw [eF, fadd]
  have hEF : ∀ b, (E b).sp - 80#64 = F := fun b => by rw [hsp b, hFd]
  rw [← hFd] at hrw
  have hsp0 := sp0.isLt
  have hal' : ∀ b, (E b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [hsp b]; simpa using (Poly.align_iff sp0).mpr hal
  have rwF : ∀ (m : Memory) (c : Nat), c < 10 → (∀ i, i < 80 → IsRw m (F + BitVec.ofNat 64 i)) →
      RwN m (F + BitVec.ofNat 64 (8 * c)) 8 := fun m c hc hm i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  have hFlt : F.toNat + 80 < 2 ^ 64 := by omega
  -- the frame stays read-write and the code in place
  have keep : ∀ b (m : Memory), Wrote (InRange F 80) (E b).mem m →
      (∀ i, i < 80 → IsRw m (F + BitVec.ofNat 64 i)) ∧ Code m := fun b m w =>
    ⟨fun i hi => w.isRw (hrw b i hi), code_wrote (hg b).1 w (fun a ha => by
      have : a = F + BitVec.ofNat 64 (a.toNat - F.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_of _ _ (by unfold InRange at ha; omega)]
        unfold InRange at ha; omega
      rw [this]; exact hrw b _ (by unfold InRange at ha; omega))⟩
  refine stepStpPre (pcOf 0x5a40) 0x5a40 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffb0#64 sp0
    (fun b => (E b).regs.read 29) (fun b => (E b).regs.read 30) (by decide +kernel) rfl (by decide)
    (by decide) hg hpc (inK_ra hR (by decide)) hsp hal' (fun b => by rw [eF]; exact rwF _ 0 (by omega) (hrw b))
    (fun b => by rw [eF1]; exact rwF _ 1 (by omega) (hrw b)) (fun b => rd64 _ _ (by decide))
    (fun b => rd64 _ _ (by decide)) ?_ (fun b _ => by rw [eF]; simp [hsp b, hFn])
  rw [eF, fadd]
  have hal80 : (sp0 - 80#64).toNat % 16 = 0 := by rw [← hFd, hFn]; omega
  have hrw' : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i) := by
    rw [← hFd]; exact hrw
  have hps : ∀ {c : Nat} {T : Bool → State}, (∀ b, PS c (E b) (T b)) → Good T := fun hT b =>
    (hT b).good (hg b).1 (hg b).2.1 (hg b).2.2 (by rw [hsp b]; exact hrw' b) (by rw [hsp b, ← hFd]; omega)
  have p2 : ∀ b, PS 2 (E b) ({ E b with
      regs := (E b).regs, sp := F + BitVec.ofNat 64 (8 * 0), pc := pcOf 0x5a40 + 4#64,
      mem := ((E b).mem.write64 (F + BitVec.ofNat 64 (8 * 0)) ((E b).regs.read 29)).write64
        (F + BitVec.ofNat 64 (8 * 1)) ((E b).regs.read 30) }) := fun b => by
    refine ⟨by show F + BitVec.ofNat 64 (8 * 0) = _; rw [hsp b, ← hFd]; simp, fun i _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hEF b]
      exact wrote_push (wrote_push (Wrote.refl _ (E b).mem) (hrw b) hFlt 0 (by omega) ((E b).regs.read 29))
        (hrw b) hFlt 1 (by omega) ((E b).regs.read 30)
    · rw [hEF b]
      have f0 := frameAt_push (frameAt_zero (E b).mem F (frameVals (E b))) (c := 0) (by omega)
        ((E b).regs.read 29) (by simp [frameVals])
      exact frameAt_push f0 (by omega) ((E b).regs.read 30) (by simp [frameVals])
  refine pro_mov hR (hps p2) (fun b => by simp [pcOf_add4]) p2 (fun T1 hpc1 h1 => ?_)
  refine pro_stp hR 0x5a48 2 8#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h1) hpc1 h1
    sp0 hsp hal80 hlo hrw' (fun T2 hpc2 h2 => ?_)
  refine pro_stp hR 0x5a4c 4 10#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h2) hpc2 h2
    sp0 hsp hal80 hlo hrw' (fun T3 hpc3 h3 => ?_)
  refine pro_stp hR 0x5a50 6 12#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h3) hpc3 h3
    sp0 hsp hal80 hlo hrw' (fun T4 hpc4 h4 => ?_)
  refine pro_stp hR 0x5a54 8 14#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h4) hpc4 h4
    sp0 hsp hal80 hlo hrw' (fun T5 hpc5 h5 => h T5 hpc5 h5)

end

end Q794S
end

section
/-!
# q794 seal kernel: the epilogue (`0x1007974`-`0x1007988`)

`ldp d8, d9, [sp, #16]; ...; ldp d14, d15, [sp, #64]; ldp x29, x30, [sp], #80; ret`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- The return state, as `Q772.Poly.Ret` but with only the low halves of `v8`-`v15`. -/
structure RetL (A : BitVec 64 → Prop) (E T : State) : Prop where
  pc : T.pc = E.regs.read 30
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vlo : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (T.vregs.read i).extractLsb' 0 64 = (E.vregs.read i).extractLsb' 0 64
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  mem : Wrote A E.mem T.mem

/-- Bytes written after the prologue: the output and the tag. -/
def OutT (P : Pub) (a : BitVec 64) : Prop := OutB P a ∨ InBuf (P.data, 16) a

/-- The epilogue's states: `c` of `d8`-`d15` restored. -/
structure EpiS (P : Pub) (E : State) (M1 : Memory) (c : Nat) (s : State) : Prop where
  status : s.status = .Running
  dit : s.dit = true
  tp : s.tpidrEl0 = E.tpidrEl0
  fpsr : s.fpsr = E.fpsr
  excl : s.exclFails = E.exclFails
  os : s.os = E.os
  sp : s.sp = P.sp0 - 80#64
  w : Wrote (OutT P) M1 s.mem
  hi : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → s.regs.read i = E.regs.read i
  vlo : ∀ j, j < c → (s.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64 =
    (E.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64

def ldpDV (s : State) (ea : BitVec 64) (vt1 vt2 : BitVec 5) : VRegFile :=
  (s.vregs.write vt1 ((s.mem.read64 ea).zeroExtend 128)).write vt2 ((s.mem.read64 (ea + 8#64)).zeroExtend 128)

def withVP (s : State) (v : VRegFile) (p : BitVec 64) : State := { s with vregs := v, pc := p }

theorem exec_ldpD (s : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hr1 : s.mem.canRead ea 8 = true) (hr2 : s.mem.canRead (ea + 8#64) 8 = true) :
    execInstPure (.ldpSimd .D64 vt1 vt2 (.Offset .sp off)) s = withVP s (ldpDV s ea vt1 vt2) (s.pc + 4#64) := by
  simp only [execInstPure, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, SimdMemSize.bytes, hr1, hr2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  rfl

theorem eff_ldpD (s s' : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hr1 : s.mem.canRead ea 8 = true) (hr2 : s.mem.canRead (ea + 8#64) 8 = true) :
    instEffects s s' (.ldpSimd .D64 vt1 vt2 (.Offset .sp off)) = [.memRead ea 8, .memRead (ea + 8#64) 8] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode, CpuState.readReg64,
    hea, SimdMemSize.bytes, hr1, hr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]

theorem lo_trunc (x : BitVec 128) : ((x.truncate 64).zeroExtend 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 128 by omega]

section
variable {P : Pub} {A : BitVec 64 → Prop} {E : State} {M1 m : Memory}

theorem frame_byte (hE : Env P A E M1) (j i : Nat) (hj : j < 10) (hi : i < 8) :
    Frame P (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
  have := sp80 hE.spLo
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Frame
  exact inRange_add _ 80 _ (by have := hE.spHi; omega) (by omega)

theorem frame_rd (hE : Env P A E M1) (hw : Wrote (OutT P) M1 m) (j : Nat) (hj : j < 10) :
    m.read64 (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) = M1.read64 (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) ∧
    RwN m (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) 8 := by
  refine ⟨read64_congr (P := fun a => Frame P a) (fun a ha => hw.rd a ?_) _ (fun i hi => frame_byte hE j i hj hi),
    fun i hi => ?_⟩
  · rintro (h | h)
    · exact hE.outNotFrame a h ha
    · exact hE.dataNotFrame a ⟨h.1, by have := h.2; simp at this ⊢; omega⟩ ha
  · have fb := frame_byte hE j i hj hi
    exact hw.isRw (hE.w1.isRw (hE.aRw _ (hE.frameA _ fb)))

end

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `ldp dN, dN+1, [sp, #16 + 8c]`. -/
theorem epi_ldp (o c : Nat) (vt : BitVec 5) (hc : c + 3 < 10)
    (hdec : decode (word o) = some (.ldpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * (c + 2))))))
    (hk : InK o) (hv1 : BitVec.ofNat 5 (8 + c) = vt) (hv2 : BitVec.ofNat 5 (8 + (c + 1)) = vt + 1#5)
    (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hS : ∀ b, EpiS C.P (C.E b) (C.M1 b) c (S b))
    (h : ∀ T, Good T → (∀ b, (T b).pc = pcOf (o + 4)) → (∀ b, EpiS C.P (C.E b) (C.M1 b) (c + 2) (T b)) →
      Reach k C.E T Q) : Reach k C.E S Q := by
  have hE := C.env
  have hal : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [(hS b).sp]
    have := sp80 (hE b).spLo
    simpa using (Poly.align_iff _).mpr (by rw [this]; have := (hE b).spAl; omega)
  have hea : ∀ b, (S b).sp + BitVec.ofNat 64 (8 * (c + 2)) = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) :=
    fun b => by rw [(hS b).sp]
  have f1 := fun b => frame_rd (hE b) (hS b).w (c + 2) (by omega)
  have f2 := fun b => frame_rd (hE b) (hS b).w (c + 3) (by omega)
  have e2 : C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) + 8#64 = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 3)) :=
    fadd _ _
  have r1 : ∀ b, (S b).mem.canRead (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2))) 8 = true :=
    fun b => canRead_rw (f1 b).2
  have r2 : ∀ b, (S b).mem.canRead (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) + 8#64) 8 = true :=
    fun b => by rw [e2]; exact canRead_rw (f2 b).2
  let T := fun b => withVP (S b) (ldpDV (S b) (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2))) vt (vt + 1#5))
    (pcOf (o + 4))
  have hT : ∀ b, EpiS C.P (C.E b) (C.M1 b) (c + 2) (T b) := fun b => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hS b
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun j hj => ?_⟩
    simp only [T, withVP, ldpDV, VRegFile.read, VRegFile.write]
    by_cases j1 : j = c + 1
    · subst j1
      rw [if_pos hv2, e2, (f2 b).1, hfr b _ (by omega)]
      unfold frameVals
      rw [if_neg (by omega), if_neg (by omega), show c + 1 + 2 + 6 = 8 + (c + 1) by omega]
      exact lo_trunc _
    by_cases j0 : j = c
    · subst j0
      have : BitVec.ofNat 5 (8 + j) ≠ vt + 1#5 := by
        rw [← hv2]; intro e
        have := congrArg BitVec.toNat e; simp at this; omega
      rw [if_neg this, if_pos hv1, (f1 b).1, hfr b _ (by omega)]
      unfold frameVals
      rw [if_neg (by omega), if_neg (by omega), show j + 2 + 6 = 8 + j by omega]
      exact lo_trunc _
    have n1 : BitVec.ofNat 5 (8 + j) ≠ vt + 1#5 := by
      rw [← hv2]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have n0 : BitVec.ofNat 5 (8 + j) ≠ vt := by
      rw [← hv1]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [if_neg n1, if_neg n0]
    exact a10 j (by omega)
  have hgT : Good T := fun b => ⟨(hg b).1, (hT b).status, (hT b).dit⟩
  refine kx C.ra o hk _ _ T hdec (by simp) hg hpc
    (fun b => (exec_ldpD (S b) vt (vt + 1#5) _ _ (hal b) (hea b) (r1 b) (r2 b)).trans (by rw [hpc b, pcOf_add4]))
    (fun b => eff_ldpD _ _ vt (vt + 1#5) _ _ (hS b).dit (hal b) (hea b) (r1 b) (r2 b))
    (clean_read2 _ _ _ _) (fun b hb => by simpa [T, withVP] using hb) (h T hgT (fun b => rfl) hT)

/-- `ldp x29, x30, [sp], #80; ret`: the return. -/
theorem epi_end (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf 0x6984)
    (hS : ∀ b, EpiS C.P (C.E b) (C.M1 b) 8 (S b)) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b)) := by
  have hE := C.env
  have hal : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [(hS b).sp]
    have := sp80 (hE b).spLo
    simpa using (Poly.align_iff _).mpr (by rw [this]; have := (hE b).spAl; omega)
  have f0 := fun b => frame_rd (hE b) (hS b).w 0 (by omega)
  have f1 := fun b => frame_rd (hE b) (hS b).w 1 (by omega)
  have e0 : C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * 0) = C.P.sp0 - 80#64 := by simp
  have e1 : C.P.sp0 - 80#64 + 8#64 = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * 1) := rfl
  rw [e0] at f0
  have v1 : ∀ b, (S b).mem.read64 (C.P.sp0 - 80#64) = (C.E b).regs.read 29 := fun b => by
    rw [(f0 b).1, ← e0, hfr b 0 (by omega)]; rfl
  have v2 : ∀ b, (S b).mem.read64 (C.P.sp0 - 80#64 + 8#64) = (C.E b).regs.read 30 := fun b => by
    rw [e1, (f1 b).1, hfr b 1 (by omega)]; rfl
  have hsp80 : C.P.sp0 - 80#64 + 0x50#64 = C.P.sp0 := by bv_omega
  refine stepLdpPost (pcOf 0x6984) 0x6984 29#5 30#5 0x50#64 (C.P.sp0 - 80#64)
    (fun b => (C.E b).regs.read 29) (fun b => (C.E b).regs.read 30) (by decide +kernel) rfl (by decide)
    (by decide) (by decide) (by decide) hg hpc (inK_ra C.ra (by decide)) (fun b => (hS b).sp) hal
    (fun b => (f0 b).2) (fun b => by rw [e1]; exact (f1 b).2) v1 v2 ?_
    (fun b _ => by rw [hsp80, (hE b).spE])
  refine kxp C.ra 0x6988 (by decide) (.ret (.gpr 30#5))
    (fun b => ({ S b with regs := (((S b).regs.write 29#5 ((C.E b).regs.read 29)).write 30#5
      ((C.E b).regs.read 30)), sp := C.P.sp0 - 80#64 + 0x50#64, pc := (C.E b).regs.read 30 } : State))
    (by decide +kernel) (fun b => ⟨(hg b).1, (hS b).status, (hS b).dit⟩) (fun b => rfl)
    (fun b => by simp [execInstPure, CpuState.readReg64, CpuState.setPC, RegFile.read, RegFile.write])
    (fun b _ => by simp only []; rw [hsp80, (hE b).spE]) ?_ (by simp) rfl (fun _ _ => rfl)
  refine Reach.done (fun b => Or.inl ⟨(hS b).status, rfl, by simp only []; rw [hsp80, (hE b).spE]⟩)
    (fun b => ?_)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hS b
  refine ⟨rfl, fun i hi => ?_, by simp only []; rw [hsp80, (hE b).spE], fun i h1 h2 => ?_,
    a1.trans (hE b).status.symm, a3, a4, a2.trans (hE b).dit.symm, a5, a6, ?_⟩
  · simp only [RegFile.read, RegFile.write]
    by_cases e30 : i = 30#5
    · rw [if_pos e30, e30]; rfl
    by_cases e29 : i = 29#5
    · rw [if_neg e30, if_pos e29, e29]; rfl
    rw [if_neg e30, if_neg e29]
    exact a9 i (by omega) (fun h => e29 (BitVec.eq_of_toNat_eq (by simp [h])))
      (fun h => e30 (BitVec.eq_of_toNat_eq (by simp [h])))
  · have := a10 (i.toNat - 8) (by omega)
    rw [show BitVec.ofNat 5 (8 + (i.toNat - 8)) = i from BitVec.eq_of_toNat_eq (by simp; omega)] at this
    exact this
  · exact ((hE b).w1.mono (hE b).frameA).trans (a8.mono fun x hx => by
      rcases hx with h | h
      · exact (hE b).outA x h
      · exact (hE b).dataA x ⟨h.1, by have := h.2; simp at this ⊢; omega⟩)

/-- From the finalization block (`0x10078c0`) to the return. -/
theorem fin (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x68c0)
    (h5 : ∀ b, (S b).regs.read 5 = C.P.data) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b)) := by
  have hE := C.env
  refine cblk p68c0 0x68c0 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p68c0_dec)
  rw [p68c0_len] at hpc1
  have e5 : ∀ b, (T1 b).regs.read 5#5 = C.P.data := fun b => ((hp1 b).regs 5 (by decide)).trans (h5 b)
  have d16 : ∀ i, i < 16 → InBuf (C.P.data, 16) (C.P.data + BitVec.ofNat 64 i) := fun i hi => by
    unfold InBuf InRange; simp only; rw [toNat_add_of _ _ (by have := (hE false).bData; omega)]; omega
  have dA : ∀ i, i < 16 → InBuf (C.P.data, 64) (C.P.data + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(d16 i hi).1, by have := (d16 i hi).2; simp only at this ⊢; omega⟩
  have d8 : ∀ i, C.P.data + 8#64 + BitVec.ofNat 64 i = C.P.data + BitVec.ofNat 64 (8 + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w1 : ∀ b, RwN (T1 b).mem C.P.data 8 := fun b =>
    (hI1 b).rwN (hE b) (fun i hi => (hE b).dataA _ (dA i (by omega)))
  have w2 : ∀ b, RwN (T1 b).mem (C.P.data + 8#64) 8 := fun b =>
    (hI1 b).rwN (hE b) (fun i hi => by rw [d8]; exact (hE b).dataA _ (dA _ (by omega)))
  refine stepStp (pcOf 0x6970) 0x6970 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 5#5) 0#64) C.P.data
    (fun b => (T1 b).readReg64 (.gpr 8#5)) (fun b => (T1 b).readReg64 (.gpr 9#5)) (by decide +kernel) rfl
    (by decide) (by decide) hI1.good hpc1 (inK_ra C.ra (by decide)) (fun b => rfl)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, e5 b]) w1 w2 (fun b => rfl) (fun b => rfl) ?_
  have hU : ∀ b, EpiS C.P (C.E b) (C.M1 b) 0 ({ T1 b with
      mem := ((T1 b).mem.write64 C.P.data ((T1 b).readReg64 (.gpr 8#5))).write64 (C.P.data + 8#64)
        ((T1 b).readReg64 (.gpr 9#5)), pc := pcOf 0x6970 + 4#64 }) := fun b => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI1 b
    refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_, a9, fun j hj => absurd hj (by omega)⟩
    refine (a8.mono fun x hx => Or.inl hx).trans ((Wrote.w64 _ (fun i hi => Or.inr ?_) (w1 b)).trans
      (Wrote.w64 _ (fun i hi => Or.inr ?_) (fun i hi => (Wrote.w64 (A := OutT C.P) _ (fun i hi => Or.inr ?_) (w1 b)).isRw (w2 b i hi))))
    · exact d16 i (by omega)
    · rw [d8]; exact d16 _ (by omega)
    · exact d16 i (by omega)
  have hg0 : ∀ {c : Nat} {U : Bool → State}, (∀ b, EpiS C.P (C.E b) (C.M1 b) c (U b)) → Good U :=
    fun hU b => ⟨code_wrote (hE b).code (((hE b).w1.mono (hE b).frameA).trans ((hU b).w.mono fun x hx => by
      rcases hx with h | h
      · exact (hE b).outA x h
      · exact (hE b).dataA x ⟨h.1, by have := h.2; simp at this ⊢; omega⟩)) (hE b).aRw, (hU b).status, (hU b).dit⟩
  refine epi_ldp 0x6974 0 8#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr (hg0 hU)
    (fun b => by simp [pcOf_add4]) hU (fun T2 hg2 hpc2 h2 => ?_)
  refine epi_ldp 0x6978 2 10#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg2 hpc2 h2
    (fun T3 hg3 hpc3 h3 => ?_)
  refine epi_ldp 0x697c 4 12#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg3 hpc3 h3
    (fun T4 hg4 hpc4 h4 => ?_)
  refine epi_ldp 0x6980 6 14#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg4 hpc4 h4
    (fun T5 hg5 hpc5 h5 => ?_)
  exact epi_end hfr hg5 hpc5 h5

end

end Q794S
end

section
/-!
# q794 seal kernel: the tails

* `0x100738c`: 64-byte blocks (`tail64`);
* `0x10075e4`: 16-byte blocks (`tail16`), reloading `x3, x4` = the extra ciphertext;
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem rk {D : List (BitVec 5)} {s t : State} (h : Keep D s t) (j : BitVec 5) {v : BitVec 64}
    (hv : s.regs.read j = v) (hj : j ∉ D := by decide) : t.regs.read j = v := (h j hj).trans hv

/-- At `o` with `w` bytes of the message done. -/
structure AtT (C : Ctx) (S : Bool → State) (w : Nat) (o : Nat) : Prop where
  inv : I C S
  pc : ∀ b, (S b).pc = pcOf o
  r0 : ∀ b, (S b).regs.read 0 = C.P.out + BitVec.ofNat 64 w
  r1 : ∀ b, (S b).regs.read 1 = C.P.inp + BitVec.ofNat 64 w
  r2 : ∀ b, (S b).regs.read 2 = BitVec.ofNat 64 (C.P.n - w)
  r5 : ∀ b, (S b).regs.read 5 = C.P.data
  hw : w ≤ C.P.n

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem nlt (C : Ctx) : C.P.n < 2 ^ 38 := by have := (C.env false).nLt; omega

/-- The 64-byte tail loop. -/
theorem tail64 (hT : ∀ T w, AtT C T w 0x65e4 → C.P.n - w < 64 → Reach k C.E T Q) :
    ∀ m w S, C.P.n - w = m → AtT C S w 0x638c → Reach k C.E S Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w S hm A
  have hE := C.env
  have hn := nlt C
  refine cop (.cmpi 2#5 64#12) 0x638c A.inv A.pc (fun T1 hI1 hp1 hpc1 he1 => ?_)
  have ps : ∀ b, (T1 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((64#12).zeroExtend 64) :=
    fun b => by rw [he1 b]; exact (v_cmpi _ 2#5 64#12 (by decide)).trans (congrArg (Poly.cmpf · _) (A.r2 b))
  by_cases hlt : C.P.n - w < 64
  · refine cbt 0x6390 0x65e4 .LT 0x254#64 hI1 hpc1 (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T2 hI2 hp2 _ hpc2 => hT T2 w ⟨hI2, hpc2, fun b => rk (hp2 b).keep 0 (rk (hp1 b).keep 0 (A.r0 b)),
        fun b => rk (hp2 b).keep 1 (rk (hp1 b).keep 1 (A.r1 b)), fun b => rk (hp2 b).keep 2 (rk (hp1 b).keep 2 (A.r2 b)),
        fun b => rk (hp2 b).keep 5 (rk (hp1 b).keep 5 (A.r5 b)), A.hw⟩ hlt)
  refine cbn 0x6390 .LT 0x254#64 hI1 hpc1 (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
    (fun T2 hI2 hp2 _ hpc2 => ?_)
  have k2 := fun b => (hp1 b).keep.trans (hp2 b).keep
  refine cld1 0x6394 4 0#2 1#5 20#5 31#5 true (C.P.inp + BitVec.ofNat 64 w) hI2 hpc2 (fun b => rk (k2 b) 1 (A.r1 b))
    (fun b i hi => (hE b).rdInp _ (inbuf_add _ _ _ _ (hE b).bInp (by omega))) (fun T3 hI3 hp3 e3 hpc3 => ?_)
  refine cblk p6398 0x6398 hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p6398_dec)
  rw [p6398_len] at hpc4
  have k4 := fun b => ((k2 b).trans (hp3 b).keep).trans (hp4 b).keep
  refine cst1 0x6598 4 0#2 0#5 20#5 (C.P.out + BitVec.ofNat 64 w) hI4 hpc4 (fun b => rk (k4 b) 0 (A.r0 b))
    (fun i hi => inbuf_add _ _ _ _ (hE false).bOut (by omega)) (fun T5 hI5 hk5 e5 hpc5 => ?_)
  refine cop (.subi 2#5 2#5 64#12) 0x659c hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
  refine cblk p65a0 0x65a0 hI6 hpc6 (fun T7 hI7 hp7 hpc7 _ => ?_) (hdl := p65a0_dec)
  rw [p65a0_len] at hpc7
  refine cb 0x65e0 0x638c 0xfffffffffffffdac#64 hI7 hpc7 (fun T8 hI8 hp8 _ hpc8 => ?_)
  have k5 := fun b => (k4 b).trans (hk5 b)
  have k68 := fun b => ((hp6 b).keep.trans (hp7 b).keep).trans (hp8 b).keep
  refine ih (C.P.n - (w + 64)) (by omega) (w + 64) T8 rfl ⟨hI8, hpc8, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => rk (k68 b) 5 (rk (k5 b) 5 (A.r5 b)), by omega⟩
  · refine rk (k68 b) 0 (e5 b |>.trans ?_)
    rw [add_ofNat2]
  · refine rk (k68 b) 1 (rk (hk5 b) 1 (rk (hp4 b).keep 1 ((e3 b).trans ?_)))
    rw [if_pos rfl, add_ofNat2]
  · refine rk ((hp7 b).keep.trans (hp8 b).keep) 2 ?_
    rw [he6 b]
    refine (v_subi _ 2#5 2#5 64#12 (by decide) (by decide)).trans ?_
    rw [show (T5 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w) from rk (k5 b) 2 (A.r2 b),
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1

end

end Q794S
end

section
/-!
# q794 seal kernel: byte loops and carried registers
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- Registers `js` hold `f` in both runs. -/
def RV (S : Bool → State) (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) : Prop :=
  ∀ b, ∀ j ∈ js, (S b).regs.read j = f j

theorem RV.keepS {S T : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64}
    {D D' : List (BitVec 5)} (h : RV S js f) (hk : ∀ b, Keep D (S b) (T b))
    (hjs : ∀ i ∈ js, i ∉ D') (hs : ∀ x ∈ D, x ∈ D' := by decide) : RV T js f :=
  fun b j hj => (hk b j (fun hm => hjs j hj (hs j hm))).trans (h b j hj)

theorem RV.get {S : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64} (h : RV S js f)
    (j : BitVec 5) (v : BitVec 64) (hv : f j = v) (hj : j ∈ js := by decide) (b : Bool) :
    (S b).regs.read j = v := (h b j hj).trans hv

theorem dec1 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 (x + 1) + 0xffffffffffffffff#64 = a + BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

theorem inbuf1 (x : BitVec 64) (len i : Nat) (hb : x.toNat + len ≤ 2 ^ 64) (h : i < len) :
    InBuf (x, len) (x + BitVec.ofNat 64 i) := by
  have := inbuf_add x len 0 i hb (by omega)
  simpa using this

theorem exlt (C : Ctx) : C.P.exLen < 2 ^ 38 := by have := (C.env false).nLt; omega

theorem ofNat_sub_ofNat (a c : Nat) (h : c ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_beq0 (v : Nat) (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v == 0#64) = decide (v = 0) := by
  by_cases h : v = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 v ≠ 0#64 := fun e => h (by
      have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega)
    simp [h, this]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- Byte loop at `0x66c4`: `x3` walks down over the extra ciphertext, counter `x7`. -/
theorem loopA (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [3#5, 7#5, 11#5])
    (t0 : Nat) (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x66d8) → RV T js f →
      (∀ b, (T b).regs.read 3 = C.P.ex + BitVec.ofNat 64 t0) → Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf 0x66c4) → RV S js f →
      (∀ b, (S b).regs.read 3 = C.P.ex + BitVec.ofNat 64 (t0 + j)) →
      (∀ b, (S b).regs.read 7 = BitVec.ofNat 64 j) → 1 ≤ j → t0 + j ≤ C.P.exLen → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc hR h3 h7 h1 hle
  have hn := exlt C
  have hE := C.env
  refine cblk p66c4 0x66c4 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p66c4_dec)
  rw [p66c4_len] at hpc1
  refine cldrb_pre 0x66c8 11#5 3#5 0xffffffffffffffff#64 (C.P.ex + BitVec.ofNat 64 (t0 + j)) hI1 hpc1
    (fun b => (congrArg (· + 0xffffffffffffffff#64) (rk (hp1 b).keep 3 (h3 b))).trans (dec1 _ _))
    (fun b => (hE b).rdEx _ (inbuf1 _ _ _ (hE b).bEx (by omega))) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p66cc 0x66cc hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p66cc_dec)
  rw [p66cc_len] at hpc3
  refine cop (.subsi 7#5 7#5 1#12) 0x66d0 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have x7 : ∀ b, (T3 b).regs.read 7 = BitVec.ofNat 64 (j + 1) := fun b =>
    rk (hp3 b).keep 7 (rk (hp2 b).keep 7 (rk (hp1 b).keep 7 (h7 b)))
  have ps : ∀ b, (T4 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he4 b]; exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x7 b))
  have v7 : ∀ b, (T4 b).regs.read 7 = BitVec.ofNat 64 j := fun b => by
    rw [he4 b]
    exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x7 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v3 : ∀ b, (T4 b).regs.read 3 = C.P.ex + BitVec.ofNat 64 (t0 + j) := fun b =>
    rk (hp4 b).keep 3 (rk (hp3 b).keep 3 (e2 b))
  have hR4 : RV T4 js f := hR.keepS (fun b => (((hp1 b).keep.trans (hp2 b).keep).trans (hp3 b).keep).trans
    (hp4 b).keep) hjs
  by_cases hj : 1 ≤ j
  · refine cbt 0x66d4 0x66c4 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T5 hI5 hp5 _ hpc5 => ih T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 3 (v3 b)) (fun b => rk (hp5 b).keep 7 (v7 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    refine cbn 0x66d4 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T5 hI5 hp5 _ hpc5 => hK T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 3 (v3 b)))

/-- Byte loop at `0x66dc`: `x1` walks down over the input, counter `x2`. -/
theorem loopB (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [1#5, 2#5, 11#5])
    (t0 : Nat) (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x66f4) → RV T js f →
      (∀ b, (T b).regs.read 1 = C.P.inp + BitVec.ofNat 64 t0) → Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf 0x66dc) → RV S js f →
      (∀ b, (S b).regs.read 1 = C.P.inp + BitVec.ofNat 64 (t0 + j)) →
      (∀ b, (S b).regs.read 2 = BitVec.ofNat 64 j) → 1 ≤ j → t0 + j ≤ C.P.n → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc hR h1' h2 h1 hle
  have hn := nlt C
  have hE := C.env
  refine cblk p66dc 0x66dc hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p66dc_dec)
  rw [p66dc_len] at hpc1
  refine cldrb_pre 0x66e0 11#5 1#5 0xffffffffffffffff#64 (C.P.inp + BitVec.ofNat 64 (t0 + j)) hI1 hpc1
    (fun b => (congrArg (· + 0xffffffffffffffff#64) (rk (hp1 b).keep 1 (h1' b))).trans (dec1 _ _))
    (fun b => (hE b).rdInp _ (inbuf1 _ _ _ (hE b).bInp (by omega))) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p66e4 0x66e4 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p66e4_dec)
  rw [p66e4_len] at hpc3
  refine cop (.subsi 2#5 2#5 1#12) 0x66ec hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have x2 : ∀ b, (T3 b).regs.read 2 = BitVec.ofNat 64 (j + 1) := fun b =>
    rk (hp3 b).keep 2 (rk (hp2 b).keep 2 (rk (hp1 b).keep 2 (h2 b)))
  have ps : ∀ b, (T4 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he4 b]; exact (v_subsi _ 2#5 2#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x2 b))
  have v2 : ∀ b, (T4 b).regs.read 2 = BitVec.ofNat 64 j := fun b => by
    rw [he4 b]
    exact (v_subsi _ 2#5 2#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x2 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v1 : ∀ b, (T4 b).regs.read 1 = C.P.inp + BitVec.ofNat 64 (t0 + j) := fun b =>
    rk (hp4 b).keep 1 (rk (hp3 b).keep 1 (e2 b))
  have hR4 : RV T4 js f := hR.keepS (fun b => (((hp1 b).keep.trans (hp2 b).keep).trans (hp3 b).keep).trans
    (hp4 b).keep) hjs
  by_cases hj : 1 ≤ j
  · refine cbt 0x66f0 0x66dc .GT 0xffffffffffffffec#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T5 hI5 hp5 _ hpc5 => ih T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 1 (v1 b)) (fun b => rk (hp5 b).keep 2 (v2 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    refine cbn 0x66f0 .GT 0xffffffffffffffec#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T5 hI5 hp5 _ hpc5 => hK T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 1 (v1 b)))

/-- Byte loop at `0x6830` (hashing the extra ciphertext): `x3` down, counter `x4`. -/
theorem loopH (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [3#5, 4#5, 11#5])
    (t0 : Nat) (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6844) → RV T js f →
      (∀ b, (T b).regs.read 3 = C.P.ex + BitVec.ofNat 64 t0) → Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf 0x6830) → RV S js f →
      (∀ b, (S b).regs.read 3 = C.P.ex + BitVec.ofNat 64 (t0 + j)) →
      (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 j) → 1 ≤ j → t0 + j ≤ C.P.exLen → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc hR h3 h4 h1 hle
  have hn := exlt C
  have hE := C.env
  refine cblk p6830 0x6830 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p6830_dec)
  rw [p6830_len] at hpc1
  refine cldrb_pre 0x6834 11#5 3#5 0xffffffffffffffff#64 (C.P.ex + BitVec.ofNat 64 (t0 + j)) hI1 hpc1
    (fun b => (congrArg (· + 0xffffffffffffffff#64) (rk (hp1 b).keep 3 (h3 b))).trans (dec1 _ _))
    (fun b => (hE b).rdEx _ (inbuf1 _ _ _ (hE b).bEx (by omega))) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p6838 0x6838 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p6838_dec)
  rw [p6838_len] at hpc3
  refine cop (.subsi 4#5 4#5 1#12) 0x683c hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have x4 : ∀ b, (T3 b).regs.read 4 = BitVec.ofNat 64 (j + 1) := fun b =>
    rk (hp3 b).keep 4 (rk (hp2 b).keep 4 (rk (hp1 b).keep 4 (h4 b)))
  have ps : ∀ b, (T4 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he4 b]; exact (v_subsi _ 4#5 4#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x4 b))
  have v4 : ∀ b, (T4 b).regs.read 4 = BitVec.ofNat 64 j := fun b => by
    rw [he4 b]
    exact (v_subsi _ 4#5 4#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x4 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v3 : ∀ b, (T4 b).regs.read 3 = C.P.ex + BitVec.ofNat 64 (t0 + j) := fun b =>
    rk (hp4 b).keep 3 (rk (hp3 b).keep 3 (e2 b))
  have hR4 : RV T4 js f := hR.keepS (fun b => (((hp1 b).keep.trans (hp2 b).keep).trans (hp3 b).keep).trans
    (hp4 b).keep) hjs
  by_cases hj : 1 ≤ j
  · refine cbt 0x6840 0x6830 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T5 hI5 hp5 _ hpc5 => ih T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 3 (v3 b)) (fun b => rk (hp5 b).keep 4 (v4 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    refine cbn 0x6840 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T5 hI5 hp5 _ hpc5 => hK T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 3 (v3 b)))

end

end Q794S
end

section
/-!
# q794 seal kernel: the partial block, the extra ciphertext and the whole tail
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem RV.nil {S : Bool → State} {f : BitVec 5 → BitVec 64} : RV S [] f := fun _ _ h => by simp at h

theorem RV.cons {S : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64} (h : RV S js f)
    (j : BitVec 5) (v : BitVec 64) (hv : ∀ b, (S b).regs.read j = v) :
    RV S (j :: js) (fun i => if i = j then v else f i) := by
  intro b i hi
  by_cases e : i = j
  · subst e; simp [hv b]
  · simp only [e, if_false]
    exact h b i (by simpa [e] using hi)

theorem RV.sub {S : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64} (h : RV S js f)
    (js' : List (BitVec 5)) (hs : ∀ j ∈ js', j ∈ js := by decide) : RV S js' f :=
  fun b j hj => h b j (hs j hj)

theorem rw_rd {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a := ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem exld {C : Ctx} {S : Bool → State} (hI : I C S) (b : Bool) :
    (S b).mem.read64 (C.P.data + 48#64) = C.P.ex ∧
    (S b).mem.read64 (C.P.data + 56#64) = BitVec.ofNat 64 C.P.exLen := by
  have hE := C.env b
  have e : ∀ a, InBuf (C.P.data, 64) a → (S b).mem.read8 a = (C.E b).mem.read8 a := fun a ha =>
    ((hI b).w2.rd a (hE.dataNotOut a ha)).trans (hE.w1.rd a (hE.dataNotFrame a ha))
  refine ⟨(read64_congr e _ (fun i hi => inbuf_add C.P.data 64 48 i hE.bData (by omega))).trans
      ((read64_of_readLe hE.exAt).trans (by simp)),
    (read64_congr e _ (fun i hi => inbuf_add C.P.data 64 56 i hE.bData (by omega))).trans
      (read64_of_readLe hE.exLenAt)⟩

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- Store loop at `0x6700`: `x0` walks up over the output, counter `x6`. -/
theorem loopS (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [0#5, 6#5, 11#5])
    (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6714) → RV T js f → Reach k C.E T Q) :
    ∀ j t S, I C S → (∀ b, (S b).pc = pcOf 0x6700) → RV S js f →
      (∀ b, (S b).regs.read 0 = C.P.out + BitVec.ofNat 64 t) →
      (∀ b, (S b).regs.read 6 = BitVec.ofNat 64 j) → 1 ≤ j → t + j ≤ C.P.n → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro t S hI hpc hR h0 h6 h1 hle
  have hn := nlt C
  have hE := C.env
  refine cblk p6700 0x6700 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p6700_dec)
  rw [p6700_len] at hpc1
  refine cstrb_post 0x6704 11#5 0#5 1#64 (C.P.out + BitVec.ofNat 64 t) hI1 hpc1
    (fun b => rk (hp1 b).keep 0 (h0 b)) (inbuf1 _ _ _ (hE false).bOut (by omega))
    (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p6708 0x6708 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p6708_dec)
  rw [p6708_len] at hpc3
  refine cop (.subsi 6#5 6#5 1#12) 0x670c hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have x6 : ∀ b, (T3 b).regs.read 6 = BitVec.ofNat 64 (j + 1) := fun b =>
    rk (hp3 b).keep 6 (rk (hp2 b) 6 (rk (hp1 b).keep 6 (h6 b)))
  have ps : ∀ b, (T4 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he4 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))
  have v6 : ∀ b, (T4 b).regs.read 6 = BitVec.ofNat 64 j := fun b => by
    rw [he4 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x6 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v0 : ∀ b, (T4 b).regs.read 0 = C.P.out + BitVec.ofNat 64 (t + 1) := fun b =>
    rk (hp4 b).keep 0 (rk (hp3 b).keep 0 ((e2 b).trans (add_ofNat2 _ _ 1)))
  have hR4 : RV T4 js f := hR.keepS (fun b => (((hp1 b).keep.trans (hp2 b)).trans (hp3 b).keep).trans
    (hp4 b).keep) hjs
  by_cases hj : 1 ≤ j
  · refine cbt 0x6710 0x6700 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T5 hI5 hp5 _ hpc5 => ih (t + 1) T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs)
        (fun b => rk (hp5 b).keep 0 (v0 b)) (fun b => rk (hp5 b).keep 6 (v6 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    refine cbn 0x6710 .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T5 hI5 hp5 _ hpc5 => hK T5 hI5 hpc5 (hR4.keepS (fun b => (hp5 b).keep) hjs))

/-- The extra ciphertext is hashed from `0x6790`; continuation at `0x68c0`. -/
abbrev HashK (k : State → State) (C : Ctx) (Q : (Bool → State) → Prop) : Prop :=
  ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x68c0) → (∀ b, (T b).regs.read 5 = C.P.data) → Reach k C.E T Q

/-- Entry of the extra-ciphertext hash, `e` bytes already absorbed. -/
abbrev AtH (C : Ctx) (S : Bool → State) (e o : Nat) : Prop :=
  I C S ∧ (∀ b, (S b).pc = pcOf o) ∧ (∀ b, (S b).regs.read 3 = C.P.ex + BitVec.ofNat 64 e) ∧
    (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 (C.P.exLen - e)) ∧
    (∀ b, (S b).regs.read 5 = C.P.data) ∧ e ≤ C.P.exLen

theorem hashX (hF : HashK k C Q) : ∀ m e S, C.P.exLen - e = m → AtH C S e 0x6794 → Reach k C.E S Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e S hm ⟨hI, hpc, h3, h4, h5, he⟩
  have hn := exlt C
  have hE := C.env
  refine cop (.cmpi 4#5 16#12) 0x6794 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
  have ps : ∀ b, (T1 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.exLen - e)) ((16#12).zeroExtend 64) :=
    fun b => by rw [he1 b]; exact (v_cmpi _ 4#5 16#12 (by decide)).trans (congrArg (Poly.cmpf · _) (h4 b))
  by_cases hlt : C.P.exLen - e < 16
  · refine cbt 0x6798 0x6824 .LT 0x8c#64 hI1 hpc1
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T2 hI2 hp2 _ hpc2 => ?_)
    have k2 := fun b => (hp1 b).keep.trans (hp2 b).keep
    by_cases h0 : C.P.exLen - e = 0
    · refine ccbt 0x6824 0x68c0 false 4#5 0x9c#64 (BitVec.ofNat 64 (C.P.exLen - e)) hI2 hpc2
        (fun b => rk (k2 b) 4 (h4 b)) (by rw [ofNat_beq0 _ (by omega)]; simpa using h0)
        (fun T3 hI3 hp3 _ hpc3 => hF T3 hI3 hpc3 (fun b => rk (hp3 b).keep 5 (rk (k2 b) 5 (h5 b))))
    refine ccbn 0x6824 false 4#5 0x9c#64 (BitVec.ofNat 64 (C.P.exLen - e)) hI2 hpc2
      (fun b => rk (k2 b) 4 (h4 b)) (by rw [ofNat_beq0 _ (by omega)]; simpa using h0)
      (fun T3 hI3 hp3 _ hpc3 => ?_)
    refine cblk p6828 0x6828 hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p6828_dec)
    rw [p6828_len] at hpc4
    have k4 := fun b => ((k2 b).trans (hp3 b).keep).trans (hp4 b).keep
    refine cop (.add 3#5 3#5 4#5) 0x682c hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
    refine loopH [5#5] (fun _ => C.P.data) (by decide) e (fun T6 hI6 hpc6 hR6 _ => ?_) (C.P.exLen - e) T5
      hI5 hpc5 (fun b j hj => by
        simp only [List.mem_singleton] at hj; subst hj
        exact rk (hp5 b).keep 5 (rk (k4 b) 5 (h5 b)))
      (fun b => by
        rw [he5 b]
        refine (v_add _ 3#5 3#5 4#5 (by decide) (by decide) (by decide)).trans ?_
        rw [show (T4 b).regs.read 3#5 = _ from rk (k4 b) 3 (h3 b),
          show (T4 b).regs.read 4#5 = _ from rk (k4 b) 4 (h4 b), add_ofNat2])
      (fun b => rk (hp5 b).keep 4 (rk (k4 b) 4 (h4 b)))
      (by omega) (by omega)
    refine cblk p6844 0x6844 hI6 hpc6 (fun T7 hI7 hp7 hpc7 _ => ?_) (hdl := p6844_dec)
    rw [p6844_len] at hpc7
    exact hF T7 hI7 hpc7 (fun b => rk (hp7 b).keep 5 (hR6.get 5 _ rfl (by decide) b))
  refine cbn 0x6798 .LT 0x8c#64 hI1 hpc1
    (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
    (fun T2 hI2 hp2 _ hpc2 => ?_)
  have k2 := fun b => (hp1 b).keep.trans (hp2 b).keep
  refine cld1 0x679c 1 0#2 3#5 20#5 31#5 true (C.P.ex + BitVec.ofNat 64 e) hI2 hpc2
    (fun b => rk (k2 b) 3 (h3 b))
    (fun b i hi => (hE b).rdEx _ (inbuf_add _ _ _ _ (hE b).bEx (by omega))) (fun T3 hI3 hp3 e3 hpc3 => ?_)
  refine cblk p67a0 0x67a0 hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p67a0_dec)
  rw [p67a0_len] at hpc4
  have k4 := fun b => ((k2 b).trans (hp3 b).keep).trans (hp4 b).keep
  refine cop (.subi 4#5 4#5 16#12) 0x681c hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  refine cb 0x6820 0x6794 0xffffffffffffff74#64 hI5 hpc5 (fun T6 hI6 hp6 _ hpc6 => ?_)
  have k56 := fun b => (hp5 b).keep.trans (hp6 b).keep
  refine ih (C.P.exLen - (e + 16)) (by omega) (e + 16) T6 rfl ⟨hI6, hpc6, fun b => ?_, fun b => ?_,
    fun b => rk (k56 b) 5 (rk (hp4 b).keep 5 (rk (hp3 b).keep 5 (rk (k2 b) 5 (h5 b)))), by omega⟩
  · refine rk (k56 b) 3 (rk (hp4 b).keep 3 ((e3 b).trans ?_))
    rw [if_pos rfl, add_ofNat2]
  · refine rk (hp6 b).keep 4 ?_
    rw [he5 b]
    refine (v_subi _ 4#5 4#5 16#12 (by decide) (by decide)).trans ?_
    rw [show (T4 b).regs.read 4#5 = BitVec.ofNat 64 (C.P.exLen - e) from rk (k4 b) 4 (h4 b),
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1

theorem hash0 (hF : HashK k C Q) (e : Nat) (S : Bool → State) (A : AtH C S e 0x6790) : Reach k C.E S Q := by
  obtain ⟨hI, hpc, h3, h4, h5, he⟩ := A
  have hn := exlt C
  by_cases h0 : C.P.exLen - e = 0
  · exact ccbt 0x6790 0x68c0 false 4#5 0x130#64 (BitVec.ofNat 64 (C.P.exLen - e)) hI hpc h4
      (by rw [ofNat_beq0 _ (by omega)]; simpa using h0)
      (fun T3 hI3 hp3 _ hpc3 => hF T3 hI3 hpc3 (fun b => rk (hp3 b).keep 5 (h5 b)))
  exact ccbn 0x6790 false 4#5 0x130#64 (BitVec.ofNat 64 (C.P.exLen - e)) hI hpc h4
    (by rw [ofNat_beq0 _ (by omega)]; simpa using h0)
    (fun T3 hI3 hp3 _ hpc3 => hashX hF _ e T3 rfl ⟨hI3, hpc3, fun b => rk (hp3 b).keep 3 (h3 b),
      fun b => rk (hp3 b).keep 4 (h4 b), fun b => rk (hp3 b).keep 5 (h5 b), he⟩)

end

end Q794S
end

section
/-!
# q794 seal kernel: the last partial block (`0x668c`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem bt2 (hH : ∀ T e, AtH C T e 0x6790 → Reach k C.E T Q) (w r c : Nat) (S : Bool → State)
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x66dc)
    (h0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w)
    (h1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + r))
    (h2 : ∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 r)
    (h3 : ∀ b, (S b).regs.read 3#5 = C.P.ex + BitVec.ofNat 64 c)
    (h4 : ∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 (C.P.exLen - c))
    (h5 : ∀ b, (S b).regs.read 5#5 = C.P.data)
    (h6 : ∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 r)
    (hr : 1 ≤ r) (hwr : w + r = C.P.n) (hc : c ≤ C.P.exLen) : Reach k C.E S Q := by
  have hR := (((((RV.nil (S := S) (f := fun _ => 0#64)).cons 6#5 _ h6).cons 5#5 _ h5).cons 4#5 _ h4).cons
    3#5 _ h3).cons 0#5 _ h0
  refine loopB _ _ (by decide) w (fun T1 hI1 hpc1 hR1 _ => ?_) r S hI hpc hR h1 h2 hr (by omega)
  refine cblk p66f4 0x66f4 hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) (hdl := p66f4_dec)
  rw [p66f4_len] at hpc2
  have hR2 := hR1.keepS (fun b => (hp2 b).keep) (D' := []) (by decide)
  refine loopS _ _ (by decide) (fun T3 hI3 hpc3 hR3 => ?_) r w T2 hI2 hpc2 (hR2.sub [3#5, 4#5, 5#5])
    (hR2.get 0#5 _ rfl) (hR2.get 6#5 _ rfl) hr (by omega)
  refine cblk p6714 0x6714 hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p6714_dec)
  rw [p6714_len] at hpc4
  have hR4 := hR3.keepS (fun b => (hp4 b).keep) (D' := [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]) (by decide)
  exact hH T4 c ⟨hI4, hpc4, hR4.get 3#5 _ rfl, hR4.get 4#5 _ rfl, hR4.get 5#5 _ rfl, hc⟩

theorem bt (hH : ∀ T e, AtH C T e 0x6790 → Reach k C.E T Q) (w : Nat) (S : Bool → State)
    (A : AtT C S w 0x668c) (h3 : ∀ b, (S b).regs.read 3#5 = C.P.ex)
    (h4 : ∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 C.P.exLen) (hlt : C.P.n - w < 16) :
    Reach k C.E S Q := by
  have hn := nlt C
  have hx := exlt C
  have hw := A.hw
  by_cases hr0 : C.P.n - w = 0
  · exact ccbt 0x668c 0x6790 false 2#5 0x104#64 _ A.inv A.pc A.r2
      (by rw [ofNat_beq0 _ (by omega)]; simpa using hr0)
      (fun T hI hp _ hpc => hH T 0 ⟨hI, hpc, fun b => (rk (hp b).keep 3#5 (h3 b)).trans (by simp),
        fun b => (rk (hp b).keep 4#5 (h4 b)).trans (by simp), fun b => rk (hp b).keep 5#5 (A.r5 b), by omega⟩)
  refine ccbn 0x668c false 2#5 0x104#64 _ A.inv A.pc A.r2
    (by rw [ofNat_beq0 _ (by omega)]; simpa using hr0) (fun T1 hI1 hp1 _ hpc1 => ?_)
  refine cblk p6690 0x6690 hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) (hdl := p6690_dec)
  rw [p6690_len] at hpc2
  refine cop (.mov 6#5 2#5) 0x669c hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  refine cop (.add 1#5 1#5 2#5) 0x66a0 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have k2 := fun b => (hp1 b).keep.trans (hp2 b).keep
  have k4 := fun b => (hp3 b).keep.trans (hp4 b).keep
  set r := C.P.n - w with hrdef
  have x2 : ∀ b, (T2 b).regs.read 2#5 = BitVec.ofNat 64 r := fun b => rk (k2 b) 2#5 (A.r2 b)
  have y0 : ∀ b, (T4 b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w := fun b =>
    rk (k4 b) 0#5 (rk (k2 b) 0#5 (A.r0 b))
  have y1 : ∀ b, (T4 b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + r) := fun b => by
    rw [he4 b]
    refine (v_add _ 1#5 1#5 2#5 (by decide) (by decide) (by decide)).trans ?_
    rw [show (T3 b).regs.read 1#5 = _ from rk (hp3 b).keep 1#5 (rk (k2 b) 1#5 (A.r1 b)),
      show (T3 b).regs.read 2#5 = _ from rk (hp3 b).keep 2#5 (x2 b), add_ofNat2]
  have y2 : ∀ b, (T4 b).regs.read 2#5 = BitVec.ofNat 64 r := fun b => rk (k4 b) 2#5 (x2 b)
  have y3 : ∀ b, (T4 b).regs.read 3#5 = C.P.ex := fun b => rk (k4 b) 3#5 (rk (k2 b) 3#5 (h3 b))
  have y4 : ∀ b, (T4 b).regs.read 4#5 = BitVec.ofNat 64 C.P.exLen := fun b =>
    rk (k4 b) 4#5 (rk (k2 b) 4#5 (h4 b))
  have y5 : ∀ b, (T4 b).regs.read 5#5 = C.P.data := fun b => rk (k4 b) 5#5 (rk (k2 b) 5#5 (A.r5 b))
  have y6 : ∀ b, (T4 b).regs.read 6#5 = BitVec.ofNat 64 r := fun b => by
    refine rk (hp4 b).keep 6#5 ?_
    rw [he3 b]; exact (v_mov _ 6#5 2#5 (by decide) (by decide)).trans (x2 b)
  have hwr : w + r = C.P.n := by omega
  by_cases hx0 : C.P.exLen = 0
  · refine ccbt 0x66a4 0x66dc false 4#5 0x38#64 _ hI4 hpc4 y4
      (by rw [ofNat_beq0 _ (by omega)]; simpa using hx0) (fun T5 hI5 hp5 _ hpc5 => ?_)
    exact bt2 hH w r 0 T5 hI5 hpc5 (fun b => rk (hp5 b).keep 0#5 (y0 b)) (fun b => rk (hp5 b).keep 1#5 (y1 b))
      (fun b => rk (hp5 b).keep 2#5 (y2 b)) (fun b => (rk (hp5 b).keep 3#5 (y3 b)).trans (by simp))
      (fun b => (rk (hp5 b).keep 4#5 (y4 b)).trans (by simp)) (fun b => rk (hp5 b).keep 5#5 (y5 b))
      (fun b => rk (hp5 b).keep 6#5 (y6 b)) (by omega) hwr (by omega)
  refine ccbn 0x66a4 false 4#5 0x38#64 _ hI4 hpc4 y4
    (by rw [ofNat_beq0 _ (by omega)]; simpa using hx0) (fun T5 hI5 hp5 _ hpc5 => ?_)
  refine cop (.movz 7#5 16#16) 0x66a8 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
  refine cop (.sub 7#5 7#5 2#5) 0x66ac hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  refine cop (.cmp 4#5 7#5) 0x66b0 hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
  refine cop (.csel 7#5 4#5 7#5 .LT) 0x66b4 hI8 hpc8 (fun T9 hI9 hp9 hpc9 he9 => ?_)
  refine cop (.mov 12#5 7#5) 0x66b8 hI9 hpc9 (fun T10 hI10 hp10 hpc10 he10 => ?_)
  refine cop (.add 3#5 3#5 7#5) 0x66bc hI10 hpc10 (fun T11 hI11 hp11 hpc11 he11 => ?_)
  refine cop (.sub 4#5 4#5 7#5) 0x66c0 hI11 hpc11 (fun T12 hI12 hp12 hpc12 he12 => ?_)
  have k58 := fun b => (((hp5 b).keep.trans (hp6 b).keep).trans (hp7 b).keep).trans (hp8 b).keep
  have k9 := fun b => (k58 b).trans (hp9 b).keep
  have k12 := fun b => ((hp10 b).keep.trans (hp11 b).keep).trans (hp12 b).keep
  have x7_7 : ∀ b, (T7 b).regs.read 7#5 = BitVec.ofNat 64 (16 - r) := fun b => by
    rw [he7 b]
    refine (v_sub _ 7#5 7#5 2#5 (by decide) (by decide) (by decide)).trans ?_
    rw [show (T6 b).regs.read 7#5 = BitVec.ofNat 64 16 from by
        rw [he6 b]; exact v_movz _ 7#5 16#16 (by decide),
      show (T6 b).regs.read 2#5 = _ from rk (hp6 b).keep 2#5 (rk (hp5 b).keep 2#5 (y2 b)),
      ofNat_sub_ofNat _ _ (by omega) (by omega)]
  have x4_7 : ∀ b, (T7 b).regs.read 4#5 = BitVec.ofNat 64 C.P.exLen := fun b =>
    rk (hp7 b).keep 4#5 (rk (hp6 b).keep 4#5 (rk (hp5 b).keep 4#5 (y4 b)))
  have ps8 : ∀ b, (T8 b).pstate = Poly.cmpf (BitVec.ofNat 64 C.P.exLen) (BitVec.ofNat 64 (16 - r)) :=
    fun b => by
      rw [he8 b]
      refine (v_cmp _ 4#5 7#5 (by decide) (by decide)).trans ?_
      rw [x4_7 b, x7_7 b]
  set c := if C.P.exLen < 16 - r then C.P.exLen else 16 - r with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; split <;> omega
  have hc2 : c ≤ C.P.exLen := by rw [hcdef]; split <;> omega
  have x7_9 : ∀ b, (T9 b).regs.read 7#5 = BitVec.ofNat 64 c := fun b => by
    rw [he9 b]
    refine (v_csel _ 7#5 4#5 7#5 .LT (by decide) (by decide) (by decide)).trans ?_
    rw [ps8 b, cond_lt _ _ (by rw [toNat_ofNat_lt _ (by omega)]; omega)
      (by rw [toNat_ofNat_lt _ (by omega)]; omega), toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega),
      show (T8 b).regs.read 4#5 = _ from rk (hp8 b).keep 4#5 (x4_7 b),
      show (T8 b).regs.read 7#5 = _ from rk (hp8 b).keep 7#5 (x7_7 b)]
    by_cases hc : C.P.exLen < 16 - r <;> simp [hcdef, hc]
  have z12 : ∀ b, (T12 b).regs.read 12#5 = BitVec.ofNat 64 c := fun b => by
    refine rk ((hp11 b).keep.trans (hp12 b).keep) 12#5 ?_
    rw [he10 b]; exact (v_mov _ 12#5 7#5 (by decide) (by decide)).trans (x7_9 b)
  have x7_11 : ∀ b, (T10 b).regs.read 7#5 = BitVec.ofNat 64 c := fun b => rk (hp10 b).keep 7#5 (x7_9 b)
  have z3 : ∀ b, (T12 b).regs.read 3#5 = C.P.ex + BitVec.ofNat 64 (0 + c) := fun b => by
    refine rk (hp12 b).keep 3#5 ?_
    rw [he11 b]
    refine (v_add _ 3#5 3#5 7#5 (by decide) (by decide) (by decide)).trans ?_
    rw [show (T10 b).regs.read 3#5 = _ from rk (hp10 b).keep 3#5 (rk (k9 b) 3#5 (y3 b)), x7_11 b,
      Nat.zero_add]
  have z4 : ∀ b, (T12 b).regs.read 4#5 = BitVec.ofNat 64 (C.P.exLen - c) := fun b => by
    rw [he12 b]
    refine (v_sub _ 4#5 4#5 7#5 (by decide) (by decide) (by decide)).trans ?_
    rw [show (T11 b).regs.read 4#5 = _ from rk ((hp10 b).keep.trans (hp11 b).keep) 4#5
        (rk (hp9 b).keep 4#5 (rk (hp8 b).keep 4#5 (x4_7 b))),
      show (T11 b).regs.read 7#5 = _ from rk (hp11 b).keep 7#5 (x7_11 b),
      ofNat_sub_ofNat _ _ hc2 (by omega)]
  have z7 : ∀ b, (T12 b).regs.read 7#5 = BitVec.ofNat 64 c := fun b =>
    rk ((hp11 b).keep.trans (hp12 b).keep) 7#5 (x7_11 b)
  have hR := ((((((RV.nil (S := T12) (f := fun _ => 0#64)).cons 12#5 _ z12).cons 6#5 _
    (fun b => rk (k12 b) 6#5 (rk (k9 b) 6#5 (y6 b)))).cons 5#5 _
    (fun b => rk (k12 b) 5#5 (rk (k9 b) 5#5 (y5 b)))).cons 4#5 _ z4).cons 2#5 _
    (fun b => rk (k12 b) 2#5 (rk (k9 b) 2#5 (y2 b)))).cons 1#5 _
    (fun b => rk (k12 b) 1#5 (rk (k9 b) 1#5 (y1 b))) |>.cons 0#5 _
    (fun b => rk (k12 b) 0#5 (rk (k9 b) 0#5 (y0 b)))
  refine loopA _ _ (by decide) 0 (fun T13 hI13 hpc13 hR13 h3' => ?_) c T12 hI12 hpc12 hR z3 z7 hc1
    (by omega)
  refine cop (.add 3#5 3#5 12#5) 0x66d8 hI13 hpc13 (fun T14 hI14 hp14 hpc14 he14 => ?_)
  have hR14 := hR13.keepS (fun b => (hp14 b).keep) (D' := [3#5]) (by decide)
  refine bt2 hH w r c T14 hI14 hpc14 (hR14.get 0#5 _ rfl) (hR14.get 1#5 _ rfl) (hR14.get 2#5 _ rfl)
    (fun b => ?_) (hR14.get 4#5 _ rfl) (hR14.get 5#5 _ rfl) (hR14.get 6#5 _ rfl) (by omega) hwr hc2
  rw [he14 b]
  refine (v_add _ 3#5 3#5 12#5 (by decide) (by decide) (by decide)).trans ?_
  rw [show (T13 b).regs.read 3#5 = _ from h3' b, show (T13 b).regs.read 12#5 = _ from hR13.get 12#5 (BitVec.ofNat 64 c) rfl (by decide) b,
    add_ofNat2, Nat.zero_add]

end

end Q794S
end

section
/-!
# q794 seal kernel: the 16-byte tail loop (`0x65e4`) and the whole tail
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem tail16 (hH : ∀ T e, AtH C T e 0x6790 → Reach k C.E T Q) :
    ∀ m w S, C.P.n - w = m → AtT C S w 0x65e4 → Reach k C.E S Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w S hm A
  have hE := C.env
  have hn := nlt C
  refine cldp_off 0x65e4 3#5 4#5 5#5 0x30#64 (C.P.data + 48#64) A.inv A.pc
    (fun b => (congrArg (· + 0x30#64) (A.r5 b)).trans rfl)
    (fun b i hi => rw_rd ((hE b).aRw _ ((hE b).dataA _ (inbuf_add C.P.data 64 48 i (hE b).bData (by omega)))))
    (fun T1 hI1 hp1 x3 x4 hpc1 => ?_)
  have y3 : ∀ b, (T1 b).regs.read 3#5 = C.P.ex := fun b => (x3 b).trans (exld A.inv b).1
  have y4 : ∀ b, (T1 b).regs.read 4#5 = BitVec.ofNat 64 C.P.exLen := fun b =>
    (x4 b).trans (by rw [BitVec.add_assoc]; exact (exld A.inv b).2)
  refine cop (.cmpi 2#5 16#12) 0x65e8 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have k2 := fun b => (hp1 b).keep.trans (hp2 b).keep
  have ps : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((16#12).zeroExtend 64) :=
    fun b => by
      rw [he2 b]
      exact (v_cmpi _ 2#5 16#12 (by decide)).trans
        (congrArg (Poly.cmpf · _) (rk (hp1 b).keep 2#5 (A.r2 b)))
  by_cases hlt : C.P.n - w < 16
  · refine cbt 0x65ec 0x668c .LT 0xa0#64 hI2 hpc2
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T3 hI3 hp3 _ hpc3 => ?_)
    exact bt hH w T3 ⟨hI3, hpc3, fun b => rk (hp3 b).keep 0#5 (rk (k2 b) 0#5 (A.r0 b)),
      fun b => rk (hp3 b).keep 1#5 (rk (k2 b) 1#5 (A.r1 b)), fun b => rk (hp3 b).keep 2#5 (rk (k2 b) 2#5 (A.r2 b)),
      fun b => rk (hp3 b).keep 5#5 (rk (k2 b) 5#5 (A.r5 b)), A.hw⟩
      (fun b => rk (hp3 b).keep 3#5 (rk (hp2 b).keep 3#5 (y3 b)))
      (fun b => rk (hp3 b).keep 4#5 (rk (hp2 b).keep 4#5 (y4 b))) hlt
  refine cbn 0x65ec .LT 0xa0#64 hI2 hpc2
    (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
    (fun T3 hI3 hp3 _ hpc3 => ?_)
  have k3 := fun b => (k2 b).trans (hp3 b).keep
  refine cld1 0x65f0 1 0#2 1#5 20#5 31#5 true (C.P.inp + BitVec.ofNat 64 w) hI3 hpc3
    (fun b => rk (k3 b) 1#5 (A.r1 b))
    (fun b i hi => (hE b).rdInp _ (inbuf_add _ _ _ _ (hE b).bInp (by omega))) (fun T4 hI4 hp4 e4 hpc4 => ?_)
  refine cblk p65f4 0x65f4 hI4 hpc4 (fun T5 hI5 hp5 hpc5 _ => ?_) (hdl := p65f4_dec)
  rw [p65f4_len] at hpc5
  have k5 := fun b => ((k3 b).trans (hp4 b).keep).trans (hp5 b).keep
  refine cst1 0x6674 1 0#2 0#5 20#5 (C.P.out + BitVec.ofNat 64 w) hI5 hpc5 (fun b => rk (k5 b) 0#5 (A.r0 b))
    (fun i hi => inbuf_add _ _ _ _ (hE false).bOut (by omega)) (fun T6 hI6 hk6 e6 hpc6 => ?_)
  refine cop (.subi 2#5 2#5 16#12) 0x6678 hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  refine cblk p667c 0x667c hI7 hpc7 (fun T8 hI8 hp8 hpc8 _ => ?_) (hdl := p667c_dec)
  rw [p667c_len] at hpc8
  refine cb 0x6688 0x65e4 0xffffffffffffff5c#64 hI8 hpc8 (fun T9 hI9 hp9 _ hpc9 => ?_)
  have k6 := fun b => (k5 b).trans (hk6 b)
  have k79 := fun b => ((hp7 b).keep.trans (hp8 b).keep).trans (hp9 b).keep
  refine ih (C.P.n - (w + 16)) (by omega) (w + 16) T9 rfl ⟨hI9, hpc9, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => rk (k79 b) 5#5 (rk (k6 b) 5#5 (A.r5 b)), by omega⟩
  · refine rk (k79 b) 0#5 (e6 b |>.trans ?_)
    rw [add_ofNat2]
  · refine rk (k79 b) 1#5 (rk (hk6 b) 1#5 (rk (hp5 b).keep 1#5 ((e4 b).trans ?_)))
    rw [if_pos rfl, add_ofNat2]
  · refine rk ((hp8 b).keep.trans (hp9 b).keep) 2#5 ?_
    rw [he7 b]
    refine (v_subi _ 2#5 2#5 16#12 (by decide) (by decide)).trans ?_
    rw [show (T6 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w) from rk (k6 b) 2#5 (A.r2 b),
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1

/-- Everything from `0x638c` (64-byte tail loop) to the return. -/
theorem tailAll (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    (w : Nat) (S : Bool → State) (A : AtT C S w 0x638c) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b)) :=
  tail64 (fun T w A _ => tail16 (fun T e A => hash0 (fun T hI hpc h5 => fin hfr hI hpc h5) e T A)
    _ w T rfl A) _ w S rfl A

end

end Q794S
end

section
/-!
# q794 seal kernel: `adr`, the main loop's hashing passes (`0x5ec0`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem ge_neg : ∀ m, m < 12 → 1 ≤ m →
    ConditionHolds .GE (Poly.cmpf (0 - BitVec.ofNat 64 m) ((1#12).zeroExtend 64)) = false := by
  decide +kernel

theorem neg_step (m : Nat) (hm : m < 2 ^ 62) :
    0 - BitVec.ofNat 64 m - (1#12).zeroExtend 64 = 0 - BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `adr xd, off`. -/
theorem cadr (o : Nat) (d : BitVec 5) (off v : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure [d] (S b) (T b)) → (∀ b, (T b).regs.read d = v) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.adr false (.gpr d) off) := by decide +kernel)
    (hk : InK o := by decide) (hv : pcOf o + off = v := by decide) (hd : d ≠ 31#5 := by decide)
    (hD : Scratch [d] := by decide) : Reach k C.E S Q := by
  let T := fun b => ((S b).writeReg64 (.gpr d) v).advancePC
  have hp : ∀ b, Pure [d] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ d := by simpa using hj
      simp [T, CpuState.advancePC, CpuState.writeReg64, hd, RegFile.read, RegFile.write, this]⟩
  have hT : I C T := hI.of_pure hp hD
  refine kxp C.ra o hk _ T hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => ?_)) (by simp) rfl (fun _ _ => rfl)
  · simp only [execInstPure, Bool.false_eq_true, if_false, hpc b, hv, T]
  · simp [T, CpuState.advancePC, CpuState.writeReg64, hd, RegFile.read, RegFile.write]
  · simp [T, CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

theorem rd_out {C : Ctx} (h a : Nat) (hh : h + 16 ≤ C.P.n) (b : Bool) :
    ∀ i, i < 16 → IsReadable (C.E b).mem (C.P.out + BitVec.ofNat 64 h + BitVec.ofNat 64 i) :=
  fun i hi => rw_rd ((C.env b).aRw _ ((C.env b).outA _ (inbuf_add _ _ _ _ (C.env b).bOut (by omega))))

/-- The first half of a hashing pass (`0x5ec0`–`0x6180`): one block from `x3`, `x6` counted down. -/
theorem passX (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64)
    (hjs : ∀ i ∈ js, i ∉ [3#5, 6#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5])
    (h : Nat) (v u : BitVec 64) (S : Bool → State) (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x5ec0)
    (hR : RV S js f) (h3 : ∀ b, (S b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 h)
    (h6 : ∀ b, (S b).regs.read 6#5 = v) (h7 : ∀ b, (S b).regs.read 7#5 = u) (hh : h + 16 ≤ C.P.n)
    (K : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6184) → RV T js f →
      (∀ b, (T b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 (h + 16)) →
      (∀ b, (T b).regs.read 6#5 = v - (1#12).zeroExtend 64) →
      (∀ b, (T b).regs.read 7#5 = u) →
      (∀ b, (T b).pstate = Poly.cmpf v ((1#12).zeroExtend 64)) → Reach k C.E T Q) :
    Reach k C.E S Q := by
  refine cblk p5ec0 0x5ec0 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p5ec0_dec)
  rw [p5ec0_len] at hpc1
  refine cldp_post 0x5fe4 11#5 12#5 3#5 0x10#64 (C.P.out + BitVec.ofNat 64 h) hI1 hpc1
    (fun b => rk (hp1 b).keep 3#5 (h3 b)) (fun b => rd_out h 0 hh b) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p5fe8 0x5fe8 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p5fe8_dec)
  rw [p5fe8_len] at hpc3
  refine cop (.subsi 6#5 6#5 1#12) 0x6180 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have k3 := fun b => ((hp1 b).keep.trans (hp2 b).keep).trans (hp3 b).keep
  have x6 : ∀ b, (T3 b).regs.read 6#5 = v := fun b => rk (k3 b) 6#5 (h6 b)
  refine K T4 hI4 hpc4 (hR.keepS (fun b => (k3 b).trans (hp4 b).keep) hjs) (fun b => ?_) (fun b => ?_)
    (fun b => rk (hp4 b).keep 7#5 (rk (k3 b) 7#5 (h7 b))) (fun b => ?_)
  · refine rk (hp4 b).keep 3#5 (rk (hp3 b).keep 3#5 ((e2 b).trans ?_))
    exact add_ofNat2 _ _ 16
  · rw [he4 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans (congrArg (· - _) (x6 b))
  · rw [he4 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))

/-- The second half (`0x6188`–`0x6200`): one more block, `x7` counted down. -/
theorem passY (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64)
    (hjs : ∀ i ∈ js, i ∉ [3#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5])
    (h : Nat) (v u : BitVec 64) (S : Bool → State) (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x6188)
    (hR : RV S js f) (h3 : ∀ b, (S b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 h)
    (h6 : ∀ b, (S b).regs.read 6#5 = v) (h7 : ∀ b, (S b).regs.read 7#5 = u) (hh : h + 16 ≤ C.P.n)
    (K : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6204) → RV T js f →
      (∀ b, (T b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 (h + 16)) →
      (∀ b, (T b).regs.read 6#5 = v) →
      (∀ b, (T b).regs.read 7#5 = u - (1#12).zeroExtend 64) →
      (∀ b, (T b).pstate = Poly.cmpf u ((1#12).zeroExtend 64)) → Reach k C.E T Q) :
    Reach k C.E S Q := by
  refine cldp_post 0x6188 11#5 12#5 3#5 0x10#64 (C.P.out + BitVec.ofNat 64 h) hI hpc
    h3 (fun b => rd_out h 0 hh b) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cblk p618c 0x618c hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p618c_dec)
  rw [p618c_len] at hpc3
  refine cop (.subsi 7#5 7#5 1#12) 0x6200 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have k3 := fun b => (hp2 b).keep.trans (hp3 b).keep
  have x7 : ∀ b, (T3 b).regs.read 7#5 = u := fun b => rk (k3 b) 7#5 (h7 b)
  refine K T4 hI4 hpc4 (hR.keepS (fun b => (k3 b).trans (hp4 b).keep) hjs) (fun b => ?_)
    (fun b => rk (hp4 b).keep 6#5 (rk (k3 b) 6#5 (h6 b))) (fun b => ?_) (fun b => ?_)
  · refine rk (hp4 b).keep 3#5 (rk (hp3 b).keep 3#5 ((e2 b).trans ?_))
    exact add_ofNat2 _ _ 16
  · rw [he4 b]
    exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1.trans (congrArg (· - _) (x7 b))
  · rw [he4 b]
    exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x7 b))

/-- Hashing passes once `x6` is negative: two blocks each, until `x7` runs out. -/
theorem lneg (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64)
    (hjs : ∀ i ∈ js, i ∉ [3#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]) (H : Nat)
    (hH : H ≤ C.P.n)
    (K : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6208) → RV T js f →
      (∀ b, (T b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 H) → Reach k C.E T Q) :
    ∀ c m h S, I C S → (∀ b, (S b).pc = pcOf 0x5ec0) → RV S js f →
      (∀ b, (S b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 h) →
      (∀ b, (S b).regs.read 6#5 = 0 - BitVec.ofNat 64 m) →
      (∀ b, (S b).regs.read 7#5 = BitVec.ofNat 64 c) → 1 ≤ m → 1 ≤ c → m + c ≤ 11 →
      h + 32 * c = H → Reach k C.E S Q := by
  intro c
  induction c with
  | zero => intros; omega
  | succ c ih =>
  intro m h S hI hpc hR h3 h6 h7 hm hc hmc hh
  refine passX js f (fun i hi => by have := hjs i hi; simp_all) h _ _ S hI hpc hR h3 h6 h7 (by omega)
    (fun T1 hI1 hpc1 hR1 x3 x6 x7 ps => ?_)
  refine cbn 0x6184 .GE 0xfffffffffffffd3c#64 hI1 hpc1
    (fun b => by rw [ps b]; exact ge_neg m (by omega) hm) (fun T2 hI2 hp2 _ hpc2 => ?_)
  refine passY js f (fun i hi => by have := hjs i hi; simp_all) (h + 16) _ _ T2 hI2 hpc2
    (hR1.keepS (fun b => (hp2 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
    (fun b => rk (hp2 b).keep 3#5 (x3 b)) (fun b => rk (hp2 b).keep 6#5 (x6 b))
    (fun b => rk (hp2 b).keep 7#5 (x7 b)) (by omega) (fun T3 hI3 hpc3 hR3 y3 y6 y7 ps3 => ?_)
  have v7 : ∀ b, (T3 b).regs.read 7#5 = BitVec.ofNat 64 c := fun b =>
    (y7 b).trans ((ofNat_subk (c + 1) 1 (by decide) (by omega) (by omega)).trans (by simp))
  by_cases hc1 : 1 ≤ c
  · refine cbt 0x6204 0x5ec0 .GT 0xfffffffffffffcbc#64 hI3 hpc3
      (fun b => by rw [ps3 b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T4 hI4 hp4 _ hpc4 => ih (m + 1) (h + 32) T4 hI4 hpc4
        (hR3.keepS (fun b => (hp4 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
        (fun b => (rk (hp4 b).keep 3#5 (y3 b)).trans (by rw [Nat.add_assoc]))
        (fun b => (rk (hp4 b).keep 6#5 (y6 b)).trans (neg_step m (by omega)))
        (fun b => rk (hp4 b).keep 7#5 (v7 b)) (by omega) hc1 (by omega) (by omega))
  · obtain rfl : c = 0 := by omega
    refine cbn 0x6204 .GT 0xfffffffffffffcbc#64 hI3 hpc3
      (fun b => by rw [ps3 b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T4 hI4 hp4 _ hpc4 => K T4 hI4 hpc4 (hR3.keepS (fun b => (hp4 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
        (fun b => (rk (hp4 b).keep 3#5 (y3 b)).trans (by rw [← hh, Nat.add_assoc])))

/-- Hashing passes from `x6 = a ≥ 0`. -/
theorem lpos (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64)
    (hjs : ∀ i ∈ js, i ∉ [3#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]) (H : Nat)
    (hH : H ≤ C.P.n)
    (K : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6208) → RV T js f →
      (∀ b, (T b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 H) → Reach k C.E T Q) :
    ∀ a c h S, I C S → (∀ b, (S b).pc = pcOf 0x5ec0) → RV S js f →
      (∀ b, (S b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 h) →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 a) →
      (∀ b, (S b).regs.read 7#5 = BitVec.ofNat 64 c) → a ≤ 4 → 1 ≤ c → c ≤ 10 →
      h + 16 * a + 32 * c = H → Reach k C.E S Q := by
  intro a
  induction a with
  | succ a ih =>
    intro c h S hI hpc hR h3 h6 h7 ha hc hc10 hh
    refine passX js f (fun i hi => by have := hjs i hi; simp_all) h _ _ S hI hpc hR h3 h6 h7 (by omega)
      (fun T1 hI1 hpc1 hR1 x3 x6 x7 ps => ?_)
    refine cbt 0x6184 0x5ec0 .GE 0xfffffffffffffd3c#64 hI1 hpc1
      (fun b => by rw [ps b, ge_imm _ _ (by omega) (by decide)]; simp)
      (fun T2 hI2 hp2 _ hpc2 => ih c (h + 16) T2 hI2 hpc2
        (hR1.keepS (fun b => (hp2 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
        (fun b => rk (hp2 b).keep 3#5 (x3 b))
        (fun b => (rk (hp2 b).keep 6#5 (x6 b)).trans
          ((ofNat_subk (a + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
        (fun b => rk (hp2 b).keep 7#5 (x7 b)) (by omega) hc hc10 (by omega))
  | zero =>
    intro c h S hI hpc hR h3 h6 h7 ha hc hc10 hh
    refine passX js f (fun i hi => by have := hjs i hi; simp_all) h _ _ S hI hpc hR h3 h6 h7 (by omega)
      (fun T1 hI1 hpc1 hR1 x3 x6 x7 ps => ?_)
    refine cbn 0x6184 .GE 0xfffffffffffffd3c#64 hI1 hpc1
      (fun b => by rw [ps b, ge_imm _ _ (by omega) (by decide)]; decide) (fun T2 hI2 hp2 _ hpc2 => ?_)
    refine passY js f (fun i hi => by have := hjs i hi; simp_all) (h + 16) _ _ T2 hI2 hpc2
      (hR1.keepS (fun b => (hp2 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
      (fun b => rk (hp2 b).keep 3#5 (x3 b)) (fun b => rk (hp2 b).keep 6#5 (x6 b))
      (fun b => rk (hp2 b).keep 7#5 (x7 b)) (by omega) (fun T3 hI3 hpc3 hR3 y3 y6 y7 ps3 => ?_)
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have v7 : ∀ b, (T3 b).regs.read 7#5 = BitVec.ofNat 64 c := fun b =>
      (y7 b).trans ((ofNat_subk (c + 1) 1 (by decide) (by omega) (by omega)).trans (by simp))
    by_cases hc1 : 1 ≤ c
    · refine cbt 0x6204 0x5ec0 .GT 0xfffffffffffffcbc#64 hI3 hpc3
        (fun b => by rw [ps3 b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
        (fun T4 hI4 hp4 _ hpc4 => lneg js f hjs H hH K c 1 (h + 32) T4 hI4 hpc4
          (hR3.keepS (fun b => (hp4 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
          (fun b => (rk (hp4 b).keep 3#5 (y3 b)).trans (by rw [Nat.add_assoc]))
          (fun b => (rk (hp4 b).keep 6#5 (y6 b)).trans (by decide))
          (fun b => rk (hp4 b).keep 7#5 (v7 b)) le_rfl hc1 (by omega) (by omega))
    · obtain rfl : c = 0 := by omega
      refine cbn 0x6204 .GT 0xfffffffffffffcbc#64 hI3 hpc3
        (fun b => by rw [ps3 b, gt_imm _ _ (by omega) (by decide)]; decide)
        (fun T4 hI4 hp4 _ hpc4 => K T4 hI4 hpc4 (hR3.keepS (fun b => (hp4 b).keep) (D' := []) (fun _ _ => List.not_mem_nil))
          (fun b => (rk (hp4 b).keep 3#5 (y3 b)).trans (by rw [← hh])))

end

end Q794S
end

section
/-!
# q794 seal kernel: the round loops, 64-byte encryption chunks and the main loop (`0x5e74`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem sub32 (d : BitVec 64) : d + 16#64 + 16#64 - (32#12).zeroExtend 64 = d := by
  rw [show (32#12).zeroExtend 64 = 16#64 + 16#64 from rfl, BitVec.add_assoc, BitVec.add_sub_cancel]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem rd_data (j : Nat) (hj : j + 16 ≤ 64) (b : Bool) :
    ∀ i, i < 16 → IsReadable (C.E b).mem (C.P.data + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
  fun i hi => rw_rd ((C.env b).aRw _ ((C.env b).dataA _ (inbuf_add _ _ _ _ (C.env b).bData (by omega))))

theorem rd_ro (b : Bool) : ∀ i, i < 16 → IsReadable (C.E b).mem (0x1000400#64 + BitVec.ofNat 64 i) :=
  fun i hi => (C.env b).rdRo i (by omega)

/-- The double-round loop at `0x5ac0`. -/
theorem roundsA (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [6#5])
    (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x5d10) → RV T js f → Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf 0x5ac0) → RV S js f →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 j) → 1 ≤ j → j ≤ 10 → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc hR h6 h1 hle
  refine cblk p5ac0 0x5ac0 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p5ac0_dec)
  rw [p5ac0_len] at hpc1
  refine cop (.subsi 6#5 6#5 1#12) 0x5d08 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have x6 : ∀ b, (T1 b).regs.read 6#5 = BitVec.ofNat 64 (j + 1) := fun b => rk (hp1 b).keep 6#5 (h6 b)
  have ps : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he2 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))
  have v6 : ∀ b, (T2 b).regs.read 6#5 = BitVec.ofNat 64 j := fun b => by
    rw [he2 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x6 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have hR2 : RV T2 js f := hR.keepS (fun b => (hp1 b).keep.trans (hp2 b).keep) hjs
  by_cases hj : 1 ≤ j
  · exact cbt 0x5d0c 0x5ac0 .HI 0xfffffffffffffdb4#64 hI2 hpc2
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T3 hI3 hp3 _ hpc3 => ih T3 hI3 hpc3 (hR2.keepS (fun b => (hp3 b).keep) (D' := [])
        (fun _ _ => List.not_mem_nil)) (fun b => rk (hp3 b).keep 6#5 (v6 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    exact cbn 0x5d0c .HI 0xfffffffffffffdb4#64 hI2 hpc2
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; decide)
      (fun T3 hI3 hp3 _ hpc3 => hK T3 hI3 hpc3 (hR2.keepS (fun b => (hp3 b).keep) (D' := [])
        (fun _ _ => List.not_mem_nil)))

/-- The double-round loop at `0x69cc`. -/
theorem roundsB (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) (hjs : ∀ i ∈ js, i ∉ [6#5])
    (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6b6c) → RV T js f → Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf 0x69cc) → RV S js f →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 j) → 1 ≤ j → j ≤ 10 → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc hR h6 h1 hle
  refine cblk p69cc 0x69cc hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p69cc_dec)
  rw [p69cc_len] at hpc1
  refine cop (.subsi 6#5 6#5 1#12) 0x6b64 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have x6 : ∀ b, (T1 b).regs.read 6#5 = BitVec.ofNat 64 (j + 1) := fun b => rk (hp1 b).keep 6#5 (h6 b)
  have ps : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he2 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))
  have v6 : ∀ b, (T2 b).regs.read 6#5 = BitVec.ofNat 64 j := fun b => by
    rw [he2 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x6 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have hR2 : RV T2 js f := hR.keepS (fun b => (hp1 b).keep.trans (hp2 b).keep) hjs
  by_cases hj : 1 ≤ j
  · exact cbt 0x6b68 0x69cc .HI 0xfffffffffffffe64#64 hI2 hpc2
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T3 hI3 hp3 _ hpc3 => ih T3 hI3 hpc3 (hR2.keepS (fun b => (hp3 b).keep) (D' := [])
        (fun _ _ => List.not_mem_nil)) (fun b => rk (hp3 b).keep 6#5 (v6 b)) hj (by omega))
  · obtain rfl : j = 0 := by omega
    exact cbn 0x6b68 .HI 0xfffffffffffffe64#64 hI2 hpc2
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; decide)
      (fun T3 hI3 hp3 _ hpc3 => hK T3 hI3 hpc3 (hR2.keepS (fun b => (hp3 b).keep) (D' := [])
        (fun _ _ => List.not_mem_nil)))

/-- The 64-byte encryption chunk: `ld1 {v20-v23}, [x1], #64; eor ...; st1 {v20-v23}, [x0], #64`. -/
theorem enc (o1 o2 : Nat) (l : List Op) (w : Nat) (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64)
    (hjs : ∀ i ∈ js, i ∉ [0#5, 1#5]) (S : Bool → State) (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o1)
    (hR : RV S js f) (h0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w)
    (h1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w) (hw : w + 64 ≤ C.P.n)
    (K : ∀ T, I C T → (∀ b, (T b).pc = pcOf (o2 + 4)) → RV T js f →
      (∀ b, (T b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + 64)) →
      (∀ b, (T b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + 64)) → Reach k C.E T Q)
    (hld : decode (word o1) = some (.simdLdSt1Multi true true 0#2 4 (.gpr 1#5) true 31#5 20#5) := by
      decide +kernel)
    (hk1 : InK o1 := by decide) (hok : l.all Op.ok = true := by decide)
    (hdl : DecOk (o1 + 4) l := by decide +kernel)
    (hr : 0x5900 ≤ o1 + 4 ∧ o1 + 4 + 4 * l.length ≤ 0x6bc0 := by decide) (h4 : (o1 + 4) % 4 = 0 := by decide)
    (hnd : l.flatMap Op.dst = [] := by decide) (hlen : o1 + 4 + 4 * l.length = o2 := by decide)
    (hst : decode (word o2) = some (.simdLdSt1Multi false true 0#2 4 (.gpr 0#5) true 31#5 20#5) := by
      decide +kernel)
    (hk2 : InK o2 := by decide) : Reach k C.E S Q := by
  have hE := C.env
  have hn := nlt C
  refine cld1 o1 4 0#2 1#5 20#5 31#5 true (C.P.inp + BitVec.ofNat 64 w) hI hpc h1
    (fun b i hi => (hE b).rdInp _ (inbuf_add _ _ _ _ (hE b).bInp (by omega))) (fun T1 hI1 hp1 e1 hpc1 => ?_)
    hld (by decide) hk1
  refine cblk l (o1 + 4) hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) hok hdl hr h4 (by rw [hnd]; decide)
  rw [hlen] at hpc2
  have hp2' : ∀ b, Keep [] (T1 b) (T2 b) := fun b => hnd ▸ (hp2 b).keep
  refine cst1 o2 4 0#2 0#5 20#5 (C.P.out + BitVec.ofNat 64 w) hI2 hpc2
    (fun b => rk (hp2' b) 0#5 (rk (hp1 b).keep 0#5 (h0 b)))
    (fun i hi => inbuf_add _ _ _ _ (hE false).bOut (by omega)) (fun T3 hI3 hk3 e3 hpc3 => ?_) hst hk2
  refine K T3 hI3 hpc3 (hR.keepS (fun b => (((hp1 b).keep.trans (hp2' b)).trans (hk3 b))) hjs)
    (fun b => (e3 b).trans (add_ofNat2 _ _ _)) (fun b => ?_)
  refine rk (hk3 b) 1#5 (rk (hp2' b) 1#5 ((e1 b).trans ?_))
  rw [if_pos rfl, add_ofNat2]

end

end Q794S
end

section
/-!
# q794 seal kernel: the main loop (`0x5e74`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem mainL (hT : ∀ T w, AtT C T w 0x638c → Reach k C.E T Q) :
    ∀ m w h a c S, C.P.n - w = m → AtT C S w 0x5e74 →
      (∀ b, (S b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 h) →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 a) →
      (∀ b, (S b).regs.read 7#5 = BitVec.ofNat 64 c) → a ≤ 4 → 1 ≤ c → c ≤ 10 →
      h + 16 * a + 32 * c = w → Reach k C.E S Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w h a c S hm A h3 h6 h7 ha hc hc10 hh
  have hE := C.env
  have hn := nlt C
  have hR0 := (((((RV.nil (S := S) (f := fun _ => 0#64)).cons 7#5 _ h7).cons 6#5 _ h6).cons 3#5 _ h3).cons
    2#5 _ A.r2 |>.cons 1#5 _ A.r1).cons 0#5 _ A.r0
  refine cblk p5e74 0x5e74 A.inv A.pc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p5e74_dec)
  rw [p5e74_len] at hpc1
  refine cadr 0x5e78 11#5 0xffffffffffff9588#64 0x1000400#64 hI1 hpc1 (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cld4r 0x5e7c 11#5 0#5 0#5 false 0x1000400#64 hI2 hpc2 e2 (fun b => rd_ro b)
    (fun T3 hI3 hp3 _ hpc3 => ?_)
  refine cblk p5e80 0x5e80 hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p5e80_dec)
  rw [p5e80_len] at hpc4
  have x5_4 : ∀ b, (T4 b).regs.read 5#5 = C.P.data := fun b =>
    rk (hp4 b).keep 5#5 (rk (hp3 b).keep 5#5 (rk (hp2 b).keep 5#5 (rk (hp1 b).keep 5#5 (A.r5 b))))
  refine cld4r 0x5e84 5#5 5#5 31#5 true C.P.data hI4 hpc4 x5_4
    (fun b i hi => by simpa using rd_data (C := C) 0 (by decide) b i hi) (fun T5 hI5 hp5 e5 hpc5 => ?_)
  refine cblk p5e88 0x5e88 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p5e88_dec)
  rw [p5e88_len] at hpc6
  refine cld4r 0x5e8c 5#5 10#5 31#5 true (C.P.data + 16#64) hI6 hpc6
    (fun b => rk (hp6 b).keep 5#5 ((e5 b).trans (if_pos rfl))) (rd_data 16 (by decide))
    (fun T7 hI7 hp7 e7 hpc7 => ?_)
  refine cblk p5e90 0x5e90 hI7 hpc7 (fun T8 hI8 hp8 hpc8 _ => ?_) (hdl := p5e90_dec)
  rw [p5e90_len] at hpc8
  refine cld4r 0x5e94 5#5 15#5 0#5 false (C.P.data + 16#64 + 16#64) hI8 hpc8
    (fun b => rk (hp8 b).keep 5#5 ((e7 b).trans (if_pos rfl)))
    (fun b i hi => by rw [add_ofNat2 C.P.data 16 16]; exact rd_data 32 (by decide) b i hi)
    (fun T9 hI9 hp9 e9 hpc9 => ?_)
  refine cblk p5e98 0x5e98 hI9 hpc9 (fun T10 hI10 hp10 hpc10 _ => ?_) (hdl := p5e98_dec)
  rw [p5e98_len] at hpc10
  refine cop (.subi 5#5 5#5 32#12) 0x5eb4 hI10 hpc10 (fun T11 hI11 hp11 hpc11 he11 => ?_)
  refine cblk p5eb8 0x5eb8 hI11 hpc11 (fun T12 hI12 hp12 hpc12 _ => ?_) (hdl := p5eb8_dec)
  rw [p5eb8_len] at hpc12
  have x5 : ∀ b, (T12 b).regs.read 5#5 = C.P.data := fun b => by
    refine rk (hp12 b).keep 5#5 ?_
    rw [he11 b]
    refine (v_subi _ 5#5 5#5 32#12 (by decide) (by decide)).trans ?_
    rw [show (T10 b).regs.read 5#5 = _ from rk (hp10 b).keep 5#5 ((e9 b).trans (if_neg (by decide)))]
    exact sub32 _
  have hR12 := hR0.keepS (fun b => (hp1 b).keep.trans (hp2 b).keep |>.trans (hp3 b).keep
    |>.trans (hp4 b).keep |>.trans (hp5 b).keep |>.trans (hp6 b).keep |>.trans (hp7 b).keep
    |>.trans (hp8 b).keep |>.trans (hp9 b).keep |>.trans (hp10 b).keep |>.trans (hp11 b).keep
    |>.trans (hp12 b).keep) (D' := [5#5, 11#5]) (by decide)
  have hRL := (((RV.nil (S := T12) (f := fun _ => 0#64)).cons 5#5 _ x5).cons 2#5 _
    (hR12.get 2#5 (BitVec.ofNat 64 (C.P.n - w)) rfl)).cons 1#5 _
    (hR12.get 1#5 (C.P.inp + BitVec.ofNat 64 w) rfl) |>.cons 0#5 _
    (hR12.get 0#5 (C.P.out + BitVec.ofNat 64 w) rfl)
  refine lpos _ _ (by decide) w A.hw (fun T13 hI13 hpc13 hR13 x3 => ?_) a c h T12 hI12 hpc12 hRL
    (hR12.get 3#5 _ rfl) (hR12.get 6#5 _ rfl) (hR12.get 7#5 _ rfl) ha hc hc10 hh
  refine cblk p6208 0x6208 hI13 hpc13 (fun T14 hI14 hp14 hpc14 _ => ?_) (hdl := p6208_dec)
  rw [p6208_len] at hpc14
  have hR14 := hR13.keepS (fun b => (hp14 b).keep) (D' := [11#5]) (by decide)
  refine cop (.cmpi 2#5 320#12) 0x62fc hI14 hpc14 (fun T15 hI15 hp15 hpc15 he15 => ?_)
  have hR15 := hR14.keepS (fun b => (hp15 b).keep) (D' := []) (by decide)
  have ps : ∀ b, (T15 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((320#12).zeroExtend 64) :=
    fun b => by
      rw [he15 b]
      exact (v_cmpi _ 2#5 320#12 (by decide)).trans
        (congrArg (Poly.cmpf · _) (hR14.get 2#5 (BitVec.ofNat 64 (C.P.n - w)) rfl (by decide) b))
  have y3 : ∀ b, (T15 b).regs.read 3#5 = C.P.out + BitVec.ofNat 64 w := fun b =>
    rk (hp15 b).keep 3#5 (rk (hp14 b).keep 3#5 (x3 b))
  by_cases hle : C.P.n - w ≤ 320
  · refine cbt 0x6300 0x638c .LE 0x8c#64 hI15 hpc15
      (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using hle)
      (fun T16 hI16 hp16 _ hpc16 => ?_)
    have hR16 := hR15.keepS (fun b => (hp16 b).keep) (D' := []) (by decide)
    exact hT T16 w ⟨hI16, hpc16, hR16.get 0#5 _ rfl, hR16.get 1#5 _ rfl, hR16.get 2#5 _ rfl,
      hR16.get 5#5 _ rfl, A.hw⟩
  refine cbn 0x6300 .LE 0x8c#64 hI15 hpc15
    (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simp; omega) (fun T16 hI16 hp16 _ hpc16 => ?_)
  have hR16 := hR15.keepS (fun b => (hp16 b).keep) (D' := []) (by decide)
  have hRE := ((RV.nil (S := T16) (f := fun _ => 0#64)).cons 5#5 _ (hR16.get 5#5 C.P.data rfl)).cons 3#5 _
    (fun b => rk (hp16 b).keep 3#5 (y3 b)) |>.cons 2#5 _ (hR16.get 2#5 (BitVec.ofNat 64 (C.P.n - w)) rfl)
  refine enc 0x6304 0x6318 p6308 w _ _ (by decide) T16 hI16 hpc16 hRE (hR16.get 0#5 _ rfl)
    (hR16.get 1#5 _ rfl) (by omega) (fun T17 hI17 hpc17 hR17 a0 a1 => ?_)
  refine enc 0x631c 0x6330 p6320 (w + 64) _ _ (by decide) T17 hI17 hpc17 hR17 a0 a1 (by omega)
    (fun T18 hI18 hpc18 hR18 b0 b1 => ?_)
  refine enc 0x6334 0x6348 p6338 (w + 64 + 64) _ _ (by decide) T18 hI18 hpc18 hR18 b0 b1 (by omega)
    (fun T19 hI19 hpc19 hR19 c0 c1 => ?_)
  refine enc 0x634c 0x6360 p6350 (w + 64 + 64 + 64) _ _ (by decide) T19 hI19 hpc19 hR19 c0 c1 (by omega)
    (fun T20 hI20 hpc20 hR20 d0 d1 => ?_)
  refine enc 0x6364 0x6378 p6368 (w + 64 + 64 + 64 + 64) _ _ (by decide) T20 hI20 hpc20 hR20 d0 d1
    (by omega) (fun T21 hI21 hpc21 hR21 e0 e1 => ?_)
  refine cop (.subi 2#5 2#5 320#12) 0x637c hI21 hpc21 (fun T22 hI22 hp22 hpc22 he22 => ?_)
  refine cop (.movz 6#5 0#16) 0x6380 hI22 hpc22 (fun T23 hI23 hp23 hpc23 he23 => ?_)
  refine cop (.movz 7#5 10#16) 0x6384 hI23 hpc23 (fun T24 hI24 hp24 hpc24 he24 => ?_)
  refine cb 0x6388 0x5e74 0xfffffffffffffaec#64 hI24 hpc24 (fun T25 hI25 hp25 _ hpc25 => ?_)
  have k22 := fun b => (((hp22 b).keep.trans (hp23 b).keep).trans (hp24 b).keep).trans (hp25 b).keep
  have k23 := fun b => ((hp23 b).keep.trans (hp24 b).keep).trans (hp25 b).keep
  have e320 : w + 64 + 64 + 64 + 64 + 64 = w + 320 := by omega
  refine ih (C.P.n - (w + 320)) (by omega) (w + 320) w 0 10 T25 rfl
    ⟨hI25, hpc25, fun b => (rk (k22 b) 0#5 (e0 b)).trans (by rw [e320]),
      fun b => (rk (k22 b) 1#5 (e1 b)).trans (by rw [e320]), fun b => ?_,
      fun b => rk (k22 b) 5#5 (hR21.get 5#5 C.P.data rfl (by decide) b), by omega⟩
    (fun b => rk (k22 b) 3#5 (hR21.get 3#5 _ rfl (by decide) b)) (fun b => ?_) (fun b => ?_)
    (by omega) (by omega) (by omega) (by omega)
  · refine rk (k23 b) 2#5 ?_
    rw [he22 b]
    refine (v_subi _ 2#5 2#5 320#12 (by decide) (by decide)).trans ?_
    rw [show (T21 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w) from hR21.get 2#5 _ rfl (by decide) b,
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1
  · refine rk ((hp24 b).keep.trans (hp25 b).keep) 6#5 ?_
    rw [he23 b]; exact (v_movz _ 6#5 0#16 (by decide)).trans rfl
  · refine rk (hp25 b).keep 7#5 ?_
    rw [he24 b]; exact (v_movz _ 7#5 10#16 (by decide)).trans rfl

end

end Q794S
end

section
/-!
# q794 seal kernel: from the prologue to the tail (`0x5a58`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- The arguments' values. -/
def argsF (C : Ctx) : BitVec 5 → BitVec 64 := fun i =>
  if i = 0#5 then C.P.out else if i = 1#5 then C.P.inp else if i = 2#5 then BitVec.ofNat 64 C.P.n
  else if i = 3#5 then C.P.ad else if i = 4#5 then BitVec.ofNat 64 C.P.adLen else C.P.data

/-- The arguments in `x0`–`x5`. -/
abbrev Args (C : Ctx) (S : Bool → State) : Prop := RV S [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] (argsF C)

theorem Args.keep {S T : Bool → State} {D : List (BitVec 5)} (h : Args C S)
    (hk : ∀ b, Keep D (S b) (T b)) (hd : ∀ x ∈ D, x ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] := by decide) :
    Args C T :=
  h.keepS hk (D' := D) (fun i hi hm => hd i hm hi) (fun _ h => h)

theorem atT0 {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x638c)
    (h : RV S [0#5, 1#5, 2#5, 5#5] (argsF C)) :
    AtT C S 0 0x638c :=
  ⟨hI, hpc, fun b => (h.get 0#5 C.P.out rfl (by decide) b).trans (by simp),
    fun b => (h.get 1#5 C.P.inp rfl (by decide) b).trans (by simp), fun b => h.get 2#5 _ rfl (by decide) b,
    fun b => h.get 5#5 _ rfl (by decide) b, Nat.zero_le _⟩

theorem rd_ad (b : Bool) : ∀ i, i < C.P.adLen → IsReadable (C.E b).mem (C.P.ad + BitVec.ofNat 64 i) :=
  fun i hi => (C.env b).rdAd _ (inbuf1 _ _ _ (C.env b).bAd hi)

/-- `seal_128` (`0x698c`). -/
theorem p128 (hT : ∀ T w, AtT C T w 0x638c → Reach k C.E T Q) (S : Bool → State) (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf 0x698c) (hA : Args C S) : Reach k C.E S Q := by
  refine cblk p698c 0x698c hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p698c_dec)
  rw [p698c_len] at hpc1
  refine cop (.movz 6#5 10#16) 0x69c8 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have hA2 := hA.keep (fun b => (hp1 b).keep.trans (hp2 b).keep)
  refine roundsB _ _ (by decide) (fun T3 hI3 hpc3 hR3 => ?_) 10 T2 hI2 hpc2 hA2
    (fun b => by rw [he2 b]; exact v_movz _ 6#5 10#16 (by decide)) (by decide) (by decide)
  refine cblk p6b6c 0x6b6c hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p6b6c_dec)
  rw [p6b6c_len] at hpc4
  refine cbl 0x6bac 0x5900 0xffffffffffffed54#64 hI4 hpc4 (fun T5 hI5 hp5 x30 hpc5 => ?_)
  have hA5 : Args C T5 := Args.keep (C := C) hR3 (fun b => (hp4 b).keep.trans (hp5 b).keep)
  refine helper (pcOf 0x6bb0) C.P.adLen C.P.ad hI5 hpc5 (hA5.get 3#5 _ rfl (by decide))
    (hA5.get 4#5 _ rfl (by decide)) x30 rd_ad (C.env false).adLt (fun T6 hI6 hk6 hpc6 => ?_)
  refine cb 0x6bb0 0x638c 0xfffffffffffff7dc#64 hI6 hpc6 (fun T7 hI7 hp7 _ hpc7 => ?_)
  exact hT T7 0 (atT0 hI7 hpc7 ((hA5.sub [0#5, 1#5, 2#5, 5#5]).keepS
    (fun b => (hk6 b).trans (hp7 b).keep) (D' := HK ++ []) (by decide)))

/-- The path for more than 128 bytes (`0x5a90`). -/
theorem pbig (hT : ∀ T w, AtT C T w 0x638c → Reach k C.E T Q) (S : Bool → State) (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf 0x5a90) (hA : Args C S)
    (h11 : ∀ b, (S b).regs.read 11#5 = 0x1000400#64) (h128 : 128 < C.P.n) : Reach k C.E S Q := by
  have hn := nlt C
  have hE := C.env
  refine cld4r 0x5a90 11#5 0#5 0#5 false 0x1000400#64 hI hpc h11 (fun b => rd_ro b)
    (fun T1 hI1 hp1 _ hpc1 => ?_)
  refine cblk p5a94 0x5a94 hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) (hdl := p5a94_dec)
  rw [p5a94_len] at hpc2
  have x5 : ∀ b, (T2 b).regs.read 5#5 = C.P.data := fun b =>
    rk (hp2 b).keep 5#5 (rk (hp1 b).keep 5#5 (hA.get 5#5 _ rfl (by decide) b))
  refine cld4r 0x5a98 5#5 5#5 31#5 true C.P.data hI2 hpc2 x5
    (fun b i hi => by simpa using rd_data (C := C) 0 (by decide) b i hi) (fun T3 hI3 hp3 e3 hpc3 => ?_)
  refine cblk p5a9c 0x5a9c hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p5a9c_dec)
  rw [p5a9c_len] at hpc4
  refine cld4r 0x5aa0 5#5 10#5 31#5 true (C.P.data + 16#64) hI4 hpc4
    (fun b => rk (hp4 b).keep 5#5 ((e3 b).trans (if_pos rfl))) (rd_data 16 (by decide))
    (fun T5 hI5 hp5 e5 hpc5 => ?_)
  refine cblk p5aa4 0x5aa4 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p5aa4_dec)
  rw [p5aa4_len] at hpc6
  refine cld4r 0x5aa8 5#5 15#5 0#5 false (C.P.data + 16#64 + 16#64) hI6 hpc6
    (fun b => rk (hp6 b).keep 5#5 ((e5 b).trans (if_pos rfl)))
    (fun b i hi => by rw [add_ofNat2 C.P.data 16 16]; exact rd_data 32 (by decide) b i hi)
    (fun T7 hI7 hp7 e7 hpc7 => ?_)
  refine cblk p5aac 0x5aac hI7 hpc7 (fun T8 hI8 hp8 hpc8 _ => ?_) (hdl := p5aac_dec)
  rw [p5aac_len] at hpc8
  refine cop (.subi 5#5 5#5 32#12) 0x5ab4 hI8 hpc8 (fun T9 hI9 hp9 hpc9 he9 => ?_)
  refine cop (.movz 6#5 10#16) 0x5ab8 hI9 hpc9 (fun T10 hI10 hp10 hpc10 he10 => ?_)
  refine cblk p5abc 0x5abc hI10 hpc10 (fun T11 hI11 hp11 hpc11 _ => ?_) (hdl := p5abc_dec)
  rw [p5abc_len] at hpc11
  have y5 : ∀ b, (T11 b).regs.read 5#5 = C.P.data := fun b => by
    refine rk ((hp10 b).keep.trans (hp11 b).keep) 5#5 ?_
    rw [he9 b]
    refine (v_subi _ 5#5 5#5 32#12 (by decide) (by decide)).trans ?_
    rw [show (T8 b).regs.read 5#5 = _ from rk (hp8 b).keep 5#5 ((e7 b).trans (if_neg (by decide)))]
    exact sub32 _
  have K11 := fun b => (hp1 b).keep.trans (hp2 b).keep |>.trans (hp3 b).keep |>.trans (hp4 b).keep
    |>.trans (hp5 b).keep |>.trans (hp6 b).keep |>.trans (hp7 b).keep |>.trans (hp8 b).keep
    |>.trans (hp9 b).keep |>.trans (hp10 b).keep |>.trans (hp11 b).keep
  have hA11 : Args C T11 := fun b j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rk (K11 b) 0#5 (hA b _ (by decide))
    · exact rk (K11 b) 1#5 (hA b _ (by decide))
    · exact rk (K11 b) 2#5 (hA b _ (by decide))
    · exact rk (K11 b) 3#5 (hA b _ (by decide))
    · exact rk (K11 b) 4#5 (hA b _ (by decide))
    · exact y5 b
  refine roundsA _ _ (by decide) (fun T12 hI12 hpc12 hR12 => ?_) 10 T11 hI11 hpc11 hA11
    (fun b => rk (hp11 b).keep 6#5 (by rw [he10 b]; exact v_movz _ 6#5 10#16 (by decide)))
    (by decide) (by decide)
  refine cblk p5d10 0x5d10 hI12 hpc12 (fun T13 hI13 hp13 hpc13 _ => ?_) (hdl := p5d10_dec)
  rw [p5d10_len] at hpc13
  refine cbl 0x5df8 0x5900 0xfffffffffffffb08#64 hI13 hpc13 (fun T14 hI14 hp14 x30 hpc14 => ?_)
  have hA14 : Args C T14 := Args.keep (C := C) hR12 (fun b => (hp13 b).keep.trans (hp14 b).keep)
  refine helper (pcOf 0x5dfc) C.P.adLen C.P.ad hI14 hpc14 (hA14.get 3#5 _ rfl (by decide))
    (hA14.get 4#5 _ rfl (by decide)) x30 rd_ad (C.env false).adLt (fun T15 hI15 hk15 hpc15 => ?_)
  have hR15 := (hA14.sub [0#5, 1#5, 2#5, 5#5]).keepS hk15 (D' := HK) (by decide)
  refine cop (.mov 3#5 0#5) 0x5dfc hI15 hpc15 (fun T16 hI16 hp16 hpc16 he16 => ?_)
  refine cop (.cmpi 2#5 256#12) 0x5e00 hI16 hpc16 (fun T17 hI17 hp17 hpc17 he17 => ?_)
  have hR17 := hR15.keepS (fun b => (hp16 b).keep.trans (hp17 b).keep) (D' := [3#5]) (by decide)
  have x3 : ∀ b, (T17 b).regs.read 3#5 = C.P.out := fun b => by
    refine rk (hp17 b).keep 3#5 ?_
    rw [he16 b]
    exact (v_mov _ 3#5 0#5 (by decide) (by decide)).trans (hR15.get 0#5 _ rfl (by decide) b)
  have ps : ∀ b, (T17 b).pstate = Poly.cmpf (BitVec.ofNat 64 C.P.n) ((256#12).zeroExtend 64) :=
    fun b => by
      rw [he17 b]
      exact (v_cmpi _ 2#5 256#12 (by decide)).trans
        (congrArg (Poly.cmpf · _) (rk (hp16 b).keep 2#5 (hR15.get 2#5 _ rfl (by decide) b)))
  by_cases hle : C.P.n ≤ 256
  · refine cbt 0x5e04 0x638c .LE 0x588#64 hI17 hpc17
      (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using hle)
      (fun T18 hI18 hp18 _ hpc18 => ?_)
    exact hT T18 0 (atT0 hI18 hpc18 (hR17.keepS (fun b => (hp18 b).keep) (D' := []) (by decide)))
  refine cbn 0x5e04 .LE 0x588#64 hI17 hpc17
    (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simp; omega) (fun T18 hI18 hp18 _ hpc18 => ?_)
  have hR18 := hR17.keepS (fun b => (hp18 b).keep) (D' := []) (by decide)
  have hRE := ((RV.nil (S := T18) (f := fun _ => 0#64)).cons 5#5 _ (hR18.get 5#5 C.P.data rfl)).cons 3#5 _
    (fun b => rk (hp18 b).keep 3#5 (x3 b)) |>.cons 2#5 _ (hR18.get 2#5 (BitVec.ofNat 64 C.P.n) rfl)
  refine enc 0x5e08 0x5e1c p5e0c 0 _ _ (by decide) T18 hI18 hpc18 hRE
    (fun b => (hR18.get 0#5 C.P.out rfl (by decide) b).trans (by simp))
    (fun b => (hR18.get 1#5 C.P.inp rfl (by decide) b).trans (by simp)) (by omega)
    (fun T19 hI19 hpc19 hR19 a0 a1 => ?_)
  refine enc 0x5e20 0x5e34 p5e24 (0 + 64) _ _ (by decide) T19 hI19 hpc19 hR19 a0 a1 (by omega)
    (fun T20 hI20 hpc20 hR20 b0 b1 => ?_)
  refine enc 0x5e38 0x5e4c p5e3c (0 + 64 + 64) _ _ (by decide) T20 hI20 hpc20 hR20 b0 b1 (by omega)
    (fun T21 hI21 hpc21 hR21 c0 c1 => ?_)
  refine enc 0x5e50 0x5e64 p5e54 (0 + 64 + 64 + 64) _ _ (by decide) T21 hI21 hpc21 hR21 c0 c1 (by omega)
    (fun T22 hI22 hpc22 hR22 d0 d1 => ?_)
  refine cop (.subi 2#5 2#5 256#12) 0x5e68 hI22 hpc22 (fun T23 hI23 hp23 hpc23 he23 => ?_)
  refine cop (.movz 6#5 4#16) 0x5e6c hI23 hpc23 (fun T24 hI24 hp24 hpc24 he24 => ?_)
  refine cop (.movz 7#5 6#16) 0x5e70 hI24 hpc24 (fun T25 hI25 hp25 hpc25 he25 => ?_)
  have k23 := fun b => ((hp23 b).keep.trans (hp24 b).keep).trans (hp25 b).keep
  refine mainL hT (C.P.n - 256) 256 0 4 6 T25 rfl
    ⟨hI25, hpc25, fun b => rk (k23 b) 0#5 (d0 b), fun b => rk (k23 b) 1#5 (d1 b), fun b => ?_,
      fun b => rk (k23 b) 5#5 (hR22.get 5#5 C.P.data rfl (by decide) b), by omega⟩
    (fun b => (rk (k23 b) 3#5 (hR22.get 3#5 _ rfl (by decide) b)).trans (by simp)) (fun b => ?_) (fun b => ?_)
    (by decide) (by decide) (by decide) (by decide)
  · refine rk ((hp24 b).keep.trans (hp25 b).keep) 2#5 ?_
    rw [he23 b]
    refine (v_subi _ 2#5 2#5 256#12 (by decide) (by decide)).trans ?_
    rw [show (T22 b).regs.read 2#5 = BitVec.ofNat 64 C.P.n from hR22.get 2#5 _ rfl (by decide) b,
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
  · refine rk (hp25 b).keep 6#5 ?_
    rw [he24 b]; exact (v_movz _ 6#5 4#16 (by decide)).trans rfl
  · rw [he25 b]; exact (v_movz _ 7#5 6#16 (by decide)).trans rfl

/-- From after the prologue (`0x5a58`) to the return. -/
theorem body (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    (S : Bool → State) (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x5a58) (hA : Args C S) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b)) := by
  have hT := fun T w (A : AtT C T w 0x638c) => tailAll (k := k) hfr w T A
  have hn := nlt C
  have hE := C.env
  refine cblk p5a58 0x5a58 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p5a58_dec)
  rw [p5a58_len] at hpc1
  refine cadr 0x5a5c 11#5 0xffffffffffff99a4#64 0x1000400#64 hI1 hpc1 (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cld1 0x5a60 4 0#2 11#5 0x18#5 0#5 false 0x1000400#64 hI2 hpc2 e2
    (fun b i hi => (hE b).rdRo i (by omega)) (fun T3 hI3 hp3 e3 hpc3 => ?_)
  have x5 : ∀ b, (T3 b).regs.read 5#5 = C.P.data := fun b =>
    rk (hp3 b).keep 5#5 (rk (hp2 b).keep 5#5 (rk (hp1 b).keep 5#5 (hA b 5#5 (by decide))))
  refine cld1 0x5a64 3 0#2 5#5 0x1c#5 0#5 false C.P.data hI3 hpc3 x5
    (fun b i hi => rw_rd ((hE b).aRw _ ((hE b).dataA _ (inbuf1 _ _ _ (hE b).bData (by omega)))))
    (fun T4 hI4 hp4 e4 hpc4 => ?_)
  refine cblk p5a68 0x5a68 hI4 hpc4 (fun T5 hI5 hp5 hpc5 _ => ?_) (hdl := p5a68_dec)
  rw [p5a68_len] at hpc5
  have y5 : ∀ b, (T5 b).regs.read 5#5 = C.P.data := fun b =>
    rk (hp5 b).keep 5#5 ((e4 b).trans (if_neg (by decide)))
  refine cldr 0x5a78 .W64 .X64 12#5 (.Offset (.gpr 5#5) 0x38#64) (C.P.data + 0x38#64) hI5 hpc5
    (fun b => by simp [evalAddrMode, CpuState.readReg64, y5 b]) (fun b i hi => ?_)
    (fun T6 hI6 hp6 hpc6 => ?_)
  · simp only [MemWidth.bytes] at hi
    exact rw_rd ((hE b).aRw _ ((hE b).dataA _ (inbuf_add C.P.data 64 56 i (hE b).bData (by omega))))
  refine cblk p5a7c 0x5a7c hI6 hpc6 (fun T7 hI7 hp7 hpc7 _ => ?_) (hdl := p5a7c_dec)
  rw [p5a7c_len] at hpc7
  refine cop (.cmpi 2#5 128#12) 0x5a88 hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
  have K := fun b => (hp1 b).keep.trans (hp2 b).keep |>.trans (hp3 b).keep |>.trans (hp4 b).keep
    |>.trans (hp5 b).keep |>.trans (hp6 b).keep |>.trans (hp7 b).keep |>.trans (hp8 b).keep
  have hA8 : Args C T8 := fun b j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rk (K b) 0#5 (hA b _ (by decide))
    · exact rk (K b) 1#5 (hA b _ (by decide))
    · exact rk (K b) 2#5 (hA b _ (by decide))
    · exact rk (K b) 3#5 (hA b _ (by decide))
    · exact rk (K b) 4#5 (hA b _ (by decide))
    · exact rk ((hp6 b).keep.trans (hp7 b).keep |>.trans (hp8 b).keep) 5#5 (y5 b)
  have x11 : ∀ b, (T8 b).regs.read 11#5 = 0x1000400#64 := fun b =>
    rk ((hp4 b).keep.trans (hp5 b).keep |>.trans (hp6 b).keep |>.trans (hp7 b).keep |>.trans (hp8 b).keep)
      11#5 ((e3 b).trans (if_neg (by decide)))
  have ps : ∀ b, (T8 b).pstate = Poly.cmpf (BitVec.ofNat 64 C.P.n) ((128#12).zeroExtend 64) :=
    fun b => by
      rw [he8 b]
      exact (v_cmpi _ 2#5 128#12 (by decide)).trans
        (congrArg (Poly.cmpf · _) (rk ((hp1 b).keep.trans (hp2 b).keep |>.trans (hp3 b).keep
          |>.trans (hp4 b).keep |>.trans (hp5 b).keep |>.trans (hp6 b).keep |>.trans (hp7 b).keep) 2#5
          (hA b 2#5 (by decide))))
  by_cases hle : C.P.n ≤ 128
  · exact cbt 0x5a8c 0x698c .LE 0xf00#64 hI8 hpc8
      (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using hle)
      (fun T9 hI9 hp9 _ hpc9 => p128 hT T9 hI9 hpc9 (Args.keep (C := C) hA8 (fun b => (hp9 b).keep)))
  exact cbn 0x5a8c .LE 0xf00#64 hI8 hpc8
    (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simp; omega)
    (fun T9 hI9 hp9 _ hpc9 => pbig hT T9 hI9 hpc9 (Args.keep (C := C) hA8 (fun b => (hp9 b).keep))
      (fun b => rk (hp9 b).keep 11#5 (x11 b)) (by omega))

end

end Q794S
end

section
/-!
# q794 seal kernel: closing (`leaf_finish` for low-half vector registers)
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

theorem leafL {k : State → State} {E : Bool → State} {sec : Secrets} {stackLo : BitVec 64}
    {sh : PlainShape} {extra : Bool → State → Prop}
    (hlow : LowEq sec (E false) (E true))
    (himg : ∀ b, ImageLoaded (E b)) (hrun : ∀ b, (E b).status = .Running)
    (hpre : ∀ b, PlainPre sec stackLo sh (E b))
    (hr : Reach k E E (fun T => ∀ b, RetL (Foot sh stackLo (E b).sp) (E b) (T b) ∧ extra b (T b))) :
    ∃ s₁' s₂' tr₁ tr₂, Runs k (E false) (E false) s₁' tr₁ ∧
      Runs k (E true) (E true) s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
      ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ _ : Unit, LowEq (plainSecOut sec stackLo sh (fun _ => False) (E false)) s₁' s₂' ∧
        (s₁'.dit = (E false).dit ∧ PlainPost stackLo sh (E false) s₁' ∧ extra false s₁') ∧
        (s₂'.dit = (E true).dit ∧ PlainPost stackLo sh (E true) s₂' ∧ extra true s₂') := by
  obtain ⟨tr, T, hrt, hcl, hq⟩ := hr (fun _ => Nat.le_refl _)
  have hf := fun b => (hq b).1
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  have mm : ∀ b (a), (T b).mem.perm a = (E b).mem.perm a ∧ (T b).mem.vmMeta a = (E b).mem.vmMeta a :=
    fun b a => ⟨(hf b).mem.perm a, (hf b).mem.vm a⟩
  have img : ∀ b, ImageLoaded (T b) := by
    intro b
    obtain ⟨-, -, -, -, -, -, -, -, hrw, -, hgot, hst⟩ := hpre b
    refine imageLoaded_of (himg b) (hf b).mem (fun x hx => ?_) (fun x hx => ?_)
    · rcases hx with ⟨y, hy, hx⟩ | hx
      · exact fun h => hgot y hy x hx (Q794.got_frozen x h)
      · exact fun h => (hst.2.2 x hx).2 (Q794.got_img x h)
    · rcases hx with ⟨y, hy, hx⟩ | hx
      · exact hrw y hy x hx
      · exact (hst.2.2 x hx).1
  have post : ∀ b, PlainPost stackLo sh (E b) (T b) := by
    intro b
    refine ⟨⟨(hf b).status.trans (hrun b), (hf b).pc, (hf b).sp,
        fun i h _ => (hf b).regs i (by omega),
        fun i h h' => (hf b).vlo i h h'⟩,
      fun a ha => ⟨(mm b a).1, (mm b a).2, (hf b).mem.rd a ha⟩,
      fun a _ => mm b a, (hf b).os, (hf b).tp, (hf b).dit⟩
  refine ⟨T false, T true, tr, tr, hrt false, hrt true, ctTraceEquiv_of_clean hcl, img false,
    img true, (), ?_, ⟨(hf false).dit, post false, (hq false).2⟩,
    ⟨(hf true).dit, post true, (hq true).2⟩⟩
  have h30 : (E false).regs.read 30 = (E true).regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre false
    exact lreg 30 h
  have hsp : (E false).sp = (E true).sp := lsp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [plainSecOut, Secrets.afterCall] at hi
    by_cases h18 : i.toNat ≤ 18
    · exact absurd (Or.inr ⟨h18, fun h => h⟩) hi
    · rw [(hf false).regs i (by omega), (hf true).regs i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [plainSecOut, Secrets.afterCall] at hi
    have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
    rw [(hf false).vlo i h8.1 h8.2, (hf true).vlo i h8.1 h8.2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [(mm false a).1, (mm true a).1]; exact lperm a
  · rw [(mm false a).2, (mm true a).2]; exact lvm a
  · have h0 : ¬ Foot sh stackLo (E false).sp a := fun h => ha (Or.inr h)
    have h1 : ¬ Foot sh stackLo (E true).sp a := hsp ▸ h0
    rw [(hf false).mem.rd a h0, (hf true).mem.rd a h1]
    exact lmem a (fun h => ha (Or.inl h))
  · rw [(hf false).sp, (hf true).sp]; exact lsp
  · rw [(hf false).pc, (hf true).pc]; exact h30
  · rw [(hf false).tp, (hf true).tp]; exact ltp
  · rw [(hf false).fpsr, (hf true).fpsr]; exact lfpsr
  · rw [(hf false).dit, (hf true).dit]; exact ldit
  · rw [(hf false).excl, (hf true).excl]; exact lexcl
  · rw [(hf false).status, (hf true).status]; exact lst
  · rw [(hf false).os, (hf true).os]; exact los

end Q794S
end

section
/-!
# q794 seal kernel: `ChachaPolyCt.kernelSealOk`
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794S

/-- The 64 rodata bytes the kernel loads from `0x1000400`. -/
theorem rod400 (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 64) :
    IsReadable s.mem (0x1000400#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x400 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x400 + i)
      = 0x1000400#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at this
  have rp : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  exact ⟨⟨_, this.1, rp⟩, this.2.1⟩

theorem returnSites_seal : returnSites kernelSealAddr = [0x10040ec#64] := by decide +kernel

theorem reach_mono {k : State → State} {s₀ S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h : Reach k s₀ S Q) (hq : ∀ T, Q T → Q' T) : Reach k s₀ S Q' := fun hs => by
  obtain ⟨tr, S', a, c, d⟩ := h hs
  exact ⟨tr, S', a, c, hq _ d⟩

end Q794S

open Arm64 ChachaPolyCt Q772 Q772.Poly Q794S in
theorem Q794S.kernelSealOk (k : State → State) : KernelSealOk (kernelProgram k) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hsp1, hra1, ⟨hpre1, kp1, ex1, exl1, -⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, -, ex2, exl2, -⟩⟩ := h2
  obtain ⟨E, hE⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hE]; rfl
  have E2 : E true = s2 := by rw [hE]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hiE : ∀ b, ImageLoaded (E b) := @both (fun s => ImageLoaded s) hi1 hi2
  have hlowE : LowEq p.sec (E false) (E true) := by rw [E1, E2]; exact hlow
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hrun : ∀ b, (E b).status = .Running := @both (fun s => s.status = .Running) hrun1 hrun2
  have hdit : ∀ b, (E b).dit = true := @both (fun s => s.dit = true) hdit1 hdit2
  obtain ⟨SP, hSPd⟩ : ∃ SP, SP = s1.sp := ⟨_, rfl⟩
  have hsp : ∀ b, (E b).sp = SP :=
    @both (fun s => s.sp = SP) hSPd.symm (by rw [hSPd]; exact hlow.2.2.2.2.2.2.2.1.symm)
  have hpc : ∀ b, (E b).pc = kernelSealAddr :=
    @both (fun s => s.pc = kernelSealAddr) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (kShape 64 p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (kShape 64 p) s) hpre1 hpre2
  have hex : ∀ b, readLe (E b).mem (p.arg.data + 48#64) 8 = p.arg.ex.toNat :=
    @both (fun s => readLe s.mem (p.arg.data + 48#64) 8 = p.arg.ex.toNat) ex1 ex2
  have hexl : ∀ b, readLe (E b).mem (p.arg.data + 56#64) 8 = p.arg.exLen :=
    @both (fun s => readLe s.mem (p.arg.data + 56#64) 8 = p.arg.exLen) exl1 exl2
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = s1.regs.read 30 :=
    @both (fun s => s.regs.read 30 = s1.regs.read 30) rfl h30
  have ra : RA E := fun b => by
    rw [hra b]; rw [returnSites_seal] at hra1; exact List.mem_singleton.mp hra1
  obtain ⟨hdj, -, hnl, hadl⟩ := kp1.2
  -- shape facts
  have bnd : ∀ x ∈ (kShape 64 p).ins ++ (kShape 64 p).outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    exact h
  have mi : (p.arg.inp, p.arg.n) ∈ (kShape 64 p).ins := by simp [kShape]
  have ma : (p.arg.ad, p.arg.adLen) ∈ (kShape 64 p).ins := by simp [kShape]
  have me : (p.arg.ex, p.arg.exLen) ∈ (kShape 64 p).ins := by simp [kShape]
  have mo : (p.arg.out, p.arg.n) ∈ (kShape 64 p).outs := by simp [kShape]
  have md : (p.arg.data, 64) ∈ (kShape 64 p).outs := by simp [kShape]
  have hrd : ∀ b, ∀ x ∈ (kShape 64 p).ins, ∀ a, InBuf x a → IsReadable (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hrwo : ∀ b, ∀ x ∈ (kShape 64 p).outs, ∀ a, InBuf x a → IsRw (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hnstk : ∀ x ∈ (kShape 64 p).ins ++ (kShape 64 p).outs, ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo SP a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hstko : StackOk p.stackLo 1024 (E false) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre false
    exact h
  have hneed : p.stackLo.toNat + 1024 ≤ SP.toNat := by rw [← hsp false]; exact hstko.1
  have hspHi : SP.toNat ≤ 2 ^ 48 := by rw [← hsp false]; exact hstko.2.1
  have hstk : ∀ b a, stackBelow p.stackLo SP a → IsRw (E b).mem a := fun b a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
    have h2 := h.2.2; rw [hsp] at h2; exact (h2 a ha).1
  have hal : SP.toNat % 16 = 0 := by rw [hSPd]; exact hsp1
  have hS80 : (SP - 80#64).toNat = SP.toNat - 80 := by
    rw [BitVec.toNat_sub]; simp; omega
  have frStk : ∀ a, InRange (SP - 80#64) 80 a → stackBelow p.stackLo SP a := fun a ha => by
    unfold InRange at ha; unfold stackBelow; rw [hS80] at ha; omega
  have xr : ∀ b (i : Nat) (h : i < 6),
      (E b).regs.read (BitVec.ofNat 5 i) = (kShape 64 p).args[i]'(by simp [kShape]; omega) :=
    fun b i h => (pre b).1.1 i _ (by omega)
  let P : Pub := ⟨p.arg.out, p.arg.inp, p.arg.n, p.arg.ad, p.arg.adLen, p.arg.data, p.arg.ex,
    p.arg.exLen, SP⟩
  let A : BitVec 64 → Prop := Foot (kShape 64 p) p.stackLo SP
  have goalR : Reach k E E (fun T => ∀ b, RetL (Foot (kShape 64 p) p.stackLo (E b).sp) (E b) (T b) ∧
      (fun (_ : Bool) (_ : State) => True) b (T b)) := by
    refine pro (k := k) ra SP (fun b => hpc b) (fun b => ⟨code_of_loaded (hiE b), hrun b, hdit b⟩) hsp hal
      (by omega) (fun b i hi => hstk b _ (frStk _ ?_)) (fun S hpcS hP => ?_)
    · show InRange (SP - 80#64) 80 (SP - 80#64 + BitVec.ofNat 64 i)
      unfold InRange
      rw [toNat_add_of _ _ (by rw [hS80]; have := SP.isLt; omega), hS80]
      omega
    have env : ∀ b, Env P A (E b) (S b).mem := fun b => by
      refine ⟨code_of_loaded (hiE b), fun a ha => ?_, fun a ha => Or.inl ⟨_, mo, ha⟩,
        fun a ha => Or.inl ⟨_, md, ha⟩, fun a ha => Or.inr (frStk a ha), ?_,
        fun a ha => hrd b _ mi a ha, fun a ha => hrd b _ ma a ha, fun a ha => hrd b _ me a ha,
        fun i hi => rod400 _ (hiE b) i hi, (bnd _ (List.mem_append_right _ mo)).2,
        (bnd _ (List.mem_append_left _ mi)).2, (bnd _ (List.mem_append_left _ ma)).2,
        (bnd _ (List.mem_append_left _ me)).2, (bnd _ (List.mem_append_right _ md)).2, hnl, hadl,
        (show 1024 ≤ SP.toNat by omega), hspHi, hal, fun a ha => hdj (p.arg.out, p.arg.n) (by simp [kShape]) a ha,
        fun a ha hf => hnstk _ (List.mem_append_right _ md) a ha (frStk a hf),
        fun a ha hf => hnstk _ (List.mem_append_right _ mo) a ha (frStk a hf),
        hex b, hexl b, hrun b, hdit b, hsp b⟩
      · rcases ha with ⟨x, hx, ha⟩ | ha
        · exact hrwo b x hx a ha
        · exact hstk b a ha
      · have := (hP b).w; rw [hsp b] at this; exact this
    let C : Ctx := ⟨P, A, E, fun b => (S b).mem, env, ra⟩
    have hI : I C S := fun b =>
      ⟨(hP b).status.trans (hrun b), (hP b).dit.trans (hdit b), (hP b).tp, (hP b).fpsr, (hP b).excl,
        (hP b).os, (hP b).sp.trans (by rw [hsp b]), Wrote.refl _ _,
        fun i h1 h2 _ => (hP b).regs i (fun e => h2 (by rw [e]; rfl))⟩
    have hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10 := fun b => by
      have := (hP b).fr; rw [hsp b] at this; exact this
    have hA : Args C S := fun b j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((hP b).regs _ (by decide)).trans (xr b 0 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 1 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 2 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 3 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 4 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 5 (by omega))
    refine reach_mono (body (k := k) (C := C) hfr S hI hpcS hA) fun T hT b => ⟨?_, trivial⟩
    have R := hT b
    refine ⟨R.pc, R.regs, R.sp, R.vlo, R.status, R.tp, R.fpsr, R.dit, R.excl, R.os, ?_⟩
    rw [hsp b]; exact R.mem
  exact (by rw [← E1, ← E2]; exact leafL (extra := fun _ _ => True) hlowE hiE hrun pre goalR)
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → KernelSealOk (kernelProgram k) :=
  fun k _ => Q794S.kernelSealOk k
