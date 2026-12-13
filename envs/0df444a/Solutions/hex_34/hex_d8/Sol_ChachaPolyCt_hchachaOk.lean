-- Prove2me | solution 1 for ChachaPolyCt.hchachaOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T19:43:16.474041+00:00
-- url     : https://prove2.me/submissions/8fb5cea2-7959-4f9c-8d2e-f76523a6aac6

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha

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

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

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

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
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
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read32_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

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

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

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

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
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

theorem read_write (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

theorem hi_write (rf : RegFile) (i : BitVec 5) (v : BitVec 64) (j : BitVec 5) (hj : 18 < j.toNat)
    (hi : i.toNat ≤ 18) : (rf.write i v).read j = rf.read j := by
  rw [read_write, if_neg (by rintro rfl; omega)]

end Q772

namespace Q772

end Q772
end

section
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

def view (rf : RegFile) (j : BitVec 5) : BitVec 32 := (rf.read j).truncate 32

def upd (f : BitVec 5 → BitVec 32) (d : BitVec 5) (v : BitVec 32) (j : BitVec 5) : BitVec 32 :=
  if j = d then v else f j

/-- The shapes handled: 32-bit `add`, `eor`, and `ror` (`extr` with equal sources). -/
def wok : Instr → Bool
  | .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 => d != 31#5 && n != 31#5 && m != 31#5
  | .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 => d != 31#5 && n != 31#5 && m != 31#5
  | .extr .W32 (.gpr d) (.gpr n) (.gpr m) lsb => d != 31#5 && n != 31#5 && n == m && decide (0 < lsb ∧ lsb < 32)
  | .moveWide .W32 .MOVZ (.gpr d) _ _ => d != 31#5
  | .moveWide .W32 .MOVK (.gpr d) _ _ => d != 31#5
  | _ => false

def alu (i : Instr) (f : BitVec 5 → BitVec 32) : BitVec 5 → BitVec 32 :=
  match i with
  | .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 => upd f d (f n + f m)
  | .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 => upd f d (f n ^^^ f m)
  | .extr .W32 (.gpr d) (.gpr n) _ lsb => upd f d ((f n).rotateLeft (32 - lsb))
  | .moveWide .W32 .MOVZ (.gpr d) imm hw => upd f d (((imm.zeroExtend 64) <<< hw).truncate 32)
  | .moveWide .W32 .MOVK (.gpr d) imm hw => upd f d
      ((((f d).zeroExtend 64 &&& ~~~(0xffff#64 <<< hw)) ||| ((imm.zeroExtend 64) <<< hw)).truncate 32)
  | _ => f

/-- The register file after `i`: only the destination `d` is written, with the zero-extension of
its new 32-bit value. -/
def wd : Instr → BitVec 5
  | .addSubShift _ _ (.gpr d) _ _ _ _ => d
  | .logicalShift _ _ (.gpr d) _ _ _ _ => d
  | .extr _ (.gpr d) _ _ _ => d
  | .moveWide _ _ (.gpr d) _ _ => d
  | _ => 0#5

theorem view_upd (rf : RegFile) (d : BitVec 5) (v : BitVec 32) :
    view (rf.write d (v.zeroExtend 64)) = upd (view rf) d v := by
  funext j
  unfold view upd
  rw [read_write]
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  · rfl

theorem rotR_eq (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    x.rotateRight n = x.rotateLeft (32 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def]
  have e1 : n % 32 = n := Nat.mod_eq_of_lt h'
  have e2 : (32 - n) % 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, show 32 - (32 - n) = n by omega, BitVec.or_comm]

theorem extr_ror (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    ((x ++ x) >>> n).truncate 32 = x.rotateRight n := by
  rw [BitVec.rotateRight_def, show n % 32 = n from Nat.mod_eq_of_lt h']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases hn : n + i < 32
  · simp [hn, show i < 32 - n by omega]
  · simp [hn, show ¬ i < 32 - n by omega, BitVec.getLsbD_of_ge x (n + i) (by omega),
      show n + i - 32 = i - (32 - n) by omega]

theorem rd32 (s : State) (j : BitVec 5) (h : (j == 31#5) = false) :
    s.readReg .W32 (.gpr j) = (view s.regs j).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, view]

theorem tr_zx (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem wok_inv (i : Instr) (h : wok i = true) :
    (∃ d n m : BitVec 5, i = .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ d n m : BitVec 5, i = .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ (d n : BitVec 5) (lsb : Nat), i = .extr .W32 (.gpr d) (.gpr n) (.gpr n) lsb ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ 0 < lsb ∧ lsb < 32) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVZ (.gpr d) imm hw ∧ d ≠ 31#5) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVK (.gpr d) imm hw ∧ d ≠ 31#5) := by
  unfold wok at h
  split at h
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr (Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩)
  · rename_i d n m lsb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd, hn⟩, rfl⟩, h0, h32⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · cases h

theorem wexec (i : Instr) (hw : wok i = true) (s : State) :
    execInstPure i s = { s with
      regs := s.regs.write (wd i) ((alu i (view s.regs) (wd i)).zeroExtend 64), pc := s.pc + 4#64 } := by
  rcases wok_inv i hw with ⟨d, n, m, rfl, hd, hn, hm⟩ | ⟨d, n, m, rfl, hd, hn, hm⟩ |
    ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩ | ⟨d, imm, hh, rfl, hd⟩ | ⟨d, imm, hh, rfl, hd⟩
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalAddSub .W32 .ADD ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64) none)
        = ((view s.regs n + view s.regs m).zeroExtend 64, none) := by
      have : (AddWithCarry32 (view s.regs n) (view s.regs m) false).1 = view s.regs n + view s.regs m := by
        unfold AddWithCarry32
        apply BitVec.eq_of_toNat_eq
        simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        have := (view s.regs n).isLt; have := (view s.regs m).isLt
        omega
      unfold evalAddSub
      simp only [tr_zx, Bool.false_eq_true, if_false, this]
    simp only [execInstPure, execAddSubShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalLogical .W32 .EOR ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64)
        s.pstate) = ((view s.regs n ^^^ view s.regs m).zeroExtend 64, none) := by
      have : ((view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64).truncate 32
          = view s.regs n ^^^ view s.regs m := by
        rw [show (view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64
          = (view s.regs n ^^^ view s.regs m).zeroExtend 64 from (BitVec.setWidth_xor ..).symm, tr_zx]
      unfold evalLogical
      simp only [this, Bool.false_eq_true, if_false]
    simp only [execInstPure, execLogicalShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg32 (.gpr n) = view s.regs n := by
      simp [CpuState.readReg32, CpuState.readReg64, hn', view]
    have e : (((view s.regs n ++ view s.regs n : BitVec 64) >>> (lsb % 32)).truncate 32)
        = (view s.regs n).rotateLeft (32 - lsb) := by
      rw [Nat.mod_eq_of_lt h32, extr_ror _ _ h0 h32, rotR_eq _ _ h0 h32]
    simp only [execInstPure, r, e, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd',
      Bool.false_eq_true, if_false, wd, alu, upd, if_true, tr_zx]
  · have hd' : (d == 31#5) = false := by simpa using hd
    simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]
  · have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg .W32 (.gpr d) = (view s.regs d).zeroExtend 64 := rd32 s d hd'
    simp only [execInstPure, execMoveWide, r, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]

theorem alu_view (i : Instr) (hw : wok i = true) (s : State) :
    view (execInstPure i s).regs = alu i (view s.regs) := by
  rw [wexec i hw s]
  show view (s.regs.write _ _) = _
  rw [view_upd]
  funext j
  rcases wok_inv i hw with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩ <;>
  · simp only [alu, wd, upd]; split <;> simp_all

theorem wok_cov (i : Instr) (h : wok i = true) :
    isDitCovered i = true ∧ (∀ s s' : State, instEffectsBase s s' i = []) ∧ i ≠ .system false 0#16 := by
  rcases wok_inv i h with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩
  all_goals exact ⟨rfl, fun _ _ => rfl, by simp⟩

/-- Run a block. -/
def blk (is : List Instr) (s : State) : State := is.foldl (fun s i => execInstPure i s) s

/-- What a block of `wok` instructions keeps. -/
structure Keep (is : List Instr) (E T : State) : Prop where
  mem : T.mem = E.mem
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  pstate : T.pstate = E.pstate
  pc : T.pc = E.pc + BitVec.ofNat 64 (4 * is.length)
  view : view T.regs = is.foldl (fun f i => alu i f) (view E.regs)
  other : ∀ j, (∀ i ∈ is, wd i ≠ j) → T.regs.read j = E.regs.read j

theorem blk_keep (is : List Instr) (hw : is.all wok = true) (s : State) : Keep is s (blk is s) := by
  induction is generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (BitVec.add_zero _).symm, rfl,
      fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have h := ih hw.2 (execInstPure i s)
    have e := wexec i hw.1 s
    have hb : blk (i :: is) s = blk is (execInstPure i s) := rfl
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.mem, e]
    · rw [h.sp, e]
    · rw [h.vregs, e]
    · rw [h.status, e]
    · rw [h.tp, e]
    · rw [h.fpsr, e]
    · rw [h.dit, e]
    · rw [h.excl, e]
    · rw [h.os, e]
    · rw [h.pstate, e]
    · have p : (execInstPure i s).pc = s.pc + 4#64 := by rw [e]
      rw [h.pc, p, List.length_cons, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [h.view, alu_view i hw.1]; rfl
    · intro j hj
      rw [h.other j (fun k hk => hj k (List.mem_cons_of_mem _ hk)), e]
      show (s.regs.write _ _).read j = _
      rw [read_write, if_neg (fun he => hj i List.mem_cons_self he.symm)]

/-- Step through a block of `wok` instructions. -/
theorem stepBlk (is : List Instr) (hw : is.all wok = true) (pcv : BitVec 64) (o : Nat)
    (hdec : ∀ n (h : n < is.length), decode (word (o + 4 * n)) = some is[n])
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * is.length ≤ 0xe000 ∧ (o + 4 * is.length ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b n, n < is.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => blk is (S b)) Q) : Reach k s₀ S Q := by
  induction is generalizing pcv o S with
  | nil => exact h
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    have c := wok_cov i hw.1
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have p : ∀ b, (execInstPure i (S b)).pc = pcv + 4#64 := fun b => by
      rw [wexec i hw.1, hpc b]
    refine stepI pcv o i (fun b => execInstPure i (S b)) (by simpa using d0) hg hpc
      (fun b => by have := hra b 0 (by simp); simpa using this) (fun _ => rfl) ?_ ha
      (by simp at ho; omega) h4 c.2.2 c.1 c.2.1 (fun b hb => by rw [wexec i hw.1]; exact hb)
    refine ih hw.2 (pcv + 4#64) (o + 4) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => ?_) p (fun b n hn => ?_) h
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · rw [wexec i hw.1]; exact hg b
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this

end Q772
end

section
open Arm64 ChachaPolyCt
namespace Q772

def pro : List Instr := [
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x6574#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x2d32#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x646e#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x7865#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x11#5) 0x6b20#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x01#5) 0x7962#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x02#5) 0x3320#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x06#5) 0x6170#16 16]
def seg1 : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16]
def seg2 : List Instr := [
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0]
def seg3 : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 24,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 25]

end Q772
end

section
open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

def segS : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 24,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 25]


def vec (f : BitVec 5 → BitVec 32) : List (BitVec 32) :=
  [f 6#5, f 2#5, f 1#5, f 17#5, f 13#5, f 9#5, f 10#5, f 15#5, f 11#5, f 16#5, f 12#5, f 14#5, f 3#5, f 4#5, f 5#5, f 18#5]

def body : List Instr := seg1 ++ seg2 ++ seg3

theorem alu_add_comm (d n m : BitVec 5) :
    alu (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) =
      alu (.addSubShift .W32 .ADD (.gpr d) (.gpr m) (.gpr n) .LSL 0) :=
  funext fun f => congrArg (upd f d) (BitVec.add_comm _ _)

theorem alu_eor_comm (d n m : BitVec 5) :
    alu (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0) =
      alu (.logicalShift .W32 .EOR (.gpr d) (.gpr m) (.gpr n) .LSL 0) :=
  funext fun f => congrArg (upd f d) (BitVec.xor_comm _ _)

theorem map_alu : body.map alu = segS.map alu := by
  unfold body seg1 seg2 seg3 segS
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals first | trivial | exact alu_add_comm _ _ _ | exact alu_eor_comm _ _ _

theorem foldl_map (l : List Instr) (f : BitVec 5 → BitVec 32) :
    l.foldl (fun f i => alu i f) f = (l.map alu).foldl (fun f g => g f) f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

theorem body_eq (f : BitVec 5 → BitVec 32) :
    vec (body.foldl (fun f i => alu i f) f) = innerBlock (vec f) := by
  rw [foldl_map, map_alu, ← foldl_map]
  unfold vec segS
  obtain ⟨x1, hx1⟩ : ∃ v, v = f 1#5 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ v, v = f 2#5 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ v, v = f 3#5 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ v, v = f 4#5 := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = f 5#5 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ v, v = f 6#5 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ v, v = f 9#5 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ v, v = f 10#5 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ v, v = f 11#5 := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ v, v = f 12#5 := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ v, v = f 13#5 := ⟨_, rfl⟩
  obtain ⟨x14, hx14⟩ : ∃ v, v = f 14#5 := ⟨_, rfl⟩
  obtain ⟨x15, hx15⟩ : ∃ v, v = f 15#5 := ⟨_, rfl⟩
  obtain ⟨x16, hx16⟩ : ∃ v, v = f 16#5 := ⟨_, rfl⟩
  obtain ⟨x17, hx17⟩ : ∃ v, v = f 17#5 := ⟨_, rfl⟩
  obtain ⟨x18, hx18⟩ : ∃ v, v = f 18#5 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, v = x6 + x13 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = x2 + x9 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = x1 + x10 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = x3 ^^^ v0 := ⟨_, rfl⟩
  obtain ⟨v4, hv4⟩ : ∃ v, v = x4 ^^^ v1 := ⟨_, rfl⟩
  obtain ⟨v5, hv5⟩ : ∃ v, v = x17 + x15 := ⟨_, rfl⟩
  obtain ⟨v6, hv6⟩ : ∃ v, v = x5 ^^^ v2 := ⟨_, rfl⟩
  obtain ⟨v7, hv7⟩ : ∃ v, v = BitVec.rotateLeft v3 16 := ⟨_, rfl⟩
  obtain ⟨v8, hv8⟩ : ∃ v, v = BitVec.rotateLeft v4 16 := ⟨_, rfl⟩
  obtain ⟨v9, hv9⟩ : ∃ v, v = x18 ^^^ v5 := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v, v = BitVec.rotateLeft v6 16 := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ v, v = BitVec.rotateLeft v9 16 := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ v, v = x11 + v7 := ⟨_, rfl⟩
  obtain ⟨v13, hv13⟩ : ∃ v, v = x16 + v8 := ⟨_, rfl⟩
  obtain ⟨v14, hv14⟩ : ∃ v, v = x12 + v10 := ⟨_, rfl⟩
  obtain ⟨v15, hv15⟩ : ∃ v, v = x13 ^^^ v12 := ⟨_, rfl⟩
  obtain ⟨v16, hv16⟩ : ∃ v, v = x9 ^^^ v13 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ v, v = x14 + v11 := ⟨_, rfl⟩
  obtain ⟨v18, hv18⟩ : ∃ v, v = x10 ^^^ v14 := ⟨_, rfl⟩
  obtain ⟨v19, hv19⟩ : ∃ v, v = BitVec.rotateLeft v15 12 := ⟨_, rfl⟩
  obtain ⟨v20, hv20⟩ : ∃ v, v = x15 ^^^ v17 := ⟨_, rfl⟩
  obtain ⟨v21, hv21⟩ : ∃ v, v = BitVec.rotateLeft v16 12 := ⟨_, rfl⟩
  obtain ⟨v22, hv22⟩ : ∃ v, v = BitVec.rotateLeft v18 12 := ⟨_, rfl⟩
  obtain ⟨v23, hv23⟩ : ∃ v, v = BitVec.rotateLeft v20 12 := ⟨_, rfl⟩
  obtain ⟨v24, hv24⟩ : ∃ v, v = v0 + v19 := ⟨_, rfl⟩
  obtain ⟨v25, hv25⟩ : ∃ v, v = v1 + v21 := ⟨_, rfl⟩
  obtain ⟨v26, hv26⟩ : ∃ v, v = v2 + v22 := ⟨_, rfl⟩
  obtain ⟨v27, hv27⟩ : ∃ v, v = v7 ^^^ v24 := ⟨_, rfl⟩
  obtain ⟨v28, hv28⟩ : ∃ v, v = v8 ^^^ v25 := ⟨_, rfl⟩
  obtain ⟨v29, hv29⟩ : ∃ v, v = v5 + v23 := ⟨_, rfl⟩
  obtain ⟨v30, hv30⟩ : ∃ v, v = v10 ^^^ v26 := ⟨_, rfl⟩
  obtain ⟨v31, hv31⟩ : ∃ v, v = BitVec.rotateLeft v27 8 := ⟨_, rfl⟩
  obtain ⟨v32, hv32⟩ : ∃ v, v = BitVec.rotateLeft v28 8 := ⟨_, rfl⟩
  obtain ⟨v33, hv33⟩ : ∃ v, v = v11 ^^^ v29 := ⟨_, rfl⟩
  obtain ⟨v34, hv34⟩ : ∃ v, v = BitVec.rotateLeft v30 8 := ⟨_, rfl⟩
  obtain ⟨v35, hv35⟩ : ∃ v, v = BitVec.rotateLeft v33 8 := ⟨_, rfl⟩
  obtain ⟨v36, hv36⟩ : ∃ v, v = v13 + v32 := ⟨_, rfl⟩
  obtain ⟨v37, hv37⟩ : ∃ v, v = v12 + v31 := ⟨_, rfl⟩
  obtain ⟨v38, hv38⟩ : ∃ v, v = v14 + v34 := ⟨_, rfl⟩
  obtain ⟨v39, hv39⟩ : ∃ v, v = v17 + v35 := ⟨_, rfl⟩
  obtain ⟨v40, hv40⟩ : ∃ v, v = v21 ^^^ v36 := ⟨_, rfl⟩
  obtain ⟨v41, hv41⟩ : ∃ v, v = v22 ^^^ v38 := ⟨_, rfl⟩
  obtain ⟨v42, hv42⟩ : ∃ v, v = v23 ^^^ v39 := ⟨_, rfl⟩
  obtain ⟨v43, hv43⟩ : ∃ v, v = BitVec.rotateLeft v40 7 := ⟨_, rfl⟩
  obtain ⟨v44, hv44⟩ : ∃ v, v = v19 ^^^ v37 := ⟨_, rfl⟩
  obtain ⟨v45, hv45⟩ : ∃ v, v = BitVec.rotateLeft v41 7 := ⟨_, rfl⟩
  obtain ⟨v46, hv46⟩ : ∃ v, v = BitVec.rotateLeft v42 7 := ⟨_, rfl⟩
  obtain ⟨v47, hv47⟩ : ∃ v, v = BitVec.rotateLeft v44 7 := ⟨_, rfl⟩
  obtain ⟨v48, hv48⟩ : ∃ v, v = v24 + v43 := ⟨_, rfl⟩
  obtain ⟨v49, hv49⟩ : ∃ v, v = v25 + v45 := ⟨_, rfl⟩
  obtain ⟨v50, hv50⟩ : ∃ v, v = v26 + v46 := ⟨_, rfl⟩
  obtain ⟨v51, hv51⟩ : ∃ v, v = v35 ^^^ v48 := ⟨_, rfl⟩
  obtain ⟨v52, hv52⟩ : ∃ v, v = v29 + v47 := ⟨_, rfl⟩
  obtain ⟨v53, hv53⟩ : ∃ v, v = v31 ^^^ v49 := ⟨_, rfl⟩
  obtain ⟨v54, hv54⟩ : ∃ v, v = v32 ^^^ v50 := ⟨_, rfl⟩
  obtain ⟨v55, hv55⟩ : ∃ v, v = v34 ^^^ v52 := ⟨_, rfl⟩
  obtain ⟨v56, hv56⟩ : ∃ v, v = BitVec.rotateLeft v51 16 := ⟨_, rfl⟩
  obtain ⟨v57, hv57⟩ : ∃ v, v = BitVec.rotateLeft v53 16 := ⟨_, rfl⟩
  obtain ⟨v58, hv58⟩ : ∃ v, v = BitVec.rotateLeft v54 16 := ⟨_, rfl⟩
  obtain ⟨v59, hv59⟩ : ∃ v, v = BitVec.rotateLeft v55 16 := ⟨_, rfl⟩
  obtain ⟨v60, hv60⟩ : ∃ v, v = v38 + v56 := ⟨_, rfl⟩
  obtain ⟨v61, hv61⟩ : ∃ v, v = v39 + v57 := ⟨_, rfl⟩
  obtain ⟨v62, hv62⟩ : ∃ v, v = v37 + v58 := ⟨_, rfl⟩
  obtain ⟨v63, hv63⟩ : ∃ v, v = v36 + v59 := ⟨_, rfl⟩
  obtain ⟨v64, hv64⟩ : ∃ v, v = v43 ^^^ v60 := ⟨_, rfl⟩
  obtain ⟨v65, hv65⟩ : ∃ v, v = v45 ^^^ v61 := ⟨_, rfl⟩
  obtain ⟨v66, hv66⟩ : ∃ v, v = v46 ^^^ v62 := ⟨_, rfl⟩
  obtain ⟨v67, hv67⟩ : ∃ v, v = v47 ^^^ v63 := ⟨_, rfl⟩
  obtain ⟨v68, hv68⟩ : ∃ v, v = BitVec.rotateLeft v64 12 := ⟨_, rfl⟩
  obtain ⟨v69, hv69⟩ : ∃ v, v = BitVec.rotateLeft v65 12 := ⟨_, rfl⟩
  obtain ⟨v70, hv70⟩ : ∃ v, v = BitVec.rotateLeft v66 12 := ⟨_, rfl⟩
  obtain ⟨v71, hv71⟩ : ∃ v, v = BitVec.rotateLeft v67 12 := ⟨_, rfl⟩
  obtain ⟨v72, hv72⟩ : ∃ v, v = v48 + v68 := ⟨_, rfl⟩
  obtain ⟨v73, hv73⟩ : ∃ v, v = v49 + v69 := ⟨_, rfl⟩
  obtain ⟨v74, hv74⟩ : ∃ v, v = v50 + v70 := ⟨_, rfl⟩
  obtain ⟨v75, hv75⟩ : ∃ v, v = v52 + v71 := ⟨_, rfl⟩
  obtain ⟨v76, hv76⟩ : ∃ v, v = v56 ^^^ v72 := ⟨_, rfl⟩
  obtain ⟨v77, hv77⟩ : ∃ v, v = v57 ^^^ v73 := ⟨_, rfl⟩
  obtain ⟨v78, hv78⟩ : ∃ v, v = v58 ^^^ v74 := ⟨_, rfl⟩
  obtain ⟨v79, hv79⟩ : ∃ v, v = v59 ^^^ v75 := ⟨_, rfl⟩
  obtain ⟨v80, hv80⟩ : ∃ v, v = BitVec.rotateLeft v76 8 := ⟨_, rfl⟩
  obtain ⟨v81, hv81⟩ : ∃ v, v = BitVec.rotateLeft v77 8 := ⟨_, rfl⟩
  obtain ⟨v82, hv82⟩ : ∃ v, v = BitVec.rotateLeft v78 8 := ⟨_, rfl⟩
  obtain ⟨v83, hv83⟩ : ∃ v, v = BitVec.rotateLeft v79 8 := ⟨_, rfl⟩
  obtain ⟨v84, hv84⟩ : ∃ v, v = v60 + v80 := ⟨_, rfl⟩
  obtain ⟨v85, hv85⟩ : ∃ v, v = v61 + v81 := ⟨_, rfl⟩
  obtain ⟨v86, hv86⟩ : ∃ v, v = v62 + v82 := ⟨_, rfl⟩
  obtain ⟨v87, hv87⟩ : ∃ v, v = v63 + v83 := ⟨_, rfl⟩
  obtain ⟨v88, hv88⟩ : ∃ v, v = v68 ^^^ v84 := ⟨_, rfl⟩
  obtain ⟨v89, hv89⟩ : ∃ v, v = v69 ^^^ v85 := ⟨_, rfl⟩
  obtain ⟨v90, hv90⟩ : ∃ v, v = v70 ^^^ v86 := ⟨_, rfl⟩
  obtain ⟨v91, hv91⟩ : ∃ v, v = v71 ^^^ v87 := ⟨_, rfl⟩
  obtain ⟨v92, hv92⟩ : ∃ v, v = BitVec.rotateLeft v88 7 := ⟨_, rfl⟩
  obtain ⟨v93, hv93⟩ : ∃ v, v = BitVec.rotateLeft v89 7 := ⟨_, rfl⟩
  obtain ⟨v94, hv94⟩ : ∃ v, v = BitVec.rotateLeft v90 7 := ⟨_, rfl⟩
  obtain ⟨v95, hv95⟩ : ∃ v, v = BitVec.rotateLeft v91 7 := ⟨_, rfl⟩
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, alu, upd, BitVec.reduceEq, if_true, if_false, reduceIte, Nat.reduceSub, ← hx1, ← hx2, ← hx3, ← hx4, ← hx5, ← hx6, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx18, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]
  simp (config := {decide := true}) only [innerBlock, qround, quarterRound, List.set, List.getElem!_cons_zero,
    List.getElem!_cons_succ, ← hx1, ← hx2, ← hx3, ← hx4, ← hx5, ← hx6, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx18, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]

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

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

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

theorem canRead4 {m : Memory} {a : BitVec 64} (h : ∀ i, i < 4 → IsReadable m (a + BitVec.ofNat 64 i)) :
    m.canRead a 4 = true := by
  have h0 : IsReadable m a := by simpa using h 0 (by omega)
  have h1 : IsReadable m (a + 1#64) := h 1 (by omega)
  have h2 : IsReadable m (a + 1#64 + 1#64) := by
    rw [BitVec.add_assoc]; exact h 2 (by omega)
  have h3 : IsReadable m (a + 1#64 + 1#64 + 1#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact h 3 (by omega)
  obtain ⟨⟨p0, e0, r0⟩, m0⟩ := h0
  obtain ⟨⟨p1, e1, r1⟩, m1⟩ := h1
  obtain ⟨⟨p2, e2, r2⟩, m2⟩ := h2
  obtain ⟨⟨p3, e3, r3⟩, m3⟩ := h3
  unfold Mem.canRead
  simp only [Mem.allPerm, Mem.allMetaReadable, e0, e1, e2, e3, r0, r1, r2, r3, m0, m1, m2, m3,
    Bool.and_self, Option.getD]
  try rfl

theorem rw4 {m : Memory} {a : BitVec 64} (h : RwN m a 4) : m.canWrite a 4 = true := canWrite_rw h

/-- `ldp w_d1, w_d2, [x_n, #off]`. -/
theorem stepLdpW (pcv : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 32)
    (hdec : decode (word o) = some (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (S b).regs.read n + off = ea)
    (hr1 : ∀ b, (S b).mem.canRead ea 4 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 4#64) 4 = true)
    (hv1 : ∀ b, (S b).mem.read32 ea = v1 b) (hv2 : ∀ b, (S b).mem.read32 (ea + 4#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 ((v1 b).zeroExtend 64)).write d2 ((v2 b).zeroExtend 64),
      pc := pcv + 4#64 }) Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  have hrd : ∀ b, (S b).readReg64 (.gpr n) = (S b).regs.read n := by
    intro b; simp [CpuState.readReg64, hn]
  have hev : ∀ b, evalAddrMode (S b) (.Offset (.gpr n) off) = (ea, none) := by
    intro b; simp only [evalAddrMode, hrd b, hea b]
  have hal : ∀ b, checkAddrSPAligned (S b) (.Offset (.gpr n) off) = true := fun _ => rfl
  have z : ∀ x : BitVec 32, ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 :=
    fun x => by rw [tr_zx]
  refine step pcv o _ [.memRead ea 4, .memRead (ea + 4#64) 4]
    (fun b s => { s with
      regs := (s.regs.write d1 ((v1 b).zeroExtend 64)).write d2 ((v2 b).zeroExtend 64),
      pc := pcv + 4#64 }) hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_)
    (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, hr1 b, hr2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, Mem.readSized, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc b, z]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hev b, pairMemWidth, MemWidth.bytes, hr1 b, hr2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp w_r1, w_r2, [x_n, #off]`. -/
theorem stepStpW (pcv : BitVec 64) (o : Nat) (r1 r2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 32)
    (hdec : decode (word o) = some (.stp .W32 (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)))
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (S b).regs.read n + off = ea)
    (hr1 : ∀ b, RwN (S b).mem ea 4) (hr2 : ∀ b, RwN (S b).mem (ea + 4#64) 4)
    (hv1 : ∀ b, ((S b).regs.read r1).truncate 32 = v1 b)
    (hv2 : ∀ b, ((S b).regs.read r2).truncate 32 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write32 ea (v1 b)).write32 (ea + 4#64) (v2 b), pc := pcv + 4#64 }) Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) : Reach k s₀ S Q := by
  have hrd : ∀ b, (S b).readReg64 (.gpr n) = (S b).regs.read n := by
    intro b; simp [CpuState.readReg64, hn]
  have hev : ∀ b, evalAddrMode (S b) (.Offset (.gpr n) off) = (ea, none) := by
    intro b; simp only [evalAddrMode, hrd b, hea b]
  have hal : ∀ b, checkAddrSPAligned (S b) (.Offset (.gpr n) off) = true := fun _ => rfl
  have r1v : ∀ b, (S b).readReg64 (.gpr r1) = (S b).regs.read r1 := by
    intro b; simp [CpuState.readReg64, h1]
  have r2v : ∀ b, (S b).readReg64 (.gpr r2) = (S b).regs.read r2 := by
    intro b; simp [CpuState.readReg64, h2]
  refine step pcv o _ [.memWrite ea 4, .memWrite (ea + 4#64) 4]
    (fun b s => { s with
      mem := (s.mem.write32 ea (v1 b)).write32 (ea + 4#64) (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, rw4 (hr1 b), rw4 (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, r1v b, r2v b,
      hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hev b, pairMemWidth, MemWidth.bytes, rw4 (hr1 b), rw4 (hr2 b), Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Blocks that never touch `x8` -/

def noX8 : Instr → Bool
  | .addSubShift _ _ _ (.gpr n) (.gpr m) _ _ => n != 8#5 && m != 8#5
  | .logicalShift _ _ _ (.gpr n) (.gpr m) _ _ => n != 8#5 && m != 8#5
  | .extr _ _ (.gpr n) _ _ => n != 8#5
  | .moveWide _ _ _ _ _ => true
  | _ => false

theorem alu_upd8 (i : Instr) (hw : wok i = true) (h8 : noX8 i = true) (hd : wd i ≠ 8#5)
    (f : BitVec 5 → BitVec 32) (v : BitVec 32) : alu i (upd f 8#5 v) = upd (alu i f) 8#5 v := by
  rcases wok_inv i hw with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩
  all_goals
    simp only [noX8, Bool.and_eq_true, bne_iff_ne, ne_eq, wd] at h8 hd
    funext j
    simp only [alu, upd]
    (repeat' split) <;> simp_all

theorem fold_upd8 (is : List Instr) (hw : is.all wok = true) (h8 : is.all noX8 = true)
    (hd : is.all (fun i => wd i != 8#5) = true) (f : BitVec 5 → BitVec 32) (v : BitVec 32) :
    is.foldl (fun f i => alu i f) (upd f 8#5 v) = upd (is.foldl (fun f i => alu i f) f) 8#5 v := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw h8 hd
    rw [List.foldl_cons, List.foldl_cons, alu_upd8 i hw.1 h8.1 (by simpa using hd.1)]
    exact ih hw.2 h8.2 hd.2 _

theorem vec_upd8 (f : BitVec 5 → BitVec 32) (v : BitVec 32) : vec (upd f 8#5 v) = vec f := by
  simp [vec, upd]

/-! ## The carry of `cmp x8, #18` -/

theorem carry18 (x : BitVec 64) :
    (AddWithCarry64 x (~~~(18#64)) true).2.c = decide (18 ≤ x.toNat) := by
  show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(18#64)).zeroExtend 65 + x.zeroExtend 65)).msb) = _
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(18#64)).zeroExtend 65 + x.zeroExtend 65)).toNat = x.toNat + (2 ^ 64 - 18) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  rw [BitVec.msb_eq_decide, e]
  have := x.isLt
  refine decide_eq_decide.mpr ?_
  omega

/-! ## Reading a word of bytes -/

theorem rb_get (m : Memory) (a : BitVec 64) (n j : Nat) (h : j < n) :
    (readBytes m a n)[j]! = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold readBytes
  rw [getElem!_pos _ j (by simpa using h)]
  simp

theorem leWord_rb (m : Memory) (a : BitVec 64) (n i : Nat) (h : 4 * i + 3 < n) :
    leWord (readBytes m a n) i = m.read32 (a + BitVec.ofNat 64 (4 * i)) := by
  unfold leWord Mem.read32
  rw [rb_get _ _ _ _ h, rb_get _ _ _ _ (by omega), rb_get _ _ _ _ (by omega),
    rb_get _ _ _ _ (by omega)]
  have e : ∀ c : Nat, a + BitVec.ofNat 64 (4 * i + c) = a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c :=
    fun c => by rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e 3, e 2, e 1]
  simp only [BitVec.add_zero]
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 3#64) = b3
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 2#64) = b2
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 1#64) = b1
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i)) = b0
  show b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | omega
    | congr 1; omega

theorem ser_word (m : Memory) (a : BitVec 64) :
    (List.range 4).map (fun i => (m.read32 a).extractLsb' (8 * i) 8)
      = [m.read8 a, m.read8 (a + 1#64), m.read8 (a + 2#64), m.read8 (a + 3#64)] := by
  have e : m.read32 a = m.read8 (a + 3#64) ++ m.read8 (a + 2#64) ++ m.read8 (a + 1#64) ++ m.read8 a := by
    unfold Mem.read32
    simp only [BitVec.add_zero]
  rw [e]
  generalize m.read8 a = b0
  generalize m.read8 (a + 1#64) = b1
  generalize m.read8 (a + 2#64) = b2
  generalize m.read8 (a + 3#64) = b3
  show [_, _, _, _] = _
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat' split
    all_goals first
      | omega
      | congr 1; omega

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


theorem returnSites_hchacha : returnSites hchachaAddr = [0x10048d0#64, 0x10049a0#64] := by
  decide +kernel

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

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

def segOk (is : List Instr) : Bool := is.all (fun i => decide ((wd i).toNat ≤ 24) && wd i != 8#5)

theorem keep_far {is : List Instr} {E T : State} (K : Keep is E T) (h : segOk is = true)
    (j : BitVec 5) (hj : 24 < j.toNat ∨ j = 8#5) : T.regs.read j = E.regs.read j := by
  refine K.other j (fun i hi e => ?_)
  have := List.all_eq_true.mp h i hi
  rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
  rcases hj with hj | hj
  · rw [e] at this; omega
  · exact this.2 (e.trans hj)

/-- What the whole run keeps of the entry state `E`, with memory `m` and stack pointer `sp`. -/
structure Keeps (E T : State) (m : Memory) (sp : BitVec 64) : Prop where
  mem : T.mem = m
  sp : T.sp = sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  regs : ∀ j : BitVec 5, 24 < j.toNat → T.regs.read j = E.regs.read j

theorem Keeps.blk {E T U : State} {m : Memory} {sp : BitVec 64} {is : List Instr}
    (h : Keeps E T m sp) (K : Keep is T U) (hs : segOk is = true) : Keeps E U m sp :=
  ⟨K.mem.trans h.mem, K.sp.trans h.sp, K.vregs.trans h.vregs, K.status.trans h.status,
    K.tp.trans h.tp, K.fpsr.trans h.fpsr, K.dit.trans h.dit, K.excl.trans h.excl, K.os.trans h.os,
    fun j hj => (keep_far K hs j (Or.inl (by omega))).trans (h.regs j hj)⟩

theorem far_write (rf : RegFile) (i : BitVec 5) (v : BitVec 64) (j : BitVec 5) (hj : 24 < j.toNat)
    (hi : i.toNat ≤ 24) : (rf.write i v).read j = rf.read j := by
  rw [read_write, if_neg (by rintro rfl; omega)]

def st0 (m : Memory) (key nonce : BitVec 64) : List (BitVec 32) :=
  constants ++ leWords (readBytes m key 32) 8 ++ leWords (readBytes m nonce 16) 4

def iter (n : Nat) (st : List (BitVec 32)) : List (BitVec 32) :=
  (List.range n).foldl (fun st _ => innerBlock st) st

theorem iter_succ (n : Nat) (st : List (BitVec 32)) : iter (n + 1) st = innerBlock (iter n st) := by
  simp [iter, List.range_succ]

/-- The state at the loop head after `n` double rounds. -/
structure Head (E T : State) (m : Memory) (sp out key nonce : BitVec 64) (n : Nat) : Prop where
  k : Keeps E T m sp
  pc : T.pc = 0x1004a60#64
  x0 : T.regs.read 0#5 = out
  x8 : T.regs.read 8#5 = BitVec.ofNat 64 (2 * n) - 2#64
  vec : vec (view T.regs) = iter n (st0 E.mem key nonce)

/-- The state after the last double round. -/
structure Fin10 (E T : State) (m : Memory) (sp out key nonce : BitVec 64) : Prop where
  k : Keeps E T m sp
  pc : T.pc = 0x1004bec#64
  x0 : T.regs.read 0#5 = out
  vec : vec (view T.regs) = iter 10 (st0 E.mem key nonce)

theorem dec_of {o : Nat} {is : List Instr}
    (h : (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some) :
    ∀ n (hn : n < is.length), decode (word (o + 4 * n)) = some is[n] := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

theorem hloop (E : Bool → State) (m : Bool → Memory) (sp out key nonce : BitVec 64)
    (hra : ∀ pc : BitVec 64, 0x1004a18 ≤ pc.toNat → pc.toNat ≤ 0x1004c08 → ∀ b, pc ≠ (E b).regs.read 30)
    (hg : ∀ T : Bool → State, (∀ b, Keeps (E b) (T b) (m b) sp) → Good T)
    (hQ : ∀ T, (∀ b, Fin10 (E b) (T b) (m b) sp out key nonce) → Reach k E T Q) :
    ∀ d n (S : Bool → State), d + n = 10 → 0 < d →
      (∀ b, Head (E b) (S b) (m b) sp out key nonce n) → Reach k E S Q := by
  intro d
  induction d with
  | zero => intro n S _ h; omega
  | succ d ih =>
    intro n S hdn _ hS
    have hsegr : ∀ (pc : BitVec 64) (len : Nat), 0x1004a18 ≤ pc.toNat → pc.toNat + 4 * len ≤ 0x1004c08 →
        ∀ b j, j < len → pc + BitVec.ofNat 64 (4 * j) ≠ (E b).regs.read 30 := by
      intro pc len h1 h2 b j hj
      have e := toNat_add_of pc (4 * j) (by omega)
      exact hra _ (by omega) (by omega) b
    -- seg1
    refine stepBlk seg1 (by decide) 0x1004a60#64 0x3a60 (dec_of (by decide +kernel)) rfl
      (by decide) (by decide) (hg S (fun b => (hS b).k)) (fun b => (hS b).pc)
      (hsegr _ _ (by decide) (by decide)) ?_
    obtain ⟨T1, hT1⟩ : ∃ T1 : Bool → State, T1 = fun b => blk seg1 (S b) := ⟨_, rfl⟩
    rw [← hT1]
    have K1 : ∀ b, Keep seg1 (S b) (T1 b) := fun b => by rw [hT1]; exact blk_keep _ (by decide) _
    have k1 : ∀ b, Keeps (E b) (T1 b) (m b) sp := fun b => (hS b).k.blk (K1 b) (by decide)
    have p1 : ∀ b, (T1 b).pc = 0x1004a8c#64 := fun b => by rw [(K1 b).pc, (hS b).pc]; rfl
    -- add x8, x8, #2
    obtain ⟨T2, hT2⟩ : ∃ T2 : Bool → State, T2 = fun b => { T1 b with
        regs := (T1 b).regs.write 8#5 (BitVec.ofNat 64 (2 * n)), pc := 0x1004a90#64 } := ⟨_, rfl⟩
    have x8_1 : ∀ b, (T1 b).regs.read 8#5 = BitVec.ofNat 64 (2 * n) - 2#64 := fun b => by
      rw [keep_far (K1 b) (by decide) 8#5 (Or.inr rfl)]; exact (hS b).x8
    refine stepI 0x1004a8c#64 0x3a8c (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 2#12 false) T2
      (by decide +kernel) (hg T1 k1) p1 (hra _ (by decide) (by decide)) (fun b => ?_) ?_
    · have hr : (T1 b).readReg .W64 (.gpr 8#5) = BitVec.ofNat 64 (2 * n) - 2#64 := x8_1 b
      rw [hT2]
      simp only [execInstPure, execAddSubImm, hr, evalAddSub, CpuState.writeReg,
        CpuState.writeReg64, CpuState.advancePC, Bool.false_eq_true, if_false]
      have ad : (AddWithCarry64 (BitVec.ofNat 64 (2 * n) - 2#64) (2#64) false).1
          = BitVec.ofNat 64 (2 * n) := by
        have : ∀ x : BitVec 64, (AddWithCarry64 (x - 2#64) (2#64) false).1 = x := fun x => by
          unfold AddWithCarry64
          apply BitVec.eq_of_toNat_eq
          simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := x.isLt
          omega
        exact this _
      rw [show BitVec.zeroExtend 64 (2#12) = (2#64) from rfl, ad, p1 b]
      rfl
    have k2 : ∀ b, Keeps (E b) (T2 b) (m b) sp := fun b => by
      rw [hT2]
      exact ⟨(k1 b).mem, (k1 b).sp, (k1 b).vregs, (k1 b).status, (k1 b).tp, (k1 b).fpsr, (k1 b).dit,
        (k1 b).excl, (k1 b).os,
        fun j hj => (far_write _ _ _ _ hj (by decide)).trans ((k1 b).regs j hj)⟩
    have p2 : ∀ b, (T2 b).pc = 0x1004a90#64 := fun b => by rw [hT2]
    -- seg2
    refine stepBlk seg2 (by decide) 0x1004a90#64 0x3a90 (dec_of (by decide +kernel)) rfl
      (by decide) (by decide) (hg T2 k2) p2 (hsegr _ _ (by decide) (by decide)) ?_
    obtain ⟨T3, hT3⟩ : ∃ T3 : Bool → State, T3 = fun b => blk seg2 (T2 b) := ⟨_, rfl⟩
    rw [← hT3]
    have K3 : ∀ b, Keep seg2 (T2 b) (T3 b) := fun b => by rw [hT3]; exact blk_keep _ (by decide) _
    have k3 : ∀ b, Keeps (E b) (T3 b) (m b) sp := fun b => (k2 b).blk (K3 b) (by decide)
    have p3 : ∀ b, (T3 b).pc = 0x1004ac8#64 := fun b => by rw [(K3 b).pc, p2 b]; rfl
    have x8_3 : ∀ b, (T3 b).regs.read 8#5 = BitVec.ofNat 64 (2 * n) := fun b => by
      rw [keep_far (K3 b) (by decide) 8#5 (Or.inr rfl), hT2]
      show ((T1 b).regs.write 8#5 _).read 8#5 = _
      rw [read_write, if_pos rfl]
    -- cmp x8, #18
    obtain ⟨T4, hT4⟩ : ∃ T4 : Bool → State, T4 = fun b => { T3 b with
        pstate := (AddWithCarry64 (BitVec.ofNat 64 (2 * n)) (~~~(18#64)) true).2,
        pc := 0x1004acc#64 } := ⟨_, rfl⟩
    refine stepI 0x1004ac8#64 0x3ac8 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 18#12 false) T4
      (by decide +kernel) (hg T3 k3) p3 (hra _ (by decide) (by decide)) (fun b => ?_) ?_
    · have hr : (T3 b).readReg .W64 (.gpr 8#5) = BitVec.ofNat 64 (2 * n) := x8_3 b
      rw [hT4]
      simp only [execInstPure, execAddSubImm, hr, evalAddSub, CpuState.writeReg,
        CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, Bool.false_eq_true, if_false,
        if_true]
      rw [show BitVec.zeroExtend 64 (18#12) = (18#64) from rfl, p3 b]
      rfl
    have k4 : ∀ b, Keeps (E b) (T4 b) (m b) sp := fun b => by
      rw [hT4]
      exact ⟨(k3 b).mem, (k3 b).sp, (k3 b).vregs, (k3 b).status, (k3 b).tp, (k3 b).fpsr, (k3 b).dit,
        (k3 b).excl, (k3 b).os, (k3 b).regs⟩
    have p4 : ∀ b, (T4 b).pc = 0x1004acc#64 := fun b => by rw [hT4]
    -- seg3
    refine stepBlk seg3 (by decide) 0x1004acc#64 0x3acc (dec_of (by decide +kernel)) rfl
      (by decide) (by decide) (hg T4 k4) p4 (hsegr _ _ (by decide) (by decide)) ?_
    obtain ⟨T5, hT5⟩ : ∃ T5 : Bool → State, T5 = fun b => blk seg3 (T4 b) := ⟨_, rfl⟩
    rw [← hT5]
    have K5 : ∀ b, Keep seg3 (T4 b) (T5 b) := fun b => by rw [hT5]; exact blk_keep _ (by decide) _
    have k5 : ∀ b, Keeps (E b) (T5 b) (m b) sp := fun b => (k4 b).blk (K5 b) (by decide)
    have p5 : ∀ b, (T5 b).pc = 0x1004be8#64 := fun b => by rw [(K5 b).pc, p4 b]; rfl
    have v5 : ∀ b, vec (view (T5 b).regs) = iter (n + 1) (st0 (E b).mem key nonce) := fun b => by
      have v4 : view (T4 b).regs = upd (seg2.foldl (fun f i => alu i f)
          (seg1.foldl (fun f i => alu i f) (view (S b).regs))) 8#5 ((BitVec.ofNat 64 (2 * n)).truncate 32) := by
        have e4 : (T4 b).regs = (T3 b).regs := by rw [hT4]
        have v2 : view (T2 b).regs = upd (view (T1 b).regs) 8#5 ((BitVec.ofNat 64 (2 * n)).truncate 32) := by
          rw [hT2]
          show view ((T1 b).regs.write 8#5 _) = _
          funext j
          unfold view upd
          rw [read_write]
          split <;> rfl
        rw [e4, (K3 b).view, v2, (K1 b).view,
          fold_upd8 seg2 (by decide) (by decide) (by decide)]
      rw [(K5 b).view, v4, fold_upd8 seg3 (by decide) (by decide) (by decide), vec_upd8,
        ← List.foldl_append, ← List.foldl_append]
      rw [show seg1 ++ (seg2 ++ seg3) = body from by simp [body], body_eq, (hS b).vec, iter_succ]
    have x8_5 : ∀ b, (T5 b).regs.read 8#5 = BitVec.ofNat 64 (2 * n) := fun b => by
      rw [keep_far (K5 b) (by decide) 8#5 (Or.inr rfl), hT4]; exact x8_3 b
    have x0_5 : ∀ b, (T5 b).regs.read 0#5 = out := fun b => by
      have o : ∀ is : List Instr, is.all (fun i => wd i != 0#5) = true → ∀ i ∈ is, wd i ≠ 0#5 :=
        fun is h i hi => by simpa using List.all_eq_true.mp h i hi
      rw [(K5 b).other _ (o _ (by decide)), hT4]
      show (T3 b).regs.read 0#5 = _
      rw [(K3 b).other _ (o _ (by decide)), hT2]
      show ((T1 b).regs.write 8#5 _).read 0#5 = _
      rw [read_write, if_neg (by decide), (K1 b).other _ (o _ (by decide))]
      exact (hS b).x0
    have hc : ∀ b, (T5 b).pstate.c = decide (18 ≤ 2 * n) := fun b => by
      rw [(K5 b).pstate, hT4]
      show (AddWithCarry64 (BitVec.ofNat 64 (2 * n)) (~~~(18#64)) true).2.c = _
      rw [carry18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    -- b.cc
    by_cases hd : d = 0
    · obtain ⟨T6, hT6⟩ : ∃ T6 : Bool → State, T6 = fun b => { T5 b with pc := 0x1004bec#64 } := ⟨_, rfl⟩
      refine stepI 0x1004be8#64 0x3be8 (.bCond .CC 0xfffffffffffffe78#64) T6 (by decide +kernel)
        (hg T5 k5) p5 (hra _ (by decide) (by decide)) (fun b => ?_) ?_
      · have h : ConditionHolds .CC (T5 b).pstate = false := by
          show (!(T5 b).pstate.c) = false
          rw [hc b]; simp; omega
        rw [hT6]
        simp only [execInstPure, h, Bool.false_eq_true, if_false, CpuState.advancePC, p5 b]
        rfl
      have hn : n + 1 = 10 := by omega
      refine hQ T6 (fun b => ?_)
      refine ⟨?_, by rw [hT6], by rw [hT6]; exact x0_5 b, by rw [hT6, ← hn]; exact v5 b⟩
      rw [hT6]
      exact ⟨(k5 b).mem, (k5 b).sp, (k5 b).vregs, (k5 b).status, (k5 b).tp, (k5 b).fpsr, (k5 b).dit,
        (k5 b).excl, (k5 b).os, (k5 b).regs⟩
    · obtain ⟨T6, hT6⟩ : ∃ T6 : Bool → State, T6 = fun b => { T5 b with pc := 0x1004a60#64 } := ⟨_, rfl⟩
      refine stepI 0x1004be8#64 0x3be8 (.bCond .CC 0xfffffffffffffe78#64) T6 (by decide +kernel)
        (hg T5 k5) p5 (hra _ (by decide) (by decide)) (fun b => ?_) ?_
      · have h : ConditionHolds .CC (T5 b).pstate = true := by
          show (!(T5 b).pstate.c) = true
          rw [hc b]; simp; omega
        rw [hT6]
        simp only [execInstPure, h, if_true, CpuState.setPC, p5 b]
        rfl
      refine ih (n + 1) T6 (by omega) (by omega) (fun b => ?_)
      refine ⟨?_, by rw [hT6], by rw [hT6]; exact x0_5 b, ?_, by rw [hT6]; exact v5 b⟩
      · rw [hT6]
        exact ⟨(k5 b).mem, (k5 b).sp, (k5 b).vregs, (k5 b).status, (k5 b).tp, (k5 b).fpsr, (k5 b).dit,
          (k5 b).excl, (k5 b).os, (k5 b).regs⟩
      · rw [hT6]
        show (T5 b).regs.read 8#5 = _
        rw [x8_5 b, show 2 * (n + 1) = 2 * n + 2 from by omega, BitVec.ofNat_add]
        exact (BitVec.add_sub_cancel _ _).symm

end Q772
end

section
open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

theorem rb32 (m : Memory) (a : BitVec 64) :
    readBytes m a 32 = serialize ((List.range 8).map fun j => m.read32 (a + BitVec.ofNat 64 (4 * j))) := by
  unfold serialize
  rw [List.flatMap_map]
  simp only [ser_word]
  simp [readBytes, List.range_succ, BitVec.add_assoc]

theorem proEval (f : BitVec 5 → BitVec 32) : vec (pro.foldl (fun f i => alu i f) f) =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32,
     f 13#5, f 9#5, f 10#5, f 15#5, f 11#5, f 16#5, f 12#5, f 14#5, f 3#5, f 4#5, f 5#5, f 18#5] := by
  simp (config := { decide := true }) only [pro, List.foldl_cons, List.foldl_nil, alu, upd, vec, if_true, if_false]
  rfl

theorem leWords8 (m : Memory) (a : BitVec 64) : leWords (readBytes m a 32) 8 =
    (List.range 8).map fun j => m.read32 (a + BitVec.ofNat 64 (4 * j)) := by
  unfold leWords
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact leWord_rb _ _ _ _ (by omega)

theorem leWords4 (m : Memory) (a : BitVec 64) : leWords (readBytes m a 16) 4 =
    (List.range 4).map fun j => m.read32 (a + BitVec.ofNat 64 (4 * j)) := by
  unfold leWords
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact leWord_rb _ _ _ _ (by omega)

theorem hchachaOk (k : State → State) : HChachaOk (kernelProgram k) := by
  unfold HChachaOk
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hsp1, hra1, ⟨hpre1, -⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, -⟩⟩ := h2
  obtain ⟨E, hE⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hE]; rfl
  have E2 : E true = s2 := by rw [hE]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hiE : ∀ b, ImageLoaded (E b) := @both (fun s => ImageLoaded s) hi1 hi2
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hrun : ∀ b, (E b).status = .Running := @both (fun s => s.status = .Running) hrun1 hrun2
  have hdit : ∀ b, (E b).dit = true := @both (fun s => s.dit = true) hdit1 hdit2
  obtain ⟨SP, hSPd⟩ : ∃ SP, SP = s1.sp := ⟨_, rfl⟩
  have hsp : ∀ b, (E b).sp = SP :=
    @both (fun s => s.sp = SP) hSPd.symm (by rw [hSPd]; exact hlow.2.2.2.2.2.2.2.1.symm)
  have hpc : ∀ b, (E b).pc = 0x1004a18#64 :=
    @both (fun s => s.pc = 0x1004a18#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (hShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (hShape p) s) hpre1 hpre2
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = s1.regs.read 30 :=
    @both (fun s => s.regs.read 30 = s1.regs.read 30) rfl h30
  have hraNe : ∀ pc : BitVec 64, 0x1004a18 ≤ pc.toNat → pc.toNat ≤ 0x1004c08 →
      ∀ b, pc ≠ (E b).regs.read 30 := by
    intro pc a c b e
    rw [hra b] at e
    rw [returnSites_hchacha] at hra1
    rcases List.mem_cons.mp hra1 with h | h
    · rw [e, h] at a
      exact absurd a (by decide)
    · rw [e, List.mem_singleton.mp h] at a
      exact absurd a (by decide)
  -- the entry facts
  have x0 : ∀ b, (E b).regs.read 0#5 = p.arg.out := fun b =>
    (pre b).1.1 0 (by simp [hShape]) (by omega)
  have x1 : ∀ b, (E b).regs.read 1#5 = p.arg.key := fun b =>
    (pre b).1.1 1 (by simp [hShape]) (by omega)
  have x2 : ∀ b, (E b).regs.read 2#5 = p.arg.nonce := fun b =>
    (pre b).1.1 2 (by simp [hShape]) (by omega)
  have bnd : ∀ x ∈ (hShape p).ins ++ (hShape p).outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    exact h
  have mk : (p.arg.key, 32) ∈ (hShape p).ins := by simp [hShape]
  have mn : (p.arg.nonce, 16) ∈ (hShape p).ins := by simp [hShape]
  have mo : (p.arg.out, 32) ∈ (hShape p).outs := by simp [hShape]
  have inb : ∀ (a : BitVec 64) (n j : Nat), a.toNat + n ≤ 2 ^ 64 → j < n →
      InBuf (a, n) (a + BitVec.ofNat 64 j) := by
    intro a n j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + n
    have := a.isLt
    rw [toNat_add_of a j (by omega)]
    omega
  have bk := (bnd _ (List.mem_append_left _ mk)).2
  have bn := (bnd _ (List.mem_append_left _ mn)).2
  have bo := (bnd _ (List.mem_append_right _ mo)).2
  have hrd : ∀ b, ∀ x ∈ (hShape p).ins, ∀ a, InBuf x a → IsReadable (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hrwo : ∀ b a, InBuf (p.arg.out, 32) a → IsRw (E b).mem a := fun b a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h _ mo a ha
  have hnstk : ∀ x ∈ (hShape p).ins ++ (hShape p).outs, ∀ a, InBuf x a → ¬ stackBelow p.stackLo SP a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hgot : ∀ a, InBuf (p.arg.out, 32) a → ¬ InGot a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    exact fun a ha hg => h _ mo a ha (Q794.got_frozen a hg)
  have hneed : p.stackLo.toNat + 256 ≤ SP.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre false
    have h1 := h.1; rw [hsp] at h1; exact h1
  have hstk : ∀ b a, stackBelow p.stackLo SP a → IsRw (E b).mem a ∧ ¬ InImage a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
    have h2 := h.2.2; rw [hsp] at h2; exact h2
  obtain ⟨sp', hsp'⟩ : ∃ sp', sp' = SP + 0xffffffffffffffd0#64 := ⟨_, rfl⟩
  have spn : sp'.toNat = SP.toNat - 48 := by
    rw [hsp', BitVec.toNat_add, show (0xffffffffffffffd0#64).toNat = 18446744073709551568 from rfl]
    have := SP.isLt
    omega
  have stk : ∀ j, j < 48 → stackBelow p.stackLo SP (sp' + BitVec.ofNat 64 j) := by
    intro j hj
    have := SP.isLt
    unfold stackBelow
    rw [toNat_add_of sp' j (by omega), spn]
    omega
  have al0 : (SP &&& 15#64) = 0#64 := al16 SP (by rw [hSPd]; exact hsp1)
  have al1 : (sp' &&& 15#64) = 0#64 := by
    refine al16 sp' ?_
    have : SP.toNat % 16 = 0 := by rw [hSPd]; exact hsp1
    omega
  obtain ⟨A, hAd⟩ : ∃ A : BitVec 64 → Prop, A = fun x => stackBelow p.stackLo SP x ∨ InBuf (p.arg.out, 32) x :=
    ⟨_, rfl⟩
  have img : ∀ b (T : State), Wrote A (E b).mem T.mem → ImageLoaded T := by
    intro b T w
    refine imageLoaded_of (hiE b) w (fun x hx => ?_) (fun x hx => ?_)
    · rw [hAd] at hx
      rcases hx with h | h
      · exact fun g => (hstk b x h).2 (Q794.got_img x g)
      · exact hgot x h
    · rw [hAd] at hx
      rcases hx with h | h
      · exact (hstk b x h).1
      · exact hrwo b x h
  have good : ∀ T : Bool → State, (∀ b, Wrote A (E b).mem (T b).mem) → (∀ b, (T b).status = .Running) →
      (∀ b, (T b).dit = true) → Good T :=
    fun T w a c b => ⟨code_of_loaded (img b _ (w b)), a b, c b⟩
  have toA : ∀ {m m' : Memory}, Wrote (stackBelow p.stackLo SP) m m' → Wrote A m m' :=
    fun w => w.mono (fun x hx => by rw [hAd]; exact Or.inl hx)
  have outA : ∀ {m m' : Memory}, Wrote (InBuf (p.arg.out, 32)) m m' → Wrote A m m' :=
    fun w => w.mono (fun x hx => by rw [hAd]; exact Or.inr hx)
  -- the stack slots
  obtain ⟨at_, hat⟩ : ∃ f : Nat → BitVec 64, f = fun i => sp' + BitVec.ofNat 64 (8 * i) := ⟨_, rfl⟩
  have ins : ∀ i, i < 6 → InSet (stackBelow p.stackLo SP) (at_ i) 8 := by
    intro i hi j hj
    rw [hat]
    show stackBelow _ _ (sp' + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stk _ (by omega)
  have rwS : ∀ b i, i < 6 → RwN (E b).mem (at_ i) 8 :=
    fun b i hi j hj => (hstk b _ (ins i hi j hj)).1
  have a0 : sp' = at_ 0 := by rw [hat]; exact (BitVec.add_zero _).symm
  have a1 : sp' + 8#64 = at_ 1 := by rw [hat]
  have a2 : sp' + 16#64 = at_ 2 := by rw [hat]
  have a3 : sp' + 16#64 + 8#64 = at_ 3 := by rw [hat]; exact BitVec.add_assoc _ _ _
  have a4 : sp' + 32#64 = at_ 4 := by rw [hat]
  have a5 : sp' + 32#64 + 8#64 = at_ 5 := by rw [hat]; exact BitVec.add_assoc _ _ _
  have apS : ∀ i j, i ≠ j → i < 6 → j < 6 → Apart (at_ i) 8 (at_ j) 8 := by
    intro i j h hi hj
    rw [hat]
    exact apart_nat sp' (8 * i) 8 (8 * j) 8 (by omega) (by omega) (by omega)
  obtain ⟨M0, hM0⟩ : ∃ M0 : Bool → Memory, M0 = fun b =>
      ((E b).mem.write64 (at_ 0) ((E b).regs.read 24#5)).write64 (at_ 1) ((E b).regs.read 23#5) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b =>
      ((((M0 b).write64 (at_ 2) ((E b).regs.read 22#5)).write64 (at_ 3) ((E b).regs.read 21#5)).write64
        (at_ 4) ((E b).regs.read 20#5)).write64 (at_ 5) ((E b).regs.read 19#5) := ⟨_, rfl⟩
  have W0 : ∀ b, Wrote (stackBelow p.stackLo SP) (E b).mem (M0 b) := by
    intro b
    have w1 := Wrote.w64 ((E b).regs.read 24#5) (ins 0 (by omega)) (rwS b 0 (by omega))
    have w2 := Wrote.w64 (m := (E b).mem.write64 (at_ 0) ((E b).regs.read 24#5))
      ((E b).regs.read 23#5) (ins 1 (by omega)) (w1.rwN (rwS b 1 (by omega)))
    rw [hM0]; exact w1.trans w2
  have W1 : ∀ b, Wrote (stackBelow p.stackLo SP) (E b).mem (M1 b) := by
    intro b
    have step : ∀ (m : Memory) (i : Nat) (v : BitVec 64), i < 6 →
        Wrote (stackBelow p.stackLo SP) (E b).mem m →
        Wrote (stackBelow p.stackLo SP) (E b).mem (m.write64 (at_ i) v) :=
      fun m i v hi w => w.trans (Wrote.w64 v (ins i hi) (w.rwN (rwS b i hi)))
    rw [hM1]
    exact step _ 5 _ (by omega) (step _ 4 _ (by omega) (step _ 3 _ (by omega)
      (step _ 2 _ (by omega) (W0 b))))
  -- the key and nonce words
  have word : ∀ b (base : BitVec 64) (n j : Nat), (base, n) ∈ (hShape p).ins → base.toNat + n ≤ 2 ^ 64 →
      4 * j + 4 ≤ n → ∀ a, a = base + BitVec.ofNat 64 (4 * j) →
      (M0 b).canRead a 4 = true ∧ (M0 b).read32 a = (E b).mem.read32 (base + BitVec.ofNat 64 (4 * j)) := by
    intro b base n j hm hb hj a ha
    subst ha
    have inx : ∀ i, i < 4 → InBuf (base, n) (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inb _ _ _ hb (by omega)
    have ns : ∀ i, i < 4 → ¬ stackBelow p.stackLo SP (base + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 i) :=
      fun i hi => hnstk _ (List.mem_append_left _ hm) _ (inx i hi)
    refine ⟨canRead4 fun i hi => ?_, ?_⟩
    · exact readable_congr ((W0 b).perm _) ((W0 b).vm _) (hrd b _ hm _ (inx i hi))
    · exact read32_congr (P := fun x => ¬ stackBelow p.stackLo SP x) (fun x hx => (W0 b).rd x hx) _ ns
  have kw : ∀ b j, j < 8 → ∀ a, a = p.arg.key + BitVec.ofNat 64 (4 * j) →
      (M0 b).canRead a 4 = true ∧ (M0 b).read32 a = (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * j)) :=
    fun b j hj => word b _ 32 j mk bk (by omega)
  have nw : ∀ b j, j < 4 → ∀ a, a = p.arg.nonce + BitVec.ofNat 64 (4 * j) →
      (M0 b).canRead a 4 = true ∧ (M0 b).read32 a = (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * j)) :=
    fun b j hj => word b _ 16 j mn bn (by omega)
  have add4 : ∀ (x : BitVec 64) (c : Nat), x + BitVec.ofNat 64 c + 4#64 = x + BitVec.ofNat 64 (c + 4) :=
    fun x c => by rw [BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨kv, hkv⟩ : ∃ f : Bool → Nat → BitVec 64, f = fun b j =>
      ((E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * j))).zeroExtend 64 := ⟨_, rfl⟩
  obtain ⟨nv, hnv⟩ : ∃ f : Bool → Nat → BitVec 64, f = fun b j =>
      ((E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * j))).zeroExtend 64 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Bool → RegFile, R = fun b =>
      ((((((((((((E b).regs.write 13#5 (kv b 0)).write 9#5 (kv b 1)).write 10#5 (kv b 2)).write 15#5
        (kv b 3)).write 11#5 (kv b 4)).write 16#5 (kv b 5)).write 12#5 (kv b 6)).write 14#5
        (kv b 7)).write 3#5 (nv b 0)).write 4#5 (nv b 1)).write 5#5 (nv b 2)).write 18#5 (nv b 3) :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Bool → State, U = fun b =>
      { E b with regs := R b, mem := M0 b, sp := sp', pc := 0x1004a34#64 } := ⟨_, rfl⟩
  -- the run
  have main : Reach k E E (fun T => (∀ b, Fr (E b) (T b)) ∧
      (∀ b, Wrote A (E b).mem (T b).mem) ∧ (∀ b, (T b).pc = (E b).regs.read 30) ∧
      (∀ b, readBytes (T b).mem p.arg.out 32 =
        hchacha20 (readBytes (E b).mem p.arg.key 32) (readBytes (E b).mem p.arg.nonce 16))) := by
    have gE : Good E := good E (fun b => Wrote.refl _ _) hrun hdit
    have rap : ∀ pc : BitVec 64, 0x1004a18 ≤ pc.toNat → pc.toNat ≤ 0x1004c08 →
        ∀ b, pc ≠ (E b).regs.read 30 := hraNe
    refine stepStpPre 0x1004a18#64 0x3a18 (.gpr 24#5) (.gpr 23#5) 0xffffffffffffffd0#64 SP
      (fun b => (E b).regs.read 24#5) (fun b => (E b).regs.read 23#5) (by decide +kernel) rfl
      (by decide) (by decide) gE hpc (rap _ (by decide) (by decide)) hsp
      (fun b => by unfold CpuState.spAligned; rw [hsp b, al0]; rfl)
      (fun b => by rw [← hsp', a0]; exact rwS b 0 (by omega))
      (fun b => by rw [← hsp', a1]; exact rwS b 1 (by omega))
      (fun _ => rfl) (fun _ => rfl) ?_ (fun b _ => by rw [← hsp', spn, hsp b]; omega)
    obtain ⟨U0, hU0⟩ : ∃ U0 : Bool → State, U0 = fun b =>
        { E b with mem := M0 b, sp := sp', pc := 0x1004a1c#64 } := ⟨_, rfl⟩
    have e0 : (fun b => { E b with
        mem := ((E b).mem.write64 (SP + 0xffffffffffffffd0#64) ((E b).regs.read 24#5)).write64
          (SP + 0xffffffffffffffd0#64 + 8#64) ((E b).regs.read 23#5),
        sp := SP + 0xffffffffffffffd0#64, pc := 0x1004a18#64 + 4#64 }) = U0 := by
      funext b
      rw [hU0, hM0, ← hsp', a1, ← a0]
      rfl
    rw [e0]
    have g0 : Good U0 := good U0 (fun b => by rw [hU0]; exact toA (W0 b))
      (fun b => by rw [hU0]; exact hrun b) (fun b => by rw [hU0]; exact hdit b)
    have gm : ∀ (r : Bool → RegFile) (pc : BitVec 64),
        Good (fun b => { U0 b with regs := r b, pc := pc }) := fun r pc b => by
      have := g0 b
      exact this
    have U0m : ∀ b, (U0 b).mem = M0 b := fun b => by rw [hU0]
    have U0r : ∀ b, (U0 b).regs = (E b).regs := fun b => by rw [hU0]
    have U0p : ∀ b, (U0 b).pc = 0x1004a1c#64 := fun b => by rw [hU0]
    have r1 : ∀ b, (U0 b).regs.read 1#5 = p.arg.key := fun b => by rw [U0r]; exact x1 b
    have r2 : ∀ b, (U0 b).regs.read 2#5 = p.arg.nonce := fun b => by rw [U0r]; exact x2 b
    have cr : ∀ b j (_ : j < 8) (a), a = p.arg.key + BitVec.ofNat 64 (4 * j) → (U0 b).mem.canRead a 4 = true :=
      fun b j hj a ha => by rw [U0m]; exact (kw b j hj a ha).1
    have cv : ∀ b j (_ : j < 8) (a), a = p.arg.key + BitVec.ofNat 64 (4 * j) →
        (U0 b).mem.read32 a = (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * j)) :=
      fun b j hj a ha => by rw [U0m]; exact (kw b j hj a ha).2
    have dr : ∀ b j (_ : j < 4) (a), a = p.arg.nonce + BitVec.ofNat 64 (4 * j) → (U0 b).mem.canRead a 4 = true :=
      fun b j hj a ha => by rw [U0m]; exact (nw b j hj a ha).1
    have dv : ∀ b j (_ : j < 4) (a), a = p.arg.nonce + BitVec.ofNat 64 (4 * j) →
        (U0 b).mem.read32 a = (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * j)) :=
      fun b j hj a ha => by rw [U0m]; exact (nw b j hj a ha).2
    refine stepLdpW 0x1004a1c#64 0x3a1c 13#5 9#5 1#5 0#64 (p.arg.key + BitVec.ofNat 64 0)
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 0)))
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 1)))
      (by decide +kernel) g0 U0p (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by rw [r1])
      (fun b => cr b 0 (by omega) _ rfl) (fun b => cr b 1 (by omega) _ (add4 _ 0))
      (fun b => cv b 0 (by omega) _ rfl) (fun b => cv b 1 (by omega) _ (add4 _ 0)) ?_
    refine stepLdpW 0x1004a20#64 0x3a20 10#5 15#5 1#5 8#64 (p.arg.key + BitVec.ofNat 64 8)
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 2)))
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 3)))
      (by decide +kernel) (fun b => g0 b) (fun _ => rfl) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by show (U0 b).regs.read 1#5 + _ = _; rw [r1])
      (fun b => cr b 2 (by omega) _ rfl) (fun b => cr b 3 (by omega) _ (add4 _ 8))
      (fun b => cv b 2 (by omega) _ rfl) (fun b => cv b 3 (by omega) _ (add4 _ 8)) ?_
    refine stepLdpW 0x1004a24#64 0x3a24 11#5 16#5 1#5 16#64 (p.arg.key + BitVec.ofNat 64 16)
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 4)))
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 5)))
      (by decide +kernel) (fun b => g0 b) (fun _ => rfl) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by show (U0 b).regs.read 1#5 + _ = _; rw [r1])
      (fun b => cr b 4 (by omega) _ rfl) (fun b => cr b 5 (by omega) _ (add4 _ 16))
      (fun b => cv b 4 (by omega) _ rfl) (fun b => cv b 5 (by omega) _ (add4 _ 16)) ?_
    refine stepLdpW 0x1004a28#64 0x3a28 12#5 14#5 1#5 24#64 (p.arg.key + BitVec.ofNat 64 24)
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 6)))
      (fun b => (E b).mem.read32 (p.arg.key + BitVec.ofNat 64 (4 * 7)))
      (by decide +kernel) (fun b => g0 b) (fun _ => rfl) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by show (U0 b).regs.read 1#5 + _ = _; rw [r1])
      (fun b => cr b 6 (by omega) _ rfl) (fun b => cr b 7 (by omega) _ (add4 _ 24))
      (fun b => cv b 6 (by omega) _ rfl) (fun b => cv b 7 (by omega) _ (add4 _ 24)) ?_
    refine stepLdpW 0x1004a2c#64 0x3a2c 3#5 4#5 2#5 0#64 (p.arg.nonce + BitVec.ofNat 64 0)
      (fun b => (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * 0)))
      (fun b => (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * 1)))
      (by decide +kernel) (fun b => g0 b) (fun _ => rfl) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by show (U0 b).regs.read 2#5 + _ = _; rw [r2])
      (fun b => dr b 0 (by omega) _ rfl) (fun b => dr b 1 (by omega) _ (add4 _ 0))
      (fun b => dv b 0 (by omega) _ rfl) (fun b => dv b 1 (by omega) _ (add4 _ 0)) ?_
    refine stepLdpW 0x1004a30#64 0x3a30 5#5 18#5 2#5 8#64 (p.arg.nonce + BitVec.ofNat 64 8)
      (fun b => (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * 2)))
      (fun b => (E b).mem.read32 (p.arg.nonce + BitVec.ofNat 64 (4 * 3)))
      (by decide +kernel) (fun b => g0 b) (fun _ => rfl) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by show (U0 b).regs.read 2#5 + _ = _; rw [r2])
      (fun b => dr b 2 (by omega) _ rfl) (fun b => dr b 3 (by omega) _ (add4 _ 8))
      (fun b => dv b 2 (by omega) _ rfl) (fun b => dv b 3 (by omega) _ (add4 _ 8)) ?_
    have ff : ∀ (Q : (Bool → State) → Prop) (S : Bool → State), S = U → Reach k E U Q → Reach k E S Q :=
      fun _ _ e h => e ▸ h
    refine ff _ _ ?_ ?_
    · funext b
      rw [hU, hR, hkv, hnv, hU0]
      rfl
    -- constants
    have gU : Good U := good U (fun b => by rw [hU]; exact toA (W0 b))
      (fun b => by rw [hU]; exact hrun b) (fun b => by rw [hU]; exact hdit b)
    have hsegr : ∀ b j, j < pro.length → 0x1004a34#64 + BitVec.ofNat 64 (4 * j) ≠ (E b).regs.read 30 := by
      intro b j hj
      have hj' : j < 8 := hj
      have e := toNat_add_of 0x1004a34#64 (4 * j) (by show 0x1004a34 + 4 * j < 2 ^ 64; omega)
      refine rap _ ?_ ?_ b <;> rw [e]
      · show 0x1004a18 ≤ 0x1004a34 + 4 * j; omega
      · show 0x1004a34 + 4 * j ≤ 0x1004c08; omega
    refine stepBlk pro (by decide) 0x1004a34#64 0x3a34 (dec_of (by decide +kernel)) rfl
      (by decide) (by decide) gU (fun b => by rw [hU]) hsegr ?_
    obtain ⟨P, hP⟩ : ∃ P : Bool → State, P = fun b => blk pro (U b) := ⟨_, rfl⟩
    rw [← hP]
    have KP : ∀ b, Keep pro (U b) (P b) := fun b => by rw [hP]; exact blk_keep _ (by decide) _
    have RhiE : ∀ b (j : BitVec 5), 18 < j.toNat → (R b).read j = (E b).regs.read j := by
      intro b j hj
      rw [hR]
      simp only []
      repeat rw [hi_write _ _ _ _ hj (by decide)]
    have kP : ∀ b, Keeps (E b) (P b) (M0 b) sp' := fun b => by
      have k0 : Keeps (E b) (U b) (M0 b) sp' := by
        rw [hU]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => RhiE b j (by omega)⟩
      exact k0.blk (KP b) (by decide)
    have pP : ∀ b, (P b).pc = 0x1004a54#64 := fun b => by rw [(KP b).pc, hU]; rfl
    have gP : Good P := good P (fun b => by rw [(kP b).mem]; exact toA (W0 b))
      (fun b => (kP b).status.trans (hrun b)) (fun b => (kP b).dit.trans (hdit b))
    -- mov x8, #-2
    obtain ⟨V, hV⟩ : ∃ V : Bool → State, V = fun b => { P b with
        regs := (P b).regs.write 8#5 0xfffffffffffffffe#64, pc := 0x1004a58#64 } := ⟨_, rfl⟩
    refine stepI 0x1004a54#64 0x3a54 (.moveWide .W64 .MOVN (.gpr 8#5) 1#16 0) V
      (by decide +kernel) gP pP (rap _ (by decide) (by decide)) (fun b => ?_) ?_
    · rw [hV]
      simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
        CpuState.advancePC, pP b]
      rfl
    have kV : ∀ b, Keeps (E b) (V b) (M0 b) sp' := fun b => by
      rw [hV]
      exact ⟨(kP b).mem, (kP b).sp, (kP b).vregs, (kP b).status, (kP b).tp, (kP b).fpsr, (kP b).dit,
        (kP b).excl, (kP b).os,
        fun j hj => (far_write _ _ _ _ hj (by decide)).trans ((kP b).regs j hj)⟩
    have gV : Good V := good V (fun b => by rw [(kV b).mem]; exact toA (W0 b))
      (fun b => (kV b).status.trans (hrun b)) (fun b => (kV b).dit.trans (hdit b))
    have Vfar : ∀ b (j : BitVec 5), (j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5) →
        (V b).regs.read j = (E b).regs.read j := by
      intro b j hj
      have n8 : j ≠ 8#5 := by rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hp : ∀ i ∈ pro, wd i ≠ j := by
        have : pro.all (fun i => decide ((wd i).toNat < 19)) = true := by decide
        intro i hi e
        have h := List.all_eq_true.mp this i hi
        rw [decide_eq_true_eq, e] at h
        rcases hj with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
      rw [hV]
      show ((P b).regs.write 8#5 _).read j = _
      rw [read_write, if_neg n8, (KP b).other j hp, hU]
      exact RhiE b j (by rcases hj with rfl | rfl | rfl | rfl <;> decide)
    have spA : ∀ T : State, T.sp = sp' → T.spAligned = true := fun T h => by
      unfold CpuState.spAligned; rw [h, al1]; rfl
    -- stp x22, x21, [sp, #16]
    refine stepStp 0x1004a58#64 0x3a58 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 16#64) (sp' + 16#64)
      (fun b => (E b).regs.read 22#5) (fun b => (E b).regs.read 21#5) (by decide +kernel) rfl
      (by decide) (by decide) gV (fun b => by rw [hV]) (rap _ (by decide) (by decide))
      (fun b => spA _ (kV b).sp)
      (fun b => by show ((V b).sp + 16#64, none) = _; rw [(kV b).sp])
      (fun b => by rw [(kV b).mem, a2]; exact (W0 b).rwN (rwS b 2 (by omega)))
      (fun b => by rw [(kV b).mem, a3]; exact (W0 b).rwN (rwS b 3 (by omega)))
      (fun b => Vfar b 22#5 (by simp)) (fun b => Vfar b 21#5 (by simp)) ?_
    obtain ⟨M05, hM05⟩ : ∃ M : Bool → Memory, M = fun b =>
        ((M0 b).write64 (at_ 2) ((E b).regs.read 22#5)).write64 (at_ 3) ((E b).regs.read 21#5) := ⟨_, rfl⟩
    have W05 : ∀ b, Wrote (stackBelow p.stackLo SP) (E b).mem (M05 b) := by
      intro b
      have step : ∀ (m : Memory) (i : Nat) (v : BitVec 64), i < 6 →
          Wrote (stackBelow p.stackLo SP) (E b).mem m →
          Wrote (stackBelow p.stackLo SP) (E b).mem (m.write64 (at_ i) v) :=
        fun m i v hi w => w.trans (Wrote.w64 v (ins i hi) (w.rwN (rwS b i hi)))
      rw [hM05]
      exact step _ 3 _ (by omega) (step _ 2 _ (by omega) (W0 b))
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → State, V1 = fun b =>
        { V b with mem := M05 b, pc := 0x1004a5c#64 } := ⟨_, rfl⟩
    have e1 : (fun b => { V b with
        mem := ((V b).mem.write64 (sp' + 16#64) ((E b).regs.read 22#5)).write64
          (sp' + 16#64 + 8#64) ((E b).regs.read 21#5), pc := 0x1004a58#64 + 4#64 }) = V1 := by
      funext b
      rw [hV1, hM05, (kV b).mem, a3, a2]
      rfl
    rw [e1]
    have gV1 : Good V1 := good V1 (fun b => by rw [hV1]; exact toA (W05 b))
      (fun b => by rw [hV1]; exact (kV b).status.trans (hrun b))
      (fun b => by rw [hV1]; exact (kV b).dit.trans (hdit b))
    refine stepStp 0x1004a5c#64 0x3a5c (.gpr 20#5) (.gpr 19#5) (.Offset .sp 32#64) (sp' + 32#64)
      (fun b => (E b).regs.read 20#5) (fun b => (E b).regs.read 19#5) (by decide +kernel) rfl
      (by decide) (by decide) gV1 (fun b => by rw [hV1]) (rap _ (by decide) (by decide))
      (fun b => spA _ (by rw [hV1]; exact (kV b).sp))
      (fun b => by show ((V1 b).sp + 32#64, none) = _; rw [hV1]; show ((V b).sp + 32#64, none) = _; rw [(kV b).sp])
      (fun b => by rw [hV1, a4]; exact (W05 b).rwN (rwS b 4 (by omega)))
      (fun b => by rw [hV1, a5]; exact (W05 b).rwN (rwS b 5 (by omega)))
      (fun b => by rw [hV1]; exact Vfar b 20#5 (by simp)) (fun b => by rw [hV1]; exact Vfar b 19#5 (by simp)) ?_
    obtain ⟨H, hH⟩ : ∃ H : Bool → State, H = fun b => { V b with mem := M1 b, pc := 0x1004a60#64 } := ⟨_, rfl⟩
    have e2 : (fun b => { V1 b with
        mem := ((V1 b).mem.write64 (sp' + 32#64) ((E b).regs.read 20#5)).write64
          (sp' + 32#64 + 8#64) ((E b).regs.read 19#5), pc := 0x1004a5c#64 + 4#64 }) = H := by
      funext b
      rw [hH, hV1, hM1, a5, a4]
      simp only [hM05]
      rfl
    rw [e2]
    have HK : ∀ b, Keeps (E b) (H b) (M1 b) sp' := fun b => by
      rw [hH]
      exact ⟨rfl, (kV b).sp, (kV b).vregs, (kV b).status, (kV b).tp, (kV b).fpsr, (kV b).dit,
        (kV b).excl, (kV b).os, (kV b).regs⟩
    have head : ∀ b, Head (E b) (H b) (M1 b) sp' p.arg.out p.arg.key p.arg.nonce 0 := by
      intro b
      have p0 : ∀ i ∈ pro, wd i ≠ 0#5 := by
        have : pro.all (fun i => wd i != 0#5) = true := by decide
        exact fun i hi => by simpa using List.all_eq_true.mp this i hi
      refine ⟨HK b, by rw [hH], ?_, ?_, ?_⟩
      · rw [hH, hV]
        show ((P b).regs.write 8#5 _).read 0#5 = _
        rw [read_write, if_neg (by decide), (KP b).other _ p0, hU, hR]
        exact x0 b
      · rw [hH, hV]
        show ((P b).regs.write 8#5 _).read 8#5 = _
        rw [read_write, if_pos rfl]
        rfl
      · have vH : view (H b).regs = upd (view (P b).regs) 8#5 0xfffffffe#32 := by
          rw [hH, hV]
          funext j
          show view ((P b).regs.write 8#5 _) j = _
          unfold view upd
          rw [read_write]
          split <;> rfl
        rw [vH, vec_upd8, (KP b).view, proEval]
        show _ = st0 (E b).mem p.arg.key p.arg.nonce
        unfold st0
        rw [leWords8, leWords4]
        have vz : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
          have := x.isLt; omega
        have uR : ∀ (j : BitVec 5) (v : BitVec 64), (U b).regs.read j = v → view (U b).regs j = v.truncate 32 :=
          fun j v h => by unfold view; rw [h]
        have rr : (U b).regs = R b := by rw [hU]
        rw [uR 13#5 (kv b 0) (by rw [rr, hR]; rfl), uR 9#5 (kv b 1) (by rw [rr, hR]; rfl),
          uR 10#5 (kv b 2) (by rw [rr, hR]; rfl), uR 15#5 (kv b 3) (by rw [rr, hR]; rfl),
          uR 11#5 (kv b 4) (by rw [rr, hR]; rfl), uR 16#5 (kv b 5) (by rw [rr, hR]; rfl),
          uR 12#5 (kv b 6) (by rw [rr, hR]; rfl), uR 14#5 (kv b 7) (by rw [rr, hR]; rfl),
          uR 3#5 (nv b 0) (by rw [rr, hR]; rfl), uR 4#5 (nv b 1) (by rw [rr, hR]; rfl),
          uR 5#5 (nv b 2) (by rw [rr, hR]; rfl), uR 18#5 (nv b 3) (by rw [rr, hR]; rfl)]
        simp only [hkv, hnv, vz]
        rfl
    refine hloop E M1 sp' p.arg.out p.arg.key p.arg.nonce rap (fun T K => ?_) (fun F hF => ?_)
      10 0 H rfl (by omega) head
    · exact good T (fun b => by rw [(K b).mem]; exact toA (W1 b))
        (fun b => (K b).status.trans (hrun b)) (fun b => (K b).dit.trans (hdit b))
    -- the epilogue
    have oa : ∀ j, j < 8 → InSet (InBuf (p.arg.out, 32)) (p.arg.out + BitVec.ofNat 64 (4 * j)) 4 := by
      intro j hj i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inb _ _ _ bo (by omega)
    have sno : ∀ i j, i < 6 → j < 8 → ¬ InBuf (p.arg.out, 32) (at_ i + BitVec.ofNat 64 j) :=
      fun i j hi hj h => hnstk _ (List.mem_append_right _ mo) _ h (ins i hi j hj)
    have saved : ∀ b (m : Memory), Wrote (InBuf (p.arg.out, 32)) (M1 b) m → ∀ i, i < 6 →
        m.read64 (at_ i) = (M1 b).read64 (at_ i) ∧ RwN m (at_ i) 8 := by
      intro b m w i hi
      refine ⟨?_, w.rwN ((W1 b).rwN (rwS b i hi))⟩
      exact read64_congr (P := fun x => ¬ InBuf (p.arg.out, 32) x) (fun x hx => w.rd x hx) _
        (fun j hj => sno i j hi hj)
    have s0 : ∀ b, (M1 b).read64 (at_ 0) = (E b).regs.read 24#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 0 5 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 0 4 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 0 3 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 0 2 (by omega) (by omega) (by omega)), hM0]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 0 1 (by omega) (by omega) (by omega)), read64_write64_same]
    have s1' : ∀ b, (M1 b).read64 (at_ 1) = (E b).regs.read 23#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 1 5 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 1 4 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 1 3 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 1 2 (by omega) (by omega) (by omega)), hM0]
      simp only []
      rw [read64_write64_same]
    have s2' : ∀ b, (M1 b).read64 (at_ 2) = (E b).regs.read 22#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 2 5 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 2 4 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 2 3 (by omega) (by omega) (by omega)), read64_write64_same]
    have s3' : ∀ b, (M1 b).read64 (at_ 3) = (E b).regs.read 21#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 3 5 (by omega) (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (apS 3 4 (by omega) (by omega) (by omega)), read64_write64_same]
    have s4' : ∀ b, (M1 b).read64 (at_ 4) = (E b).regs.read 20#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_apart _ _ _ _ (apS 4 5 (by omega) (by omega) (by omega)), read64_write64_same]
    have s5' : ∀ b, (M1 b).read64 (at_ 5) = (E b).regs.read 19#5 := fun b => by
      rw [hM1]
      simp only []
      rw [read64_write64_same]
    obtain ⟨wv, hwv⟩ : ∃ f : Bool → BitVec 5 → BitVec 32, f = fun b j => view (F b).regs j := ⟨_, rfl⟩
    obtain ⟨O, hO⟩ : ∃ f : Nat → BitVec 64, f = fun j => p.arg.out + BitVec.ofNat 64 (4 * j) := ⟨_, rfl⟩
    have o0 : p.arg.out + 0#64 = O 0 := by rw [hO]
    have o1 : O 0 + 4#64 = O 1 := by rw [hO]; exact add4 _ 0
    have o2 : p.arg.out + 8#64 = O 2 := by rw [hO]
    have o3 : O 2 + 4#64 = O 3 := by rw [hO]; exact add4 _ 8
    have o4 : p.arg.out + 16#64 = O 4 := by rw [hO]
    have o5 : O 4 + 4#64 = O 5 := by rw [hO]; exact add4 _ 16
    have o6 : p.arg.out + 24#64 = O 6 := by rw [hO]
    have o7 : O 6 + 4#64 = O 7 := by rw [hO]; exact add4 _ 24
    have oin : ∀ j, j < 8 → InSet (InBuf (p.arg.out, 32)) (O j) 4 := fun j hj => by rw [hO]; exact oa j hj
    have rwO : ∀ b j, j < 8 → RwN (M1 b) (O j) 4 := fun b j hj =>
      (W1 b).rwN (fun i hi => hrwo b _ (oin j hj i hi))
    have wstep : ∀ b (m : Memory) (j : Nat) (v : BitVec 32), j < 8 →
        Wrote (InBuf (p.arg.out, 32)) (M1 b) m →
        Wrote (InBuf (p.arg.out, 32)) (M1 b) (m.write32 (O j) v) :=
      fun b m j v hj w => w.trans (Wrote.w32 v (oin j hj) (w.rwN (rwO b j hj)))
    obtain ⟨N1, hN1⟩ : ∃ N : Bool → Memory, N = fun b =>
        ((M1 b).write32 (O 0) (wv b 6#5)).write32 (O 1) (wv b 2#5) := ⟨_, rfl⟩
    obtain ⟨N2, hN2⟩ : ∃ N : Bool → Memory, N = fun b =>
        ((N1 b).write32 (O 2) (wv b 1#5)).write32 (O 3) (wv b 17#5) := ⟨_, rfl⟩
    obtain ⟨N3, hN3⟩ : ∃ N : Bool → Memory, N = fun b =>
        ((N2 b).write32 (O 4) (wv b 3#5)).write32 (O 5) (wv b 4#5) := ⟨_, rfl⟩
    obtain ⟨N4, hN4⟩ : ∃ N : Bool → Memory, N = fun b =>
        ((N3 b).write32 (O 6) (wv b 5#5)).write32 (O 7) (wv b 18#5) := ⟨_, rfl⟩
    have W10 : ∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (M1 b) := fun b => Wrote.refl _ _
    have V1w : ∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (N1 b) := fun b => by
      rw [hN1]; exact wstep b _ 1 _ (by omega) (wstep b _ 0 _ (by omega) (W10 b))
    have V2w : ∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (N2 b) := fun b => by
      rw [hN2]; exact wstep b _ 3 _ (by omega) (wstep b _ 2 _ (by omega) (V1w b))
    have V3w : ∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (N3 b) := fun b => by
      rw [hN3]; exact wstep b _ 5 _ (by omega) (wstep b _ 4 _ (by omega) (V2w b))
    have V4w : ∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (N4 b) := fun b => by
      rw [hN4]; exact wstep b _ 7 _ (by omega) (wstep b _ 6 _ (by omega) (V3w b))
    have full : ∀ b (m : Memory), Wrote (InBuf (p.arg.out, 32)) (M1 b) m → Wrote A (E b).mem m :=
      fun b m w => (toA (W1 b)).trans (outA w)
    -- the register file after each reload
    obtain ⟨G1, hG1⟩ : ∃ G : Bool → State, G = fun b => { F b with
        regs := ((F b).regs.write 20#5 ((E b).regs.read 20#5)).write 19#5 ((E b).regs.read 19#5),
        pc := 0x1004bf0#64 } := ⟨_, rfl⟩
    have gF : Good F := good F (fun b => by rw [(hF b).k.mem]; exact toA (W1 b))
      (fun b => (hF b).k.status.trans (hrun b)) (fun b => (hF b).k.dit.trans (hdit b))
    refine stepLdp 0x1004bec#64 0x3bec 20#5 19#5 (.Offset .sp 32#64) (at_ 4)
      (fun b => (E b).regs.read 20#5) (fun b => (E b).regs.read 19#5) (by decide +kernel) rfl
      (by decide) (by decide) rfl rfl gF (fun b => (hF b).pc) (rap _ (by decide) (by decide))
      (fun b => spA _ (hF b).k.sp)
      (fun b => by show ((F b).sp + 32#64, none) = _; rw [(hF b).k.sp, a4])
      (fun b => by rw [(hF b).k.mem]; exact (saved b _ (W10 b) 4 (by omega)).2)
      (fun b => by
        rw [(hF b).k.mem, show at_ 4 + 8#64 = at_ 5 from by rw [← a4, a5]]
        exact (saved b _ (W10 b) 5 (by omega)).2)
      (fun b => by rw [(hF b).k.mem]; exact s4' b)
      (fun b => by rw [(hF b).k.mem, show at_ 4 + 8#64 = at_ 5 from by rw [← a4, a5]]; exact s5' b) ?_
    show Reach k E _ _
    have eG1 : (fun b => { F b with
        regs := ((F b).regs.write 20#5 ((E b).regs.read 20#5)).write 19#5 ((E b).regs.read 19#5),
        pc := 0x1004bec#64 + 4#64 }) = G1 := by rw [hG1]; rfl
    rw [eG1]
    have G1m : ∀ b, (G1 b).mem = M1 b := fun b => by rw [hG1]; exact (hF b).k.mem
    have G1s : ∀ b, (G1 b).sp = sp' := fun b => by rw [hG1]; exact (hF b).k.sp
    have gG : ∀ (T : Bool → State), (∀ b, Wrote (InBuf (p.arg.out, 32)) (M1 b) (T b).mem) →
        (∀ b, (T b).status = (F b).status) → (∀ b, (T b).dit = (F b).dit) → Good T :=
      fun T w a c => good T (fun b => full b _ (w b)) (fun b => (a b).trans (gF b).2.1)
        (fun b => (c b).trans (gF b).2.2)
    have lowr : ∀ (rf : RegFile) (i j : BitVec 5) (v : BitVec 64), j ≠ i →
        (rf.write i v).read j = rf.read j := fun rf i j v h => by rw [read_write, if_neg h]
    have G1r : ∀ b (j : BitVec 5), j ≠ 19#5 → j ≠ 20#5 → (G1 b).regs.read j = (F b).regs.read j := by
      intro b j h19 h20
      rw [hG1]
      show (((F b).regs.write 20#5 _).write 19#5 _).read j = _
      rw [lowr _ _ _ _ h19, lowr _ _ _ _ h20]
    have vals : ∀ b (j : BitVec 5), ((F b).regs.read j).truncate 32 = wv b j := fun b j => by rw [hwv]; rfl
    -- stp w6, w2, [x0]
    refine stepStpW 0x1004bf0#64 0x3bf0 6#5 2#5 0#5 0#64 (O 0) (fun b => wv b 6#5) (fun b => wv b 2#5)
      (by decide +kernel) (gG G1 (fun b => by rw [G1m]; exact W10 b) (fun b => by rw [hG1]) (fun b => by rw [hG1]))
      (fun b => by rw [hG1]) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by rw [G1r b _ (by decide) (by decide), (hF b).x0, o0])
      (fun b => by rw [G1m]; exact rwO b 0 (by omega))
      (fun b => by rw [G1m, o1]; exact rwO b 1 (by omega))
      (fun b => by rw [G1r b _ (by decide) (by decide)]; exact vals b _)
      (fun b => by rw [G1r b _ (by decide) (by decide)]; exact vals b _) ?_
    obtain ⟨G2, hG2⟩ : ∃ G : Bool → State, G = fun b => { G1 b with mem := N1 b, pc := 0x1004bf4#64 } := ⟨_, rfl⟩
    have eG2 : (fun b => { G1 b with
        mem := ((G1 b).mem.write32 (O 0) (wv b 6#5)).write32 (O 0 + 4#64) (wv b 2#5),
        pc := 0x1004bf0#64 + 4#64 }) = G2 := by
      funext b
      rw [hG2, hN1, G1m, o1]
      rfl
    rw [eG2]
    have G2m : ∀ b, (G2 b).mem = N1 b := fun b => by rw [hG2]
    have G2s : ∀ b, (G2 b).sp = sp' := fun b => by rw [hG2]; exact G1s b
    have a45 : at_ 2 + 8#64 = at_ 3 := by rw [← a2, a3]
    -- ldp x22, x21, [sp, #16]
    refine stepLdp 0x1004bf4#64 0x3bf4 22#5 21#5 (.Offset .sp 16#64) (at_ 2)
      (fun b => (E b).regs.read 22#5) (fun b => (E b).regs.read 21#5) (by decide +kernel) rfl
      (by decide) (by decide) rfl rfl
      (gG G2 (fun b => by rw [G2m]; exact V1w b) (fun b => by rw [hG2, hG1]) (fun b => by rw [hG2, hG1]))
      (fun b => by rw [hG2]) (rap _ (by decide) (by decide))
      (fun b => spA _ (G2s b))
      (fun b => by show ((G2 b).sp + 16#64, none) = _; rw [G2s, a2])
      (fun b => by rw [G2m]; exact (saved b _ (V1w b) 2 (by omega)).2)
      (fun b => by rw [G2m, a45]; exact (saved b _ (V1w b) 3 (by omega)).2)
      (fun b => by rw [G2m, (saved b _ (V1w b) 2 (by omega)).1]; exact s2' b)
      (fun b => by rw [G2m, a45, (saved b _ (V1w b) 3 (by omega)).1]; exact s3' b) ?_
    obtain ⟨G3, hG3⟩ : ∃ G : Bool → State, G = fun b => { G2 b with
        regs := ((G2 b).regs.write 22#5 ((E b).regs.read 22#5)).write 21#5 ((E b).regs.read 21#5),
        pc := 0x1004bf8#64 } := ⟨_, rfl⟩
    have eG3 : (fun b => { G2 b with
        regs := ((G2 b).regs.write 22#5 ((E b).regs.read 22#5)).write 21#5 ((E b).regs.read 21#5),
        pc := 0x1004bf4#64 + 4#64 }) = G3 := by rw [hG3]; rfl
    rw [eG3]
    have G3m : ∀ b, (G3 b).mem = N1 b := fun b => by rw [hG3]; exact G2m b
    have G3s : ∀ b, (G3 b).sp = sp' := fun b => by rw [hG3]; exact G2s b
    have G3r : ∀ b (j : BitVec 5), j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 →
        (G3 b).regs.read j = (F b).regs.read j := by
      intro b j h19 h20 h21 h22
      rw [hG3]
      show (((G2 b).regs.write 22#5 _).write 21#5 _).read j = _
      rw [lowr _ _ _ _ h21, lowr _ _ _ _ h22, hG2]
      exact G1r b j h19 h20
    -- stp w1, w17, [x0, #8]
    refine stepStpW 0x1004bf8#64 0x3bf8 1#5 17#5 0#5 8#64 (O 2) (fun b => wv b 1#5) (fun b => wv b 17#5)
      (by decide +kernel)
      (gG G3 (fun b => by rw [G3m]; exact V1w b) (fun b => by rw [hG3, hG2, hG1]) (fun b => by rw [hG3, hG2, hG1]))
      (fun b => by rw [hG3]) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by rw [G3r b _ (by decide) (by decide) (by decide) (by decide), (hF b).x0, o2])
      (fun b => by rw [G3m]; exact (V1w b).rwN (rwO b 2 (by omega)))
      (fun b => by rw [G3m, o3]; exact (V1w b).rwN (rwO b 3 (by omega)))
      (fun b => by rw [G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _)
      (fun b => by rw [G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _) ?_
    obtain ⟨G4, hG4⟩ : ∃ G : Bool → State, G = fun b => { G3 b with mem := N2 b, pc := 0x1004bfc#64 } := ⟨_, rfl⟩
    have eG4 : (fun b => { G3 b with
        mem := ((G3 b).mem.write32 (O 2) (wv b 1#5)).write32 (O 2 + 4#64) (wv b 17#5),
        pc := 0x1004bf8#64 + 4#64 }) = G4 := by
      funext b
      rw [hG4, hN2, G3m, o3]
      rfl
    rw [eG4]
    have G4m : ∀ b, (G4 b).mem = N2 b := fun b => by rw [hG4]
    have G4r : ∀ b, (G4 b).regs = (G3 b).regs := fun b => by rw [hG4]
    -- stp w3, w4, [x0, #16]
    refine stepStpW 0x1004bfc#64 0x3bfc 3#5 4#5 0#5 16#64 (O 4) (fun b => wv b 3#5) (fun b => wv b 4#5)
      (by decide +kernel)
      (gG G4 (fun b => by rw [G4m]; exact V2w b) (fun b => by rw [hG4, hG3, hG2, hG1])
        (fun b => by rw [hG4, hG3, hG2, hG1]))
      (fun b => by rw [hG4]) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by rw [G4r, G3r b _ (by decide) (by decide) (by decide) (by decide), (hF b).x0, o4])
      (fun b => by rw [G4m]; exact (V2w b).rwN (rwO b 4 (by omega)))
      (fun b => by rw [G4m, o5]; exact (V2w b).rwN (rwO b 5 (by omega)))
      (fun b => by rw [G4r, G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _)
      (fun b => by rw [G4r, G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _) ?_
    obtain ⟨G5, hG5⟩ : ∃ G : Bool → State, G = fun b => { G4 b with mem := N3 b, pc := 0x1004c00#64 } := ⟨_, rfl⟩
    have eG5 : (fun b => { G4 b with
        mem := ((G4 b).mem.write32 (O 4) (wv b 3#5)).write32 (O 4 + 4#64) (wv b 4#5),
        pc := 0x1004bfc#64 + 4#64 }) = G5 := by
      funext b
      rw [hG5, hN3, G4m, o5]
      rfl
    rw [eG5]
    have G5m : ∀ b, (G5 b).mem = N3 b := fun b => by rw [hG5]
    have G5r : ∀ b, (G5 b).regs = (G3 b).regs := fun b => by rw [hG5]; exact G4r b
    -- stp w5, w18, [x0, #24]
    refine stepStpW 0x1004c00#64 0x3c00 5#5 18#5 0#5 24#64 (O 6) (fun b => wv b 5#5) (fun b => wv b 18#5)
      (by decide +kernel)
      (gG G5 (fun b => by rw [G5m]; exact V3w b) (fun b => by rw [hG5, hG4, hG3, hG2, hG1])
        (fun b => by rw [hG5, hG4, hG3, hG2, hG1]))
      (fun b => by rw [hG5]) (rap _ (by decide) (by decide)) rfl rfl rfl
      (fun b => by rw [G5r, G3r b _ (by decide) (by decide) (by decide) (by decide), (hF b).x0, o6])
      (fun b => by rw [G5m]; exact (V3w b).rwN (rwO b 6 (by omega)))
      (fun b => by rw [G5m, o7]; exact (V3w b).rwN (rwO b 7 (by omega)))
      (fun b => by rw [G5r, G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _)
      (fun b => by rw [G5r, G3r b _ (by decide) (by decide) (by decide) (by decide)]; exact vals b _) ?_
    obtain ⟨G6, hG6⟩ : ∃ G : Bool → State, G = fun b => { G5 b with mem := N4 b, pc := 0x1004c04#64 } := ⟨_, rfl⟩
    have eG6 : (fun b => { G5 b with
        mem := ((G5 b).mem.write32 (O 6) (wv b 5#5)).write32 (O 6 + 4#64) (wv b 18#5),
        pc := 0x1004c00#64 + 4#64 }) = G6 := by
      funext b
      rw [hG6, hN4, G5m, o7]
      rfl
    rw [eG6]
    have G6m : ∀ b, (G6 b).mem = N4 b := fun b => by rw [hG6]
    have G6s : ∀ b, (G6 b).sp = sp' := fun b => by rw [hG6, hG5, hG4]; exact G3s b
    have a01 : at_ 0 + 8#64 = at_ 1 := by rw [← a0, a1]
    -- ldp x24, x23, [sp], #48
    refine stepLdpPost 0x1004c04#64 0x3c04 24#5 23#5 48#64 (at_ 0)
      (fun b => (E b).regs.read 24#5) (fun b => (E b).regs.read 23#5) (by decide +kernel) rfl
      (by decide) (by decide) rfl rfl
      (gG G6 (fun b => by rw [G6m]; exact V4w b) (fun b => by rw [hG6, hG5, hG4, hG3, hG2, hG1])
        (fun b => by rw [hG6, hG5, hG4, hG3, hG2, hG1]))
      (fun b => by rw [hG6]) (rap _ (by decide) (by decide))
      (fun b => by rw [G6s, a0])
      (fun b => spA _ (G6s b))
      (fun b => by rw [G6m]; exact (saved b _ (V4w b) 0 (by omega)).2)
      (fun b => by rw [G6m, a01]; exact (saved b _ (V4w b) 1 (by omega)).2)
      (fun b => by rw [G6m, (saved b _ (V4w b) 0 (by omega)).1]; exact s0 b)
      (fun b => by rw [G6m, a01, (saved b _ (V4w b) 1 (by omega)).1]; exact s1' b) ?_
      (fun b _ => by
        rw [show at_ 0 + 48#64 = SP by rw [← a0, hsp', BitVec.add_assoc]; exact BitVec.add_zero _, hsp b]
        all_goals exact Nat.le_refl _)
    have spb : at_ 0 + 48#64 = SP := by
      rw [← a0, hsp', BitVec.add_assoc]
      exact BitVec.add_zero _
    obtain ⟨G7, hG7⟩ : ∃ G : Bool → State, G = fun b => { G6 b with
        regs := ((G6 b).regs.write 24#5 ((E b).regs.read 24#5)).write 23#5 ((E b).regs.read 23#5),
        sp := SP, pc := 0x1004c08#64 } := ⟨_, rfl⟩
    have eG7 : (fun b => { G6 b with
        regs := ((G6 b).regs.write 24#5 ((E b).regs.read 24#5)).write 23#5 ((E b).regs.read 23#5),
        sp := at_ 0 + 48#64, pc := 0x1004c04#64 + 4#64 }) = G7 := by rw [hG7, spb]; rfl
    rw [eG7]
    have far : ∀ b (j : BitVec 5), 18 < j.toNat → (G7 b).regs.read j = (E b).regs.read j := by
      intro b j hj
      rw [hG7]
      show (((G6 b).regs.write 24#5 _).write 23#5 _).read j = _
      rw [read_write]
      split
      · next h => rw [h]
      next h23 =>
      rw [read_write]
      split
      · next h => rw [h]
      next h24 =>
      have r6 : (G6 b).regs = (G3 b).regs := by rw [hG6]; exact G5r b
      rw [r6, hG3]
      show (((G2 b).regs.write 22#5 _).write 21#5 _).read j = _
      rw [read_write]
      split
      · next h => rw [h]
      next h21 =>
      rw [read_write]
      split
      · next h => rw [h]
      next h22 =>
      have r2 : (G2 b).regs = (G1 b).regs := by rw [hG2]
      rw [r2, hG1]
      show (((F b).regs.write 20#5 _).write 19#5 _).read j = _
      rw [read_write]
      split
      · next h => rw [h]
      next h19 =>
      rw [read_write]
      split
      · next h => rw [h]
      next h20 =>
      refine (hF b).k.regs j ?_
      have n : ∀ c : BitVec 5, j ≠ c → j.toNat ≠ c.toNat := fun c h e => h (BitVec.eq_of_toNat_eq e)
      have h19' : j.toNat ≠ 19 := n _ h19
      have h20' : j.toNat ≠ 20 := n _ h20
      have h21' : j.toNat ≠ 21 := n _ h21
      have h22' : j.toNat ≠ 22 := n _ h22
      have h23' : j.toNat ≠ 23 := n _ h23
      have h24' : j.toNat ≠ 24 := n _ h24
      omega
    have G7m : ∀ b, (G7 b).mem = N4 b := fun b => by rw [hG7]; exact G6m b
    have G7st : ∀ b, (G7 b).status = (F b).status ∧ (G7 b).dit = (F b).dit := fun b => by
      rw [hG7, hG6, hG5, hG4, hG3, hG2, hG1]; exact ⟨rfl, rfl⟩
    have G7o : ∀ b, (G7 b).vregs = (F b).vregs ∧ (G7 b).tpidrEl0 = (F b).tpidrEl0 ∧
        (G7 b).fpsr = (F b).fpsr ∧ (G7 b).exclFails = (F b).exclFails ∧ (G7 b).os = (F b).os := fun b => by
      rw [hG7, hG6, hG5, hG4, hG3, hG2, hG1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    -- ret
    obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => { G7 b with pc := (E b).regs.read 30 } := ⟨_, rfl⟩
    have g7 : Good G7 := gG G7 (fun b => by rw [G7m]; exact V4w b) (fun b => (G7st b).1) (fun b => (G7st b).2)
    refine stepI 0x1004c08#64 0x3c08 (.ret (.gpr 30#5)) T (by decide +kernel) g7
      (fun b => by rw [hG7]) (rap _ (by decide) (by decide)) (fun b => ?_) ?_
    · have h : (G7 b).readReg64 (.gpr 30#5) = (E b).regs.read 30 := far b 30#5 (by decide)
      rw [hT]
      simp only [execInstPure, h, CpuState.setPC]
    have fr : ∀ b, Fr (E b) (T b) := fun b => by
      rw [hT]
      exact ⟨far b, by rw [hG7]; exact (hsp b).symm, (G7o b).1.trans (hF b).k.vregs,
        (G7st b).1.trans (hF b).k.status, (G7o b).2.1.trans (hF b).k.tp,
        (G7o b).2.2.1.trans (hF b).k.fpsr, (G7st b).2.trans (hF b).k.dit,
        (G7o b).2.2.2.1.trans (hF b).k.excl, (G7o b).2.2.2.2.trans (hF b).k.os⟩
    refine Reach.done (fun b => Or.inl ⟨(fr b).status.trans (hrun b), by rw [hT], (fr b).sp⟩)
      ⟨fr, fun b => ?_, fun b => by rw [hT], fun b => ?_⟩
    · have : (T b).mem = N4 b := by rw [hT]; exact G7m b
      rw [this]; exact full b _ (V4w b)
    · have tm : (T b).mem = N4 b := by rw [hT]; exact G7m b
      have ap : ∀ i j, i ≠ j → i < 8 → j < 8 → Apart (O i) 4 (O j) 4 := fun i j h hi hj => by
        rw [hO]; exact apart_nat p.arg.out (4 * i) 4 (4 * j) 4 (by omega) (by omega) (by omega)
      have rd : (List.range 8).map (fun j => (N4 b).read32 (p.arg.out + BitVec.ofNat 64 (4 * j)))
          = [wv b 6#5, wv b 2#5, wv b 1#5, wv b 17#5, wv b 3#5, wv b 4#5, wv b 5#5, wv b 18#5] := by
        have e : (fun j => (N4 b).read32 (p.arg.out + BitVec.ofNat 64 (4 * j)))
            = fun j => (N4 b).read32 (O j) := by rw [hO]
        rw [e]
        show [(N4 b).read32 (O 0), (N4 b).read32 (O 1), (N4 b).read32 (O 2), (N4 b).read32 (O 3),
          (N4 b).read32 (O 4), (N4 b).read32 (O 5), (N4 b).read32 (O 6), (N4 b).read32 (O 7)] = _
        have step : ∀ (i j : Nat) (m : Memory) (v : BitVec 32), i ≠ j → i < 8 → j < 8 →
            (m.write32 (O j) v).read32 (O i) = m.read32 (O i) :=
          fun i j m v h hi hj => read32_write32_apart m _ _ v (ap i j h hi hj)
        have r0 : (N4 b).read32 (O 0) = wv b 6#5 := by
          simp only [hN4, hN3, hN2, hN1]
          rw [step 0 7 _ _ (by omega) (by omega) (by omega), step 0 6 _ _ (by omega) (by omega) (by omega),
            step 0 5 _ _ (by omega) (by omega) (by omega), step 0 4 _ _ (by omega) (by omega) (by omega),
            step 0 3 _ _ (by omega) (by omega) (by omega), step 0 2 _ _ (by omega) (by omega) (by omega),
            step 0 1 _ _ (by omega) (by omega) (by omega), read32_write32_same]
        have r1 : (N4 b).read32 (O 1) = wv b 2#5 := by
          simp only [hN4, hN3, hN2, hN1]
          rw [step 1 7 _ _ (by omega) (by omega) (by omega), step 1 6 _ _ (by omega) (by omega) (by omega),
            step 1 5 _ _ (by omega) (by omega) (by omega), step 1 4 _ _ (by omega) (by omega) (by omega),
            step 1 3 _ _ (by omega) (by omega) (by omega), step 1 2 _ _ (by omega) (by omega) (by omega),
            read32_write32_same]
        have r2 : (N4 b).read32 (O 2) = wv b 1#5 := by
          simp only [hN4, hN3, hN2]
          rw [step 2 7 _ _ (by omega) (by omega) (by omega), step 2 6 _ _ (by omega) (by omega) (by omega),
            step 2 5 _ _ (by omega) (by omega) (by omega), step 2 4 _ _ (by omega) (by omega) (by omega),
            step 2 3 _ _ (by omega) (by omega) (by omega), read32_write32_same]
        have r3 : (N4 b).read32 (O 3) = wv b 17#5 := by
          simp only [hN4, hN3, hN2]
          rw [step 3 7 _ _ (by omega) (by omega) (by omega), step 3 6 _ _ (by omega) (by omega) (by omega),
            step 3 5 _ _ (by omega) (by omega) (by omega), step 3 4 _ _ (by omega) (by omega) (by omega),
            read32_write32_same]
        have r4 : (N4 b).read32 (O 4) = wv b 3#5 := by
          simp only [hN4, hN3]
          rw [step 4 7 _ _ (by omega) (by omega) (by omega), step 4 6 _ _ (by omega) (by omega) (by omega),
            step 4 5 _ _ (by omega) (by omega) (by omega), read32_write32_same]
        have r5 : (N4 b).read32 (O 5) = wv b 4#5 := by
          simp only [hN4, hN3]
          rw [step 5 7 _ _ (by omega) (by omega) (by omega), step 5 6 _ _ (by omega) (by omega) (by omega),
            read32_write32_same]
        have r6 : (N4 b).read32 (O 6) = wv b 5#5 := by
          simp only [hN4]
          rw [step 6 7 _ _ (by omega) (by omega) (by omega), read32_write32_same]
        have r7 : (N4 b).read32 (O 7) = wv b 18#5 := by
          simp only [hN4]
          rw [read32_write32_same]
        rw [r0, r1, r2, r3, r4, r5, r6, r7]
      rw [tm, rb32, rd]
      have hv := (hF b).vec
      have : [wv b 6#5, wv b 2#5, wv b 1#5, wv b 17#5, wv b 3#5, wv b 4#5, wv b 5#5, wv b 18#5]
          = (vec (view (F b).regs)).take 4 ++ (vec (view (F b).regs)).drop 12 := by rw [hwv]; rfl
      rw [this, hv]
      rfl
  obtain ⟨tr, T, hr, hcl, hf, hm, hp, hpost⟩ := main (fun _ => Nat.le_refl _)
  have r1 := hr false
  have r2 := hr true
  rw [E1] at r1
  rw [E2] at r2
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  have out_iff : ∀ a, PlainOut (hShape p) a ↔ InBuf (p.arg.out, 32) a := fun a => by
    simp [PlainOut, hShape]
  have notA : ∀ a, ¬ (PlainOut (hShape p) a ∨ stackBelow p.stackLo SP a) → ¬ A a := by
    intro a h ha
    rw [hAd] at ha
    rcases ha with ha | ha
    · exact h (Or.inr ha)
    · exact h (Or.inl ((out_iff a).mpr ha))
  have mm : ∀ b (a), (T b).mem.perm a = (E b).mem.perm a ∧ (T b).mem.vmMeta a = (E b).mem.vmMeta a :=
    fun b a => ⟨(hm b).perm a, (hm b).vm a⟩
  have post : ∀ b, PlainPost p.stackLo (hShape p) (E b) (T b) := by
    intro b
    refine ⟨⟨(hf b).status.trans (hrun b), hp b, (hf b).sp, fun i h _ => (hf b).regs i (by omega),
        fun i _ _ => by rw [(hf b).vregs]⟩,
      fun a ha => ⟨(mm b a).1, (mm b a).2, (hm b).rd a (notA a (by rw [← hsp b]; exact ha))⟩,
      fun a _ => mm b a, (hf b).os, (hf b).tp, (hf b).dit⟩
  have low : LowEq (plainSecOut p.sec p.stackLo (hShape p) (fun _ => False) (E false)) (T false) (T true) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
      fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [plainSecOut, Secrets.afterCall] at hi
      by_cases h18 : i.toNat ≤ 18
      · exact absurd (Or.inr ⟨h18, fun h => h⟩) hi
      · rw [(hf false).regs i (by omega), (hf true).regs i (by omega), E1, E2]
        exact lreg i (fun h => hi (Or.inl h))
    · simp only [plainSecOut, Secrets.afterCall] at hi
      rw [(hf false).vregs, (hf true).vregs, E1, E2]
      exact lvl i (fun h => hi (Or.inl h))
    · exact (hi trivial).elim
    · exact (h trivial).elim
    · rw [(mm false a).1, (mm true a).1, E1, E2]; exact lperm a
    · rw [(mm false a).2, (mm true a).2, E1, E2]; exact lvm a
    · have h : ¬ (PlainOut (hShape p) a ∨ stackBelow p.stackLo SP a) := fun h =>
        ha (Or.inr (by rw [hsp]; exact h))
      rw [(hm false).rd a (notA a h), (hm true).rd a (notA a h), E1, E2]
      exact lmem a (fun h => ha (Or.inl h))
    · rw [(hf false).sp, (hf true).sp, E1, E2]; exact lsp
    · rw [hp, hp, hra, hra]
    · rw [(hf false).tp, (hf true).tp, E1, E2]; exact ltp
    · rw [(hf false).fpsr, (hf true).fpsr, E1, E2]; exact lfpsr
    · rw [(hf false).dit, (hf true).dit, E1, E2]; exact ldit
    · rw [(hf false).excl, (hf true).excl, E1, E2]; exact lexcl
    · rw [(hf false).status, (hf true).status, E1, E2]; exact lst
    · rw [(hf false).os, (hf true).os, E1, E2]; exact los
  refine ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false _ (hm false),
    img true _ (hm true), (), by rw [E1] at low; exact low, ?_, ?_⟩
  · have a := post false
    have c := hpost false
    rw [E1] at a c
    exact ⟨a.2.2.2.2.2, a, c⟩
  · have a := post true
    have c := hpost true
    rw [E2] at a c
    exact ⟨a.2.2.2.2.2, a, c⟩

end Q772
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → HChachaOk (kernelProgram k) :=
  fun k _ => Q772.hchachaOk k
