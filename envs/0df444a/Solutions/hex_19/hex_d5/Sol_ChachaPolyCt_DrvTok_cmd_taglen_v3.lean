-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_taglen_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:26:16.47636+00:00
-- url     : https://prove2.me/submissions/639db14c-a99c-43d4-8603-755be59a81de

import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

section
section
/-!
# q810: from the first-form command contracts (with one extra fact) to `TokGoal_v2`

`TokGoalX` is `TokGoal` plus: each running final state is at the loop head or has file
descriptor 0 as at the token's entry. With `TokEntry_v2` it gives `TokGoal_v2`: at the loop head
the interpreter's step succeeded, and `take?` succeeds only within standard input; elsewhere the
offset `p'.pos` is the entry's `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q810D

theorem take?_pos {stdin : Bytes} {st : St} {n : Nat} {r : Bytes × St}
    (h : take? stdin st n = some r) : r.2.pos ≤ stdin.length := by
  unfold take? at h
  split at h
  · cases h; assumption
  · cases h

theorem takeAll_pos {stdin : Bytes} :
    ∀ {st : St} {ns : List Nat} {r : List Bytes × St}, takeAll stdin st ns = some r →
      st.pos ≤ stdin.length → r.2.pos ≤ stdin.length
  | st, [], r, h, hp => by
    simp only [takeAll, Option.some.injEq] at h; subst h; exact hp
  | st, n :: ns, r, h, _ => by
    simp only [takeAll] at h
    cases h1 : take? stdin st n with
    | none => simp [h1] at h
    | some x =>
      cases h2 : takeAll stdin x.2 ns with
      | none => simp [h1, h2] at h
      | some y =>
        simp [h1, h2] at h
        subst h
        exact takeAll_pos (r := y) h2 (take?_pos h1)

theorem tokStep_pos {stdin : Bytes} {st st' : St} {t : Bytes} {v : Option Bool}
    (h : tokStep stdin st t = some (st', v)) (hp : st.pos ≤ stdin.length) :
    st'.pos ≤ stdin.length := by
  unfold tokStep at h
  cases hpt : parseTok t with
  | none => simp [hpt] at h
  | some tok =>
    simp only [hpt, Option.bind_some] at h
    cases tok <;> simp only [stepTok] at h
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, x, hx, h⟩ := h
         have hx' := takeAll_pos hx hp
         first
         | (obtain ⟨rfl, -⟩ := h; exact hx')
         | (split at h <;> simp_all))
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, h⟩ := h
         obtain ⟨rfl, -⟩ := h
         exact hp)
      | skip
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨x, hx, h⟩ := h
      have hx' := take?_pos hx
      split at h <;> (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hx')

/-- `TokGoal` with, for the shared result `w`: each running final state is at the loop head or
`w.pos = p.pos`. -/
def TokGoalX (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s S' : Bool → State) : Prop :=
  ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ w, LowEq (drvSecOut w (S' false)) (S' false) (S' true) ∧
    TokPost H E C env p w (s false) (S' false) ∧ TokPost H E C env p w (s true) (S' true) ∧
    ∀ b, (S' b).status = .Running → (S' b).pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p (s b) st →
        ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos

/-- `CmdS` with the goal `TokGoalX`. -/
def CmdSX (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V →
    (∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) → M →
    TReach k (fun b => TokStop (s b)) V (TokGoalX H E C env p s)

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem toV1 {s : Bool → State} (he : TokEntry_v2 H E C env p s) : TokEntry H E C env p s :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun b => (he.2.2.2.2.1 b).1, he.2.2.2.2.2⟩

theorem post_v2 {s₀ s : State} {w : DrvArgs} (hpre : TokPre_v2 H E C env p s₀)
    (hpost : TokPost H E C env p w s₀ s)
    (hx : s.status = .Running → s.pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p s₀ st →
        ∃ st' v, tokStep s₀.os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos) :
    TokPost_v2 H E C env p w s₀ s := by
  refine ⟨hpost, fun hr => ?_⟩
  obtain ⟨hfr, -, -, -, -, -, -, -, -, -, -, -, -, hloop⟩ := hpost hr
  have hstdin : s.os.fs.stdin = s₀.os.fs.stdin := hfr.2.2.2.2.1
  show w.pos ≤ s.os.fs.stdin.length
  rw [hstdin]
  rcases hx hr with hpc | hw | hst
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨-, -, hstep⟩ := hloop hpc
    obtain ⟨st', v, hts, hrep'⟩ := hstep st hrep
    rw [← hrep'.1]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)
  · rw [hw]; exact hpre.2
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨st', v, hts, hpos⟩ := hst st hrep
    rw [← hpos]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)

theorem goal_v2_of_X {s S' : Bool → State} (he : TokEntry_v2 H E C env p s)
    (h : TokGoalX H E C env p s S') : TokGoal_v2 H E C env p s S' := by
  obtain ⟨i1, i2, w, hl, p1, p2, hx⟩ := h
  exact ⟨i1, i2, w, hl, post_v2 (he.2.2.2.2.1 false) p1 (hx false),
    post_v2 (he.2.2.2.2.1 true) p2 (hx true)⟩

theorem treach_mono' {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach k St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach k St S Q' := by
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  exact ⟨tr, S', h1, h2, hq _ h3⟩

theorem cmdS_v2_of_X {k : State → State} {s : Bool → State} {T : BitVec 64} {M : Prop}
    (he : TokEntry_v2 H E C env p s) (h : CmdSX k H E C env p s T M) : CmdS_v2 k H E C env p s T M :=
  fun V hV hs hM => treach_mono' (h V hV hs hM) (fun _ hq => goal_v2_of_X he hq)

end Q810D

end
end

section
section
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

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

end Q786

end
end

section
section
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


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

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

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



theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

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

end Q786

namespace Q786

end Q786

end
end

section
section
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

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

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- Rewrite the current pair of states. -/
theorem _root_.ChachaPolyCt.DrvTok.TReach.congr {S' : Bool → State} (e : ∀ b, S b = S' b) (h : TReach k St S' Q) :
    TReach k St S Q := by
  have : S = S' := funext e
  subst this; exact h

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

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

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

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

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The stop of `StaysNested`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- A stop whose running states are in `main`, at or above `sp₀`. -/
def MainStop (St : State → Prop) (sp₀ : BitVec 64) : Prop :=
  ∀ u, St u → u.status = .Running → InMain u.pc ∨ sp₀.toNat < u.sp.toNat

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786

end
end

section
section
/-!
# q786: M17's `CtRun` from lockstep runs of the token (`drvOk_of_treach`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

/-- The token's secrets with the argument registers `x0`–`x2` public. -/
def secArgs (p : DrvArgs) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5) }

theorem bitvec5_cases (i : BitVec 5) (h : i.toNat < 3) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; exact BitVec.eq_of_toNat_eq h

end Q786

end
end

section
section
/-! # q786: a `strcmp` call from `main` (the analogue of `treach_strncmp`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem exitBytes_image {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, BitVec.reduceAdd,
    BitVec.toNat_ofNat] at *
  omega

theorem drvGlobals_image {a : BitVec 64} (h : DrvGlobals a) : InImage a := by
  simp only [DrvGlobals, InRange, InImage, slotsAddr, BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

/-- Every byte of a range inside the image. -/
theorem img_range (x : BitVec 64) (n : Nat) (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000) :
    ∀ j, j < n → InImage (x + BitVec.ofNat 64 j) := by
  intro j hj
  unfold InImage InRange
  rw [toNat_add_ofNat x j (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem drvMem_of_frame {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p : DrvArgs} {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : s.os = s₀.os) (htp : s.tpidrEl0 = s₀.tpidrEl0) : DrvMem H E env p s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have nOth : ∀ a, ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => ha (dReg a h).1)
  have nImg : ∀ a, InImage a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    nOth a (fun h => env.others_offImage a h ha)
  have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2
  have nLive : ∀ e ∈ p.L, ∀ a, InRange e.1 e.2 a → s.mem.read8 a = s₀.mem.read8 a :=
    fun e he a ha => nOth a ((hlive e he).2 a ha).2.1
  have rd : ∀ a, IsReadable s₀.mem a → IsReadable s.mem a := fun a h =>
    isReadable_of_pv (hpv a).1 (hpv a).2 h
  have rw' : ∀ a, IsRw s₀.mem a → IsRw s.mem a := fun a h => isRw_of_pv (hpv a).1 (hpv a).2 h
  have imgLe : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → InImage (x + BitVec.ofNat 64 j)) →
      readLe s.mem x n = readLe s₀.mem x n := fun x n h =>
    readLe_congr fun j hj => nImg _ (h j hj)
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, ?_, ?_, dB, ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hos ▸ dIn, hos ▸ dOut, fun a ha => ⟨(dReg a ha).1, rw' a (dReg a ha).2⟩, dAo, dDis, ?_, dAl,
    dLo, dHi⟩
  · -- the allocator's representation
    refine hH.frame env p.L p.R p.b p.n p.t s₀ s dH ⟨fun a => hpv a, fun a _ ho _ => nOth a ho,
      by rw [hos], by rw [hos], by show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos], htp⟩
  · -- the error queue's
    refine hE.frame env p.O p.Q s₀ s dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact nImg a (errStatic_image ha)
    · exact nLive e (dB.2.2.1 e he) a ha
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    refine readLe_congr fun j hj => nLive _ hL _ (inRange_off _ _ _ (by simp [ctxBlock]; omega)
      (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rd a (dHk a ha).1, (nImg a (hooks_image ha)).trans (dHk a ha).2⟩
  · refine ⟨htp.trans dEnv.1, fun a ha => rw' a (dEnv.2.1 a ha), fun a ha => ?_⟩
    refine (nImg a ?_).trans (dEnv.2.2 a ha)
    simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
    omega
  · rw [← dSl]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals; exact (inRange_off slotsAddr 24 j (by omega) (by decide)))
  · rw [← dNs]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (8 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · rw [← dCap]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (16 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := by
      have := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
      exact this.1
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT _ (inRange_off _ _ _ (by simp only at hb ⊢; omega) (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rd a (a3 a ha)⟩
    · rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => imgLe x n (img_range x n h)
    refine ⟨fun a ha => rd a (x1 a ha), fun a ha => rw' a (x2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x3
    · rw [il _ _ (by decide)]; exact x4
    · rw [il _ _ (by decide)]; exact x5
    · rw [nImg _ (by simp only [InImage, InRange, libcAddr, BitVec.reduceAdd, BitVec.toNat_ofNat]; omega)]
      exact x6
    · rw [il _ _ (by decide)]; exact x7
    · rw [il _ _ (by decide)]; exact x8
    · rw [il _ _ (by decide)]; exact x9
    · rw [il _ _ (by decide)]; exact x10
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x11
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x12

end Q786

end
end

section
section
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_adrp (s : State) (d : BitVec 5) (off v : BitVec 64) (hd : (d == 31#5) = false)
    (h : (s.pc &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786

end
end

section
section
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-- A stop whose running states are at a loop head or at `main`'s epilogue (`TokStop`). -/
def TokLike (St : Bool → State → Prop) : Prop :=
  ∀ b u, St b u → u.status = .Running → u.pc = loopHead ∨ u.pc = mainEpilogue

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

/-- Changing registers and `pc` keeps `CallInv` when every register outside `x0`–`x18` ends equal
in the two runs. -/
theorem callInv_regs {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc' }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11,
      l12, l13, l14, l15⟩⟩

end Q786

end
end

section
section
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786

end
end

section
section
/-! # q786: `cbz w0` / `cbnz w0` on a call's public result -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem callInv_bl {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (r tgt : BitVec 64) :
    CallInv p s₀ (fun b => { S b with regs := (S b).regs.write 30#5 r, pc := tgt }) R :=
  callInv_regs hinv (fun b => (S b).regs.write 30#5 r) tgt (fun i hi => by
    simp only [rd_write]
    split
    · rfl
    · exact hinv.low.1 i (by simpa [drvSec] using hi))

/-- The state after `bl`: return address `r` in `x30`, `pc` at the callee. -/
def blS (r tgt : BitVec 64) (s : State) : State := { s with regs := s.regs.write 30#5 r, pc := tgt }

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

end Q786

end
end

section
section
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

theorem memFrame_refl (fp : BitVec 64 → Prop) (s : State) : MemFrame fp s s :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- A frame `R` the dispatch may write besides the scratch stack: off the command line. -/
def ROk (p : DrvArgs) (R : BitVec 64 → Prop) : Prop :=
  ∀ a, R a → ¬ ArgvMem p a ∧ ¬ InImage a

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

end Q786

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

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

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: the dispatch's standard probes, `0x1001770` to `0x10018a7`

Thirteen `strncmp` probes in a row (`init:` … `getiv:`), each a `probeD`. Every match goes to
its command's code (a hypothesis here); no match goes on to the `taglen:` probe at `0x10018a8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- An 8-byte store of the same value at the same address in both runs, every byte in `R`,
writable and off the image, keeps `CallInv`. -/
theorem callInv_store {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea v pc' : BitVec 64) (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea v, pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) v (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 v (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => read8_write64_congr _ _ _ (l7 a ha), l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q786

end
end

section
section
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

end Q786

end
end

section
section
/-!
# q786: the dispatch's last probes (`taglen:` with its `stur`, `query:`, `err`, `clear`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: a token that stops at `main`'s epilogue with `p' = p`

`epi_goal`: from the dispatch invariant at `mainEpilogue` with `x0` equal in both runs, the
token's goal `Q810D.TokGoalX` holds with the next parameter `p` (nothing allocated, nothing freed).
`malformed`: the malformed-token exit (`mov w0, #2` at `0x1002948`, then the epilogue).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem lowEq_exit {p : DrvArgs} {u v : State} (h : LowEq (drvSec p false) u v)
    (h0 : u.regs.read 0 = v.regs.read 0) : LowEq (drvSec p true) u v := by
  obtain ⟨l1, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : i = 0#5
  · subst e; exact h0
  · exact l1 i (fun h' => hi (by simp only [drvSec] at h' ⊢; exact ⟨h'.1, fun ⟨_, e'⟩ => e e'⟩))

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: M17 (`drvOk_of_families`) from the dispatch and one lemma per command

`dispatch` runs a token from the loop head through `main`'s whole dispatch chain (16 `strncmp`
and 2 `strcmp` probes, the `stur` of the token index) to each command's code, and proves the
malformed-token exit outright. `drvOk_of_families'` assembles M17 from `dispatch` and the
command lemmas `cmd_*`, each the token's contract from its command's first instruction.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-! ## The commands (blueprint: each is the token's contract from its command's code) -/


end Q786

end
end

section
section
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem live_disj {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e f : BitVec 64 × Nat} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  induction L with
  | nil => cases he
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd rfl hne
      · exact hp.1 f hf'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact fun a ha hb => hp.1 e he' a hb ha
      · exact ih hp.2 he' hf'

/-- A live block outside the queue's: its bytes are not the queue's. -/
theorem notInO {p : DrvArgs} (hB : DrvBlocks p)
    (hp : p.L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e : BitVec 64 × Nat} (he : e ∈ p.L) (hno : e ∉ p.O) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InLive p.O a := by
  rintro ⟨f, hf, hfa⟩
  exact live_disj hp he (hB.2.2.1 f hf) (fun h => hno (h ▸ hf)) a ha hfa

/-- An image byte outside the allocator's, the queue's and `errno`'s statics. -/
def KeptImg (a : BitVec 64) : Prop := InImage a ∧ ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ InErrno a

/-- A static range is kept. -/
theorem kept_range (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j) := by
  intro j hj
  have e := toNat_add_ofNat x j (by omega)
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [e, BitVec.toNat_ofNat]
  omega

/-- Every byte of a kept static range. -/
theorem kept_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ a, InRange x n a → KeptImg a := by
  intro a ha
  unfold InRange at ha
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [BitVec.toNat_ofNat]
  omega

theorem kept_le {m m' : Memory} (x : BitVec 64) (n : Nat)
    (hk : ∀ a, KeptImg a → m'.read8 a = m.read8 a) (hr : ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) :
    readLe m' x n = readLe m x n :=
  readLe_congr fun j hj => hk _ (hr j hj)

end Q786

end
end

section
section
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

/-- The flags of `cmp x, y`. -/
def cmp64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmp64 x y) = decide (x ≠ y) := by
  show (!(cmp64 x y).z) = _
  rw [cmp64_z, ← decide_not]

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_bne (s : State) (off : BitVec 64) :
    execInstPure (.bCond .NE off) s
      = { s with pc := if ConditionHolds .NE s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

/-- The state after `ldp`. -/
def ldpS (d1 d2 : BitVec 5) (v1 v2 pc : BitVec 64) (s : State) : State := { s with regs := (s.regs.write d1 v1).write d2 v2, pc := pc }

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-- `ldp x_d1, x_d2` of two doublewords without write-back, the same address in both runs. -/
theorem tstepLdp {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) (S b)) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) s)
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b, ldpS]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q786

end
end

section
section
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `Q810D.TokGoalX` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `TokPost` without its loop-head clause (for a running state). -/
def TokPostM (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State) : Prop :=
  DrvFrame env p s₀ s ∧
    p'.argv = p.argv ∧ p'.argp = p.argp ∧ p'.args = p.args ∧ p'.sp = p.sp ∧
    p'.stackLo = p.stackLo ∧ p'.R = p.R ∧ s.dit = s₀.dit ∧
    (p'.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p'.cap = if p.cap = 0 then 4 else 2 * p.cap)) ∧
    p.b + drvUsedPhys p ≤ p'.b + drvUsedPhys p' ∧
    p.n + drvUsedCount p ≤ p'.n + drvUsedCount p' ∧ p.t + drvUsedBytes p ≤ p'.t + drvUsedBytes p' ∧
    DrvMem H E env p' s

/-- A register, flags and `pc` change keeps `TokPostM`. -/
theorem tokPostM_regs {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p p' : DrvArgs} {s₀ w : State}
    (h : TokPostM H E env p p' s₀ w) (R : RegFile) (ps : PState) (pc : BitVec 64) :
    TokPostM H E env p p' s₀ { w with regs := R, pstate := ps, pc := pc } := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ := h
  exact ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3,
    drvMem_of_frame hH hE hd hd.1 rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl⟩

/-- A slot representation depends only on memory. -/
theorem slotRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {s s' : State} (hm : s'.mem = s.mem) (x : Option SlotPub) (c : Option Ctx)
    (h : SlotRep C env s x c) : SlotRep C env s' x c := by
  cases x <;> cases c <;> simp only [SlotRep] at h ⊢
  exact ⟨hC.frame env _ _ s s' h.1 (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩), h.2⟩

theorem drvRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {p : DrvArgs} {s s' : State} (hm : s'.mem = s.mem) {st : St} (h : DrvRep C env p s st) :
    DrvRep C env p s' st :=
  ⟨h.1, h.2.1, fun x hx => slotRep_mem hC hm x.1 x.2 (h.2.2 x hx)⟩

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The final state of the tail. -/
def tailS (R : RegFile) (ps : PState) (pc : BitVec 64) (w : State) : State := { w with regs := R, pstate := ps, pc := pc }

end Q786

end
end

section
section
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [awc_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add]

theorem exec_addspr (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rw [addWC_add]

theorem exec_cbz64 (s : State) (off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.cbz .W64 false (.gpr d) off) s
      = { s with pc := if s.regs.read d = 0#64 then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : s.regs.read d = 0#64
  · simp only [if_pos hz]
    rw [if_pos (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl
  · simp only [if_neg hz]
    rw [if_neg (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl

theorem exec_cmpi0 (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) 0#12 false) s
      = { s with pstate := cmp64 (s.regs.read n) 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [addWC_add]

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem exec_stp (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC]

theorem eff_stp (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

end Q788

end
end

section
section
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

/-- Change registers, stack pointer, `pc` and flags: keeps `CallInv` with `sp := p.sp` when the
registers outside `x0`–`x18` agree. -/
theorem callInv_set {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, sp := p.sp, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, _, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, fun _ => rfl, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- The shadow invariant. -/
def WInv (p : DrvArgs) (s₀ : Bool → State) (R : BitVec 64 → Prop) (Y : Bool → State) : Prop :=
  CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := 0#64 }) R

theorem wInv_of {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) : WInv p s₀ R S :=
  callInv_set h (fun b => (S b).regs) 0#64 (fun b => (S b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_set {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (Rf : Bool → RegFile) (spf pcf : Bool → BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    WInv p s₀ R (fun b => { Y b with regs := Rf b, sp := spf b, pc := pcf b, pstate := ps b }) :=
  callInv_set h Rf 0#64 ps hpub

/-- Back to `CallInv` once the stack pointer is `p.sp` again. -/
theorem callInv_of_wInv {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (pc' : BitVec 64) :
    CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := pc' }) R :=
  callInv_set h (fun b => (Y b).regs) pc' (fun b => (Y b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_good {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) : Good Y := fun b => h.good b

theorem wInv_low {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (i : BitVec 5) (hi : 18 < i.toNat) :
    (Y false).regs.read i = (Y true).regs.read i :=
  h.low.1 i (by simp [drvSec]; omega)

theorem callInv_frame {p : DrvArgs} {s₀ S : Bool → State} {R R' : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (hR : ∀ a, DrvScratch p a ∨ R a → DrvScratch p a ∨ R' a) :
    CallInv p s₀ S R' :=
  ⟨h.good, h.il, h.sp, h.envok, fun b => memFrame_mono (h.fr b) hR, h.pv, h.os, h.tp, h.low⟩

/-- An 8-byte store to the scratch stack (values may differ in the two runs: the scratch stack is
secret) keeps `CallInv`. -/
theorem callInv_storeS {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea pc' : BitVec 64) (v : Bool → BitVec 64)
    (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea (v b), pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) (v b) (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 (v b) (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    refine ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => ?_, l8, rfl, l10, l11, l12, l13, l14, l15⟩
    have hoff : Off a ea 8 := off_of_ne (fun i hi e => ha (Or.inr (e ▸ hscr i hi)))
    simp only
    rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
    exact l7 a ha

theorem wInv_store {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (ea : BitVec 64) (v pcf : Bool → BitVec 64)
    (hw : ∀ b, RwN (Y b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    WInv p s₀ R (fun b => { Y b with mem := (Y b).mem.write64 ea (v b), pc := pcf b }) :=
  callInv_storeS h ea 0#64 v hw hR hscr hni

/-- Change `sp` and `pc` in both runs alike: keeps `LowEq`. -/
theorem lowEq_sppc {S : Secrets} {u v : State} (h : LowEq S u v) (x y : BitVec 64) :
    LowEq S { u with sp := x, pc := y } { v with sp := x, pc := y } := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := h
  exact ⟨l1, l2, l3, l4, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩

/-- Two 8-byte ranges at offsets `a`, `c` from one base are apart. -/
theorem apart_q (q : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (q + BitVec.ofNat 64 a) 8 (q + BitVec.ofNat 64 c) 8 := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The scratch stack between `stackLo` and `sp`. -/
theorem scr_q {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0x30) : DrvScratch p (p.sp - 0x30#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Q788

end
end

section
section
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- One effect-free instruction on states under `WInv`. -/
theorem wstepA {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : WInv p s₀ R Y) (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (Y b) = f b (Y b))
    (h : TReach k St (fun b => f b (Y b)) Q) : TReach k St Y Q :=
  tstepA _ o i f hdec rfl ho h4 hi hcov hbase (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1)
      (by rw [hpc b]; exact hnl.2)) hx h

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

/-- `p.sp - 0x30` is 16-byte aligned. -/
theorem q_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0x30 ≤ p.sp.toNat) :
    (p.sp - 0x30#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem rwN_q {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (hW : WInv p s₀ R Y) (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (b : Bool) (o : Nat) (ho : o + 8 ≤ 0x30) :
    RwN (Y b).mem (p.sp - 0x30#64 + BitVec.ofNat 64 o) 8 := fun i hi => by
  have hs := scr_q hlo o i (by omega)
  exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hstk b _ hs).1

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `stp xa, xc, [sp, #oo]` in a frame `sp = p.sp - 0x30` under `WInv`. -/
theorem wstp {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : Nat)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hoo : oo + 16 ≤ 0x30)
    (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o)) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (h : WInv p s₀ R (fun b => { Y b with
        mem := ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { Y b with
        mem := ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St Y Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  let ea := p.sp - 0x30#64 + BitVec.ofNat 64 oo
  have hw1 : ∀ b, RwN (Y b).mem ea 8 := fun b => rwN_q hW hstk hlo b oo (by omega)
  have hw2 : ∀ b, RwN (Y b).mem (ea + 8#64) 8 := fun b => by
    rw [q_add8]; exact rwN_q hW hstk hlo b (oo + 8) (by omega)
  have hea : ∀ b, (Y b).sp + BitVec.ofNat 64 oo = ea := fun b => by rw [hsp b]
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b s => { s with
      mem := (s.mem.write64 ea (s.regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) (s.regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 })
    hdec rfl ho h4 (by simp) (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => by rw [exec_stp _ _ _ _ _ ha hc (hqa b) (hea b) (hw1 b) (hw2 b), q_add8, hpc b])
    (fun b => eff_stp _ _ _ _ _ _ (wInv_good hW b).2.2 (hqa b) (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have ni : ∀ (b : Bool) (j i : Nat), j + i < 0x30 → ¬ InImage (p.sp - 0x30#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    fun b j i hji => (hstk b _ (scr_q hlo j i hji)).2
  have hW1 := wInv_store hW ea (fun b => (Y b).regs.read a) (fun _ => 0#64) hw1
    (fun i hi => hRs _ (scr_q hlo oo i (by omega))) (fun i hi => scr_q hlo oo i (by omega))
    (fun i hi => ni false oo i (by omega))
  have hW2 := wInv_store hW1 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) (fun b => (Y b).regs.read c)
    (fun _ => BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun b => by
      have := hw2 b; rw [q_add8] at this
      exact fun i hi => isRw_of_pv (write64_pv _ (hw1 b) _).1 (write64_pv _ (hw1 b) _).2 (this i hi))
    (fun i hi => hRs _ (scr_q hlo (oo + 8) i (by omega))) (fun i hi => scr_q hlo (oo + 8) i (by omega))
    (fun i hi => ni false (oo + 8) i (by omega))
  exact h hW2

/-- `write_u64`'s prologue, first half: `sub sp`, `stp x20, x19`, `add x19`, `mov w20`. -/
theorem wu_h1 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x1003718#64) (hsp : ∀ b, (Y b).sp = p.sp)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x1003728#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b, (T b).regs.read 19#5 = p.sp - 0x30#64 + 8#64) → (∀ b, (T b).regs.read 20#5 = 8#64) →
      (∀ b (i : BitVec 5), i ≠ 19#5 → i ≠ 20#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = (Y b).regs.read 20#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = (Y b).regs.read 19#5) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- sub sp, sp, #0x30
  refine wstepA htl 0x2718 (.addSubImm .W64 .SUB .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp - 0x30#64, pc := 0x100371c#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by
      rw [exec_subsp, hpc b, hsp b]
      simp only [show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl,
        show (0x1003718#64 : BitVec 64) + 4#64 = 0x100371c#64 by decide]) ?_
  have hW1 := wInv_set hW (fun b => (Y b).regs) (fun _ => p.sp - 0x30#64) (fun _ => 0x100371c#64)
    (fun b => (Y b).pstate) pY
  -- stp x20, x19, [sp, #32]
  refine wstp htl 0x271c 20#5 19#5 0x20 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW1 hRs hstk hlo hal (fun _ => rfl) (fun _ => rfl) ?_
  intro hW2
  -- add x19, sp, #8
  refine wstepA htl 0x2720 (.addSubImm .W64 .ADD (.gpr 19#5) .sp 0x8#12 false)
    (fun b s => { s with regs := s.regs.write 19#5 (p.sp - 0x30#64 + 8#64), pc := 0x1003724#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x271c) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x2720) by decide)
    (fun b => by
      rw [exec_addspr _ _ _ rfl]
      simp only [show (0x8#12 : BitVec 12).setWidth 64 = 8#64 by rfl,
        show BitVec.ofNat 64 (0x1001000 + 0x271c) + 4#64 + 4#64 = 0x1003724#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 19#5 (p.sp - 0x30#64 + 8#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW3 := wInv_set hW2 R1 (fun _ => p.sp - 0x30#64) (fun _ => 0x1003724#64) (fun b => (Y b).pstate) p1
  -- mov w20, #8
  refine wstepA htl 0x2724 (.moveWide .W32 .MOVZ (.gpr 20#5) 8#16 0)
    (fun b s => { s with regs := s.regs.write 20#5 8#64, pc := 0x1003728#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl]
      simp only [show (8#16 : BitVec 16).zeroExtend 64 = 8#64 by rfl,
        show (0x1003724#64 : BitVec 64) + 4#64 = 0x1003728#64 by decide]) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 20#5 8#64
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · rfl
    · exact p1 i hi
  have hW4 := wInv_set hW3 R2 (fun _ => p.sp - 0x30#64) (fun _ => 0x1003728#64) (fun b => (Y b).pstate) p2
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8) := by
    rw [BitVec.add_assoc]; rfl
  refine h _ hW4 (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b i n19 n20 => ?_)
    (fun b => ?_) (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R2 b).read 19#5 = _; simp [R2, R1, rd_write]
  · show (R2 b).read 20#5 = _; simp [R2, rd_write]
  · show (R2 b).read i = _; simp only [R2, R1, rd_write, n19, n20, if_false]
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x20) ((Y b).regs.read 20#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) ((Y b).regs.read 19#5)).read64 (p.sp - 0x30#64 + 0x20#64) = _
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x20) ((Y b).regs.read 20#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) ((Y b).regs.read 19#5)).read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = _
    rw [e28]
    exact read64_write64_same _ _ _

/-- `write_u64`'s prologue, second half: `stp x29, x30`, `add x29`, `str x0, [sp, #8]`. -/
theorem wu_h2 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x1003728#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x1003734#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b (i : BitVec 5), i ≠ 29#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = (Y b).regs.read 29#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = (Y b).regs.read 30#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64)) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) =
        (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64)) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  -- stp x29, x30, [sp, #16]
  refine wstp htl 0x2728 29#5 30#5 0x10 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW hRs hstk hlo hal (fun b => by rw [hpc b] <;> rfl) hsp ?_
  intro hW1
  -- add x29, sp, #16
  refine wstepA htl 0x272c (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x10#12 false)
    (fun b s => { s with regs := s.regs.write 29#5 (p.sp - 0x30#64 + 0x10#64), pc := 0x1003730#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x2728) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x272c) by decide)
    (fun b => by
      rw [exec_addspr _ _ _ rfl]
      simp only [show (0x10#12 : BitVec 12).setWidth 64 = 0x10#64 by rfl, hsp b,
        show BitVec.ofNat 64 (0x1001000 + 0x2728) + 4#64 + 4#64 = 0x1003730#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 29#5 (p.sp - 0x30#64 + 0x10#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x1003730#64) (fun b => (Y b).pstate) p1
  -- str x0, [sp, #8]
  let M1 : Bool → Memory := fun b => ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x10)
    ((Y b).regs.read 29#5)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8)) ((Y b).regs.read 30#5)
  have hqa : ∀ b, ((Y b).sp &&& 0b1111#64 == 0#64) = true := fun b => by
    rw [hsp b]; exact spAligned_of hqal
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x2730)) 0x2730 .X64 (.gpr 0#5) (.Offset .sp 8#64)
    (p.sp - 0x30#64 + BitVec.ofNat 64 8) (fun b => (Y b).regs.read 0#5) rfl rfl (by decide) (by decide)
    (wInv_good hW2) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW2 b).2.1 (by show (0x1003730#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x1003730#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, CpuState.spAligned, hqa b])
    (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b])
    (fun b => rwN_q hW2 hstk hlo b 8 (by decide))
    (fun b => by
      show (R1 b).read 0#5 = _
      simp [R1, rd_write]) ?_
  have hW3 := wInv_store hW2 (p.sp - 0x30#64 + BitVec.ofNat 64 8) (fun b => (Y b).regs.read 0#5)
    (fun _ => 0x1003734#64) (fun b => rwN_q hW2 hstk hlo b 8 (by decide))
    (fun i hi => hRs _ (scr_q hlo 8 i (by omega))) (fun i hi => scr_q hlo 8 i (by omega))
    (fun i hi => (hstk false _ (scr_q hlo 8 i (by omega))).2)
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8) := by
    rw [BitVec.add_assoc]; rfl
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  refine TReach.congr (S' := fun b => { Y b with regs := R1 b, mem := (M1 b).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 8) ((Y b).regs.read 0#5), pc := 0x1003734#64 })
    (fun b => by
      show _ = { Y b with regs := R1 b, mem := (M1 b).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 8) ((Y b).regs.read 0#5), pc := 0x1003734#64 }
      simp only [Mem.writeSized]
      congr 1) ?_
  refine h _ hW3 (fun _ => rfl) hsp (fun b i n29 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R1 b).read i = _; simp only [R1, rd_write, n29, if_false]
  · show ((M1 b).write64 _ _).read64 _ = _
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · show ((M1 b).write64 _ _).read64 _ = _
    rw [e18, read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · show ((M1 b).write64 _ _).read64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x20) = _
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
  · show ((M1 b).write64 _ _).read64 _ = _
    rw [e28, read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]

/-- From `0x1003734` (first pass) to `write`'s entry. -/
theorem wu_mid {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hpc : ∀ b, (Y b).pc = 0x1003734#64)
    (hx19 : ∀ b, (Y b).regs.read 19#5 = p.sp - 0x30#64 + 8#64) (hx20 : ∀ b, (Y b).regs.read 20#5 = 8#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = writeAddr) →
      (∀ b, (T b).regs.read 0#5 = 1#64) → (∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 8#64) →
      (∀ b, (T b).regs.read 2#5 = 8#64) → (∀ b, (T b).regs.read 30#5 = 0x1003748#64) →
      (∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem = (Y b).mem) → (∀ b, (T b).sp = (Y b).sp) → (∀ b, (T b).os = (Y b).os) →
      (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- mov w0, #1
  refine wstepA htl 0x2734 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x1003738#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; rfl) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 0#5 1#64
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW1 := wInv_set hW R1 (fun b => (Y b).sp) (fun _ => 0x1003738#64) (fun b => (Y b).pstate) p1
  -- cbz x20 (not taken)
  refine wstepA htl 0x2738 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x100373c#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : ((Y b).regs.write 0#5 1#64).read 20#5 = 8#64 := by simp [rd_write, hx20 b]
      simp only [this, show (8#64 : BitVec 64) ≠ 0#64 by decide, if_false]
      rfl) ?_
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x100373c#64) (fun b => (Y b).pstate) p1
  -- mov x1, x19
  refine wstepA htl 0x273c (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 1#5 (p.sp - 0x30#64 + 8#64), pc := 0x1003740#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : ((Y b).regs.write 0#5 1#64).read 19#5 = p.sp - 0x30#64 + 8#64 := by simp [rd_write, hx19 b]
      simp only [this]
      rfl) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 (p.sp - 0x30#64 + 8#64)
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · rfl
    · exact p1 i hi
  have hW3 := wInv_set hW2 R2 (fun b => (Y b).sp) (fun _ => 0x1003740#64) (fun b => (Y b).pstate) p2
  -- mov x2, x20
  refine wstepA htl 0x2740 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 2#5 8#64, pc := 0x1003744#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : (((Y b).regs.write 0#5 1#64).write 1#5 (p.sp - 0x30#64 + 8#64)).read 20#5 = 8#64 := by simp [rd_write, hx20 b]
      simp only [this]
      rfl) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 8#64
  have p3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := fun i hi => by
    simp only [R3, rd_write]; split
    · rfl
    · exact p2 i hi
  have hW4 := wInv_set hW3 R3 (fun b => (Y b).sp) (fun _ => 0x1003744#64) (fun b => (Y b).pstate) p3
  -- bl write
  refine wstepA htl 0x2744 (.bl 0xb678#64)
    (fun b s => { s with regs := s.regs.write 30#5 0x1003748#64, pc := writeAddr })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]
      simp only [show (0x1003744#64 : BitVec 64) + 4#64 = 0x1003748#64 by decide,
        show (0x1003744#64 : BitVec 64) + 0xb678#64 = writeAddr by decide]) ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 0x1003748#64
  have p4 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R4 false).read i = (R4 true).read i := fun i hi => by
    simp only [R4, rd_write]; split
    · rfl
    · exact p3 i hi
  have hW5 := wInv_set hW4 R4 (fun b => (Y b).sp) (fun _ => writeAddr) (fun b => (Y b).pstate) p4
  refine h _ hW5 (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · show (R4 b).read 0#5 = _; simp [R4, R3, R2, R1, rd_write]
  · show (R4 b).read 1#5 = _; simp [R4, R3, R2, rd_write]
  · show (R4 b).read 2#5 = _; simp [R4, R3, rd_write]
  · show (R4 b).read 30#5 = _; simp [R4, rd_write]
  · show (R4 b).read i = _
    have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
    have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [R4, R3, R2, R1, rd_write, n0, n1, n2, n30, if_false]

/-- `write_u64`'s epilogue from `0x100375c`. -/
theorem wu_tail {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x100375c#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = 1#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (Y b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (Y b).os) →
      TReach k St V Q) :
    TReach k St Y Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  -- ldp x20, x19, [sp, #32]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x275c)) 0x275c 20#5 19#5 (.Offset .sp 0x20#64)
    (p.sp - 0x30#64 + 0x20#64) (fun _ => sv20) (fun _ => sv19) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW) (fun b => by rw [hpc b] <;> rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b] <;> decide) (by rw [hpc b] <;> decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b])
    (fun b => rwN_q hW hstk hlo b 0x20 (by decide))
    (fun b => by rw [e28]; exact rwN_q hW hstk hlo b 0x28 (by decide))
    (fun b => hm20 b) (fun b => hm19 b) ?_
  let RG7 : Bool → RegFile := fun b => (((Y b).regs).write 20#5 sv20).write 19#5 sv19
  have pRG7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG7 false).read i = (RG7 true).read i := fun i hi => by
    simp only [RG7, rd_write]; split
    · rfl
    split
    · rfl
    · exact pY i hi
  have hW7 := wInv_set hW RG7 (fun b => (Y b).sp) (fun _ => 0x1003760#64) (fun b => (Y b).pstate) pRG7
  -- ldp x29, x30, [sp, #16]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x2760)) 0x2760 29#5 30#5 (.Offset .sp 0x10#64)
    (p.sp - 0x30#64 + 0x10#64) (fun _ => sv29) (fun _ => r) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW7) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW7 b).2.1 (by show (0x1003760#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x1003760#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b, ldpS])
    (fun b => rwN_q hW hstk hlo b 0x10 (by decide))
    (fun b => by rw [e18]; exact rwN_q hW hstk hlo b 0x18 (by decide))
    (fun b => hm29 b) (fun b => hm30 b) ?_
  let RG8 : Bool → RegFile := fun b => ((RG7 b).write 29#5 sv29).write 30#5 r
  have pRG8 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG8 false).read i = (RG8 true).read i := fun i hi => by
    simp only [RG8, rd_write]; split
    · rfl
    split
    · rfl
    · exact pRG7 i hi
  have hW8 := wInv_set hW7 RG8 (fun b => (Y b).sp) (fun _ => 0x1003764#64) (fun b => (Y b).pstate) pRG8
  -- add sp, sp, #0x30
  refine wstepA htl 0x2764 (.addSubImm .W64 .ADD .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp, pc := 0x1003768#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW8 (fun _ => rfl)
    (fun b => by
      rw [exec_addsp]
      simp only [ldpS]
      rw [hsp b, show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl, BitVec.sub_add_cancel]
      rfl) ?_
  have hW9 := wInv_set hW8 RG8 (fun _ => p.sp) (fun _ => 0x1003768#64) (fun b => (Y b).pstate) pRG8
  -- ret
  refine wstepA htl 0x2768 (.ret (.gpr 30#5)) (fun b s => { s with pc := r })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW9 (fun _ => rfl)
    (fun b => by
      rw [exec_ret]
      simp [ldpS, rd_write]) ?_
  have hW10 := wInv_set hW9 RG8 (fun _ => p.sp) (fun _ => r) (fun b => (Y b).pstate) pRG8
  have hV := callInv_of_wInv hW10 r
  refine h _ hV (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun b => ?_) (fun b => rfl)
  · show (RG8 b).read 20#5 = sv20; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 19#5 = sv19; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 29#5 = sv29; simp [RG8, rd_write]
  · show (RG8 b).read 30#5 = r; simp [RG8, rd_write]
  · show (RG8 b).read i = _
    have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
    have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
    have n29 : i ≠ 29#5 := fun e => by rw [e] at h2; simp at h2
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [RG8, RG7, rd_write, n19, n20, n29, n30, if_false]
  · show (RG8 b).read 0#5 = 1#64; simp [RG8, RG7, rd_write, hx0 b]

/-- From `write`'s return (`0x1003748`) to `write_u64`'s return. -/
theorem wu_after {p : DrvArgs} {s₀ U : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R U)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (U b).pc = 0x1003748#64) (hsp : ∀ b, (U b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (U b).regs.read 0#5 = 8#64) (hx20 : ∀ b, (U b).regs.read 20#5 = 8#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (U b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (U b).os) →
      TReach k St V Q) :
    TReach k St U Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  -- cmp x0, #0
  refine wstepA htl 0x2748 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun _ s => { s with pstate := cmp64 8#64 0#64, pc := 0x100374c#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW hpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hx0 b, hpc b]; rfl) ?_
  have hW1 := wInv_set hW (fun b => (U b).regs) (fun b => (U b).sp) (fun _ => 0x100374c#64)
    (fun _ => cmp64 8#64 0#64) (fun i hi => wInv_low hW i (by omega))
  -- add x19, x19, x0
  refine wstepA htl 0x274c (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 19#5 (s.regs.read 19#5 + 8#64), pc := 0x1003750#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl]; simp only [hx0 b]; rfl) ?_
  have hW2 := wInv_set hW1 (fun b => (U b).regs.write 19#5 ((U b).regs.read 19#5 + 8#64))
    (fun b => (U b).sp) (fun _ => 0x1003750#64) (fun _ => cmp64 8#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- sub x20, x20, x0
  refine wstepA htl 0x2750 (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 20#5 0#64, pc := 0x1003754#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl]
      simp only [rd_write, show (20#5 : BitVec 5) ≠ 19#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
        if_false, hx0 b, hx20 b]
      rfl) ?_
  have hW3 := wInv_set hW2 (fun b => ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 8#64)).write 20#5 0#64)
    (fun b => (U b).sp) (fun _ => 0x1003754#64) (fun _ => cmp64 8#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rfl
      split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- b.gt 0x1003734
  refine wstepA htl 0x2754 (.bCond .GT 0xffffffffffffffe0#64) (fun b s => { s with pc := 0x1003734#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]
      simp only [show ConditionHolds .GT (cmp64 8#64 0#64) = true by decide, if_true,
        show (0x1003754#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0x1003734#64 by decide]) ?_
  let RG : Bool → RegFile := fun b =>
    ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 8#64)).write 20#5 0#64
  have pRG : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG false).read i = (RG true).read i := fun i hi => by
    simp only [RG, rd_write]; split
    · rfl
    split
    · rw [wInv_low hW 19#5 (by decide)]
    · exact wInv_low hW i (by omega)
  have hW4 := wInv_set hW3 RG (fun b => (U b).sp) (fun _ => 0x1003734#64) (fun _ => cmp64 8#64 0#64) pRG
  -- mov w0, #1
  refine wstepA htl 0x2734 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x1003738#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  let RG5 : Bool → RegFile := fun b => (RG b).write 0#5 1#64
  have pRG5 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG5 false).read i = (RG5 true).read i := fun i hi => by
    simp only [RG5, rd_write]; split
    · rfl
    · exact pRG i hi
  have hW5 := wInv_set hW4 RG5 (fun b => (U b).sp) (fun _ => 0x1003738#64) (fun _ => cmp64 8#64 0#64) pRG5
  -- cbz x20, 0x100375c
  refine wstepA htl 0x2738 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x100375c#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW5 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : (RG5 b).read 20#5 = 0#64 := by simp [RG5, RG, rd_write]
      simp only [this, if_true]
      rfl) ?_
  have hW6 := wInv_set hW5 RG5 (fun b => (U b).sp) (fun _ => 0x100375c#64) (fun _ => cmp64 8#64 0#64) pRG5
  refine wu_tail htl hW6 hstk hlo hal (fun _ => rfl) (fun b => hsp b) (fun b => by simp [RG5, rd_write])
    sv20 sv19 sv29 r (fun b => hm20 b) (fun b => hm19 b) (fun b => hm29 b) (fun b => hm30 b) ?_
  intro V hV hpcV h20 h19 h29 h30 hcs h0 hos
  refine h V hV hpcV h20 h19 h29 h30 (fun b i h1 h2 => ?_) h0 hos
  rw [hcs b i h1 h2]
  have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
  have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
  have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
  show (RG5 b).read i = _
  simp only [RG5, RG, rd_write, n0, n19, n20, if_false]


end Q788

end
end

section
section
/-!
# q788: the `write(1, buf, 8)` call inside `write_u64`, and `write_u64` from `main`
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem lowEq_of_wInv {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (hsp : (Y false).sp = (Y true).sp) (hpc : (Y false).pc = (Y true).pc) :
    LowEq (drvSec p false) (Y false) (Y true) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := h.low
  exact ⟨l1, l2, l3, l4, l5, l6, l7, hsp, hpc, l10, l11, l12, l13, l14, l15⟩

theorem q8_toNat {p : DrvArgs} (hlo : 0x30 ≤ p.sp.toNat) (o : Nat) (ho : o ≤ 0x30) :
    (p.sp - 0x30#64 + BitVec.ofNat 64 o).toNat = p.sp.toNat - 0x30 + o := by
  have := p.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The call `write(1, sp + 8, 8)` at `0x1003744` (entry `writeAddr`). -/
theorem wu_call {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hW : WInv p s₀ R T)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (T b))
    (hpc : ∀ b, (T b).pc = writeAddr) (hsp : ∀ b, (T b).sp = p.sp - 0x30#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = 1#64) (h1 : ∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 8#64)
    (h2 : ∀ b, (T b).regs.read 2#5 = 8#64) (h30 : ∀ b, (T b).regs.read 30#5 = 0x1003748#64)
    (h : ∀ U : Bool → State, WInv p (fun b => { s₀ b with os := (U b).os }) R U →
      (∀ b, (U b).pc = 0x1003748#64) → (∀ b, (U b).sp = p.sp - 0x30#64) →
      (∀ b, (U b).regs.read 0#5 = 8#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b (o : Nat), 8 ≤ o → o + 8 ≤ 0x30 →
        (U b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o) = (T b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o)) →
      (∀ b, ∃ t, (U b).os = { (T b).os with trace := t }) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hlo30 : 0x30 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal hlo30
  have hQ : (p.sp - 0x30#64).toNat = p.sp.toNat - 0x30 := by
    have := q8_toNat hlo30 0 (by omega); simpa using this
  have hB : (p.sp - 0x30#64 + 8#64).toNat = p.sp.toNat - 0x30 + 8 := q8_toNat hlo30 8 (by omega)
  let pp : PlainArgs IoArgs := ⟨secArgs p, p.stackLo, ⟨p.sp - 0x30#64 + 8#64, 8, 0⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hsp b, hQ]; simp only [drvStackNeed] at hlo; omega, by rw [hsp b, hQ]; omega,
      fun x hx => ?_⟩
    rw [hsp b] at hx
    have hx' : DrvScratch p x := by
      unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hQ] at hx; omega
    obtain ⟨hrw, hni⟩ := hstk b x hx'
    exact ⟨isRw_of_pv (hW.pv b x).1 (hW.pv b x).2 hrw, hni⟩
  have hbuf : ∀ b, RwN (T b).mem (p.sp - 0x30#64 + 8#64) 8 := fun b => rwN_q hW hstk hlo b 8 (by decide)
  have hargs : ∀ b, ArgsAt (T b) (writeShape pp).args := fun b => by
    refine ⟨fun i hi _ => ?_, fun j hj => ?_⟩
    · simp only [writeShape, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
    · simp only [writeShape, List.length_cons, List.length_nil] at hj; omega
  have hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites writeAddr ∧
      (PlainPre pp.sec pp.stackLo (writeShape pp) (T b) ∧ StdoutOk (T b) ∧
        (T b).mem.canRead pp.arg.buf (min pp.arg.n maxRwCount) = true ∧
        pp.arg.buf.toNat + pp.arg.n ≤ 2 ^ 48) := fun b => by
    refine ⟨hW.envok b, (hW.good b).2.2, by rw [hsp b]; exact hqal, by show (T b).regs.read 30#5 ∈ _; rw [h30 b]; decide,
      ⟨hargs b, by simp [writeShape], by simp [writeShape], by simp [writeShape],
        fun i hi hs => hs.2 (bitvec5_cases i (by simpa [writeShape] using hi)),
        by simp [pp, secArgs, drvSec], ?_, ?_, by simp [writeShape], ?_, by simp [writeShape], hsk b⟩,
      hout b, ?_, ?_⟩
    · intro x hx
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      refine ⟨show (8 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (p.sp - 0x30#64 + 8#64).toNat + 8 ≤ 2 ^ 64
      rw [hB]; omega
    · intro x hx a ha
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, a2⟩ := ha
      have : a = p.sp - 0x30#64 + 8#64 + BitVec.ofNat 64 (a.toNat - (p.sp - 0x30#64 + 8#64).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
        have := a.isLt
        simp only at a1 a2
        rw [hB] at a1 a2
        omega
      have hrw := hbuf b (a.toNat - (p.sp - 0x30#64 + 8#64).toNat) (by simp only at a2; omega)
      rw [← this] at hrw
      exact ⟨⟨_, hrw.1, rfl⟩, hrw.2⟩
    · intro x hx a ha hsb
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, -⟩ := ha
      unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      simp only at a1
      rw [hB] at a1
      omega
    · show (T b).mem.canRead (p.sp - 0x30#64 + 8#64) (min 8 maxRwCount) = true
      rw [show min 8 maxRwCount = 8 by decide]
      exact canRead_rw (hbuf b)
    · show (p.sp - 0x30#64 + 8#64).toNat + 8 ≤ 2 ^ 48
      rw [hB]; omega
  have hlowT := lowEq_of_wInv hW (by rw [hsp, hsp]) (by rw [hpc, hpc])
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]
      · rw [h2, h2]) hlowT
  refine treach_call (Q := Q) hio.write pp hpc (fun b => (hW.good b).2.1) hW.il
    (fun b hc => ?_) hpre hlow (fun b => ?_) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, h30 b] at hc
      revert hc; decide
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hW.good b).2.1] at hc <;> cases hc
  · intro u hu hr
    rcases hst b u hu hr with hm | hm
    · exact Or.inl hm
    · right; rw [hsp b, hQ]; omega
  intro w U hcs hil hlowU hpost
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5) (stackBelow pp.stackLo (T false).sp)).Sub
      (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · exact h
      · simpa [drvSec] using h
    · rcases hx with h | h
      · exact h
      · right; unfold DrvScratch stackBelow; unfold stackBelow at h; rw [hsp false, hQ] at h
        obtain ⟨h1, h2⟩ := h; exact ⟨h1, by omega⟩
  have hlowU' := lowEq_mono hsub hlowU
  obtain ⟨_, hsyp, _⟩ := hpost false
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil, fun _ => rfl,
      fun b => envOk_of_kept (hW.envok b) (hpost b).1, fun b => ?_, fun b x => ?_, fun _ => rfl,
      fun b => ?_, lowEq_sppc hlowU' p.sp 0#64⟩
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2)
    (fun b o ho1 ho2 => ?_) (fun b => ⟨_, (hpost b).2.2.2.2⟩)
  · rw [(hpost b).2.1]; exact (hW.good b).2.2
  · have hf : MemFrame (fun a => DrvScratch p a ∨ R a) (s₀ b) (T b) := hW.fr b
    have := memFrame_trans hf (hpost b).2.2.1.2.1
    refine memFrame_mono this fun x hx => ?_
    rcases hx with hx | hx | hx
    · exact hx
    · exact hx.elim
    · left; unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hsp b, hQ] at hx
      obtain ⟨h1, h2⟩ := hx; exact ⟨h1, by omega⟩
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hW.pv b x).1, v1.trans (hW.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hW.tp b
  · exact (hpost b).2.2.1.1.2.1.trans (h30 b)
  · rw [(hpost b).2.2.1.1.2.2.1, hsp b]
  · exact (hpost b).2.2.2.1.trans (show len64 (min 8 maxRwCount) = 8#64 by decide)
  · refine read64_congr (P := fun a => ¬ (False ∨ stackBelow p.stackLo (T b).sp a))
      (fun a ha => ((hpost b).2.2.1.2.1 a ha).2.2) _ (fun i hi => ?_)
    rintro (hf | hsb)
    · exact hf
    · unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      have := q8_toNat hlo30 o (by omega)
      have h3 : (p.sp - 0x30#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat
          = p.sp.toNat - 0x30 + o + i := by
        rw [BitVec.toNat_add, this, BitVec.toNat_ofNat]
        have : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
      rw [h3] at hsb
      omega

/-- `bl write_u64` from `main`: the call at `0x1003718` with `x30 = r` writes the eight bytes of
`x0` to standard output and returns `1` to `r`, with the callee-saved registers kept and only the
trace of the operating-system state changed. -/
theorem treach_write_u64 {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ S R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (S b))
    (hpc : ∀ b, (S b).pc = 0x1003718#64) (r : BitVec 64) (hr : ∀ b, (S b).regs.read 30#5 = r)
    (h : ∀ V : Bool → State, CallInv p (fun b => { s₀ b with os := (V b).os }) V R →
      (∀ b, (V b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (S b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ∃ t, (V b).os = { (S b).os with trace := t }) →
      TReach k St V Q) :
    TReach k St S Q := by
  let R' : BitVec 64 → Prop := fun a => DrvScratch p a ∨ R a
  have hinv' : CallInv p s₀ S R' := callInv_frame hinv fun a ha => by
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hRs : ∀ x, DrvScratch p x → R' x := fun x hx => Or.inl hx
  have sv : ∀ i : BitVec 5, 18 < i.toNat → (S true).regs.read i = (S false).regs.read i :=
    fun i hi => (hinv.low.1 i (by simp [drvSec]; omega)).symm
  have hsv : ∀ (i : BitVec 5), 18 < i.toNat → ∀ b, (S b).regs.read i = (S false).regs.read i := by
    intro i hi b; cases b
    · rfl
    · exact sv i hi
  refine wu_h1 htl (wInv_of hinv') hRs hstk hlo hal hpc hinv.sp ?_
  intro T1 hW1 hpc1 hsp1 h19 h20 hr1 hm20 hm19 hos1 _
  refine wu_h2 htl hW1 hRs hstk hlo hal hpc1 hsp1 ?_
  intro T2 hW2 hpc2 hsp2 hr2 hm29 hm30 hm20' hm19' hos2 _
  refine wu_mid htl hW2 hpc2 (fun b => by rw [hr2 b 19#5 (by decide), h19 b])
    (fun b => by rw [hr2 b 20#5 (by decide), h20 b]) ?_
  intro T3 hW3 hpc3 h0 h1 h2 h30 hr3 hm3 hsp3 hos3 _
  have hos3' : ∀ b, (T3 b).os = (S b).os := fun b => by rw [hos3, hos2, hos1]
  refine wu_call hio hst hW3 hstk hlo hsp48 hal
    (fun b => by unfold StdoutOk; rw [hos3' b]; exact hout b)
    hpc3 (fun b => by rw [hsp3, hsp2]) h0 h1 h2 h30 ?_
  intro U hWU hpcU hspU h0U hrU hmU hosU
  have hstk' : ∀ b a, DrvScratch p a → IsRw ({ s₀ b with os := (U b).os }).mem a ∧ ¬ InImage a := hstk
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  -- registers of `T3` back to `S`
  have r3 : ∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 20#5 → i ≠ 29#5 →
      (T3 b).regs.read i = (S b).regs.read i := fun b i a1 a2 n19 n20 n29 => by
    rw [hr3 b i a1 a2, hr2 b i n29, hr1 b i n19 n20]
  refine wu_after htl hWU hstk' hlo hal hpcU hspU h0U
    (fun b => by rw [hrU b 20#5 (by decide) (by decide), hr3 b 20#5 (by decide) (by decide),
      hr2 b 20#5 (by decide), h20 b])
    ((S false).regs.read 20#5) ((S false).regs.read 19#5) ((S false).regs.read 29#5) r
    (fun b => by
      rw [show p.sp - 0x30#64 + 0x20#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x20 from rfl,
        hmU b 0x20 (by decide) (by decide), hm3 b, ← show p.sp - 0x30#64 + 0x20#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x20 from rfl,
        hm20' b, hm20 b, hsv 20#5 (by decide) b])
    (fun b => by
      rw [e28, hmU b 0x28 (by decide) (by decide), hm3 b, ← e28, hm19' b, hm19 b, hsv 19#5 (by decide) b])
    (fun b => by
      rw [show p.sp - 0x30#64 + 0x10#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x10 from rfl,
        hmU b 0x10 (by decide) (by decide), hm3 b, ← show p.sp - 0x30#64 + 0x10#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x10 from rfl,
        hm29 b, hr1 b 29#5 (by decide) (by decide), hsv 29#5 (by decide) b])
    (fun b => by
      rw [e18, hmU b 0x18 (by decide) (by decide), hm3 b, ← e18, hm30 b, hr1 b 30#5 (by decide) (by decide), hr b])
    ?_
  intro V hV hpcV h20V h19V h29V _ hcsV h0V hosV
  have eo : (fun b => { s₀ b with os := (V b).os }) = (fun b => { s₀ b with os := (U b).os }) :=
    funext fun b => by rw [hosV b]
  refine h V ?_ hpcV (fun b i a1 a2 => ?_) h0V (fun b => ?_)
  · rw [eo]
    exact callInv_frame hV fun a ha => by
      rcases ha with h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
  · by_cases e19 : i = 19#5
    · subst e19; rw [h19V b, hsv 19#5 (by decide) b]
    by_cases e20 : i = 20#5
    · subst e20; rw [h20V b, hsv 20#5 (by decide) b]
    by_cases e29 : i = 29#5
    · subst e29; rw [h29V b, hsv 29#5 (by decide) b]
    have n19 : 19 ≠ i.toNat := fun e => e19 (BitVec.eq_of_toNat_eq e.symm)
    have n20 : 20 ≠ i.toNat := fun e => e20 (BitVec.eq_of_toNat_eq e.symm)
    have n29 : i.toNat ≠ 29 := fun e => e29 (BitVec.eq_of_toNat_eq e)
    rw [hcsV b i (by omega) (by omega), hrU b i a1 a2, r3 b i (by omega) a2 e19 e20 e29]
  · obtain ⟨t, ht⟩ := hosU b
    exact ⟨t, by rw [hosV b, ht, hos3' b]⟩

end Q788

end
end

section
section
/-!
# q788: leaf calls from `main` (`CtxOk.aeadFn`, `CtxOk.query`), and `write_u64` with its frame
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Change registers, `pc` and flags (the stack pointer stays). -/
theorem callInv_gen {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- `CallInv` from the current states themselves (an empty extra frame). -/
theorem callInv_self {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) : CallInv p S S (fun _ => False) :=
  ⟨h.good, h.il, h.sp, h.envok, fun b => memFrame_refl _ _, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ => rfl, h.low⟩

/-- `bl write_u64`, with the memory frame of the call. -/
theorem treach_write_u64' {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ S R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (S b))
    (hpc : ∀ b, (S b).pc = 0x1003718#64) (r : BitVec 64) (hr : ∀ b, (S b).regs.read 30#5 = r)
    (h : ∀ V : Bool → State, CallInv p (fun b => { s₀ b with os := (V b).os }) V R →
      (∀ b, (V b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (S b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ∃ t, (V b).os = { (S b).os with trace := t }) →
      (∀ b, MemFrame (DrvScratch p) (S b) (V b)) →
      TReach k St V Q) :
    TReach k St S Q := by
  have hstk' : ∀ b a, DrvScratch p a → IsRw (S b).mem a ∧ ¬ InImage a := fun b a ha =>
    ⟨isRw_of_pv (hinv.pv b a).1 (hinv.pv b a).2 (hstk b a ha).1, (hstk b a ha).2⟩
  refine treach_write_u64 hio htl hst (callInv_self hinv) hstk' hlo hsp48 hal hout hpc r hr ?_
  intro V hV hpcV hcs h0 hos
  have fV : ∀ b, MemFrame (DrvScratch p) (S b) (V b) := fun b =>
    memFrame_mono (hV.fr b) fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact hx.elim
  refine h V ⟨hV.good, hV.il, hV.sp, hV.envok, fun b => ?_, fun b x => ?_, fun _ => rfl,
    fun b => (hV.tp b).trans (hinv.tp b), hV.low⟩ hpcV hcs h0 hos fV
  · have := memFrame_trans (hinv.fr b) (fV b)
    exact memFrame_mono this fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact Or.inl hx
  · exact ⟨(hV.pv b x).1.trans (hinv.pv b x).1, (hV.pv b x).2.trans (hinv.pv b x).2⟩

end Q788

end
end

section
section
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `DrvMem` does not read the output trace. -/
theorem drvMem_os {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s : State}
    (hd : DrvMem H E env p s) (t : List TraceEvent) :
    DrvMem H E env p { s with os := { s.os with trace := t } } := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  refine ⟨d1, d2, ?_, ?_, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩
  · exact hH.frame env p.L p.R p.b p.n p.t s _ dH ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl,
      rfl, rfl⟩
  · exact hE.frame env p.O p.Q s _ dE ⟨fun a _ => ⟨rfl, rfl, rfl⟩, rfl⟩

/-- `drvMem_of_frame` with the output trace changed. -/
theorem drvMem_trace {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : ∃ t, s.os = { s₀.os with trace := t }) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env p s := by
  obtain ⟨t, ht⟩ := hos
  have h1 := drvMem_of_frame (s := { s with os := s₀.os }) hH hE hd hst hsp hpv hby rfl htp
  have h2 := drvMem_os hH hE h1 t
  have e : ({ { s with os := s₀.os } with os := { ({ s with os := s₀.os } : State).os with trace := t } } : State) = s := by
    rw [← ht]
  rw [e] at h2
  exact h2

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

/-- The interpreter's view of the slots survives a frame outside `main`'s frame and the scratch
stack. -/
theorem drvRep_frame {prog : Program} (hH : HeapOk_v2 prog H) (hC : CtxOk prog H E C) {s₀ s : State}
    (hd : DrvMem H E env p s₀)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    {st : St} (h : DrvRep C env p s₀ st) : DrvRep C env p s st := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  have hr := h3 x hx
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | none => cases x2 <;> simpa [SlotRep] using hr
  | some y =>
    cases x2 with
    | none => simp [SlotRep] at hr
    | some c =>
      obtain ⟨hc, r2, r3, r4⟩ := hr
      refine ⟨hC.frame env y.q c s₀ s hc fun a ha => ⟨(hpv a).1, (hpv a).2, hby a ?_⟩, r2, r3, r4⟩
      have hy : y ∈ p.ctxs := mem_ctxs (List.of_mem_zip hx).1
      obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
      obtain ⟨hL, -⟩ := dB.2.2.2.2.1 y hy
      have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2 _ hL
      intro hm
      apply ((hlive.2 a ?_).2.1) (hreg a hm).1
      obtain ⟨hq, a1, a2⟩ := ha
      have hb := hlive.1
      unfold ctxBlock at hb ⊢
      unfold InRange
      simp only at hb ⊢
      have hq8 : 8 ≤ y.q.toNat := by
        rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
        · exfalso
          rw [BitVec.toNat_sub] at hb
          simp only [BitVec.toNat_ofNat] at hb
          have := y.q.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hb
          simp only [ctxSize] at hb
          omega
        · exact hge
      have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        have := y.q.isLt
        omega
      rw [he] at hb ⊢
      constructor <;> omega

/-- A byte of a C string. -/
theorem cstr_byte {m : Memory} {a : BitVec 64} {bs : Bytes} (h : CStrAt m a bs) (j : Nat)
    (hj : j ≤ bs.length) : (bs ++ [0#8])[j]? = some (m.read8 (a + BitVec.ofNat 64 j)) := by
  rw [← h.2.2.1]
  unfold readBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Q788

end
end

section
section
/-!
# q788: `aead_of` (`0x1003808`), the `query:` command's AEAD from its letter

```
1003808 and w8, w0, #0xff        100381c b 0x1003a7c   (EVP_aead_chacha20_poly1305)
100380c cmp w8, #0x78            1003820 b 0x1003a88   (EVP_aead_xchacha20_poly1305)
1003810 b.eq 0x1003820           1003824 mov x0, xzr
1003814 cmp w8, #0x63            1003828 ret
1003818 b.ne 0x1003824
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop}

/-- One effect-free instruction under `CallInv` (registers, `pc`, flags). -/
theorem cstep {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i)
    (h : CallInv p s₀ (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) R →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, pc := pc', pstate := ps b }) hdec rfl ho h4 hi
    hcov hbase hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (callInv_gen hinv Rf pc' ps hpub))

theorem pub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) (hd : d.toNat ≤ 18) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  have : i ≠ d := fun e => hi (e ▸ hd)
  simp only [rd_write, this, if_false]
  exact hR i hi

end Q788

end
end

section
section
/-!
# q788: one round of the `query:` command: `bl EVP_AEAD_<getter>`, `bl write_u64`

From `0x1002390` on, the command calls each of the four getters on the AEAD (kept in `x24`) and
writes the result with `write_u64`; `QI` is what holds between the rounds.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: the `query:` command (`0x1002374`)

```
1002374 ldrb w0, [x27, #6]        1002390 bl EVP_AEAD_key_length      ...
1002378 cbz w0, malformed         1002394 bl write_u64                10023c0 bl EVP_AEAD_max_tag_len
100237c bl aead_of                1002398 cbz w0, exit(2)             10023c4 bl write_u64
1002380 cbz x0, malformed         100239c mov x0, x24                 10023c8 cbnz w0, next token
1002384 ldrb w8, [x27, #7]        10023a0 bl EVP_AEAD_nonce_length    10023cc b exit(2)
1002388 cbnz w8, malformed        ...
100238c mov x24, x0
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true, Bool.not_true, Bool.false_eq_true, if_false]; rfl
  · simp only [hz, if_false, Bool.false_eq_true, Bool.not_false, if_true]; rfl

theorem w32_zero (s : State) (d : BitVec 5) (v : BitVec 64) (hv : s.regs.read d = v) (hd : (d == 31#5) = false) :
    (s.readReg .W32 (.gpr d) == 0#64) = (v.setWidth 32 == 0#32) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, Bool.false_eq_true,
    if_false, hv]
  by_cases h : v.setWidth 32 = 0#32
  · rw [show BitVec.truncate 32 v = v.setWidth 32 from rfl, h]; rfl
  · have : BitVec.zeroExtend 64 (BitVec.truncate 32 v) ≠ 0#64 := by
      intro e; apply h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this ⊢
      simp only [BitVec.toNat_ofNat] at this ⊢
      have : v.toNat % 2 ^ 32 < 2 ^ 64 := by omega
      omega
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]

theorem setWidth8_32 (c : BitVec 8) : (c.setWidth 64).setWidth 32 = 0#32 ↔ c = 0#8 := by
  constructor
  · intro e
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    have := c.isLt; omega
  · intro e; subst e; rfl

end Q788

end
end

section
section
/-!
# q788: the dispatch's last probes with the loop index in its slot

q786's `DAt p s (slot p)` lets the slot at `p.sp + 0x70` hold anything. The `taglen:` probe's
`stur x24, [x29, #-0x30]` (`0x10018bc`) stores the index there, and the later probes keep it:
each inner call is run with the call states themselves as the frame's origin (`callInv_self`),
so its continuation sees that only the scratch stack changed (`callInv_comb`).
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: M17 (`drvOk_of_families`) with the slot carried to the last four commands

`dispatch'` is q786's `dispatch` with the last four probes replaced by the slot-keeping ones of
`ProbesS`, so `taglen:`, `query:`, `err` and `clear` are entered with `Q810D.CmdSX` (the loop index in
its slot). The other nine commands write the slot themselves and keep q786's `Q810D.CmdX`.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-! ## The command stubs (q786's, with `Q810D.CmdSX` for `taglen:`, `err` and `clear`) -/


end Q788

end
end

section
section
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

/-- The first-use indicator of a queue call that allocated `N`. -/
def firstOf (N : Live) : Nat := if N = [] then 0 else 1

/-- The token's parameter after a queue call. -/
def errNext (p : DrvArgs) (N : Live) (Q' : List (BitVec 32)) : DrvArgs :=
  { p with
    L := p.L ++ N
    b := p.b - firstOf N * errFirstPhys
    n := p.n - firstOf N * errFirstCount
    t := p.t - firstOf N * errFirstBytes
    O := p.O ++ N
    Q := Q' }

/-- A context object lies in a live block outside the queue's. -/
theorem ctxObj_live {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {x : SlotPub} (hx : x ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj x.q a) :
    InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hlive := hl.2 _ hL
  have hin : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
    obtain ⟨hq, a1, a2⟩ := ha
    have hb := hlive.1
    unfold ctxBlock at hb ⊢
    unfold InRange
    simp only at hb ⊢
    have hq8 : 8 ≤ x.q.toNat := by
      rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
      · exfalso
        rw [BitVec.toNat_sub] at hb
        simp only [BitVec.toNat_ofNat] at hb
        have := x.q.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hb
        simp only [ctxSize] at hb
        omega
      · exact hge
    have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := x.q.isLt
      omega
    rw [he]
    constructor <;> omega
  exact ⟨⟨_, hL, hin⟩, notInO dB hl.1 hL hnO hin⟩

theorem inRange_self {x : BitVec 64} {n : Nat} (h : 0 < n) : InRange x n x := by
  unfold InRange; omega

/-- `DrvBlocks` after a queue call: the first-use blocks are fresh and nonempty. -/
theorem drvBlocks_errNext {N : Live} {Q' : List (BitVec 32)} (hB : DrvBlocks p)
    (hpw : (p.L ++ N).Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {m : Memory} (hfr : ∀ e ∈ N, FreshBlock env.others p.L m e.1 e.2) :
    DrvBlocks (errNext p N Q') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have nL : ∀ e ∈ N, e ∉ p.L := fun e he hL =>
    (hfr e he).2.2.2.2 e.1 (inRange_self (hfr e he).2.1) |>.2.1 ⟨e, hL, inRange_self (hfr e he).2.1⟩
  have hpN : N.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) :=
    (List.pairwise_append.1 hpw).2.1
  have nN : N.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpN
    intro e f he _ h hef
    subst hef
    exact h e.1 (inRange_self (hfr e he).2.1) (inRange_self (hfr e he).2.1)
  show (p.L ++ N).Nodup ∧ (p.ctxs.map SlotPub.q).Nodup ∧ (∀ e ∈ p.O ++ N, e ∈ p.L ++ N) ∧
    (∀ e ∈ p.tableBlock, e ∈ p.L ++ N ∧ e ∉ p.O ++ N) ∧
    (∀ x ∈ p.ctxs, ctxBlock x ∈ p.L ++ N ∧ ctxBlock x ∉ p.O ++ N) ∧
    ∀ e ∈ p.L ++ N, e ∈ p.O ++ N ∨ p.tableBlock = some e ∨ ∃ x ∈ p.ctxs, e = ctxBlock x
  refine ⟨?_, b2, fun e he => ?_, fun e he => ?_, fun x hx => ?_, fun e he => ?_⟩
  · exact List.nodup_append.2 ⟨b1, nN, fun a ha b hb hab => nL b hb (hab ▸ ha)⟩
  · rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (b3 e h)
    · exact List.mem_append_right _ h
  · obtain ⟨h1, h2⟩ := b4 e he
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL e h h1
  · obtain ⟨h1, h2⟩ := b5 x hx
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL _ h h1
  · rcases List.mem_append.1 he with h | h
    · rcases b6 e h with h' | h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inl (List.mem_append_right _ h)

/-- What a queue call entered at `T` keeps, by its footprint. -/
theorem errFp_facts {prog : Program} (hH : HeapOk_v2 prog H) {T : State} (hdT : DrvMem H E env p T)
    {a : BitVec 64} :
    let FP := HeapCallFp env p.L p.stackLo T (fun a => ErrStatic a ∨ InLive p.O a)
    (env.others a → ¬ DrvScratch p a → ¬ FP a) ∧ (KeptImg a → ¬ FP a) ∧
    (InLive p.L a → ¬ InLive p.O a → ¬ FP a) ∧ (FP a → DrvFp env p a) := by
  intro FP
  have hd := hdT
  obtain ⟨-, hsp, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t T dH
  have hO : ∀ a, InLive p.O a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    let h := (hl.2 e (dB.2.2.1 e he)).2 a ha
    ⟨h.2.1, h.2.2⟩
  have hL : ∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    let h := (hl.2 e he).2 a ha
    ⟨h.2.1, h.2.2⟩
  have hscr : stackBelow p.stackLo T.sp a ↔ DrvScratch p a := by rw [hsp]; rfl
  refine ⟨fun ho hns hf => ?_, fun hk hf => ?_, fun hin hno hf => ?_, fun hf => ?_⟩
  · rcases hf with h | h | h | h | h | h
    · exact h.2.1 ho
    · exact env.others_offImage a ho (heapStatic_image h)
    · exact hns (hscr.1 h)
    · exact env.others_offImage a ho (errno_image h)
    · exact env.others_offImage a ho (errStatic_image h)
    · exact (hO a h).1 ho
  · obtain ⟨hi, nh, ne, nr⟩ := hk
    rcases hf with h | h | h | h | h | h
    · exact h.2.2 hi
    · exact nh h
    · exact env.others_offImage a (hdT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inr (hscr.1 h))).1 hi
    · exact nr h
    · exact ne h
    · exact (hO a h).2 hi
  · rcases hf with h | h | h | h | h | h
    · exact h.1 hin
    · exact (hL a hin).2 (heapStatic_image h)
    · exact (hL a hin).1 (hdT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inr (hscr.1 h))).1
    · exact (hL a hin).2 (errno_image h)
    · exact (hL a hin).2 (errStatic_image h)
    · exact hno h
  · rcases hf with h | h | h | h | h | h
    · exact Or.inl ⟨h.2.1, h.2.2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hscr.1 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (hO a h)

/-- `main`'s frame is apart from the scratch stack. -/
theorem mainFrame_not_scratch {a : BitVec 64} (h : MainFrame p a) : ¬ DrvScratch p a := by
  unfold MainFrame InRange at h
  unfold DrvScratch stackBelow
  omega

end Q796

end
end

section
section
/-!
# q796: the `clear` command (`0x1001904`)

```
1001904 bl ERR_clear_error
1001908 b  0x1001c24            (the next-token tail)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q796

end
end

section
section
/-!
# q796: q786's `next_tail` asking only for the callee-saved registers the loop head reads

`next_tail'` is `Q786.next_tail` (copied) with `x19`, `x23` and `x28` free: the `err` command saves
`argv` in `x19` and never restores it; the loop head (`DrvAt`) reads `x20`–`x22`, `x25`, `x26`, `x29`.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q796

end
end

section
section
/-!
# q796: 32-bit and 8-bit stores under `CallInv`

`callInv_mem`: any memory update that keeps the code, every permission and VM metadata, the bytes
outside a frame `R` (off the image), and makes the two runs agree on public bytes, keeps `CallInv`.
`callInv_store32` / `callInv_store8`: a `str w` / `strb w` of the same value in both runs.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

theorem write8_pv {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : IsRw m a) (x : BitVec 64) :
    (m.write8 a v).perm x = m.perm x ∧ (m.write8 a v).vmMeta x = m.vmMeta x :=
  ⟨perm_write8 _ _ _ _, vmMeta_write8_of v h.2 x⟩

end Q796

end
end

section
section
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

end Q796

end
end

section
section
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem callInv_monoR {p : DrvArgs} {s₀ S : Bool → State} {R R' : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (hR : ∀ x, R x → R' x) : CallInv p s₀ S R' :=
  ⟨h.good, h.il, h.sp, h.envok,
    fun b => memFrame_mono (h.fr b) fun x hx => hx.elim Or.inl (fun h' => Or.inr (hR x h')),
    h.pv, h.os, h.tp, h.low⟩

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exec_subi96 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub96]

theorem sp_a0_sub8 (x : BitVec 64) : x + 0xa0#64 - (8#12).zeroExtend 64 = x + 0x98#64 := by
  rw [show (8#12).zeroExtend 64 = (8#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sp_a0_m8 (x : BitVec 64) : x + 0xa0#64 + 0xfffffffffffffff8#64 = x + 0x98#64 := by
  rw [BitVec.add_assoc]; rfl

end Q796

end
end

section
section
/-!
# q796: the `err` command (`0x1002610`)

```
1002610 mov  x19, x25
1002614 bl   ERR_get_error
1002618 ...  (err_tail: store w0 at sp + 0x98, write the 4 bytes, mov x25, x19; b 1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q796

end
end

section
section
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- `sub wd, wn, #imm`. -/
def subwI (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  ((evalAddSub .W32 .SUB (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).1.truncate 32).zeroExtend 64

/-- The flags of `cmp wn, #imm` / `cmn wn, #imm`. -/
def flagsWI (op : AddSubOp) (x : BitVec 64) (imm : BitVec 12) : PState :=
  ((evalAddSub .W32 op (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).2).getD default

/-- `and wd, wn, #mask`. -/
def andwI (x mask : BitVec 64) : BitVec 64 :=
  ((((((x.truncate 32).zeroExtend 64 : BitVec 64) &&& mask).truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64

theorem exec_subwI (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (subwI (s.regs.read n) imm), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    subwI, evalAddSub]
  try rfl

theorem exec_cmpwI (s : State) (op : AddSubOp) (hop : op = .SUBS ∨ op = .ADDS) (n : BitVec 5)
    (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 op .xzr (.gpr n) imm false) s
      = { s with pstate := flagsWI op (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  rcases hop with rfl | rfl <;>
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn,
    Bool.false_eq_true, if_false, flagsWI, evalAddSub] <;> try rfl

theorem exec_andwI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (andwI (s.regs.read n) mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    andwI, evalLogical]
  try rfl

theorem exec_eorI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .EOR (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (s.regs.read n ^^^ mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    evalLogical]
  try rfl

theorem exec_movz64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_movn64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVN (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (~~~(imm.zeroExtend 64 <<< hw)), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_movk64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVK (.gpr d) imm hw) s
      = { s with regs := s.regs.write d ((s.regs.read d &&& ~~~(0xffff#64 <<< hw)) ||| imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_umulh (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64)), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc3, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  have e : BitVec.truncate 64 ((BitVec.zeroExtend 128 (s.regs.read n) * BitVec.zeroExtend 128 (s.regs.read m)) >>> 64)
      = BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hx := (s.regs.read n).isLt
    have hy := (s.regs.read m).isLt
    have hp : (s.regs.read n).toNat * (s.regs.read m).toNat < 2 ^ 128 := by
      calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
        _ = 2 ^ 128 := by rfl
    have hq : (s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; calc _ < 2 ^ 128 := hp
        _ = 2 ^ 64 * 2 ^ 64 := by rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := (s.regs.read n).toNat) (by omega),
      Nat.mod_eq_of_lt (a := (s.regs.read m).toNat) (by omega), Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq]
  rw [e]

theorem exec_lslv (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) s
      = { s with regs := s.regs.write d (shift64 (s.regs.read n) .LSL (s.regs.read m).toNat), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  try rfl

theorem exec_tstr (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := { n := (s.regs.read n &&& s.regs.read m).msb, z := (s.regs.read n &&& s.regs.read m) == 0#64, c := false, v := false }, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, evalLogical, shiftVal, shift64]

theorem exec_cmplsr (s : State) (n m : BitVec 5) (sh : Nat) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSR sh) s
      = { s with pstate := cmp64 (s.regs.read n) (shift64 (s.regs.read m) .LSR sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, Bool.false_eq_true, if_false,
    evalAddSub, shiftVal, cmp64]
  try rfl

theorem exec_movw (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (((s.regs.read m).truncate 32).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, evalLogical, shiftVal, shift32]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, evalLogical, shiftVal, shift32]

theorem exec_madd' (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_orrI (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_addlsl' (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with regs := s.regs.write d (s.regs.read n + shift64 (s.regs.read m) .LSL sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false, evalAddSub,
    shiftVal]
  simp only [addWC_add]
  try rfl

theorem exec_ret' (s : State) (tgt : BitVec 64) (h : s.regs.read 30#5 = tgt) :
    execInstPure (.ret (.gpr 30#5)) s = { s with pc := tgt } := by
  show s.setPC (s.readReg64 (.gpr 30#5)) = _
  rw [show s.readReg64 (.gpr 30#5) = s.regs.read 30#5 from rfl, h]; rfl

theorem exec_ldrbPre (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n + off) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n + off)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, ldVal]

end Q796

end
end

section
section
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

theorem cond_cs' (x y : BitVec 64) : ConditionHolds .CS (cmp64 x y) = decide (y.toNat ≤ x.toNat) :=
  cmp64_c' x y

/-- Every byte. -/
theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A byte zero-extended. -/
abbrev zb8 (c : BitVec 8) : BitVec 64 := c.zeroExtend 64

def isDig (c : BitVec 8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

instance (c : BitVec 8) : Decidable (isDig c) := by unfold isDig; infer_instance

theorem digit?_of {c : BitVec 8} (h : isDig c) : digit? c = some (c.toNat - 48) := by
  unfold digit?; exact if_pos h

theorem digit?_none {c : BitVec 8} (h : ¬ isDig c) : digit? c = none := by
  unfold digit?; exact if_neg h

theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)

theorem b_cs : ∀ c : BitVec 8,
    ConditionHolds .CS (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_cc : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_and : ∀ c : BitVec 8, isDig c →
    andwI (zb8 c) 0x0000000f0000000f#64 = BitVec.ofNat 64 (c.toNat - 48) :=
  byte_all (by decide +kernel)

theorem b_hi3a : ∀ c : BitVec 8, ConditionHolds .HI (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (58 < c.toNat) :=
  byte_all (by decide +kernel)

theorem b_delim : ∀ c : BitVec 8, c.toNat ≤ 58 →
    ((shift64 1#64 .LSL (zb8 c).toNat &&& 0x0400100000000001#64) == 0#64) =
      decide (¬ (c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8)) :=
  byte_all (by decide +kernel)

end Q796

end
end

section
section
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Byte `j` of the token and its terminating zero (zero past it). -/
def tb (p : DrvArgs) (j : Nat) : BitVec 8 := (tokStr p ++ [0#8]).getD j 0#8

/-- `Y`'s registers outside `S` are `X`'s. -/
def Agree (S : List (BitVec 5)) (X Y : Bool → State) : Prop :=
  ∀ b (j : BitVec 5), j ∉ S → (Y b).regs.read j = (X b).regs.read j

theorem agree_mono {S S' : List (BitVec 5)} {X Y : Bool → State} (h : Agree S X Y)
    (hs : ∀ j, j ∈ S → j ∈ S') : Agree S' X Y := fun b j hj => h b j (fun h' => hj (hs j h'))

theorem agree_trans {S : List (BitVec 5)} {X Y Z : Bool → State} (h1 : Agree S X Y)
    (h2 : Agree S Y Z) : Agree S X Z := fun b j hj => (h2 b j hj).trans (h1 b j hj)

theorem addr_succ (A : BitVec 64) (i : Nat) : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem tok_drop_cons {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) :
    (tokStr p).drop i = tb p i :: (tokStr p).drop (i + 1) := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem tb_len (p : DrvArgs) : tb p (tokStr p).length = 0#8 := by
  unfold tb; simp

theorem tb_lt_of_nz {p : DrvArgs} {i : Nat} (hi : i ≤ (tokStr p).length) (h : tb p i ≠ 0#8) :
    i < (tokStr p).length := by
  rcases Nat.lt_or_ge i (tokStr p).length with h' | h'
  · exact h'
  · exfalso; apply h; rw [show i = (tokStr p).length by omega, tb_len]

theorem isDig_nz {c : BitVec 8} (h : isDig c) : c ≠ 0#8 := by
  intro e; subst e; unfold isDig at h; simp at h

/-- The overflow test of `slot_field`. -/
theorem sf_sub (d : Nat) (hd : d ≤ 9) :
    (0x10000000000#64 - BitVec.ofNat 64 d).toNat = 0x10000000000 - d := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
  omega

theorem sf_umulh (d : Nat) (hd : d ≤ 9) :
    (BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
      (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64)).toNat = (0x10000000000 - d) / 10 := by
  rw [sf_sub d hd, show (0x199999999999999a#64 : BitVec 64).toNat = 0x199999999999999a from
    BitVec.toNat_ofNat _ _]
  have hq : (0x10000000000 - d) * 0x199999999999999a / 2 ^ 64 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  omega

theorem madd_val (x d : Nat) (h : x * 10 + d < 2 ^ 64) :
    BitVec.ofNat 64 d + BitVec.ofNat 64 x * 10#64 = BitVec.ofNat 64 (x * 10 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem digits_cons_dig {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hle : ¬ x * 10 + d > max) :
    digits max x any (b :: bs) = digits max (x * 10 + d) true bs := by
  rw [digits, hb]; simp only [hle, if_false]

theorem digits_cons_over {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hgt : x * 10 + d > max) :
    digits max x any (b :: bs) = none := by
  rw [digits, hb]; simp only [hgt, if_true]

theorem digits_cons_nd {max x : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = none) : digits max x any (b :: bs) = some (x, any, b :: bs) := by
  rw [digits, hb]

theorem digits_nil' (max x : Nat) (any : Bool) : digits max x any [] = some (x, any, []) := by
  rw [digits]

/-- `ldrb wd, [xn, #off]!` from the token, the same address and byte in both runs. -/
theorem cldrbPre {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hd18 : d.toNat ≤ 18) (hn18 : n.toNat ≤ 18)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (a : BitVec 64) (ha : ∀ b, (T b).regs.read n = a) (c : BitVec 8)
    (hc : ∀ b, (T b).mem.read8 (a + off) = c) (hr : ∀ b, (T b).mem.canRead (a + off) 1 = true)
    (h : CallInv p s₀ (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  have hns : ∀ b, ¬ St b (T b) := fun b =>
    not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2)
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead (a + off) 1]
    (fun b s => { s with regs := (s.regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
    hdec rfl ho h4 (by simp) hinv.good hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrbPre _ _ _ _ hd hn (by rw [ha b]; exact hr b), ha b, hc b, hpc b, pc_add4 _ o rfl]
  · have := eff_ldr (T b) ({ T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
      .W32 .B8 (.gpr d) (.PreIndex (.gpr n) off) (a + off) (hinv.good b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hn])
      (by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) (hr b)
    simpa [MemWidth.bytes] using this
  · refine h (callInv_regs hinv _ _ (fun i hi => ?_))
    have h1 : i ≠ d := fun e => hi (e ▸ hd18)
    have h2 : i ≠ n := fun e => hi (e ▸ hn18)
    simp only [rd_write, h1, h2, if_false]
    exact hinv.low.1 i (by simpa [drvSec] using hi)

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem maxLen_eq : maxLen = 0x10000000000 := by unfold maxLen; rfl

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The state at the head of `slot_field`'s digit loop. -/
structure SfHead (p : DrvArgs) (s₀ X : Bool → State) (R : BitVec 64 → Prop) (i x : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x2624)
  mem : ∀ b j, j ≤ (tokStr p).length →
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true
  dig : isDig (tb p i)
  ilt : i < (tokStr p).length
  xle : x ≤ maxLen
  x9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 x
  x10 : ∀ b, (X b).regs.read 10#5 = tokAddr p + BitVec.ofNat 64 i
  x11 : ∀ b, (X b).regs.read 11#5 = zb8 (tb p i)
  x8 : ∀ b, (X b).regs.read 8#5 = 0x10000000000#64
  x12 : ∀ b, (X b).regs.read 12#5 = 0x199999999999999a#64
  x13 : ∀ b, (X b).regs.read 13#5 = 10#64

/-- The digit loop of `slot_field`: overflow to `0x1003608`, or the end of the digits at
`0x100364c` with the value and the position the spec's `digits` gives. -/
theorem sf_loop {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) :
    ∀ (n i x : Nat) (X : Bool → State), (tokStr p).length - i ≤ n → SfHead p s₀ X R i x →
    (digits maxLen x true ((tokStr p).drop i) = none → ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x2608)) → Agree [9#5, 10#5, 11#5, 14#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q) →
    (∀ x' r, digits maxLen x true ((tokStr p).drop i) = some (x', true, r) →
      ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x264c)) → Agree [9#5, 10#5, 11#5, 14#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → r.length ≤ (tokStr p).length →
      (∀ b, (Y b).regs.read 9#5 = BitVec.ofNat 64 x') →
      (∀ b, (Y b).regs.read 10#5 = tokAddr p + BitVec.ofNat 64 ((tokStr p).length - r.length)) →
      (∀ b, (Y b).regs.read 11#5 = zb8 (tb p ((tokStr p).length - r.length))) →
      x' ≤ maxLen → TReach k St Y Q) →
    TReach k St X Q := by
  intro n
  induction n with
  | zero => intro i x X hn hX; exact absurd hX.ilt (by omega)
  | succ n ih =>
  intro i x X hn hX hF hD
  have hdig := hX.dig
  have hd9 : (tb p i).toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hxle : x ≤ 0x10000000000 := by have := hX.xle; rw [maxLen_eq] at this; exact this
  generalize hd : (tb p i).toNat - 48 = d at hd9 hdg
  have hdrop := tok_drop_cons hX.ilt
  -- and w14, w11, #0xf
  let R1 : Bool → RegFile := fun b => (X b).regs.write 14#5 (BitVec.ofNat 64 d)
  refine cstep htl 0x2624 (.logicalImm .W32 .AND (.gpr 14#5) (.gpr 11#5) 0x0000000f0000000f#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x2624 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX.inv hX.pc
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, hX.x11 b, b_and _ hdig, hd, hX.pc b, pc_add4 _ 0x2624 rfl])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)) 14#5 _ (by decide)) ?_
  intro h1
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i :=
    pub_write (R := fun b => (X b).regs) (fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)) 14#5 _ (by decide)
  -- sub x11, x8, x14
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i :=
    pub_write (R := R1) pR1 11#5 _ (by decide)
  refine cstep htl 0x2628 (.addSubShift .W64 .SUB (.gpr 11#5) (.gpr 8#5) (.gpr 14#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x2628 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x2628 rfl]
      have e8 : (R1 b).read 8#5 = 0x10000000000#64 := by
        simp only [R1, rd_write, show (8#5 : BitVec 5) ≠ 14#5 by decide, if_false]; exact hX.x8 b
      have e14 : (R1 b).read 14#5 = BitVec.ofNat 64 d := by simp [R1, rd_write]
      dsimp only
      rw [e8, e14]) pR2 ?_
  intro h2
  -- umulh x11, x11, x12
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write 11#5 (BitVec.ofNat 64 q)
  have pR3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i :=
    pub_write (R := R2) pR2 11#5 _ (by decide)
  refine cstep htl 0x262c (.dataProc3 .W64 .UMULH (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .xzr) R3
    (BitVec.ofNat 64 (0x1001000 + (0x262c + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_umulh _ _ _ _ rfl rfl rfl, pc_add4 _ 0x262c rfl]
      have e11 : (R2 b).read 11#5 = 0x10000000000#64 - BitVec.ofNat 64 d := by simp [R2, rd_write]
      have e12 : (R2 b).read 12#5 = 0x199999999999999a#64 := by
        simp only [R2, R1, rd_write, show (12#5 : BitVec 5) ≠ 11#5 by decide, show (12#5 : BitVec 5) ≠ 14#5 by decide, if_false]; exact hX.x12 b
      dsimp only
      rw [e11, e12]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this]) pR3 ?_
  intro h3
  -- cmp x9, x11
  refine cstep htl 0x2630 (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 11#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x2630 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0x2630 rfl]
      have e9 : (R3 b).read 9#5 = BitVec.ofNat 64 x := by
        simp only [R3, R2, R1, rd_write, show (9#5 : BitVec 5) ≠ 11#5 by decide, show (9#5 : BitVec 5) ≠ 14#5 by decide, if_false]; exact hX.x9 b
      have e11 : (R3 b).read 11#5 = BitVec.ofNat 64 q := by simp [R3, rd_write]
      dsimp only
      rw [e9, e11]) pR3 ?_
  intro h4
  have hcond : ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) =
      decide (x * 10 + d > maxLen) := by
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  have ag3 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 14#5] → (R3 b).read j = (X b).regs.read j := by
    intro b j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [R3, R2, R1, rd_write, hj.2.2.1, hj.2.2.2, if_false]
  by_cases hov : x * 10 + d > maxLen
  · -- b.hi taken: overflow
    refine cstep htl 0x2634 (.bCond .HI 0xffffffffffffffd4#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x2608))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_true hov, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x2630 + 4)) + 0xffffffffffffffd4#64 = BitVec.ofNat 64 (0x1001000 + 0x2608) by decide]) pR3 ?_
    intro h5
    refine hF ?_ _ h5 (fun _ => rfl) (fun b j hj => ag3 b j hj) (fun _ => rfl)
    rw [hdrop, digits_cons_over hdg hov]
  · -- falls through
    refine cstep htl 0x2634 (.bCond .HI 0xffffffffffffffd4#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x2638))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_false hov]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x2630 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x2638) by decide]) pR3 ?_
    intro h5
    have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    -- madd x9, x9, x13, x14
    let R6 : Bool → RegFile := fun b => (R3 b).write 9#5 (BitVec.ofNat 64 (x * 10 + d))
    have pR6 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R6 false).read i = (R6 true).read i :=
      pub_write (R := R3) pR3 9#5 _ (by decide)
    refine cstep htl 0x2638 (.dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 9#5) (.gpr 13#5) (.gpr 14#5)) R6
      (BitVec.ofNat 64 (0x1001000 + (0x2638 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, pc_add4 _ 0x2638 rfl]
        have e14 : (R3 b).read 14#5 = BitVec.ofNat 64 d := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        have e9 : (R3 b).read 9#5 = BitVec.ofNat 64 x := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x9 b
        have e13 : (R3 b).read 13#5 = 10#64 := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x13 b
        dsimp only
        rw [e14, e9, e13, madd_val x d hxd']) pR6 ?_
    intro h6
    -- ldrb w11, [x10, #1]!
    have hi1 : i + 1 ≤ (tokStr p).length := hX.ilt
    have e10 : ∀ b, (R6 b).read 10#5 = tokAddr p + BitVec.ofNat 64 i := fun b => by
      simp only [R6, R3, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hX.x10 b
    refine cldrbPre htl 0x263c 11#5 10#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
      (by decide) h6 (fun _ => rfl) (tokAddr p + BitVec.ofNat 64 i) e10 (tb p (i + 1))
      (fun b => by rw [addr_succ]; exact (hX.mem b (i + 1) hi1).1)
      (fun b => by rw [addr_succ]; exact (hX.mem b (i + 1) hi1).2) ?_
    intro h7
    let c := tb p (i + 1)
    let R7 : Bool → RegFile := fun b =>
      ((R6 b).write 10#5 (tokAddr p + BitVec.ofNat 64 i + 1#64)).write 11#5 (zb8 c)
    have pR7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R7 false).read i = (R7 true).read i :=
      pub_write (R := fun b => (R6 b).write 10#5 (tokAddr p + BitVec.ofNat 64 i + 1#64))
        (pub_write (R := R6) pR6 10#5 _ (by decide)) 11#5 _ (by decide)
    -- sub w14, w11, #0x30
    let R8 : Bool → RegFile := fun b => (R7 b).write 14#5 (subwI (zb8 c) 0x30#12)
    have pR8 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R8 false).read i = (R8 true).read i :=
      pub_write (R := R7) pR7 14#5 _ (by decide)
    refine cstep htl 0x2640 (.addSubImm .W32 .SUB (.gpr 14#5) (.gpr 11#5) 0x30#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x2640 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x2640 rfl]
        have e11 : (R7 b).read 11#5 = zb8 c := rws _ _ _
        dsimp only
        rw [e11]) pR8 ?_
    intro h8
    -- cmp w14, #10
    refine cstep htl 0x2644 (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 0xa#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x2644 + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x2644 rfl]
        have e14 : (R8 b).read 14#5 = subwI (zb8 c) 0x30#12 := rws _ _ _
        dsimp only
        rw [e14]) pR8 ?_
    intro h9
    have ag8 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 14#5] → (R8 b).read j = (X b).regs.read j := by
      intro b j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [R8, R7, R6]
      rw [rwn _ _ hj.2.2.2, rwn _ _ hj.2.2.1, rwn _ _ hj.2.1, rwn _ _ hj.1]
      exact ag3 b j (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hj)
    have e9' : ∀ b, (R8 b).read 9#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
      simp only [R8, R7, R6]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e10' : ∀ b, (R8 b).read 10#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, addr_succ]
    have e11' : ∀ b, (R8 b).read 11#5 = zb8 c := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rws]
    have hstep : digits maxLen x true ((tokStr p).drop i) =
        digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
      rw [hdrop, digits_cons_dig hdg hov]
    by_cases hdc : isDig c
    · -- b.lo taken: the next digit
      refine cstep htl 0x2648 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x2624))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_true hdc, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0x2644 + 4)) + 0xffffffffffffffdc#64 = BitVec.ofNat 64 (0x1001000 + 0x2624) by decide]) pR8 ?_
      intro h10
      have hlt : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
      refine ih (i + 1) (x * 10 + d) _ (by omega)
        ⟨h10, fun _ => rfl, fun b j hj => hX.mem b j hj, hdc, hlt, hxd, e9', e10', e11',
          fun b => by
            show (R8 b).read 8#5 = _
            rw [ag8 b 8#5 (by decide)]; exact hX.x8 b,
          fun b => by
            show (R8 b).read 12#5 = _
            rw [ag8 b 12#5 (by decide)]; exact hX.x12 b,
          fun b => by
            show (R8 b).read 13#5 = _
            rw [ag8 b 13#5 (by decide)]; exact hX.x13 b⟩
        (fun hn Y hY hpY agY hmY => hF (hstep.trans hn) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
        (fun x' r hr Y hY hpY agY hmY => hD x' r (hstep.trans hr) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
    · -- falls through: the digits end
      refine cstep htl 0x2648 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x264c))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_false hdc]
          simp only [Bool.false_eq_true, if_false]
          rw [show BitVec.ofNat 64 (0x1001000 + (0x2644 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x264c) by decide]) pR8 ?_
      intro h10
      have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
          some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
        · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
        · rw [List.drop_eq_nil_of_le hl, digits_nil']
      have hlen : (tokStr p).length - ((tokStr p).drop (i + 1)).length = i + 1 := by
        rw [List.length_drop]; omega
      refine hD (x * 10 + d) _ (hstep.trans hend) _ h10 (fun _ => rfl) (fun b j hj => ag8 b j hj)
        (fun _ => rfl) (by rw [List.length_drop]; omega) e9' (fun b => by rw [hlen]; exact e10' b)
        (fun b => by rw [hlen]; exact e11' b) hxd

end Q796

end
end

section
section
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `-1`. -/
abbrev neg1 : BitVec 64 := 0xffffffffffffffff#64

/-- The registers `slot_field` and `field` may change. -/
abbrev sfRegs : List (BitVec 5) := [0#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]

/-- The registers `slot_field`'s head changes. -/
abbrev hdRegs : List (BitVec 5) := [8#5, 9#5, 10#5, 11#5, 12#5, 13#5]

/-- `ret` to `r` (in `main`), under `CallInv`. -/
theorem cret {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (hdec : decode (word o) = some (.ret (.gpr 30#5)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : CallInv p s₀ X R) (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r)
    (h : CallInv p s₀ (fun b => { X b with regs := (X b).regs, pc := r, pstate := (X b).pstate }) R →
      TReach k St (fun b => { X b with regs := (X b).regs, pc := r, pstate := (X b).pstate }) Q) :
    TReach k St X Q :=
  cstep htl o (.ret (.gpr 30#5)) (fun b => (X b).regs) r (fun b => (X b).pstate) hdec ho h4 (by simp)
    rfl (fun _ _ => rfl) hnl hX hpc (fun b => by rw [exec_ret' _ _ (h30 b)])
    (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) h

/-- `0x10036b4`: `mov x0, x8; ret`. -/
theorem sf_ret8 {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x26b4))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (v : BitVec 64)
    (h8 : ∀ b, (X b).regs.read 8#5 = v)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree [0#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → (∀ b, (Y b).regs.read 0#5 = v) → TReach k St Y Q) :
    TReach k St X Q := by
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 v
  refine cstep htl 0x26b4 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x26b4 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_movx _ _ _ rfl rfl, h8 b, hpc b, pc_add4 _ 0x26b4 rfl])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 0#5 v
      (by decide)) ?_
  intro h1
  refine cret htl 0x26b8 rfl (by decide) (by decide) (by decide) h1 (fun _ => rfl) r
    (fun b => by show (R1 b).read 30#5 = r; rw [rwn _ _ (by decide)]; exact h30 b) ?_
  intro h2
  refine h _ h2 (fun _ => rfl) (fun b j hj => ?_) (fun _ => rfl) (fun b => rws _ _ _)
  show (R1 b).read j = _
  exact rwn _ _ (fun e => hj (by rw [e]; simp))

/-- `0x1003608`: `mov x0, #-1; ret`. -/
theorem sf_fail {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x2608))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree [0#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → (∀ b, (Y b).regs.read 0#5 = neg1) → TReach k St Y Q) :
    TReach k St X Q := by
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 neg1
  refine cstep htl 0x2608 (.moveWide .W64 .MOVN (.gpr 0#5) 0x0000#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x2608 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by
      rw [exec_movn64 _ _ _ _ rfl, hpc b, pc_add4 _ 0x2608 rfl,
        show ~~~((0x0000#16 : BitVec 16).zeroExtend 64 <<< 0) = neg1 by decide])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 0#5 neg1
      (by decide)) ?_
  intro h1
  refine cret htl 0x260c rfl (by decide) (by decide) (by decide) h1 (fun _ => rfl) r
    (fun b => by show (R1 b).read 30#5 = r; rw [rwn _ _ (by decide)]; exact h30 b) ?_
  intro h2
  refine h _ h2 (fun _ => rfl) (fun b j hj => ?_) (fun _ => rfl) (fun b => rws _ _ _)
  show (R1 b).read j = _
  exact rwn _ _ (fun e => hj (by rw [e]; simp))

/-- A load, the same address and value in both runs, under `CallInv`. -/
theorem cldr {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false) (hd18 : d.toNat ≤ 18)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : CallInv p s₀ (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  refine tstepLdr _ o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hr hv ?_
  have e : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := pc_add4 _ o rfl
  rw [e]
  refine h (callInv_regs hinv _ _ (fun i hi => ?_))
  have h1 : i ≠ d := fun e => hi (e ▸ hd18)
  simp only [rd_write, h1, if_false]
  exact hinv.low.1 i (by simpa [drvSec] using hi)

theorem b_eq1 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x1#12) = decide (c = 1#8) :=
  byte_all (by decide +kernel)

theorem b_ne2 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x2#12) = decide (c ≠ 2#8) :=
  byte_all (by decide +kernel)

theorem shl4 (v : Nat) (h : v < 2 ^ 59) : shift64 (BitVec.ofNat 64 v) .LSL 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), show 2 ^ (4 % 64) = 16 from rfl]
  omega

/-- `0x10036b0`: `mov x8, x9`, then `sf_ret8`. -/
theorem sf_ok {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x26b0))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (v : BitVec 64)
    (h9 : ∀ b, (X b).regs.read 9#5 = v)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) → (∀ b, (Y b).regs.read 0#5 = v) → TReach k St Y Q) :
    TReach k St X Q := by
  let R1 : Bool → RegFile := fun b => (X b).regs.write 8#5 v
  refine cstep htl 0x26b0 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 9#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + 0x26b4)) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_movx _ _ _ rfl rfl, h9 b, hpc b, pc_add4 _ 0x26b0 rfl])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 8#5 v
      (by decide)) ?_
  intro h1
  refine sf_ret8 htl h1 (fun _ => rfl) r
    (fun b => by show (R1 b).read 30#5 = r; rw [rwn _ _ (by decide)]; exact h30 b) v
    (fun b => rws _ _ _) ?_
  intro Y hY hpY agY hmY h0Y
  refine h Y hY hpY (fun b j hj => ?_) hmY h0Y
  have hj0 : j ∉ [0#5] := fun h' => hj (by simp at h'; subst h'; simp)
  rw [agY b j hj0]
  show (R1 b).read j = _
  exact rwn _ _ (fun e => hj (by rw [e]; simp))

/-- `0x10036a0`: `mov x8, #-1; cbz w1, ret; cmp w10, #2; b.ne ret; mov x8, x9; ret`. -/
theorem sf_t3 {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x26a0))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (any : Bool)
    (h1 : ∀ b, (X b).regs.read 1#5 = if any then 1#64 else 0#64)
    (v : BitVec 64) (h9 : ∀ b, (X b).regs.read 9#5 = v)
    (e : BitVec 8) (h10 : ∀ b, (X b).regs.read 10#5 = zb8 e)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) →
      (∀ b, (Y b).regs.read 0#5 = if any = true ∧ e = 2#8 then v else neg1) → TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let R1 : Bool → RegFile := fun b => (X b).regs.write 8#5 neg1
  have pR1 := pub_write (R := fun b => (X b).regs) pX 8#5 neg1 (by decide)
  have ag1 : ∀ b j, j ∉ sfRegs → (R1 b).read j = (X b).regs.read j := fun b j hj =>
    rwn _ _ (fun e => hj (by rw [e]; simp))
  refine cstep htl 0x26a0 (.moveWide .W64 .MOVN (.gpr 8#5) 0x0000#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x26a0 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by
      rw [exec_movn64 _ _ _ _ rfl, hpc b, pc_add4 _ 0x26a0 rfl,
        show ~~~((0x0000#16 : BitVec 16).zeroExtend 64 <<< 0) = neg1 by decide]) pR1 ?_
  intro h2
  have e1 : ∀ b, (R1 b).read 1#5 = if any then 1#64 else 0#64 := fun b => by
    rw [rwn _ _ (by decide)]; exact h1 b
  have e8 : ∀ b, (R1 b).read 8#5 = neg1 := fun b => rws _ _ _
  have e30 : ∀ b, (R1 b).read 30#5 = r := fun b => by rw [rwn _ _ (by decide)]; exact h30 b
  cases any
  · -- cbz taken
    refine cstep htl 0x26a4 (.cbz .W32 false (.gpr 1#5) 0x10#64) R1
      (BitVec.ofNat 64 (0x1001000 + 0x26b4)) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32]; dsimp only
        rw [w32_zero ({ X b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0x26a0 + 4)), pstate := (X b).pstate } : State) 1#5 _ (e1 b) rfl]
        simp only [Bool.false_eq_true, if_false]
        rw [show ((0#64 : BitVec 64).setWidth 32 == 0#32) = true by decide, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x26a0 + 4)) + 0x10#64 = BitVec.ofNat 64 (0x1001000 + 0x26b4) by decide]) pR1 ?_
    intro h3
    refine sf_ret8 htl h3 (fun _ => rfl) r e30 neg1 e8 ?_
    intro Y hY hpY agY hmY h0Y
    refine h Y hY hpY (agree_trans (fun b j hj => ag1 b j hj) (agree_mono agY (by simp))) hmY
      (fun b => by rw [h0Y b]; simp)
  · -- cbz not taken
    refine cstep htl 0x26a4 (.cbz .W32 false (.gpr 1#5) 0x10#64) R1
      (BitVec.ofNat 64 (0x1001000 + (0x26a4 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32]; dsimp only
        rw [w32_zero ({ X b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0x26a0 + 4)), pstate := (X b).pstate } : State) 1#5 _ (e1 b) rfl]
        simp only [if_true]
        rw [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide]
        simp only [Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x26a4 rfl]) pR1 ?_
    intro h3
    refine cstep htl 0x26a8 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x002#12 false) R1
      (BitVec.ofNat 64 (0x1001000 + (0x26a8 + 4))) (fun _ => flagsWI .SUBS (zb8 e) 0x2#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x26a8 rfl]
        have e10 : (R1 b).read 10#5 = zb8 e := by rw [rwn _ _ (by decide)]; exact h10 b
        dsimp only
        rw [e10]) pR1 ?_
    intro h4
    by_cases he2 : e = 2#8
    · refine cstep htl 0x26ac (.bCond .NE 0x8#64) R1
        (BitVec.ofNat 64 (0x1001000 + 0x26b0)) (fun _ => flagsWI .SUBS (zb8 e) 0x2#12) rfl
        (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_ne2, decide_eq_false (fun h => h he2)]
          simp only [Bool.false_eq_true, if_false]
          rw [pc_add4 _ 0x26ac rfl]) pR1 ?_
      intro h5
      refine sf_ok htl h5 (fun _ => rfl) r e30 v (fun b => by rw [rwn _ _ (by decide)]; exact h9 b) ?_
      intro Y hY hpY agY hmY h0Y
      refine h Y hY hpY (agree_trans (fun b j hj => ag1 b j hj) agY) hmY
        (fun b => by rw [h0Y b]; simp [he2])
    · refine cstep htl 0x26ac (.bCond .NE 0x8#64) R1
        (BitVec.ofNat 64 (0x1001000 + 0x26b4)) (fun _ => flagsWI .SUBS (zb8 e) 0x2#12) rfl
        (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_ne2, decide_eq_true he2, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0x26a8 + 4)) + 0x8#64 = BitVec.ofNat 64 (0x1001000 + 0x26b4) by decide]) pR1 ?_
      intro h5
      refine sf_ret8 htl h5 (fun _ => rfl) r e30 neg1 e8 ?_
      intro Y hY hpY agY hmY h0Y
      refine h Y hY hpY (agree_trans (fun b j hj => ag1 b j hj) (agree_mono agY (by simp))) hmY
        (fun b => by rw [h0Y b]; simp [he2])

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

/-- `0x1003694`: `ldrb w10, [x8, #9]; cmp w10, #1; b.eq ok`, then `sf_t3`. -/
theorem sf_t2 {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x2694))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (any : Bool)
    (h1 : ∀ b, (X b).regs.read 1#5 = if any then 1#64 else 0#64)
    (v : BitVec 64) (h9 : ∀ b, (X b).regs.read 9#5 = v)
    (A : BitVec 64) (h8 : ∀ b, (X b).regs.read 8#5 = A)
    (e : BitVec 8) (he : ∀ b, (X b).mem.read8 (A + 9#64) = e)
    (her : ∀ b, (X b).mem.canRead (A + 9#64) 1 = true)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) →
      (∀ b, (Y b).regs.read 0#5 = if e = 1#8 ∨ (any = true ∧ e = 2#8) then v else neg1) →
      TReach k St Y Q) :
    TReach k St X Q := by
  refine cldr htl 0x2694 .W32 .B8 10#5 (.Offset (.gpr 8#5) 9#64) (A + 9#64) (zb8 e) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hX hpc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h8 b])
    (fun b => her b) (fun b => by simp only [ldVal, Mem.readSized]; rw [he b]; exact zx_ldb e) ?_
  intro h2
  let R1 : Bool → RegFile := fun b => (X b).regs.write 10#5 (zb8 e)
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i :=
    pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 10#5 (zb8 e)
      (by decide)
  have ag1 : ∀ b j, j ∉ sfRegs → (R1 b).read j = (X b).regs.read j := fun b j hj =>
    rwn _ _ (fun e => hj (by rw [e]; simp))
  refine cstep htl 0x2698 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x001#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + (0x2698 + 4))) (fun _ => flagsWI .SUBS (zb8 e) 0x1#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x2698 rfl]
      have e10 : (R1 b).read 10#5 = zb8 e := rws _ _ _
      dsimp only
      rw [e10]) pR1 ?_
  intro h3
  have e30 : ∀ b, (R1 b).read 30#5 = r := fun b => by rw [rwn _ _ (by decide)]; exact h30 b
  have e9 : ∀ b, (R1 b).read 9#5 = v := fun b => by rw [rwn _ _ (by decide)]; exact h9 b
  by_cases he1 : e = 1#8
  · refine cstep htl 0x269c (.bCond .EQ 0x14#64) R1
      (BitVec.ofNat 64 (0x1001000 + 0x26b0)) (fun _ => flagsWI .SUBS (zb8 e) 0x1#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq1, decide_eq_true he1, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x2698 + 4)) + 0x14#64 = BitVec.ofNat 64 (0x1001000 + 0x26b0) by decide]) pR1 ?_
    intro h4
    refine sf_ok htl h4 (fun _ => rfl) r e30 v e9 ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag1 b j hj) agY) hmY
      (fun b => by rw [h0Y b, if_pos (Or.inl he1)])
  · refine cstep htl 0x269c (.bCond .EQ 0x14#64) R1
      (BitVec.ofNat 64 (0x1001000 + 0x26a0)) (fun _ => flagsWI .SUBS (zb8 e) 0x1#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq1, decide_eq_false he1]
        simp only [Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x269c rfl]) pR1 ?_
    intro h4
    refine sf_t3 htl h4 (fun _ => rfl) r e30 any (fun b => by rw [rwn _ _ (by decide)]; exact h1 b) v e9 e
      (fun b => rws _ _ _) ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag1 b j hj) agY) hmY
      (fun b => by rw [h0Y b]; simp [he1])

/-- `0x10035e8`-`0x1003620`: load the cursor, require `:` and a digit, set up the digit loop. -/
theorem sf_head {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x25e8))
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (j : Nat) (hj : j ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 P = tokAddr p + BitVec.ofNat 64 j)
    (hcurr : ∀ b, (X b).mem.canRead P 8 = true)
    (hmem : ∀ b i, i ≤ (tokStr p).length →
      (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true)
    (hF : ¬ (tb p j = 0x3a#8 ∧ isDig (tb p (j + 1))) → ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x2608)) → Agree hdRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q)
    (hS : tb p j = 0x3a#8 → ∀ Y : Bool → State, SfHead p s₀ Y R (j + 1) 0 → Agree hdRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let A := tokAddr p
  -- ldr x10, [x0]
  refine cldr htl 0x25e8 .W64 .X64 10#5 (.Offset (.gpr 0#5) 0#64) P (A + BitVec.ofNat 64 j) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hX hpc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h0 b, BitVec.add_zero])
    (fun b => hcurr b) (fun b => by simp only [ldVal, Mem.readSized]; exact hcur b) ?_
  intro h1
  let R1 : Bool → RegFile := fun b => (X b).regs.write 10#5 (A + BitVec.ofNat 64 j)
  have pR1 := pub_write (R := fun b => (X b).regs) pX 10#5 (A + BitVec.ofNat 64 j) (by decide)
  -- ldrb w8, [x10]
  refine cldr htl 0x25ec .W32 .B8 8#5 (.Offset (.gpr 10#5) 0#64) (A + BitVec.ofNat 64 j) (zb8 (tb p j)) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 10#5 + 0#64, none) = _
      rw [rws, BitVec.add_zero])
    (fun b => (hmem b j hj).2)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(hmem b j hj).1]; exact zx_ldb _) ?_
  intro h2
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (zb8 (tb p j))
  have pR2 := pub_write (R := R1) pR1 8#5 (zb8 (tb p j)) (by decide)
  -- cmp w8, #0x3a
  refine cstep htl 0x25f0 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x25f0 + 4))) (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x25f0 rfl]
      have e8 : (R2 b).read 8#5 = zb8 (tb p j) := rws _ _ _
      dsimp only
      rw [e8]) pR2 ?_
  intro h3
  have rd2 : ∀ b i, i ∉ hdRegs → (R2 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R2, R1, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 10#5 from fun e => hi (by rw [e]; simp), if_false]
  by_cases hc : tb p j = 0x3a#8
  case neg =>
    refine cstep htl 0x25f4 (.bCond .NE 0x14#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x2608))
      (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne3a, decide_eq_true hc, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x25f0 + 4)) + 0x14#64 = BitVec.ofNat 64 (0x1001000 + 0x2608) by decide]) pR2 ?_
    intro h4
    exact hF (fun h' => hc h'.1) _ h4 (fun _ => rfl) (fun b i hi => rd2 b i hi) (fun _ => rfl)
  case pos =>
  refine cstep htl 0x25f4 (.bCond .NE 0x14#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x25f4 + 4)))
    (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne3a, decide_eq_false (fun h' => h' hc)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x25f4 rfl]) pR2 ?_
  intro h4
  have hjl : j < (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
  -- ldrb w11, [x10, #1]!
  let c := tb p (j + 1)
  refine cldrbPre htl 0x25f8 11#5 10#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) h4 (fun _ => rfl) (A + BitVec.ofNat 64 j)
    (fun b => by show (R2 b).read 10#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _) c
    (fun b => by rw [addr_succ]; exact (hmem b (j + 1) hjl).1)
    (fun b => by rw [addr_succ]; exact (hmem b (j + 1) hjl).2) ?_
  intro h5
  let R3 : Bool → RegFile := fun b => ((R2 b).write 10#5 (A + BitVec.ofNat 64 j + 1#64)).write 11#5 (zb8 c)
  have pR3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i :=
    pub_write (R := fun b => (R2 b).write 10#5 (A + BitVec.ofNat 64 j + 1#64))
      (pub_write (R := R2) pR2 10#5 _ (by decide)) 11#5 _ (by decide)
  -- sub w8, w11, #0x3a
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 (subwI (zb8 c) 0x3a#12)
  have pR4 := pub_write (R := R3) pR3 8#5 (subwI (zb8 c) 0x3a#12) (by decide)
  refine cstep htl 0x25fc (.addSubImm .W32 .SUB (.gpr 8#5) (.gpr 11#5) 0x03a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x25fc + 4))) (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x25fc rfl]
      have e11 : (R3 b).read 11#5 = zb8 c := rws _ _ _
      dsimp only
      rw [e11]) pR4 ?_
  intro h6
  -- cmn w8, #10
  refine cstep htl 0x2600 (.addSubImm .W32 .ADDS .xzr (.gpr 8#5) 0x00a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x2600 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl, pc_add4 _ 0x2600 rfl]
      have e8 : (R4 b).read 8#5 = subwI (zb8 c) 0x3a#12 := rws _ _ _
      dsimp only
      rw [e8]) pR4 ?_
  intro h7
  have rd4 : ∀ b i, i ∉ hdRegs → (R4 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R4, R3, R2, R1, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 10#5 from fun e => hi (by rw [e]; simp), show i ≠ 11#5 from fun e => hi (by rw [e]; simp),
      if_false]
  by_cases hd : isDig c
  case neg =>
    refine cstep htl 0x2604 (.bCond .CS 0xc#64) R4 (BitVec.ofNat 64 (0x1001000 + 0x2608))
      (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_cs, decide_eq_false hd]
        simp only [Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x2604 rfl]) pR4 ?_
    intro h8
    exact hF (fun h' => hd h'.2) _ h8 (fun _ => rfl) (fun b i hi => rd4 b i hi) (fun _ => rfl)
  case pos =>
  refine cstep htl 0x2604 (.bCond .CS 0xc#64) R4 (BitVec.ofNat 64 (0x1001000 + 0x2610))
    (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_cs, decide_eq_true hd, if_pos rfl,
        show BitVec.ofNat 64 (0x1001000 + (0x2600 + 4)) + 0xc#64 = BitVec.ofNat 64 (0x1001000 + 0x2610) by decide]) pR4 ?_
  intro h8
  -- mov x12, #0x9999999999999999
  let R5 : Bool → RegFile := fun b => (R4 b).write 12#5 0x9999999999999999#64
  have pR5 := pub_write (R := R4) pR4 12#5 0x9999999999999999#64 (by decide)
  refine cstep htl 0x2610 (.logicalImm .W64 .ORR (.gpr 12#5) .xzr 0x9999999999999999#64) R5
    (BitVec.ofNat 64 (0x1001000 + (0x2610 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by rw [exec_orrI _ _ _ rfl, pc_add4 _ 0x2610 rfl]) pR5 ?_
  intro h9
  -- mov x9, xzr
  let R6 : Bool → RegFile := fun b => (R5 b).write 9#5 0#64
  have pR6 := pub_write (R := R5) pR5 9#5 0#64 (by decide)
  refine cstep htl 0x2614 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (0x2614 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0x2614 rfl]) pR6 ?_
  intro h10
  -- mov x8, #0x10000000000
  let R7 : Bool → RegFile := fun b => (R6 b).write 8#5 0x10000000000#64
  have pR7 := pub_write (R := R6) pR6 8#5 0x10000000000#64 (by decide)
  refine cstep htl 0x2618 (.moveWide .W64 .MOVZ (.gpr 8#5) 0x0100#16 32) R7
    (BitVec.ofNat 64 (0x1001000 + (0x2618 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl, pc_add4 _ 0x2618 rfl,
        show (0x0100#16 : BitVec 16).zeroExtend 64 <<< 32 = 0x10000000000#64 by decide]) pR7 ?_
  intro h11
  -- eor x12, x12, #0x8000000000000003
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 0x199999999999999a#64
  have pR8 := pub_write (R := R7) pR7 12#5 0x199999999999999a#64 (by decide)
  refine cstep htl 0x261c (.logicalImm .W64 .EOR (.gpr 12#5) (.gpr 12#5) 0x8000000000000003#64) R8
    (BitVec.ofNat 64 (0x1001000 + (0x261c + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl, pc_add4 _ 0x261c rfl]
      have e12 : (R7 b).read 12#5 = 0x9999999999999999#64 := by
        show ((R6 b).write 8#5 _).read 12#5 = _
        rw [rwn _ _ (by decide)]; show ((R5 b).write 9#5 _).read 12#5 = _
        rw [rwn _ _ (by decide)]; exact rws _ _ _
      dsimp only
      rw [e12, show (0x9999999999999999#64 : BitVec 64) ^^^ 0x8000000000000003#64 = 0x199999999999999a#64 by decide]) pR8 ?_
  intro h12
  -- mov w13, #10
  let R9 : Bool → RegFile := fun b => (R8 b).write 13#5 10#64
  have pR9 := pub_write (R := R8) pR8 13#5 10#64 (by decide)
  refine cstep htl 0x2620 (.moveWide .W32 .MOVZ (.gpr 13#5) 0x000a#16 0) R9
    (BitVec.ofNat 64 (0x1001000 + (0x2620 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h12 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x2620 rfl,
        show (0x000a#16 : BitVec 16).zeroExtend 64 = 10#64 by decide]) pR9 ?_
  intro h13
  have rd9 : ∀ b i, i ∉ hdRegs → (R9 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R9, R8, R7, R6, R5, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 9#5 from fun e => hi (by rw [e]; simp), show i ≠ 12#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 13#5 from fun e => hi (by rw [e]; simp), if_false]
    exact rd4 b i hi
  refine hS hc _ ⟨h13, fun _ => rfl, fun b i hi => hmem b i hi, hd, by
      exact tb_lt_of_nz (by omega) (isDig_nz hd), by simp [maxLen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun b i hi => rd9 b i hi) (fun _ => rfl)
  · intro b
    show (R9 b).read 9#5 = _
    simp only [R9, R8, R7, R6, rd_write, show (9#5 : BitVec 5) ≠ 13#5 by decide,
      show (9#5 : BitVec 5) ≠ 12#5 by decide, show (9#5 : BitVec 5) ≠ 8#5 by decide, if_false, if_true]
  · intro b
    show (R9 b).read 10#5 = _
    simp only [R9, R8, R7, R6, R5, R4, R3, rd_write, show (10#5 : BitVec 5) ≠ 13#5 by decide,
      show (10#5 : BitVec 5) ≠ 12#5 by decide, show (10#5 : BitVec 5) ≠ 8#5 by decide,
      show (10#5 : BitVec 5) ≠ 9#5 by decide, show (10#5 : BitVec 5) ≠ 11#5 by decide, if_false, if_true]
    exact addr_succ _ _
  · intro b
    show (R9 b).read 11#5 = _
    simp only [R9, R8, R7, R6, R5, R4, R3, rd_write, show (11#5 : BitVec 5) ≠ 13#5 by decide,
      show (11#5 : BitVec 5) ≠ 12#5 by decide, show (11#5 : BitVec 5) ≠ 8#5 by decide,
      show (11#5 : BitVec 5) ≠ 9#5 by decide, if_false, if_true]
    rfl
  · intro b
    show (R9 b).read 8#5 = _
    simp only [R9, R8, R7, rd_write, show (8#5 : BitVec 5) ≠ 13#5 by decide,
      show (8#5 : BitVec 5) ≠ 12#5 by decide, if_false, if_true]
  · intro b
    show (R9 b).read 12#5 = _
    simp only [R9, R8, rd_write, show (12#5 : BitVec 5) ≠ 13#5 by decide, if_false, if_true]
  · intro b
    exact rws _ _ _

/-- `0x1003688`-`0x10036b8`: the slot's state byte `e` (the slot `v` below `nslots`): `v` if it is
live (1), or zeroed (2) when `any`; else `-1`. -/
theorem sf_table {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x2688))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (any : Bool)
    (h1 : ∀ b, (X b).regs.read 1#5 = if any then 1#64 else 0#64)
    (v : Nat) (hv : v < 2 ^ 59) (h9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 v)
    (tab : BitVec 64) (htab : ∀ b, (X b).mem.read64 (0x1011000#64 + 8#64) = tab)
    (htr : ∀ b, (X b).mem.canRead (0x1011000#64 + 8#64) 8 = true)
    (e : BitVec 8) (he : ∀ b, (X b).mem.read8 (tab + BitVec.ofNat 64 (16 * v) + 9#64) = e)
    (her : ∀ b, (X b).mem.canRead (tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) →
      (∀ b, (Y b).regs.read 0#5 = if e = 1#8 ∨ (any = true ∧ e = 2#8) then BitVec.ofNat 64 v else neg1) →
      TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  -- adrp x8, 0x1011000
  let R1 : Bool → RegFile := fun b => (X b).regs.write 8#5 0x1011000#64
  have pR1 := pub_write (R := fun b => (X b).regs) pX 8#5 0x1011000#64 (by decide)
  refine cstep htl 0x2688 (.adr true (.gpr 8#5) 0x000000000000e000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x2688 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hpc b]; decide), hpc b, pc_add4 _ 0x2688 rfl]) pR1 ?_
  intro h2
  -- ldr x8, [x8, #8]
  refine cldr htl 0x268c .W64 .X64 8#5 (.Offset (.gpr 8#5) 8#64) (0x1011000#64 + 8#64) tab rfl
    (by decide) (by decide) rfl (by decide) (by decide) h2 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 8#5 + 8#64, none) = _
      rw [rws])
    (fun b => htr b) (fun b => by simp only [ldVal, Mem.readSized]; exact htab b) ?_
  intro h3
  have pX3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 →
      ((R1 false).write 8#5 tab).read i = ((R1 true).write 8#5 tab).read i :=
    pub_write (R := R1) pR1 8#5 tab (by decide)
  -- add x8, x8, x9, lsl #4
  let R3 : Bool → RegFile := fun b => (R1 b).write 8#5 tab
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 (tab + BitVec.ofNat 64 (16 * v))
  have pR4 := pub_write (R := R3) pX3 8#5 (tab + BitVec.ofNat 64 (16 * v)) (by decide)
  refine cstep htl 0x2690 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 4) R4
    (BitVec.ofNat 64 (0x1001000 + (0x2690 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0x2690 rfl]
      have e8 : ((R1 b).write 8#5 tab).read 8#5 = tab := rws _ _ _
      have e9 : ((R1 b).write 8#5 tab).read 9#5 = BitVec.ofNat 64 v := by
        rw [rwn _ _ (by decide)]; show (R1 b).read 9#5 = _; rw [rwn _ _ (by decide)]; exact h9 b
      dsimp only
      rw [e8, e9, shl4 v hv]) pR4 ?_
  intro h4
  have ag4 : ∀ b j, j ∉ sfRegs → (R4 b).read j = (X b).regs.read j := fun b j hj => by
    have h8 : j ≠ 8#5 := fun e => hj (by rw [e]; simp)
    show ((((X b).regs.write 8#5 0x1011000#64).write 8#5 tab).write 8#5 (tab + BitVec.ofNat 64 (16 * v))).read j = _
    rw [rwn _ _ h8, rwn _ _ h8, rwn _ _ h8]
  have r4 : ∀ j, j ≠ 8#5 → ∀ b, (R4 b).read j = (X b).regs.read j := fun j h8 b => by
    show ((((X b).regs.write 8#5 0x1011000#64).write 8#5 tab).write 8#5 (tab + BitVec.ofNat 64 (16 * v))).read j = _
    rw [rwn _ _ h8, rwn _ _ h8, rwn _ _ h8]
  refine sf_t2 htl h4 (fun _ => rfl) r (fun b => (r4 _ (by decide) b).trans (h30 b)) any
    (fun b => (r4 _ (by decide) b).trans (h1 b)) _ (fun b => (r4 _ (by decide) b).trans (h9 b))
    _ (fun b => rws _ _ _) e he her ?_
  intro Y hY hpY agY hmY h0Y
  exact h Y hY hpY (agree_trans (fun b j hj => ag4 b j hj) agY) hmY h0Y

theorem allPerm_pv {m m' : Memory} (h : ∀ x, m'.perm x = m.perm x) (f : Option Perm → Bool) :
    ∀ n a, m'.allPerm f a n = m.allPerm f a n
  | 0, _ => rfl
  | n + 1, a => by simp only [Mem.allPerm, h a, allPerm_pv h f n]

theorem allMeta_pv {m m' : Memory} (h : ∀ x, m'.perm x = m.perm x ∧ m'.vmMeta x = m.vmMeta x) :
    ∀ n a, m'.allMetaReadable a n = m.allMetaReadable a n
  | 0, _ => rfl
  | n + 1, a => by
    simp only [Mem.allMetaReadable, metaReadable_of_pv (h a).1 (h a).2, allMeta_pv h n]

theorem canRead_pv {m m' : Memory} (h : ∀ x, m'.perm x = m.perm x ∧ m'.vmMeta x = m.vmMeta x)
    (a : BitVec 64) (n : Nat) : m'.canRead a n = m.canRead a n := by
  unfold Mem.canRead
  rw [allPerm_pv (fun x => (h x).1), allMeta_pv h]

/-- A delimiter after a number: the end of the token, `,` or `:`. -/
abbrev Dl (c : BitVec 8) : Prop := c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8

theorem cond_eq_z (q : PState) : ConditionHolds .EQ q = q.z := rfl

/-- `0x100364c`-`0x1003684`: the delimiter test, the cursor store, the bound test, then
`sf_table`. -/
theorem sf_tail {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x264c))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (any : Bool)
    (h1 : ∀ b, (X b).regs.read 1#5 = if any then 1#64 else 0#64)
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (hPw : ∀ b, RwN (X b).mem P 8) (hPR : ∀ i, i < 8 → R (P + BitVec.ofNat 64 i))
    (hPni : ∀ i, i < 8 → ¬ InImage (P + BitVec.ofNat 64 i))
    (x : Nat) (hx : x ≤ maxLen) (h9 : ∀ b, (X b).regs.read 9#5 = BitVec.ofNat 64 x)
    (D : BitVec 64) (h10 : ∀ b, (X b).regs.read 10#5 = D)
    (c : BitVec 8) (h11 : ∀ b, (X b).regs.read 11#5 = zb8 c)
    (ns : Nat) (hns64 : ns < 2 ^ 64)
    (hns : ∀ b, (X b).mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 ns)
    (hnsr : ∀ b, (X b).mem.canRead (0x1011000#64 + 0x10#64) 8 = true)
    (hnsA : Apart (0x1011000#64 + 0x10#64) 8 P 8)
    (tab : BitVec 64) (htab : ∀ b, (X b).mem.read64 (0x1011000#64 + 8#64) = tab)
    (htr : ∀ b, (X b).mem.canRead (0x1011000#64 + 8#64) 8 = true)
    (htA : Apart (0x1011000#64 + 8#64) 8 P 8)
    (ent : Nat → BitVec 8)
    (hent : ∀ v, v < ns → Off (tab + BitVec.ofNat 64 (16 * v) + 9#64) P 8 ∧
      ∀ b, (X b).mem.read8 (tab + BitVec.ofNat 64 (16 * v) + 9#64) = ent v ∧
        (X b).mem.canRead (tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = if Dl c then (X b).mem.write64 P D else (X b).mem) →
      (∀ b, (Y b).regs.read 0#5 =
        if Dl c ∧ x < ns ∧ (ent x = 1#8 ∨ (any = true ∧ ent x = 2#8)) then BitVec.ofNat 64 x else neg1) →
      TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  have hxm : x < 2 ^ 59 := by rw [maxLen_eq] at hx; omega
  -- cmp w11, #0x3a
  refine cstep htl 0x264c (.addSubImm .W32 .SUBS .xzr (.gpr 11#5) 0x03a#12 false) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x264c + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hpc b, pc_add4 _ 0x264c rfl, h11 b]) pX ?_
  intro hA
  -- mov x8, #-1
  let R2 : Bool → RegFile := fun b => (X b).regs.write 8#5 neg1
  have pR2 := pub_write (R := fun b => (X b).regs) pX 8#5 neg1 (by decide)
  refine cstep htl 0x2650 (.moveWide .W64 .MOVN (.gpr 8#5) 0x0000#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x2650 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hA (fun _ => rfl)
    (fun b => by
      rw [exec_movn64 _ _ _ _ rfl, pc_add4 _ 0x2650 rfl,
        show ~~~((0x0000#16 : BitVec 16).zeroExtend 64 <<< 0) = neg1 by decide]) pR2 ?_
  intro hB
  have ag2 : ∀ b j, j ∉ sfRegs → (R2 b).read j = (X b).regs.read j := fun b j hj =>
    rwn _ _ (fun e => hj (by rw [e]; simp))
  by_cases hhi : 58 < c.toNat
  · -- b.hi: not a delimiter
    have hnd : ¬ Dl c := by
      rintro (e | e | e) <;> subst e <;> revert hhi <;> decide
    refine cstep htl 0x2654 (.bCond .HI 0x60#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x26b4))
      (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_hi3a, decide_eq_true hhi, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x2650 + 4)) + 0x60#64 = BitVec.ofNat 64 (0x1001000 + 0x26b4) by decide]) pR2 ?_
    intro hC
    refine sf_ret8 htl hC (fun _ => rfl) r (fun b => by rw [rwn _ _ (by decide)]; exact h30 b) neg1
      (fun b => rws _ _ _) ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag2 b j hj) (agree_mono agY (by simp)))
      (fun b => by rw [hmY b, if_neg hnd]) (fun b => by rw [h0Y b, if_neg (fun h' => hnd h'.1)])
  have hc58 : c.toNat ≤ 58 := by omega
  refine cstep htl 0x2654 (.bCond .HI 0x60#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x2654 + 4)))
    (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_hi3a, decide_eq_false hhi]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x2654 rfl]) pR2 ?_
  intro hC
  -- mov w12, #1
  let R4 : Bool → RegFile := fun b => (R2 b).write 12#5 1#64
  have pR4 := pub_write (R := R2) pR2 12#5 1#64 (by decide)
  refine cstep htl 0x2658 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x0001#16 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0x2658 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hC (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x2658 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR4 ?_
  intro hD
  -- lsl x11, x12, x11
  let M : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R5 : Bool → RegFile := fun b => (R4 b).write 11#5 M
  have pR5 := pub_write (R := R4) pR4 11#5 M (by decide)
  refine cstep htl 0x265c (.dataProc2 .W64 .LSLV (.gpr 11#5) (.gpr 12#5) (.gpr 11#5)) R5
    (BitVec.ofNat 64 (0x1001000 + (0x265c + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hD (fun _ => rfl)
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl, pc_add4 _ 0x265c rfl]
      have e12 : (R4 b).read 12#5 = 1#64 := rws _ _ _
      have e11 : (R4 b).read 11#5 = zb8 c := by
        rw [rwn _ _ (by decide)]; show (R2 b).read 11#5 = _; rw [rwn _ _ (by decide)]; exact h11 b
      dsimp only
      rw [e12, e11]) pR5 ?_
  intro hE
  -- the mask 0x0400100000000001
  let R6 : Bool → RegFile := fun b => (R5 b).write 12#5 1#64
  have pR6 := pub_write (R := R5) pR5 12#5 1#64 (by decide)
  refine cstep htl 0x2660 (.moveWide .W64 .MOVZ (.gpr 12#5) 0x0001#16 0) R6
    (BitVec.ofNat 64 (0x1001000 + (0x2660 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hE (fun _ => rfl)
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl, pc_add4 _ 0x2660 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 <<< 0 = 1#64 by decide]) pR6 ?_
  intro hF
  let R7 : Bool → RegFile := fun b => (R6 b).write 12#5 0x0000100000000001#64
  have pR7 := pub_write (R := R6) pR6 12#5 0x0000100000000001#64 (by decide)
  refine cstep htl 0x2664 (.moveWide .W64 .MOVK (.gpr 12#5) 0x1000#16 32) R7
    (BitVec.ofNat 64 (0x1001000 + (0x2664 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hF (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x2664 rfl]
      have e12 : (R6 b).read 12#5 = 1#64 := rws _ _ _
      dsimp only
      rw [e12, show ((1#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
        = 0x0000100000000001#64 by decide]) pR7 ?_
  intro hG
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 0x0400100000000001#64
  have pR8 := pub_write (R := R7) pR7 12#5 0x0400100000000001#64 (by decide)
  refine cstep htl 0x2668 (.moveWide .W64 .MOVK (.gpr 12#5) 0x0400#16 48) R8
    (BitVec.ofNat 64 (0x1001000 + (0x2668 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hG (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x2668 rfl]
      have e12 : (R7 b).read 12#5 = 0x0000100000000001#64 := rws _ _ _
      dsimp only
      rw [e12, show ((0x0000100000000001#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48
        = 0x0400100000000001#64 by decide]) pR8 ?_
  intro hH
  -- tst x11, x12
  let N : BitVec 64 := M &&& 0x0400100000000001#64
  let ps : PState := { n := N.msb, z := N == 0#64, c := false, v := false }
  refine cstep htl 0x266c (.logicalShift .W64 .ANDS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) R8
    (BitVec.ofNat 64 (0x1001000 + (0x266c + 4))) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hH (fun _ => rfl)
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl, pc_add4 _ 0x266c rfl]
      have e12 : (R8 b).read 12#5 = 0x0400100000000001#64 := rws _ _ _
      have e11 : (R8 b).read 11#5 = M := by
        rw [rwn _ _ (by decide)]; show (R7 b).read 11#5 = _; rw [rwn _ _ (by decide)]
        show (R6 b).read 11#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _
      dsimp only
      rw [e12, e11]) pR8 ?_
  intro hI
  have hz : ConditionHolds .EQ ps = decide (¬ Dl c) := by
    rw [cond_eq_z]; exact b_delim c hc58
  have rd8 : ∀ b j, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → (R8 b).read j = (X b).regs.read j :=
    fun b j n8 n11 n12 => by simp only [R8, R7, R6, R5, R4, R2, rd_write, n8, n11, n12, if_false]
  have ag8 : ∀ b j, j ∉ sfRegs → (R8 b).read j = (X b).regs.read j := fun b j hj =>
    rd8 b j (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp))
  by_cases hdl : Dl c
  case neg =>
    refine cstep htl 0x2670 (.bCond .EQ 0x44#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x26b4)) (fun _ => ps) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hI (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hz, decide_eq_true hdl, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x266c + 4)) + 0x44#64 = BitVec.ofNat 64 (0x1001000 + 0x26b4) by decide]) pR8 ?_
    intro hJ
    refine sf_ret8 htl hJ (fun _ => rfl) r (fun b => (rd8 b _ (by decide) (by decide) (by decide)).trans (h30 b))
      neg1 (fun b => by
        show (R8 b).read 8#5 = _
        simp only [R8, R7, R6, R5, R4, R2, rd_write, show (8#5 : BitVec 5) ≠ 12#5 by decide,
          show (8#5 : BitVec 5) ≠ 11#5 by decide, if_false, if_true]) ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag8 b j hj) (agree_mono agY (by simp)))
      (fun b => by rw [hmY b, if_neg hdl]) (fun b => by rw [h0Y b, if_neg (fun h' => hdl h'.1)])
  case pos =>
  refine cstep htl 0x2670 (.bCond .EQ 0x44#64) R8 (BitVec.ofNat 64 (0x1001000 + (0x2670 + 4))) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hI (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hz, decide_eq_false (fun h' => h' hdl)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x2670 rfl]) pR8 ?_
  intro hJ
  -- adrp x8, 0x1011000
  let R9 : Bool → RegFile := fun b => (R8 b).write 8#5 0x1011000#64
  have pR9 := pub_write (R := R8) pR8 8#5 0x1011000#64 (by decide)
  refine cstep htl 0x2674 (.adr true (.gpr 8#5) 0x000000000000e000#64) R9
    (BitVec.ofNat 64 (0x1001000 + (0x2674 + 4))) (fun _ => ps) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hJ (fun _ => rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl
        (by show (BitVec.ofNat 64 (0x1001000 + (0x2670 + 4)) &&& 0xfffffffffffff000#64) + 0xe000#64 = _; decide),
        pc_add4 _ 0x2674 rfl]) pR9 ?_
  intro hK
  have rd9 : ∀ b j, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → (R9 b).read j = (X b).regs.read j :=
    fun b j n8 n11 n12 => by rw [rwn _ _ n8]; exact rd8 b j n8 n11 n12
  -- str x10, [x0]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x2678)) 0x2678 .X64 (.gpr 10#5)
    (.Offset (.gpr 0#5) 0#64) P (fun _ => D)
    rfl rfl (by decide) (by decide) hK.good (fun _ => rfl)
    (fun b => not_stop htl (hK.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0x2674 + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0x2674 + 4)) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) (fun b => ?_)
    (fun b => hPw b) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    show ((R9 b).read 0#5 + 0#64, none) = _
    rw [rd9 b 0#5 (by decide) (by decide) (by decide), h0 b, BitVec.add_zero]
  · simp only [CpuState.readReg64, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact (rd9 b 10#5 (by decide) (by decide) (by decide)).trans (h10 b)
  have hW := callInv_store hK P D (BitVec.ofNat 64 (0x1001000 + (0x2678 + 4))) (fun b => hPw b) hPR hPni
  let W : Bool → State := fun b => { X b with regs := R9 b, pstate := ps, mem := (X b).mem.write64 P D, pc := BitVec.ofNat 64 (0x1001000 + (0x2678 + 4)) }
  refine TReach.congr (S' := W) (fun b => by dsimp only; rw [pc_add4 _ 0x2678 rfl]; rfl) ?_
  have hWi : CallInv p s₀ W R := hW
  have hpvW : ∀ b x, (W b).mem.perm x = (X b).mem.perm x ∧ (W b).mem.vmMeta x = (X b).mem.vmMeta x :=
    fun b x => write64_pv D (hPw b) x
  -- ldr x8, [x8, #0x10]
  refine cldr htl 0x267c .W64 .X64 8#5 (.Offset (.gpr 8#5) 0x10#64) (0x1011000#64 + 0x10#64)
    (BitVec.ofNat 64 ns) rfl (by decide) (by decide) rfl (by decide) (by decide) hWi (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R9 b).read 8#5 + 0x10#64, none) = _
      rw [rws])
    (fun b => by rw [canRead_pv (hpvW b)]; exact hnsr b)
    (fun b => by
      show ((X b).mem.write64 P D).read64 (0x1011000#64 + 0x10#64) = _
      rw [read64_write64_apart _ _ _ _ hnsA]; exact hns b) ?_
  intro hL
  let R10 : Bool → RegFile := fun b => (R9 b).write 8#5 (BitVec.ofNat 64 ns)
  have pR10 := pub_write (R := R9) pR9 8#5 (BitVec.ofNat 64 ns) (by decide)
  have rd10 : ∀ b j, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → (R10 b).read j = (X b).regs.read j :=
    fun b j n8 n11 n12 => by rw [rwn _ _ n8]; exact rd9 b j n8 n11 n12
  -- cmp x9, x8
  refine cstep htl 0x2680 (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 8#5) .LSL 0) R10
    (BitVec.ofNat 64 (0x1001000 + (0x2680 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 ns))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hL (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0x2680 rfl]
      have e9 : (R10 b).read 9#5 = BitVec.ofNat 64 x :=
        (rd10 b 9#5 (by decide) (by decide) (by decide)).trans (h9 b)
      have e8 : (R10 b).read 8#5 = BitVec.ofNat 64 ns := rws _ _ _
      dsimp only
      rw [e9, e8]) pR10 ?_
  intro hM
  have hcs : ConditionHolds .CS (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 ns)) = decide (ns ≤ x) := by
    rw [cond_cs', ofNat_toNat_lt hns64, ofNat_toNat_lt (by omega)]
  have ag10 : ∀ b j, j ∉ sfRegs → (R10 b).read j = (X b).regs.read j := fun b j hj =>
    rd10 b j (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp))
  by_cases hlt : x < ns
  case neg =>
    refine cstep htl 0x2684 (.bCond .CS 0xffffffffffffff84#64) R10 (BitVec.ofNat 64 (0x1001000 + 0x2608))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 ns)) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hM (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcs, decide_eq_true (by omega), if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x2680 + 4)) + 0xffffffffffffff84#64 = BitVec.ofNat 64 (0x1001000 + 0x2608) by decide]) pR10 ?_
    intro hN
    refine sf_fail htl hN (fun _ => rfl) r
      (fun b => (rd10 b _ (by decide) (by decide) (by decide)).trans (h30 b)) ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag10 b j hj) (agree_mono agY (by simp)))
      (fun b => by rw [hmY b, if_pos hdl]) (fun b => by rw [h0Y b, if_neg (fun h' => hlt h'.2.1)])
  case pos =>
  refine cstep htl 0x2684 (.bCond .CS 0xffffffffffffff84#64) R10 (BitVec.ofNat 64 (0x1001000 + (0x2684 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 ns)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hM (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hcs, decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x2684 rfl]) pR10 ?_
  intro hN
  obtain ⟨hoff, hev⟩ := hent x hlt
  refine sf_table htl hN (fun _ => rfl) r
    (fun b => (rd10 b _ (by decide) (by decide) (by decide)).trans (h30 b)) any
    (fun b => (rd10 b _ (by decide) (by decide) (by decide)).trans (h1 b)) x hxm
    (fun b => (rd10 b _ (by decide) (by decide) (by decide)).trans (h9 b)) tab
    (fun b => by
      show ((X b).mem.write64 P D).read64 (0x1011000#64 + 8#64) = _
      rw [read64_write64_apart _ _ _ _ htA]; exact htab b)
    (fun b => by
      show ((X b).mem.write64 P D).canRead _ _ = _
      rw [canRead_pv (hpvW b)]; exact htr b) (ent x)
    (fun b => by
      show ((X b).mem.write64 P D).read8 _ = _
      rw [read8_write64_off _ _ _ _ hoff]; exact (hev b).1)
    (fun b => by
      show ((X b).mem.write64 P D).canRead _ _ = _
      rw [canRead_pv (hpvW b)]; exact (hev b).2) ?_
  intro Y hY hpY agY hmY h0Y
  exact h Y hY hpY (agree_trans (fun b j hj => ag10 b j hj) agY)
    (fun b => by rw [hmY b, if_pos hdl])
    (fun b => by
      rw [h0Y b]
      by_cases hq : ent x = 1#8 ∨ (any = true ∧ ent x = 2#8)
      · rw [if_pos hq, if_pos ⟨hdl, hlt, hq⟩]
      · rw [if_neg hq, if_neg (fun h' => hq h'.2.2)])

end Q796

end
end

section
section
/-!
# q796: `slot_field`'s contract against the specification's `field maxLen`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem digits_suffix {max : Nat} : ∀ (s : Bytes) (x : Nat) (any : Bool) (x' : Nat) (a' : Bool) (r : Bytes),
    digits max x any s = some (x', a', r) → ∃ k, r = s.drop k
  | [], x, any, x', a', r, h => by
    rw [digits_nil'] at h; cases h; exact ⟨0, rfl⟩
  | b :: bs, x, any, x', a', r, h => by
    rcases hd : digit? b with _ | d
    · rw [digits_cons_nd hd] at h; cases h; exact ⟨0, rfl⟩
    · by_cases hgt : x * 10 + d > max
      · rw [digits_cons_over hd hgt] at h; cases h
      · rw [digits_cons_dig hd hgt] at h
        obtain ⟨k, hk⟩ := digits_suffix bs _ _ _ _ _ h
        exact ⟨k + 1, by rw [hk]; rfl⟩

theorem ascii_colon : ascii ':' = 0x3a#8 := by decide
theorem ascii_comma : ascii ',' = 0x2c#8 := by decide

theorem field_colon {mx : Nat} {L : Bytes} {c : BitVec 8} (hc : c = 0x3a#8) : field mx (c :: L) = num mx L := by
  subst hc; simp only [field, ascii_colon, if_true]

theorem field_not_colon {mx : Nat} {L : Bytes} {c : BitVec 8} (hc : c ≠ 0x3a#8) : field mx (c :: L) = none := by
  simp only [field, ascii_colon, hc, if_false]

/-- The head of the parser fails exactly when `field` has no `:` and digit. -/
theorem field_none_head {mx : Nat} {p : DrvArgs} {j : Nat} (hj : j ≤ (tokStr p).length)
    (h : ¬ (tb p j = 0x3a#8 ∧ isDig (tb p (j + 1)))) : field mx ((tokStr p).drop j) = none := by
  rcases Nat.lt_or_ge j (tokStr p).length with hl | hl
  · rw [tok_drop_cons hl]
    by_cases hc : tb p j = 0x3a#8
    · rw [field_colon hc]
      have hd : ¬ isDig (tb p (j + 1)) := fun hd => h ⟨hc, hd⟩
      unfold num
      rcases Nat.lt_or_ge (j + 1) (tokStr p).length with hl' | hl'
      · rw [tok_drop_cons hl', digits_cons_nd (digit?_none hd)]
      · rw [List.drop_of_length_le hl', digits_nil']
    · rw [field_not_colon hc]
  · rw [List.drop_of_length_le hl]; rfl

theorem digits_zero_any {max : Nat} {b : BitVec 8} {bs : Bytes} (hd : isDig b) (hm : 9 ≤ max) (a a' : Bool) :
    digits max 0 a (b :: bs) = digits max 0 a' (b :: bs) := by
  have hb := digit?_of hd
  have hle : ¬ 0 * 10 + (b.toNat - 48) > max := by unfold isDig at hd; omega
  rw [digits_cons_dig hb hle, digits_cons_dig hb hle]

/-- The digit loop's overflow: no `field`. -/
theorem field_none_loop {mx : Nat} (hm9 : 9 ≤ mx) {p : DrvArgs} {j : Nat} (hjl : j < (tokStr p).length)
    (hc : tb p j = 0x3a#8)
    (hd : isDig (tb p (j + 1))) (hn : digits mx 0 true ((tokStr p).drop (j + 1)) = none) :
    field mx ((tokStr p).drop j) = none := by
  have hl' : j + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (isDig_nz hd)
  rw [tok_drop_cons hjl, field_colon hc]
  unfold num
  rw [tok_drop_cons hl'] at hn ⊢
  rw [digits_zero_any hd hm9 false true, hn]

/-- The digit loop's end: `field` exactly when a delimiter follows. -/
theorem field_some_loop {mx : Nat} (hm9 : 9 ≤ mx) {p : DrvArgs} {j : Nat} (hjl : j < (tokStr p).length)
    (hc : tb p j = 0x3a#8)
    (hd : isDig (tb p (j + 1))) {x' : Nat} {r : Bytes}
    (hs : digits mx 0 true ((tokStr p).drop (j + 1)) = some (x', true, r)) :
    field mx ((tokStr p).drop j) =
      if Dl (tb p ((tokStr p).length - r.length)) then some (x', r) else none := by
  have hl' : j + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (isDig_nz hd)
  obtain ⟨k, hk⟩ := digits_suffix _ _ _ _ _ _ hs
  rw [List.drop_drop] at hk
  rw [tok_drop_cons hjl, field_colon hc]
  unfold num
  rw [tok_drop_cons hl'] at hs ⊢
  rw [digits_zero_any hd hm9 false true, hs]
  rcases r with _ | ⟨b, bs⟩
  · simp only [List.length_nil, Nat.sub_zero, tb_len]
    rw [if_pos (Or.inl rfl)]
  · have hlt : j + 1 + k < (tokStr p).length := by
      rcases Nat.lt_or_ge (j + 1 + k) (tokStr p).length with h' | h'
      · exact h'
      · rw [List.drop_of_length_le h'] at hk; cases hk
    have hlen : (b :: bs).length = (tokStr p).length - (j + 1 + k) := by rw [hk, List.length_drop]
    have hb : tb p ((tokStr p).length - (b :: bs).length) = b := by
      rw [hlen, show (tokStr p).length - ((tokStr p).length - (j + 1 + k)) = j + 1 + k by omega]
      have := tok_drop_cons hlt
      rw [← hk] at this
      exact (List.cons.inj this).1.symm
    rw [hb]
    have hb0 : b ≠ 0#8 := tokStr_nz p b (by
      have : b ∈ (tokStr p).drop (j + 1 + k) := by rw [← hk]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this)
    simp only [ascii_colon, ascii_comma]
    by_cases h1 : b = 0x3a#8
    · rw [if_pos (Or.inl h1), if_pos (Or.inr (Or.inr h1))]
    · by_cases h2 : b = 0x2c#8
      · rw [if_pos (Or.inr h2), if_pos (Or.inr (Or.inl h2))]
      · rw [if_neg (fun h' => h'.elim h1 h2), if_neg (fun h' => h'.elim hb0 (fun h'' => h''.elim h2 h1))]

theorem maxLen_ge9 : 9 ≤ maxLen := by rw [maxLen_eq]; omega

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `slot_field`'s `x0`: the slot of `field`, if below `nslots` and live (or zeroed, given `any`). -/
def sfRes (f : Option (Nat × Bytes)) (ns : Nat) (ent : Nat → BitVec 8) (any : Bool) : BitVec 64 :=
  match f with
  | some (s, _) => if s < ns ∧ (ent s = 1#8 ∨ (any = true ∧ ent s = 2#8)) then BitVec.ofNat 64 s else neg1
  | none => neg1

/-- `slot_field`'s memory: the cursor moves to the delimiter when `field` parses. -/
def sfMem (f : Option (Nat × Bytes)) (m : Memory) (P A : BitVec 64) (L : Nat) : Memory :=
  match f with
  | some (_, r) => m.write64 P (A + BitVec.ofNat 64 (L - r.length))
  | none => m

/-- **`slot_field(&cursor, any)`** (`0x10035e8`), called with the cursor at token index `j`. -/
theorem sf_call {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x25e8))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (any : Bool)
    (h1 : ∀ b, (X b).regs.read 1#5 = if any then 1#64 else 0#64)
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (hPw : ∀ b, RwN (X b).mem P 8) (hPR : ∀ i, i < 8 → R (P + BitVec.ofNat 64 i))
    (hPni : ∀ i, i < 8 → ¬ InImage (P + BitVec.ofNat 64 i))
    (j : Nat) (hj : j ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 P = tokAddr p + BitVec.ofNat 64 j)
    (hcurr : ∀ b, (X b).mem.canRead P 8 = true)
    (hmem : ∀ b i, i ≤ (tokStr p).length →
      (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true)
    (ns : Nat) (hns64 : ns < 2 ^ 64)
    (hns : ∀ b, (X b).mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 ns)
    (hnsr : ∀ b, (X b).mem.canRead (0x1011000#64 + 0x10#64) 8 = true)
    (hnsA : Apart (0x1011000#64 + 0x10#64) 8 P 8)
    (tab : BitVec 64) (htab : ∀ b, (X b).mem.read64 (0x1011000#64 + 8#64) = tab)
    (htr : ∀ b, (X b).mem.canRead (0x1011000#64 + 8#64) 8 = true)
    (htA : Apart (0x1011000#64 + 8#64) 8 P 8)
    (ent : Nat → BitVec 8)
    (hent : ∀ v, v < ns → Off (tab + BitVec.ofNat 64 (16 * v) + 9#64) P 8 ∧
      ∀ b, (X b).mem.read8 (tab + BitVec.ofNat 64 (16 * v) + 9#64) = ent v ∧
        (X b).mem.canRead (tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree sfRegs X Y →
      (∀ b, (Y b).mem = sfMem (field maxLen ((tokStr p).drop j)) (X b).mem P (tokAddr p) (tokStr p).length) →
      (∀ b, (Y b).regs.read 0#5 = sfRes (field maxLen ((tokStr p).drop j)) ns ent any) →
      TReach k St Y Q) :
    TReach k St X Q := by
  refine sf_head htl hX hpc P h0 j hj hcur hcurr hmem ?_ ?_
  · intro hn Y hY hpY agY hmY
    refine sf_fail htl hY hpY r (fun b => (agY b 30#5 (by decide)).trans (h30 b)) ?_
    intro Z hZ hpZ agZ hmZ h0Z
    refine h Z hZ hpZ (agree_trans (agree_mono agY (by simp)) (agree_mono agZ (by simp))) (fun b => ?_) (fun b => ?_)
    · rw [field_none_head hj hn, hmZ b, hmY b]; rfl
    · rw [field_none_head hj hn, h0Z b]; rfl
  · intro hc Y hYh agY hmY
    have hjl : j < (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
    have hd := hYh.dig
    refine sf_loop htl ((tokStr p).length - (j + 1)) (j + 1) 0 Y (Nat.le_refl _) hYh ?_ ?_
    · intro hn Z hZ hpZ agZ hmZ
      refine sf_fail htl hZ hpZ r
        (fun b => (agZ b 30#5 (by decide)).trans ((agY b 30#5 (by decide)).trans (h30 b))) ?_
      intro W hW hpW agW hmW h0W
      refine h W hW hpW (agree_trans (agree_mono agY (by simp)) (agree_trans (agree_mono agZ (by simp)) (agree_mono agW (by simp))))
        (fun b => ?_) (fun b => ?_)
      · rw [field_none_loop maxLen_ge9 hjl hc hd hn, hmW b, hmZ b, hmY b]; rfl
      · rw [field_none_loop maxLen_ge9 hjl hc hd hn, h0W b]; rfl
    · intro x' rr hs Z hZ hpZ agZ hmZ hrl h9 h10 h11 hx'
      have hmXZ : ∀ b, (Z b).mem = (X b).mem := fun b => (hmZ b).trans (hmY b)
      have rZ : ∀ b (i : BitVec 5), i ∉ 14#5 :: hdRegs → (Z b).regs.read i = (X b).regs.read i := fun b i hi =>
        (agZ b i (fun h' => hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
          rcases h' with e | e | e | e <;> simp [e]))).trans (agY b i (fun h' => hi (List.mem_cons_of_mem _ h')))
      refine sf_tail htl hZ hpZ r (fun b => (rZ b 30#5 (by decide)).trans (h30 b)) any
        (fun b => (rZ b 1#5 (by decide)).trans (h1 b)) P (fun b => (rZ b 0#5 (by decide)).trans (h0 b))
        (fun b => by rw [hmXZ b]; exact hPw b) hPR hPni x' hx' h9 _ h10 _ h11 ns hns64
        (fun b => by rw [hmXZ b]; exact hns b) (fun b => by rw [hmXZ b]; exact hnsr b) hnsA tab
        (fun b => by rw [hmXZ b]; exact htab b) (fun b => by rw [hmXZ b]; exact htr b) htA ent
        (fun v hv => ⟨(hent v hv).1, fun b => by rw [hmXZ b]; exact (hent v hv).2 b⟩) ?_
      intro W hW hpW agW hmW h0W
      have hf := field_some_loop maxLen_ge9 hjl hc hd hs
      refine h W hW hpW (agree_trans (agree_mono (fun b i hi => rZ b i hi) (by simp)) agW) (fun b => ?_) (fun b => ?_)
      · rw [hf, hmW b, hmXZ b]
        by_cases hdl : Dl (tb p ((tokStr p).length - rr.length))
        · rw [if_pos hdl, if_pos hdl]; rfl
        · rw [if_neg hdl, if_neg hdl]; rfl
      · rw [hf, h0W b]
        by_cases hdl : Dl (tb p ((tokStr p).length - rr.length))
        · rw [if_pos hdl]
          simp only [sfRes, hdl, true_and]
        · rw [if_neg hdl]
          simp only [sfRes, hdl, false_and, if_false]

end Q796

end
end

section
section
/-!
# q796: the digit loop of `field` (`0x10037a4`-`0x10037c8`)

`field(&cursor, &out, max)`: the value is in `x10`, the cursor in `x9`, the byte in `x11`, the digit in
`x13`, `0xcccccccccccccccd` in `x8`, `10` in `x12`, `max` in `x2`. The overflow test is
`x10 > umulh(max - d, 0xcccccccccccccccd) >> 3`, i.e. `x10 > (max - d) / 10`.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem div10 (n : Nat) (h : n < 2 ^ 64) : n * 0xcccccccccccccccd / 2 ^ 64 / 8 = n / 10 := by omega

theorem fd_q (mx d : Nat) (hd : d ≤ mx) (hm : mx < 2 ^ 64) :
    (shift64 (BitVec.ofNat 64 ((BitVec.ofNat 64 mx - BitVec.ofNat 64 d).toNat *
      (0xcccccccccccccccd#64 : BitVec 64).toNat / 2 ^ 64)) .LSR 3).toNat = (mx - d) / 10 := by
  have hs : (BitVec.ofNat 64 mx - BitVec.ofNat 64 d).toNat = mx - d := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
    omega
  rw [hs, show (0xcccccccccccccccd#64 : BitVec 64).toNat = 0xcccccccccccccccd from BitVec.toNat_ofNat _ _]
  have hq : (mx - d) * 0xcccccccccccccccd / 2 ^ 64 < 2 ^ 64 := by omega
  simp only [shift64, show 3 % 64 = 3 from rfl, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hq, Nat.shiftRight_eq_div_pow]
  rw [show 2 ^ 3 = 8 from rfl, div10 _ (by omega)]

/-- The state at the head of `field`'s digit loop. -/
structure FdHead (p : DrvArgs) (s₀ X : Bool → State) (R : BitVec 64 → Prop) (mx i x : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x27a4)
  mem : ∀ b j, j ≤ (tokStr p).length →
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true
  dig : isDig (tb p i)
  ilt : i < (tokStr p).length
  xle : x ≤ mx
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 x
  x9 : ∀ b, (X b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 i
  x11 : ∀ b, (X b).regs.read 11#5 = zb8 (tb p i)
  x8 : ∀ b, (X b).regs.read 8#5 = 0xcccccccccccccccd#64
  x12 : ∀ b, (X b).regs.read 12#5 = 10#64
  x2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 mx

/-- The digit loop of `field`: overflow to `0x100378c`, or the end of the digits at `0x10037cc`. -/
theorem fd_loop {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St)
    (mx : Nat) (hm9 : 9 ≤ mx) (hm : mx < 2 ^ 64) :
    ∀ (n i x : Nat) (X : Bool → State), (tokStr p).length - i ≤ n → FdHead p s₀ X R mx i x →
    (digits mx x true ((tokStr p).drop i) = none → ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x278c)) → Agree [9#5, 10#5, 11#5, 13#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q) →
    (∀ x' r, digits mx x true ((tokStr p).drop i) = some (x', true, r) →
      ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x27cc)) → Agree [9#5, 10#5, 11#5, 13#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → r.length ≤ (tokStr p).length →
      (∀ b, (Y b).regs.read 10#5 = BitVec.ofNat 64 x') →
      (∀ b, (Y b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 ((tokStr p).length - r.length)) →
      (∀ b, (Y b).regs.read 11#5 = zb8 (tb p ((tokStr p).length - r.length))) →
      x' ≤ mx → TReach k St Y Q) →
    TReach k St X Q := by
  intro n
  induction n with
  | zero => intro i x X hn hX; exact absurd hX.ilt (by omega)
  | succ n ih =>
  intro i x X hn hX hF hD
  have hdig := hX.dig
  have hd9 : (tb p i).toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hxle := hX.xle
  generalize hd : (tb p i).toNat - 48 = d at hd9 hdg
  have hdrop := tok_drop_cons hX.ilt
  -- and w13, w11, #0xf
  let R1 : Bool → RegFile := fun b => (X b).regs.write 13#5 (BitVec.ofNat 64 d)
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i :=
    pub_write (R := fun b => (X b).regs) (fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)) 13#5 _ (by decide)
  refine cstep htl 0x27a4 (.logicalImm .W32 .AND (.gpr 13#5) (.gpr 11#5) 0x0000000f0000000f#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x27a4 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX.inv hX.pc
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, hX.x11 b, b_and _ hdig, hd, hX.pc b, pc_add4 _ 0x27a4 rfl]) pR1 ?_
  intro h1
  -- sub x11, x2, x13
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 (BitVec.ofNat 64 mx - BitVec.ofNat 64 d)
  have pR2 := pub_write (R := R1) pR1 11#5 (BitVec.ofNat 64 mx - BitVec.ofNat 64 d) (by decide)
  refine cstep htl 0x27a8 (.addSubShift .W64 .SUB (.gpr 11#5) (.gpr 2#5) (.gpr 13#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x27a8 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x27a8 rfl]
      have e2 : (R1 b).read 2#5 = BitVec.ofNat 64 mx := by rw [rwn _ _ (by decide)]; exact hX.x2 b
      have e13 : (R1 b).read 13#5 = BitVec.ofNat 64 d := rws _ _ _
      dsimp only
      rw [e2, e13]) pR2 ?_
  intro h2
  -- umulh x11, x11, x8
  let u : Nat := (BitVec.ofNat 64 mx - BitVec.ofNat 64 d).toNat * (0xcccccccccccccccd#64 : BitVec 64).toNat / 2 ^ 64
  let R3 : Bool → RegFile := fun b => (R2 b).write 11#5 (BitVec.ofNat 64 u)
  have pR3 := pub_write (R := R2) pR2 11#5 (BitVec.ofNat 64 u) (by decide)
  refine cstep htl 0x27ac (.dataProc3 .W64 .UMULH (.gpr 11#5) (.gpr 11#5) (.gpr 8#5) .xzr) R3
    (BitVec.ofNat 64 (0x1001000 + (0x27ac + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_umulh _ _ _ _ rfl rfl rfl, pc_add4 _ 0x27ac rfl]
      have e11 : (R2 b).read 11#5 = BitVec.ofNat 64 mx - BitVec.ofNat 64 d := rws _ _ _
      have e8 : (R2 b).read 8#5 = 0xcccccccccccccccd#64 := by
        rw [rwn _ _ (by decide)]; show (R1 b).read 8#5 = _; rw [rwn _ _ (by decide)]; exact hX.x8 b
      dsimp only
      rw [e11, e8]) pR3 ?_
  intro h3
  have ag3 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 13#5] → (R3 b).read j = (X b).regs.read j := by
    intro b j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [R3, R2, R1]
    rw [rwn _ _ hj.2.2.1, rwn _ _ hj.2.2.1, rwn _ _ hj.2.2.2]
  -- cmp x10, x11, lsr #3
  refine cstep htl 0x27b0 (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSR 3) R3
    (BitVec.ofNat 64 (0x1001000 + (0x27b0 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmplsr _ _ _ _ rfl rfl, pc_add4 _ 0x27b0 rfl]
      have e10 : (R3 b).read 10#5 = BitVec.ofNat 64 x := by
        simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x10 b
      have e11 : (R3 b).read 11#5 = BitVec.ofNat 64 u := rws _ _ _
      dsimp only
      rw [e10, e11]) pR3 ?_
  intro h4
  have hcond : ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3)) =
      decide (x * 10 + d > mx) := by
    rw [cond_hi', ofNat_toNat_lt (by omega), fd_q mx d (by omega) hm]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > mx
  · -- b.hi taken: overflow
    refine cstep htl 0x27b4 (.bCond .HI 0xffffffffffffffd8#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x278c))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_true hov, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x27b0 + 4)) + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (0x1001000 + 0x278c) by decide]) pR3 ?_
    intro h5
    refine hF ?_ _ h5 (fun _ => rfl) (fun b j hj => ag3 b j hj) (fun _ => rfl)
    rw [hdrop, digits_cons_over hdg hov]
  · refine cstep htl 0x27b4 (.bCond .HI 0xffffffffffffffd8#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x27b8))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_false hov]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x27b0 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x27b8) by decide]) pR3 ?_
    intro h5
    have hxd : x * 10 + d ≤ mx := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by omega
    -- madd x10, x10, x12, x13
    let R6 : Bool → RegFile := fun b => (R3 b).write 10#5 (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := pub_write (R := R3) pR3 10#5 (BitVec.ofNat 64 (x * 10 + d)) (by decide)
    refine cstep htl 0x27b8 (.dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 10#5) (.gpr 12#5) (.gpr 13#5)) R6
      (BitVec.ofNat 64 (0x1001000 + (0x27b8 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, pc_add4 _ 0x27b8 rfl]
        have e13 : (R3 b).read 13#5 = BitVec.ofNat 64 d := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        have e10 : (R3 b).read 10#5 = BitVec.ofNat 64 x := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x10 b
        have e12 : (R3 b).read 12#5 = 10#64 := (ag3 b 12#5 (by decide)).trans (hX.x12 b)
        dsimp only
        rw [e13, e10, e12, madd_val x d hxd']) pR6 ?_
    intro h6
    -- ldrb w11, [x9, #1]!
    have hi1 : i + 1 ≤ (tokStr p).length := hX.ilt
    have e9 : ∀ b, (R6 b).read 9#5 = tokAddr p + BitVec.ofNat 64 i := fun b => by
      show ((R3 b).write 10#5 _).read 9#5 = _
      rw [rwn _ _ (by decide)]
      simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x9 b
    refine cldrbPre htl 0x27bc 11#5 9#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
      (by decide) h6 (fun _ => rfl) (tokAddr p + BitVec.ofNat 64 i) e9 (tb p (i + 1))
      (fun b => by rw [addr_succ]; exact (hX.mem b (i + 1) hi1).1)
      (fun b => by rw [addr_succ]; exact (hX.mem b (i + 1) hi1).2) ?_
    intro h7
    let c := tb p (i + 1)
    let R7 : Bool → RegFile := fun b =>
      ((R6 b).write 9#5 (tokAddr p + BitVec.ofNat 64 i + 1#64)).write 11#5 (zb8 c)
    have pR7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R7 false).read i = (R7 true).read i :=
      pub_write (R := fun b => (R6 b).write 9#5 (tokAddr p + BitVec.ofNat 64 i + 1#64))
        (pub_write (R := R6) pR6 9#5 _ (by decide)) 11#5 _ (by decide)
    -- sub w13, w11, #0x30
    let R8 : Bool → RegFile := fun b => (R7 b).write 13#5 (subwI (zb8 c) 0x30#12)
    have pR8 := pub_write (R := R7) pR7 13#5 (subwI (zb8 c) 0x30#12) (by decide)
    refine cstep htl 0x27c0 (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 11#5) 0x30#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x27c0 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (shift64 (BitVec.ofNat 64 u) .LSR 3))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x27c0 rfl]
        have e11 : (R7 b).read 11#5 = zb8 c := rws _ _ _
        dsimp only
        rw [e11]) pR8 ?_
    intro h8
    -- cmp w13, #10
    refine cstep htl 0x27c4 (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0xa#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x27c4 + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x27c4 rfl]
        have e13 : (R8 b).read 13#5 = subwI (zb8 c) 0x30#12 := rws _ _ _
        dsimp only
        rw [e13]) pR8 ?_
    intro h9
    have ag8 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 13#5] → (R8 b).read j = (X b).regs.read j := by
      intro b j hj
      have hj' := hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [R8, R7, R6]
      rw [rwn _ _ hj.2.2.2, rwn _ _ hj.2.2.1, rwn _ _ hj.1, rwn _ _ hj.2.1]
      exact ag3 b j hj'
    have e10' : ∀ b, (R8 b).read 10#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
      simp only [R8, R7, R6]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e9' : ∀ b, (R8 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, addr_succ]
    have e11' : ∀ b, (R8 b).read 11#5 = zb8 c := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rws]
    have hstep : digits mx x true ((tokStr p).drop i) =
        digits mx (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
      rw [hdrop, digits_cons_dig hdg hov]
    by_cases hdc : isDig c
    · refine cstep htl 0x27c8 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x27a4))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_true hdc, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0x27c4 + 4)) + 0xffffffffffffffdc#64 = BitVec.ofNat 64 (0x1001000 + 0x27a4) by decide]) pR8 ?_
      intro h10
      have hlt : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
      refine ih (i + 1) (x * 10 + d) _ (by omega)
        ⟨h10, fun _ => rfl, fun b j hj => hX.mem b j hj, hdc, hlt, hxd, e10', e9', e11',
          fun b => by
            show (R8 b).read 8#5 = _
            rw [ag8 b 8#5 (by decide)]; exact hX.x8 b,
          fun b => by
            show (R8 b).read 12#5 = _
            rw [ag8 b 12#5 (by decide)]; exact hX.x12 b,
          fun b => by
            show (R8 b).read 2#5 = _
            rw [ag8 b 2#5 (by decide)]; exact hX.x2 b⟩
        (fun hn Y hY hpY agY hmY => hF (hstep.trans hn) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
        (fun x' r hr Y hY hpY agY hmY => hD x' r (hstep.trans hr) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
    · refine cstep htl 0x27c8 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x27cc))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_false hdc]
          simp only [Bool.false_eq_true, if_false]
          rw [show BitVec.ofNat 64 (0x1001000 + (0x27c4 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x27cc) by decide]) pR8 ?_
      intro h10
      have hend : digits mx (x * 10 + d) true ((tokStr p).drop (i + 1)) =
          some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
        · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
        · rw [List.drop_eq_nil_of_le hl, digits_nil']
      have hlen : (tokStr p).length - ((tokStr p).drop (i + 1)).length = i + 1 := by
        rw [List.length_drop]; omega
      refine hD (x * 10 + d) _ (hstep.trans hend) _ h10 (fun _ => rfl) (fun b j hj => ag8 b j hj)
        (fun _ => rfl) (by rw [List.length_drop]; omega) e10' (fun b => by rw [hlen]; exact e9' b)
        (fun b => by rw [hlen]; exact e11' b) hxd

end Q796

end
end

section
section
/-!
# q796: `field(&cursor, &out, max)` (`0x100376c`): its exits, head, tail and whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The registers `field` may change. -/
abbrev fdRegs : List (BitVec 5) := [0#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5]

/-- The registers `field`'s head changes. -/
abbrev fdHdRegs : List (BitVec 5) := [8#5, 9#5, 10#5, 11#5, 12#5]

/-- `0x1003800`: `mov w0, w8; ret`, with `w8` a 32-bit value. -/
theorem fd_ret {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x2800))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r) (v : BitVec 64)
    (h8 : ∀ b, (X b).regs.read 8#5 = v) (hv : (v.truncate 32).zeroExtend 64 = v)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree [0#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → (∀ b, (Y b).regs.read 0#5 = v) → TReach k St Y Q) :
    TReach k St X Q := by
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 v
  refine cstep htl 0x2800 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x2800 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_movw _ _ _ rfl rfl, h8 b, hv, hpc b, pc_add4 _ 0x2800 rfl])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 0#5 v
      (by decide)) ?_
  intro h1
  refine cret htl 0x2804 rfl (by decide) (by decide) (by decide) h1 (fun _ => rfl) r
    (fun b => by show (R1 b).read 30#5 = r; rw [rwn _ _ (by decide)]; exact h30 b) ?_
  intro h2
  refine h _ h2 (fun _ => rfl) (fun b j hj => ?_) (fun _ => rfl) (fun b => rws _ _ _)
  show (R1 b).read j = _
  exact rwn _ _ (fun e => hj (by rw [e]; simp))

/-- `0x100378c`: `mov w0, wzr; ret`. -/
theorem fd_fail {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x278c))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree [0#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → (∀ b, (Y b).regs.read 0#5 = 0#64) → TReach k St Y Q) :
    TReach k St X Q := by
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 0#64
  refine cstep htl 0x278c (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x278c + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [Q796.exec_movwzr _ _ rfl, hpc b, pc_add4 _ 0x278c rfl])
    (pub_write (R := fun b => (X b).regs) (fun i hi => hX.low.1 i (by simpa [drvSec] using hi)) 0#5 0#64
      (by decide)) ?_
  intro h1
  refine cret htl 0x2790 rfl (by decide) (by decide) (by decide) h1 (fun _ => rfl) r
    (fun b => by show (R1 b).read 30#5 = r; rw [rwn _ _ (by decide)]; exact h30 b) ?_
  intro h2
  refine h _ h2 (fun _ => rfl) (fun b j hj => ?_) (fun _ => rfl) (fun b => rws _ _ _)
  show (R1 b).read j = _
  exact rwn _ _ (fun e => hj (by rw [e]; simp))

/-- `0x100376c`-`0x10037a0`: load the cursor, require `:` and a digit, set up the digit loop. -/
theorem fd_head {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x276c))
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (mx : Nat) (h2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 mx)
    (j : Nat) (hj : j ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 P = tokAddr p + BitVec.ofNat 64 j)
    (hcurr : ∀ b, (X b).mem.canRead P 8 = true)
    (hmem : ∀ b i, i ≤ (tokStr p).length →
      (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true)
    (hF : ¬ (tb p j = 0x3a#8 ∧ isDig (tb p (j + 1))) → ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x278c)) → Agree fdHdRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q)
    (hS : tb p j = 0x3a#8 → ∀ Y : Bool → State, FdHead p s₀ Y R mx (j + 1) 0 → Agree fdHdRegs X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let A := tokAddr p
  -- ldr x9, [x0]
  refine cldr htl 0x276c .W64 .X64 9#5 (.Offset (.gpr 0#5) 0#64) P (A + BitVec.ofNat 64 j) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hX hpc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h0 b, BitVec.add_zero])
    (fun b => hcurr b) (fun b => by simp only [ldVal, Mem.readSized]; exact hcur b) ?_
  intro h1
  let R1 : Bool → RegFile := fun b => (X b).regs.write 9#5 (A + BitVec.ofNat 64 j)
  have pR1 := pub_write (R := fun b => (X b).regs) pX 9#5 (A + BitVec.ofNat 64 j) (by decide)
  -- ldrb w8, [x9]
  refine cldr htl 0x2770 .W32 .B8 8#5 (.Offset (.gpr 9#5) 0#64) (A + BitVec.ofNat 64 j) (zb8 (tb p j)) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 9#5 + 0#64, none) = _
      rw [rws, BitVec.add_zero])
    (fun b => (hmem b j hj).2)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(hmem b j hj).1]; exact zx_ldb _) ?_
  intro h2'
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (zb8 (tb p j))
  have pR2 := pub_write (R := R1) pR1 8#5 (zb8 (tb p j)) (by decide)
  -- cmp w8, #0x3a
  refine cstep htl 0x2774 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x2774 + 4))) (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2' (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x2774 rfl]
      have e8 : (R2 b).read 8#5 = zb8 (tb p j) := rws _ _ _
      dsimp only
      rw [e8]) pR2 ?_
  intro h3
  have rd2 : ∀ b i, i ∉ fdHdRegs → (R2 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R2, R1, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 9#5 from fun e => hi (by rw [e]; simp), if_false]
  by_cases hc : tb p j = 0x3a#8
  case neg =>
    refine cstep htl 0x2778 (.bCond .NE 0x14#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x278c))
      (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne3a, decide_eq_true hc, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x2774 + 4)) + 0x14#64 = BitVec.ofNat 64 (0x1001000 + 0x278c) by decide]) pR2 ?_
    intro h4
    exact hF (fun h' => hc h'.1) _ h4 (fun _ => rfl) (fun b i hi => rd2 b i hi) (fun _ => rfl)
  case pos =>
  refine cstep htl 0x2778 (.bCond .NE 0x14#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x2778 + 4)))
    (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne3a, decide_eq_false (fun h' => h' hc)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x2778 rfl]) pR2 ?_
  intro h4
  have hjl : j < (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
  -- ldrb w11, [x9, #1]!
  let c := tb p (j + 1)
  refine cldrbPre htl 0x277c 11#5 9#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) h4 (fun _ => rfl) (A + BitVec.ofNat 64 j)
    (fun b => by show (R2 b).read 9#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _) c
    (fun b => by rw [addr_succ]; exact (hmem b (j + 1) hjl).1)
    (fun b => by rw [addr_succ]; exact (hmem b (j + 1) hjl).2) ?_
  intro h5
  let R3 : Bool → RegFile := fun b => ((R2 b).write 9#5 (A + BitVec.ofNat 64 j + 1#64)).write 11#5 (zb8 c)
  have pR3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i :=
    pub_write (R := fun b => (R2 b).write 9#5 (A + BitVec.ofNat 64 j + 1#64))
      (pub_write (R := R2) pR2 9#5 _ (by decide)) 11#5 _ (by decide)
  -- sub w8, w11, #0x3a
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 (subwI (zb8 c) 0x3a#12)
  have pR4 := pub_write (R := R3) pR3 8#5 (subwI (zb8 c) 0x3a#12) (by decide)
  refine cstep htl 0x2780 (.addSubImm .W32 .SUB (.gpr 8#5) (.gpr 11#5) 0x03a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x2780 + 4))) (fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x2780 rfl]
      have e11 : (R3 b).read 11#5 = zb8 c := rws _ _ _
      dsimp only
      rw [e11]) pR4 ?_
  intro h6
  -- cmn w8, #10
  refine cstep htl 0x2784 (.addSubImm .W32 .ADDS .xzr (.gpr 8#5) 0x00a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x2784 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl, pc_add4 _ 0x2784 rfl]
      have e8 : (R4 b).read 8#5 = subwI (zb8 c) 0x3a#12 := rws _ _ _
      dsimp only
      rw [e8]) pR4 ?_
  intro h7
  have rd4 : ∀ b i, i ∉ fdHdRegs → (R4 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R4, R3, R2, R1, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 9#5 from fun e => hi (by rw [e]; simp), show i ≠ 11#5 from fun e => hi (by rw [e]; simp),
      if_false]
  by_cases hd : isDig c
  case neg =>
    refine cstep htl 0x2788 (.bCond .CS 0xc#64) R4 (BitVec.ofNat 64 (0x1001000 + 0x278c))
      (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_cs, decide_eq_false hd]
        simp only [Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x2788 rfl]) pR4 ?_
    intro h8
    exact hF (fun h' => hd h'.2) _ h8 (fun _ => rfl) (fun b i hi => rd4 b i hi) (fun _ => rfl)
  case pos =>
  refine cstep htl 0x2788 (.bCond .CS 0xc#64) R4 (BitVec.ofNat 64 (0x1001000 + 0x2794))
    (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_cs, decide_eq_true hd, if_pos rfl,
        show BitVec.ofNat 64 (0x1001000 + (0x2784 + 4)) + 0xc#64 = BitVec.ofNat 64 (0x1001000 + 0x2794) by decide]) pR4 ?_
  intro h8
  -- mov x8, #0xcccccccccccccccc
  let R5 : Bool → RegFile := fun b => (R4 b).write 8#5 0xcccccccccccccccc#64
  have pR5 := pub_write (R := R4) pR4 8#5 0xcccccccccccccccc#64 (by decide)
  refine cstep htl 0x2794 (.logicalImm .W64 .ORR (.gpr 8#5) .xzr 0xcccccccccccccccc#64) R5
    (BitVec.ofNat 64 (0x1001000 + (0x2794 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by rw [exec_orrI _ _ _ rfl, pc_add4 _ 0x2794 rfl]) pR5 ?_
  intro h9
  -- mov x10, xzr
  let R6 : Bool → RegFile := fun b => (R5 b).write 10#5 0#64
  have pR6 := pub_write (R := R5) pR5 10#5 0#64 (by decide)
  refine cstep htl 0x2798 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (0x2798 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0x2798 rfl]) pR6 ?_
  intro h10
  -- mov w12, #10
  let R7 : Bool → RegFile := fun b => (R6 b).write 12#5 10#64
  have pR7 := pub_write (R := R6) pR6 12#5 10#64 (by decide)
  refine cstep htl 0x279c (.moveWide .W32 .MOVZ (.gpr 12#5) 0x000a#16 0) R7
    (BitVec.ofNat 64 (0x1001000 + (0x279c + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x279c rfl,
        show (0x000a#16 : BitVec 16).zeroExtend 64 = 10#64 by decide]) pR7 ?_
  intro h11
  -- movk x8, #0xcccd
  let R8 : Bool → RegFile := fun b => (R7 b).write 8#5 0xcccccccccccccccd#64
  have pR8 := pub_write (R := R7) pR7 8#5 0xcccccccccccccccd#64 (by decide)
  refine cstep htl 0x27a0 (.moveWide .W64 .MOVK (.gpr 8#5) 0xcccd#16 0) R8
    (BitVec.ofNat 64 (0x1001000 + (0x27a0 + 4))) (fun _ => flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x27a0 rfl]
      have e8 : (R7 b).read 8#5 = 0xcccccccccccccccc#64 := by
        show ((R6 b).write 12#5 _).read 8#5 = _
        rw [rwn _ _ (by decide)]; show ((R5 b).write 10#5 _).read 8#5 = _
        rw [rwn _ _ (by decide)]; exact rws _ _ _
      dsimp only
      rw [e8, show ((0xcccccccccccccccc#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 0)) ||| (0xcccd#16 : BitVec 16).zeroExtend 64 <<< 0
        = 0xcccccccccccccccd#64 by decide]) pR8 ?_
  intro h12
  have rd8 : ∀ b i, i ∉ fdHdRegs → (R8 b).read i = (X b).regs.read i := fun b i hi => by
    simp only [R8, R7, R6, R5, rd_write, show i ≠ 8#5 from fun e => hi (by rw [e]; simp),
      show i ≠ 10#5 from fun e => hi (by rw [e]; simp), show i ≠ 12#5 from fun e => hi (by rw [e]; simp),
      if_false]
    exact rd4 b i hi
  refine hS hc _ ⟨h12, fun _ => rfl, fun b i hi => hmem b i hi, hd,
      tb_lt_of_nz (by omega) (isDig_nz hd), Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (fun b i hi => rd8 b i hi) (fun _ => rfl)
  · intro b
    show (R8 b).read 10#5 = _
    simp only [R8, R7, R6, rd_write, show (10#5 : BitVec 5) ≠ 8#5 by decide,
      show (10#5 : BitVec 5) ≠ 12#5 by decide, if_false, if_true]
  · intro b
    show (R8 b).read 9#5 = _
    simp only [R8, R7, R6, R5, R4, R3, rd_write, show (9#5 : BitVec 5) ≠ 8#5 by decide,
      show (9#5 : BitVec 5) ≠ 12#5 by decide, show (9#5 : BitVec 5) ≠ 10#5 by decide,
      show (9#5 : BitVec 5) ≠ 11#5 by decide, if_false, if_true]
    exact addr_succ _ _
  · intro b
    show (R8 b).read 11#5 = _
    simp only [R8, R7, R6, R5, R4, R3, rd_write, show (11#5 : BitVec 5) ≠ 8#5 by decide,
      show (11#5 : BitVec 5) ≠ 12#5 by decide, show (11#5 : BitVec 5) ≠ 10#5 by decide, if_false, if_true]
    rfl
  · intro b
    exact rws _ _ _
  · intro b
    show (R8 b).read 12#5 = _
    simp only [R8, R7, rd_write, show (12#5 : BitVec 5) ≠ 8#5 by decide, if_false, if_true]
  · intro b
    exact (rd8 b 2#5 (by decide)).trans (h2 b)

theorem trunc01 : ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 ∧
    ((1#64 : BitVec 64).truncate 32).zeroExtend 64 = 1#64 := by decide

/-- `0x10037cc`-`0x10037fc`: the delimiter test, then `*out = value; *cursor = delimiter`, `1`. -/
theorem fd_tail {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x27cc))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r)
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (hPw : ∀ b, RwN (X b).mem P 8) (hPR : ∀ i, i < 8 → R (P + BitVec.ofNat 64 i))
    (hPni : ∀ i, i < 8 → ¬ InImage (P + BitVec.ofNat 64 i))
    (O : BitVec 64) (h1 : ∀ b, (X b).regs.read 1#5 = O)
    (hOw : ∀ b, RwN (X b).mem O 8) (hOR : ∀ i, i < 8 → R (O + BitVec.ofNat 64 i))
    (hOni : ∀ i, i < 8 → ¬ InImage (O + BitVec.ofNat 64 i))
    (x : Nat) (h10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 x)
    (D : BitVec 64) (h9 : ∀ b, (X b).regs.read 9#5 = D)
    (c : BitVec 8) (h11 : ∀ b, (X b).regs.read 11#5 = zb8 c)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree fdRegs X Y →
      (∀ b, (Y b).mem = if Dl c then ((X b).mem.write64 O (BitVec.ofNat 64 x)).write64 P D else (X b).mem) →
      (∀ b, (Y b).regs.read 0#5 = if Dl c then 1#64 else 0#64) →
      TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  -- cmp w11, #0x3a
  refine cstep htl 0x27cc (.addSubImm .W32 .SUBS .xzr (.gpr 11#5) 0x03a#12 false) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x27cc + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hpc b, pc_add4 _ 0x27cc rfl, h11 b]) pX ?_
  intro hA
  -- mov w8, wzr
  let R2 : Bool → RegFile := fun b => (X b).regs.write 8#5 0#64
  have pR2 := pub_write (R := fun b => (X b).regs) pX 8#5 0#64 (by decide)
  refine cstep htl 0x27d0 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x27d0 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hA (fun _ => rfl)
    (fun b => by rw [Q796.exec_movwzr _ _ rfl, pc_add4 _ 0x27d0 rfl]) pR2 ?_
  intro hB
  have ag2 : ∀ b j, j ∉ fdRegs → (R2 b).read j = (X b).regs.read j := fun b j hj =>
    rwn _ _ (fun e => hj (by rw [e]; simp))
  by_cases hhi : 58 < c.toNat
  · have hnd : ¬ Dl c := by
      rintro (e | e | e) <;> subst e <;> revert hhi <;> decide
    refine cstep htl 0x27d4 (.bCond .HI 0x2c#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x2800))
      (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_hi3a, decide_eq_true hhi, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x27d0 + 4)) + 0x2c#64 = BitVec.ofNat 64 (0x1001000 + 0x2800) by decide]) pR2 ?_
    intro hC
    refine fd_ret htl hC (fun _ => rfl) r (fun b => by rw [rwn _ _ (by decide)]; exact h30 b) 0#64
      (fun b => rws _ _ _) trunc01.1 ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag2 b j hj) (agree_mono agY (by simp)))
      (fun b => by rw [hmY b, if_neg hnd]) (fun b => by rw [h0Y b, if_neg hnd])
  have hc58 : c.toNat ≤ 58 := by omega
  refine cstep htl 0x27d4 (.bCond .HI 0x2c#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x27d4 + 4)))
    (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_hi3a, decide_eq_false hhi]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x27d4 rfl]) pR2 ?_
  intro hC
  -- mov w12, #1
  let R4 : Bool → RegFile := fun b => (R2 b).write 12#5 1#64
  have pR4 := pub_write (R := R2) pR2 12#5 1#64 (by decide)
  refine cstep htl 0x27d8 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x0001#16 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0x27d8 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hC (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x27d8 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR4 ?_
  intro hD
  -- lsl x11, x12, x11
  let M : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R5 : Bool → RegFile := fun b => (R4 b).write 11#5 M
  have pR5 := pub_write (R := R4) pR4 11#5 M (by decide)
  refine cstep htl 0x27dc (.dataProc2 .W64 .LSLV (.gpr 11#5) (.gpr 12#5) (.gpr 11#5)) R5
    (BitVec.ofNat 64 (0x1001000 + (0x27dc + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hD (fun _ => rfl)
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl, pc_add4 _ 0x27dc rfl]
      have e12 : (R4 b).read 12#5 = 1#64 := rws _ _ _
      have e11 : (R4 b).read 11#5 = zb8 c := by
        rw [rwn _ _ (by decide)]; show (R2 b).read 11#5 = _; rw [rwn _ _ (by decide)]; exact h11 b
      dsimp only
      rw [e12, e11]) pR5 ?_
  intro hE
  let R6 : Bool → RegFile := fun b => (R5 b).write 12#5 1#64
  have pR6 := pub_write (R := R5) pR5 12#5 1#64 (by decide)
  refine cstep htl 0x27e0 (.moveWide .W64 .MOVZ (.gpr 12#5) 0x0001#16 0) R6
    (BitVec.ofNat 64 (0x1001000 + (0x27e0 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hE (fun _ => rfl)
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl, pc_add4 _ 0x27e0 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 <<< 0 = 1#64 by decide]) pR6 ?_
  intro hF
  let R7 : Bool → RegFile := fun b => (R6 b).write 12#5 0x0000100000000001#64
  have pR7 := pub_write (R := R6) pR6 12#5 0x0000100000000001#64 (by decide)
  refine cstep htl 0x27e4 (.moveWide .W64 .MOVK (.gpr 12#5) 0x1000#16 32) R7
    (BitVec.ofNat 64 (0x1001000 + (0x27e4 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hF (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x27e4 rfl]
      have e12 : (R6 b).read 12#5 = 1#64 := rws _ _ _
      dsimp only
      rw [e12, show ((1#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
        = 0x0000100000000001#64 by decide]) pR7 ?_
  intro hG
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 0x0400100000000001#64
  have pR8 := pub_write (R := R7) pR7 12#5 0x0400100000000001#64 (by decide)
  refine cstep htl 0x27e8 (.moveWide .W64 .MOVK (.gpr 12#5) 0x0400#16 48) R8
    (BitVec.ofNat 64 (0x1001000 + (0x27e8 + 4))) (fun _ => flagsWI .SUBS (zb8 c) 0x3a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hG (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x27e8 rfl]
      have e12 : (R7 b).read 12#5 = 0x0000100000000001#64 := rws _ _ _
      dsimp only
      rw [e12, show ((0x0000100000000001#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48
        = 0x0400100000000001#64 by decide]) pR8 ?_
  intro hH
  -- tst x11, x12
  let N : BitVec 64 := M &&& 0x0400100000000001#64
  let ps : PState := { n := N.msb, z := N == 0#64, c := false, v := false }
  refine cstep htl 0x27ec (.logicalShift .W64 .ANDS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) R8
    (BitVec.ofNat 64 (0x1001000 + (0x27ec + 4))) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hH (fun _ => rfl)
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl, pc_add4 _ 0x27ec rfl]
      have e12 : (R8 b).read 12#5 = 0x0400100000000001#64 := rws _ _ _
      have e11 : (R8 b).read 11#5 = M := by
        rw [rwn _ _ (by decide)]; show (R7 b).read 11#5 = _; rw [rwn _ _ (by decide)]
        show (R6 b).read 11#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _
      dsimp only
      rw [e12, e11]) pR8 ?_
  intro hI
  have hz : ConditionHolds .EQ ps = decide (¬ Dl c) := by
    rw [cond_eq_z]; exact b_delim c hc58
  have rd8 : ∀ b j, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → (R8 b).read j = (X b).regs.read j :=
    fun b j n8 n11 n12 => by simp only [R8, R7, R6, R5, R4, R2, rd_write, n8, n11, n12, if_false]
  have ag8 : ∀ b j, j ∉ fdRegs → (R8 b).read j = (X b).regs.read j := fun b j hj =>
    rd8 b j (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp))
  by_cases hdl : Dl c
  case neg =>
    refine cstep htl 0x27f0 (.bCond .EQ 0x10#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x2800)) (fun _ => ps) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hI (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hz, decide_eq_true hdl, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x27ec + 4)) + 0x10#64 = BitVec.ofNat 64 (0x1001000 + 0x2800) by decide]) pR8 ?_
    intro hJ
    refine fd_ret htl hJ (fun _ => rfl) r (fun b => (rd8 b _ (by decide) (by decide) (by decide)).trans (h30 b))
      0#64 (fun b => by
        show (R8 b).read 8#5 = _
        simp only [R8, R7, R6, R5, R4, R2, rd_write, show (8#5 : BitVec 5) ≠ 12#5 by decide,
          show (8#5 : BitVec 5) ≠ 11#5 by decide, if_false, if_true]) trunc01.1 ?_
    intro Y hY hpY agY hmY h0Y
    exact h Y hY hpY (agree_trans (fun b j hj => ag8 b j hj) (agree_mono agY (by simp)))
      (fun b => by rw [hmY b, if_neg hdl]) (fun b => by rw [h0Y b, if_neg hdl])
  case pos =>
  refine cstep htl 0x27f0 (.bCond .EQ 0x10#64) R8 (BitVec.ofNat 64 (0x1001000 + (0x27f0 + 4))) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hI (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hz, decide_eq_false (fun h' => h' hdl)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x27f0 rfl]) pR8 ?_
  intro hJ
  -- mov w8, #1
  let R9 : Bool → RegFile := fun b => (R8 b).write 8#5 1#64
  have pR9 := pub_write (R := R8) pR8 8#5 1#64 (by decide)
  refine cstep htl 0x27f4 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) R9
    (BitVec.ofNat 64 (0x1001000 + (0x27f4 + 4))) (fun _ => ps) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hJ (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x27f4 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR9 ?_
  intro hK
  have rd9 : ∀ b j, j ≠ 8#5 → j ≠ 11#5 → j ≠ 12#5 → (R9 b).read j = (X b).regs.read j :=
    fun b j n8 n11 n12 => by rw [rwn _ _ n8]; exact rd8 b j n8 n11 n12
  -- str x10, [x1]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x27f8)) 0x27f8 .X64 (.gpr 10#5)
    (.Offset (.gpr 1#5) 0#64) O (fun _ => BitVec.ofNat 64 x)
    rfl rfl (by decide) (by decide) hK.good (fun _ => rfl)
    (fun b => not_stop htl (hK.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0x27f4 + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0x27f4 + 4)) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) (fun b => ?_)
    (fun b => hOw b) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, show ((1#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    show ((R9 b).read 1#5 + 0#64, none) = _
    rw [rd9 b 1#5 (by decide) (by decide) (by decide), h1 b, BitVec.add_zero]
  · simp only [CpuState.readReg64, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact (rd9 b 10#5 (by decide) (by decide) (by decide)).trans (h10 b)
  have hW := callInv_store hK O (BitVec.ofNat 64 x) (BitVec.ofNat 64 (0x1001000 + (0x27f8 + 4))) (fun b => hOw b) hOR hOni
  let W : Bool → State := fun b => { X b with regs := R9 b, pstate := ps, mem := (X b).mem.write64 O (BitVec.ofNat 64 x), pc := BitVec.ofNat 64 (0x1001000 + (0x27f8 + 4)) }
  refine TReach.congr (S' := W) (fun b => by dsimp only; rw [pc_add4 _ 0x27f8 rfl]; rfl) ?_
  have hWi : CallInv p s₀ W R := hW
  have hPw' : ∀ b, RwN (W b).mem P 8 := fun b i hi =>
    isRw_of_pv (write64_pv _ (hOw b) _).1 (write64_pv _ (hOw b) _).2 (hPw b i hi)
  -- str x9, [x0]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x27fc)) 0x27fc .X64 (.gpr 9#5)
    (.Offset (.gpr 0#5) 0#64) P (fun _ => D)
    rfl rfl (by decide) (by decide) hWi.good (fun _ => rfl)
    (fun b => not_stop htl (hWi.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0x27f8 + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0x27f8 + 4)) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) (fun b => ?_)
    hPw' (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    show ((R9 b).read 0#5 + 0#64, none) = _
    rw [rd9 b 0#5 (by decide) (by decide) (by decide), h0 b, BitVec.add_zero]
  · simp only [CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact (rd9 b 9#5 (by decide) (by decide) (by decide)).trans (h9 b)
  have hW2 := callInv_store hWi P D (BitVec.ofNat 64 (0x1001000 + (0x27fc + 4))) hPw' hPR hPni
  let W2 : Bool → State := fun b => { X b with regs := R9 b, pstate := ps, mem := ((X b).mem.write64 O (BitVec.ofNat 64 x)).write64 P D, pc := BitVec.ofNat 64 (0x1001000 + 0x2800) }
  refine TReach.congr (S' := W2) (fun b => by dsimp only; rw [pc_add4 _ 0x27fc rfl]; rfl) ?_
  have hW2i : CallInv p s₀ W2 R := hW2
  refine fd_ret htl hW2i (fun _ => rfl) r
    (fun b => (rd9 b _ (by decide) (by decide) (by decide)).trans (h30 b)) 1#64
    (fun b => rws _ _ _) trunc01.2 ?_
  intro Y hY hpY agY hmY h0Y
  have ag9 : ∀ b j, j ∉ fdRegs → (R9 b).read j = (X b).regs.read j := fun b j hj =>
    rd9 b j (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp)) (fun e => hj (by rw [e]; simp))
  exact h Y hY hpY (agree_trans (fun b j hj => ag9 b j hj) (agree_mono agY (by simp)))
    (fun b => by rw [hmY b, if_pos hdl]) (fun b => by rw [h0Y b, if_pos hdl])

/-- `field`'s result: `1` when it parses. -/
def fdRes (f : Option (Nat × Bytes)) : BitVec 64 :=
  match f with
  | some _ => 1#64
  | none => 0#64

/-- `field`'s memory: on a parse, `*out` is the value and the cursor moves to the delimiter. -/
def fdMem (f : Option (Nat × Bytes)) (m : Memory) (O P A : BitVec 64) (L : Nat) : Memory :=
  match f with
  | some (v, r) => (m.write64 O (BitVec.ofNat 64 v)).write64 P (A + BitVec.ofNat 64 (L - r.length))
  | none => m

/-- **`field(&cursor, &out, max)`** (`0x100376c`), called with the cursor at token index `j`. -/
theorem fd_call {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hX : CallInv p s₀ X R)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x276c))
    (r : BitVec 64) (h30 : ∀ b, (X b).regs.read 30#5 = r)
    (P : BitVec 64) (h0 : ∀ b, (X b).regs.read 0#5 = P)
    (hPw : ∀ b, RwN (X b).mem P 8) (hPR : ∀ i, i < 8 → R (P + BitVec.ofNat 64 i))
    (hPni : ∀ i, i < 8 → ¬ InImage (P + BitVec.ofNat 64 i))
    (O : BitVec 64) (h1 : ∀ b, (X b).regs.read 1#5 = O)
    (hOw : ∀ b, RwN (X b).mem O 8) (hOR : ∀ i, i < 8 → R (O + BitVec.ofNat 64 i))
    (hOni : ∀ i, i < 8 → ¬ InImage (O + BitVec.ofNat 64 i))
    (mx : Nat) (hm9 : 9 ≤ mx) (hm : mx < 2 ^ 64) (h2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 mx)
    (j : Nat) (hj : j ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 P = tokAddr p + BitVec.ofNat 64 j)
    (hcurr : ∀ b, (X b).mem.canRead P 8 = true)
    (hmem : ∀ b i, i ≤ (tokStr p).length →
      (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
      (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = r) → Agree fdRegs X Y →
      (∀ b, (Y b).mem = fdMem (field mx ((tokStr p).drop j)) (X b).mem O P (tokAddr p) (tokStr p).length) →
      (∀ b, (Y b).regs.read 0#5 = fdRes (field mx ((tokStr p).drop j))) →
      TReach k St Y Q) :
    TReach k St X Q := by
  refine fd_head htl hX hpc P h0 mx h2 j hj hcur hcurr hmem ?_ ?_
  · intro hn Y hY hpY agY hmY
    refine fd_fail htl hY hpY r (fun b => (agY b 30#5 (by decide)).trans (h30 b)) ?_
    intro Z hZ hpZ agZ hmZ h0Z
    refine h Z hZ hpZ (agree_trans (agree_mono agY (by simp)) (agree_mono agZ (by simp))) (fun b => ?_) (fun b => ?_)
    · rw [field_none_head hj hn, hmZ b, hmY b]; rfl
    · rw [field_none_head hj hn, h0Z b]; rfl
  · intro hc Y hYh agY hmY
    have hjl : j < (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
    have hd := hYh.dig
    refine fd_loop htl mx hm9 hm ((tokStr p).length - (j + 1)) (j + 1) 0 Y (Nat.le_refl _) hYh ?_ ?_
    · intro hn Z hZ hpZ agZ hmZ
      refine fd_fail htl hZ hpZ r
        (fun b => (agZ b 30#5 (by decide)).trans ((agY b 30#5 (by decide)).trans (h30 b))) ?_
      intro W hW hpW agW hmW h0W
      refine h W hW hpW (agree_trans (agree_mono agY (by simp)) (agree_trans (agree_mono agZ (by simp)) (agree_mono agW (by simp))))
        (fun b => ?_) (fun b => ?_)
      · rw [field_none_loop hm9 hjl hc hd hn, hmW b, hmZ b, hmY b]; rfl
      · rw [field_none_loop hm9 hjl hc hd hn, h0W b]; rfl
    · intro x' rr hs Z hZ hpZ agZ hmZ hrl h10 h9 h11 hx'
      have hmXZ : ∀ b, (Z b).mem = (X b).mem := fun b => (hmZ b).trans (hmY b)
      have rZ : ∀ b (i : BitVec 5), i ∉ 13#5 :: fdHdRegs → (Z b).regs.read i = (X b).regs.read i := fun b i hi =>
        (agZ b i (fun h' => hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
          rcases h' with e | e | e | e <;> simp [e]))).trans (agY b i (fun h' => hi (List.mem_cons_of_mem _ h')))
      refine fd_tail htl hZ hpZ r (fun b => (rZ b 30#5 (by decide)).trans (h30 b))
        P (fun b => (rZ b 0#5 (by decide)).trans (h0 b))
        (fun b => by rw [hmXZ b]; exact hPw b) hPR hPni
        O (fun b => (rZ b 1#5 (by decide)).trans (h1 b))
        (fun b => by rw [hmXZ b]; exact hOw b) hOR hOni x' h10 _ h9 _ h11 ?_
      intro W hW hpW agW hmW h0W
      have hf := field_some_loop hm9 hjl hc hd hs
      refine h W hW hpW (agree_trans (agree_mono (fun b i hi => rZ b i hi) (by simp)) agW) (fun b => ?_) (fun b => ?_)
      · rw [hf, hmW b, hmXZ b]
        by_cases hdl : Dl (tb p ((tokStr p).length - rr.length))
        · rw [if_pos hdl, if_pos hdl]; rfl
        · rw [if_neg hdl, if_neg hdl]; rfl
      · rw [hf, h0W b]
        by_cases hdl : Dl (tb p ((tokStr p).length - rr.length))
        · rw [if_pos hdl, if_pos hdl]; rfl
        · rw [if_neg hdl, if_neg hdl]; rfl

end Q796

end
end

section
section
/-!
# q796: the exits a parsing command needs

`epi_goal_R` / `malformed_R`: q786's malformed-token exit for a frame `R` inside `main`'s locals
(the parsers' cursor and outputs), not only the loop index's slot. `tag_fail`: `0x1001bb0` with
`w0 = 0`. `next_tail19`: q786's next-token tail without `x19` (the next token's `DrvAt` does not
constrain it; a command may keep its slot index there).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem locals_frame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : MainLocals p a) :
    MainFrame p a := by
  unfold MainLocals InRange mainLocalsSize at h; unfold MainFrame InRange mainFrameSize; omega

/-- `epi_goal` for a frame `R` in `main`'s locals. -/
theorem epi_goal_R {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s V : Bool → State}
    (he : TokEntry H E C env p s) {R : BitVec 64 → Prop} (hRL : ∀ a, R a → MainLocals p a)
    (hV : CallInv p s V R)
    (hpc : ∀ b, (V b).pc = mainEpilogue) (h0 : (V false).regs.read 0 = (V true).regs.read 0) :
    Q810D.TokGoalX H E C env p s V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have run : ∀ b, (V b).status = .Running := fun b => (hV.good b).2.1
  have post : ∀ b, TokPost H E C env p p (s b) (V b) := by
    intro b _
    have hd := tokEntry_drvMem he b
    have hos := hV.os b
    refine ⟨⟨memFrame_mono (hV.fr b) (fun a ha => ?_), hV.tp b, by rw [hos], by rw [hos],
      by rw [hos], fun fd _ _ => by rw [hos], by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      ?_, fun h => absurd ((hpc b).symm.trans h) (by decide)⟩
    · rcases ha with ha | ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hRL a ha))))
    · rw [(hV.good b).2.2, (tokEntry_drvAt he b).2.1]
    · refine drvMem_of_frame hH hE hd (run b) (by rw [hV.sp b, hd.2.1]) (hV.pv b)
        (fun a ha => ((hV.fr b) a (fun h => ha ?_)).2.2) hos (hV.tp b)
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (locals_frame h48 (hRL _ h))
  refine ⟨hV.il false, hV.il true, p, ?_, post false, post true, fun _ _ => Or.inr (Or.inl rfl)⟩
  unfold drvSecOut
  rw [if_pos (run false), hpc false, decide_eq_true rfl]
  exact lowEq_exit hV.low h0

/-- The malformed-token exit (`0x1002948`) for a frame `R` in `main`'s locals. -/
theorem malformed_R {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hRL : ∀ a, R a → MainLocals p a) {U : Bool → State} (hU : CallInv p s U R)
    (hpc : ∀ b, (U b).pc = 0x1002948#64) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  let R1 : Bool → RegFile := fun b => (U b).regs.write 0#5 2#64
  refine cstep htl 0x1948 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R1 mainEpilogue
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hU
    (fun b => by rw [hpc b])
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, hpc b, show (0x1002948#64 : BitVec 64) + 4#64 = mainEpilogue by decide,
        show (2#16 : BitVec 16).zeroExtend 64 = 2#64 by decide])
    (pub_write (R := fun b => (U b).regs) (fun i hi => hU.low.1 i (by simpa [drvSec] using hi)) 0#5 2#64
      (by decide)) ?_
  intro hV
  refine TReach.done (fun b => Or.inl ⟨(hV.good b).2.1, ?_, Or.inr rfl⟩)
    (epi_goal_R hH hE he hRL hV (fun _ => rfl) (by
      show (R1 false).read 0#5 = (R1 true).read 0#5
      rw [rws, rws]))
  rw [hV.sp b, (tokEntry_drvMem he b).2.1]

/-- `0x1001bb0` with `w0 = 0`: `cbnz w0` falls through, `b 0x1002948`, the malformed exit. -/
theorem tag_fail {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hRL : ∀ a, R a → MainLocals p a) {U : Bool → State} (hU : CallInv p s U R)
    (hpc : ∀ b, (U b).pc = 0x1001bb0#64) (h0 : ∀ b, (U b).regs.read 0#5 = 0#64) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  refine cstep htl 0xbb0 (.cbz .W32 true (.gpr 0#5) 0x74#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0xbb4)) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hU (fun b => by rw [hpc b])
    (fun b => by
      rw [Q788.exec_cbnz32, w32_zero _ _ _ (h0 b) rfl, hpc b]
      simp only [show ((0#64 : BitVec 64).setWidth 32 == 0#32) = true by decide, if_true]
      rw [show (0x1001bb0#64 : BitVec 64) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0xbb4) by decide])
    (fun i hi => hU.low.1 i (by simpa [drvSec] using hi)) ?_
  intro h1
  refine cstep htl 0xbb4 (.b 0xd94#64) (fun b => (U b).regs) 0x1002948#64 (fun b => (U b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0xbb4) + 0xd94#64 = 0x1002948#64 by decide])
    (fun i hi => hU.low.1 i (by simpa [drvSec] using hi)) ?_
  intro h2
  exact malformed_R hH hE he hRL h2 (fun _ => rfl)

theorem next_tail19 {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (p' : DrvArgs) (hi' : p'.i = p.i + 1)
    {W : Bool → State} (hg : Good W) (hil : ∀ b, ImageLoaded (W b))
    (hpc : ∀ b, (W b).pc = 0x1001c24#64)
    (hlow : LowEq (drvSec p' false) (W false) (W true))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargc : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpm : ∀ b, TokPostM H E env p p' (s b) (W b))
    (hrep : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env p' (W b) st') :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hda := tokEntry_drvAt he
  have hi1 := (hda false).2.2.2.2.2.2.2.2.2.2.1
  have hi2 := (hda false).2.2.2.2.2.2.2.2.2.2.2
  have hdW : ∀ b, DrvMem H E env p' (W b) := fun b => (hpm b).2.2.2.2.2.2.2.2.2.2.2.2
  have hsp' : p'.sp = p.sp := (hpm false).2.2.2.2.1
  have hWsp : ∀ b, (W b).sp = p.sp := fun b => ((hdW b).2.1).trans hsp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hab, -⟩ := hdW false
  have hargs' : p'.args = p.args := (hpm false).2.2.2.1
  have hlen : p.args.length + 1 < 2 ^ 64 := by
    rw [hargs'] at hab; omega
  have hrw : ∀ b j, j < 16 → IsRw (W b).mem (p.sp + 0x70#64 + BitVec.ofNat 64 j) := by
    intro b j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hdW b
    refine (hreg _ (Or.inl ?_)).2
    simp only [mainFrameSize, hsp'] at h48
    have e : (p.sp + 0x70#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x70 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold MainFrame InRange
    rw [hsp', e]
    simp only [mainFrameSize]
    omega
  let i1 := BitVec.ofNat 64 p.i
  let ac := BitVec.ofNat 64 (p.args.length + 1)
  have run : ∀ b, (W b).status = .Running := fun b => (hg b).2.1
  have nst : ∀ (U : Bool → State) (c : BitVec 64), (∀ b, (U b).status = .Running) →
      (∀ b, (U b).pc = c) → c ≠ loopHead → c ≠ mainEpilogue → ∀ b, ¬ TokStop (s b) (U b) :=
    fun U c hr hp h1 h2 b => not_stop (tokLike_tokStop s) (hr b) (by rw [hp b]; exact h1)
      (by rw [hp b]; exact h2)
  -- ldp x24, x8, [x29, #-0x30]
  refine tstepLdp 0x1001c24#64 0xc24 24#5 8#5 (.Offset (.gpr 29#5) 0xffffffffffffffd0#64)
    (p.sp + 0x70#64) (fun _ => i1) (fun _ => ac) rfl rfl (by decide) (by decide) rfl rfl hg hpc
    (nst W _ run hpc (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b j hj => ?_)
    (fun b j hj => ?_) hslot (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    have h29 : (s b).regs.read 29#5 = p.sp + 0xa0#64 := (hda b).2.2.2.2.2.2.2.2.1
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide), h29, BitVec.add_assoc]; rfl
  · exact hrw b j (by omega)
  · have := hrw b (8 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show p.sp + 0x70#64 + 8#64 = p.sp + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      hargc b]
    simp only [ac, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hlen).symm
  -- mov w0, wzr; add x24, x24, #1; cmp x24, x8
  let R1 : Bool → RegFile := fun b => ((W b).regs.write 24#5 i1).write 8#5 ac
  let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 0#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 24#5 ((R2 b).read 24#5 + (1#12 : BitVec 12).zeroExtend 64)
  let ps : PState := cmp64 (i1 + 1#64) ac
  have r24 : ∀ b, (R3 b).read 24#5 = i1 + 1#64 := fun b => by simp [R3, R2, R1, rd_write]
  have r8 : ∀ b, (R3 b).read 8#5 = ac := fun b => by simp [R3, R2, R1, rd_write]
  have r0 : ∀ b, (R3 b).read 0#5 = 0#64 := fun b => by simp [R3, R2, R1, rd_write]
  have rhi : ∀ b (j : BitVec 5), 18 < j.toNat → j ≠ 24#5 → (R3 b).read j = (W b).regs.read j :=
    fun b j hj h24 => by
      have n8 : j ≠ 8#5 := fun e => by rw [e] at hj; simp at hj
      have n0 : j ≠ 0#5 := fun e => by rw [e] at hj; simp at hj
      simp [R3, R2, R1, rd_write, h24, n8, n0]
  refine tstepA _ 0xc28 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun b _ => { W b with regs := R2 b, pc := 0x1001c24#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_movwzr _ _ rfl]; rfl) ?_
  refine tstepA _ 0xc2c (.addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false)
    (fun b _ => { W b with regs := R3 b, pc := 0x1001c24#64 + 4#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl]) ?_
  refine tstepA _ 0xc30 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 8#5) .LSL 0)
    (fun b _ => tailS (R3 b) ps (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64) (W b))
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_cmpx _ _ _ rfl rfl]; simp only [r24, r8]; rfl) ?_
  -- the final states and their goal
  have goal : ∀ pc : BitVec 64, (pc = loopHead → p.i ≠ p.args.length) →
      (pc = loopHead ∨ pc = mainEpilogue) →
      Q810D.TokGoalX H E C env p s (fun b => tailS (R3 b) ps pc (W b)) := by
    intro pc hne hpc'
    have post : ∀ b, TokPost H E C env p p' (s b) (tailS (R3 b) ps pc (W b)) := by
      intro b _
      obtain ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ :=
        tokPostM_regs hH hE (hpm b) (R3 b) ps pc
      refine ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd, fun hl => ?_⟩
      have hnl := hne hl
      have d := hda b
      refine ⟨hi', ⟨hd, (hg b).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [hi', e3]; omega⟩,
        fun st hst => ?_⟩
      · show (R3 b).read 20#5 = _
        rw [rhi b 20#5 (by decide) (by decide), hcs b 20#5 (by decide) (by decide) (by decide)
          (by decide)]; exact d.2.2.1
      · show (R3 b).read 21#5 = _
        rw [rhi b 21#5 (by decide) (by decide), hcs b 21#5 (by decide) (by decide) (by decide)
          (by decide)]; exact d.2.2.2.1
      · show (R3 b).read 22#5 = _
        rw [rhi b 22#5 (by decide) (by decide), hcs b 22#5 (by decide) (by decide) (by decide)
          (by decide)]; exact d.2.2.2.2.1
      · show (R3 b).read 24#5 = _
        rw [r24 b, hi']; simp only [i1]; rw [BitVec.ofNat_add]
      · show (R3 b).read 25#5 = _
        rw [rhi b 25#5 (by decide) (by decide), hcs b 25#5 (by decide) (by decide) (by decide)
          (by decide), e1]; exact d.2.2.2.2.2.2.1
      · show (R3 b).read 26#5 = _
        rw [rhi b 26#5 (by decide) (by decide), hcs b 26#5 (by decide) (by decide) (by decide)
          (by decide)]; exact d.2.2.2.2.2.2.2.1
      · show (R3 b).read 29#5 = _
        rw [rhi b 29#5 (by decide) (by decide), hcs b 29#5 (by decide) (by decide) (by decide)
          (by decide), e4]; exact d.2.2.2.2.2.2.2.2.1
      · show readLe (W b).mem _ 8 = _
        rw [e4, e3]; exact hargc b
      · obtain ⟨st', v, h1, h2⟩ := hrep b st hst
        exact ⟨st', v, h1, drvRep_mem (s := W b) (s' := tailS (R3 b) ps pc (W b)) hC rfl h2⟩
    refine ⟨hil false, hil true, p', ?_, post false, post true, fun b _ => Or.inr (Or.inr
      fun st hst => (hrep b st hst).imp fun st' ⟨v, h1, h2⟩ => ⟨v, h1, h2.1⟩)⟩
    unfold drvSecOut
    rw [if_pos (show (tailS (R3 false) ps pc (W false)).status = .Running from run false)]
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hlow
    refine ⟨fun j hj => ?_, l2, l3, fun h => absurd trivial h, l5, l6, l7, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩
    show (R3 false).read j = (R3 true).read j
    by_cases h0 : j = 0#5
    · rw [h0, r0, r0]
    by_cases h24 : j = 24#5
    · rw [h24, r24, r24]
    have hj' : 18 < j.toNat := by
      rcases Nat.lt_or_ge 18 j.toNat with h | h
      · exact h
      · exact absurd ⟨h, fun ⟨_, e⟩ => h0 e⟩ hj
    rw [rhi false j hj' h24, rhi true j hj' h24]
    exact l1 j (fun h => by simp only [drvSec] at h; omega)
  -- b.ne
  have hcnd : ConditionHolds .NE ps = decide (i1 + 1#64 ≠ ac) := cond_ne _ _
  by_cases hc : i1 + 1#64 ≠ ac
  · have hne : p.i ≠ p.args.length := fun e => hc (by simp only [i1, ac]; rw [e, BitVec.ofNat_add])
    refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps loopHead (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 0xfffffffffffffb24#64
            = loopHead := by decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_true hc, decide_true, if_true, e1]) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inl ⟨rfl, by show (R3 b).read 24#5 = _; rw [r24 b, (hda b).2.2.2.2.2.1]⟩⟩)
      (goal loopHead (fun _ => hne) (Or.inl rfl))
  · refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps (0x1001c38#64) (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 4#64 = 0x1001c38#64 := by
          decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_false hc, Bool.false_eq_true, if_false, e1]) ?_
    refine tstepA _ 0xc38 (.b 0xd14#64) (fun b _ => tailS (R3 b) ps mainEpilogue (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by rw [Q786.exec_b]; rfl) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inr rfl⟩) (goal mainEpilogue (fun h => absurd h (by decide)) (Or.inr rfl))


end Q796

end
end

section
section
/-!
# q796: the slot table as `slot_field` reads it, from `DrvMem`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The state byte of slot `v` (`+9`): `0` free, `1` live, `2` zeroed. -/
def entB (p : DrvArgs) (v : Nat) : BitVec 8 :=
  match p.slots[v]? with
  | some (some x) => if x.zeroed then 2#8 else 1#8
  | _ => 0#8

theorem off_of_others {s : State} {x P : BitVec 64} (hd : DrvMem H E env p s)
    (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) (hx : ¬ env.others x) : Off x P 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  exact off_of_ne fun i hi e => hx (e ▸ (dReg _ (Or.inl (hP i hi))).1)

theorem wimg_slots (j : Nat) (hj : j < 24) : InWritableImage (0x1011008#64 + BitVec.ofNat 64 j) := by
  unfold InWritableImage InRange
  right
  rw [toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem sf_facts {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    (P : BitVec 64) (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) :
    s.mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    s.mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    Apart (0x1011000#64 + 0x10#64) 8 P 8 ∧
    s.mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    s.mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    Apart (0x1011000#64 + 8#64) 8 P 8 ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length → Off (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) P 8 ∧
      s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      s.mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd' := hd
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  have eNs : (0x1011000#64 + 0x10#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 8 := by decide
  have eSl : (0x1011000#64 + 8#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 0 := by decide
  have rwg : ∀ o, o + 8 ≤ 24 → RwN s.mem (0x1011008#64 + BitVec.ofNat 64 o) 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dEnv.2.1 _ (wimg_slots _ (by omega))
  have apg : ∀ o, o + 8 ≤ 24 → Apart (0x1011008#64 + BitVec.ofNat 64 o) 8 P 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine off_of_others hd' hP (fun h => env.others_offImage _ h ?_)
    exact inWritableImage_inImage (wimg_slots _ (by omega))
  have hlen : p.slots.length < 2 ^ 64 := by
    have := (s.mem.read64 nslotsAddr).isLt
    rw [readLe_read64, dNs] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlen, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 0x10#64 : BitVec 64) = nslotsAddr by decide, dNs,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  · rw [eNs]; exact canRead_rw (rwg 8 (by omega))
  · rw [eNs]; exact apg 8 (by omega)
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 8#64 : BitVec 64) = slotsAddr by decide, dSl]
  · rw [eSl]; exact canRead_rw (rwg 0 (by omega))
  · rw [eSl]; exact apg 0 (by omega)
  · intro v hv
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
    have hb := (hlive _ hT).1
    have ea : p.tab + BitVec.ofNat 64 (16 * v) + 9#64 = p.tab + BitVec.ofNat 64 (16 * v + 9) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hin : InRange p.tab (16 * p.cap) (p.tab + BitVec.ofNat 64 (16 * v + 9)) :=
      inRange_off _ _ _ (by omega) (by simp only at hb; omega)
    have hl := (hlive _ hT).2 _ hin
    rw [ea]
    refine ⟨off_of_others hd' hP hl.2.1, ?_, canRead_rw (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact hl.1)⟩
    have he := dEnt v hv
    unfold entB
    rw [List.getElem?_eq_getElem hv]
    revert he
    cases p.slots[v] with
    | none => intro he; exact he
    | some x => intro he; exact he.2.2

end Q796

end
end

section
section
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

/-- The body of `parseTok` for `taglen:` followed by `r`. -/
def taglenParse (r : Bytes) : Option Tok := do
  let (s, r) ← field maxLen (ascii ':' :: r)
  let (i, r) ← field sizeMax r
  let (ex, r) ← field sizeMax r
  if r = [] then pure (.taglen s i ex) else none

theorem parse_taglen {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litTaglen ++ r) :
    parseTok t0 = taglenParse r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litTaglen ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem drop_suffix {L r : Bytes} (h : ∃ k, r = L.drop k) : r = L.drop (L.length - r.length) := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.lt_or_ge k L.length with hk | hk
  · rw [List.length_drop, show L.length - (L.length - k) = k by omega]
  · rw [List.drop_of_length_le hk]; simp

theorem field_suffix {mx : Nat} {s r : Bytes} {v : Nat} (h : field mx s = some (v, r)) : ∃ k, r = s.drop k := by
  rcases s with _ | ⟨c, s⟩
  · simp [field] at h
  · by_cases hc : c = ascii ':'
    · simp only [field, hc, if_true] at h
      unfold num at h
      rcases hd : digits mx 0 false s with _ | ⟨x, a, r'⟩
      · rw [hd] at h; cases h
      · obtain ⟨k, hk⟩ := digits_suffix _ _ _ _ _ _ hd
        rw [hd] at h
        rcases a with _ | _
        · cases h
        · rcases r' with _ | ⟨b, bs⟩
          · cases h; exact ⟨k + 1, by rw [List.drop_succ_cons, ← hk]⟩
          · simp only at h
            split at h
            · cases h; exact ⟨k + 1, by rw [List.drop_succ_cons, ← hk]⟩
            · cases h
    · simp [field, hc] at h

/-- Slot `v`'s state byte is `1` exactly when `slot? st v false` finds a context. -/
theorem entB_slot {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} {st : St} (hr : DrvRep C env p s st) (v : Nat) :
    (v < p.slots.length ∧ entB p v = 1#8) ↔ (slot? st v false).isSome := by
  obtain ⟨-, hlen, hrep⟩ := hr
  unfold slot? entB
  rcases Nat.lt_or_ge v p.slots.length with hv | hv
  · have hv' : v < st.slots.length := by omega
    rw [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hv']
    have hx := hrep (p.slots[v], st.slots[v]) (by
      rw [List.mem_iff_getElem]
      exact ⟨v, by simp; omega, by simp⟩)
    revert hx
    rcases p.slots[v] with _ | x <;> rcases st.slots[v] with _ | c <;> intro hx <;>
      simp only [SlotRep] at hx
    · simp
    · obtain ⟨-, -, -, hz⟩ := hx
      dsimp only
      rw [hz]
      cases x.zeroed <;> simp [hv]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp

end Q796

end
end

section
section
/-!
# q796: `status` (`0x10036bc`) called from `main` inside a token

```
10036bc sub  sp, sp, #0x30          10036e8 mov  x1, x19
10036c0 stp  x29, x30, [sp, #0x10]  10036ec mov  x2, x20
10036c4 add  x29, sp, #0x10         10036f0 bl   write
10036c8 cmp  w0, #0x0               10036f4 cmp  x0, #0x0
10036cc stp  x20, x19, [sp, #0x20]  10036f8 add  x19, x19, x0
10036d0 sub  x19, x29, #0x4         10036fc sub  x20, x20, x0
10036d4 cset w8, ne                 1003700 b.gt 0x10036e0
10036d8 mov  w20, #0x1              1003704 mov  w0, wzr
10036dc sturb w8, [x29, #-0x4]      1003708 ldp  x20, x19, [sp, #0x20]
10036e0 mov  w0, #0x1               100370c ldp  x29, x30, [sp, #0x10]
10036e4 cbz  x20, 0x1003708         1003710 add  sp, sp, #0x30
                                    1003714 ret
```
`write(1, buf, 1)` returns 1 (`IoOk.write`), so the loop runs once and `status` returns 1.
This mirrors q788's `write_u64` (`Solutions/Q788/WriteU64.lean`, `Solutions/Q788/WriteCall.lean`).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A one-byte store to the scratch stack keeps `CallInv` (values may differ in the two runs). -/
theorem st_callInv_store8 {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea pc' : BitVec 64) (v : Bool → BitVec 8)
    (hw : ∀ b, IsRw (S b).mem ea) (hR : R ea) (hscr : DrvScratch p ea) (hni : ¬ InImage ea) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write8 ea (v b), pc := pc' }) R := by
  have hpv := fun b => Q796.write8_pv (m := (S b).mem) (v b) (hw b)
  have img : ∀ x, InImage x → x ≠ ea := fun x hx e => hni (e ▸ hx)
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write8 (v b) (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.start + BitVec.ofNat 64 i ≠ ea := fun e => by
        have hrw := (hw b).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write8, if_neg hne]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write8, if_neg (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write8, if_neg (img _ hin)]; exact e3 a ha
  · have hne : x ≠ ea := fun e => hx (Or.inr (e ▸ hR))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (by rw [read8_write8, if_neg hne]; exact f3)⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    refine ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => ?_, l8, rfl, l10, l11, l12, l13, l14, l15⟩
    have hne : a ≠ ea := fun e => ha (Or.inr (e ▸ hscr))
    simp only
    rw [read8_write8, if_neg hne, read8_write8, if_neg hne]
    exact l7 a ha

theorem st_wInv_store8 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (ea : BitVec 64) (v : Bool → BitVec 8) (pcf : Bool → BitVec 64)
    (hw : ∀ b, IsRw (Y b).mem ea) (hR : R ea) (hscr : DrvScratch p ea) (hni : ¬ InImage ea) :
    WInv p s₀ R (fun b => { Y b with mem := (Y b).mem.write8 ea (v b), pc := pcf b }) :=
  st_callInv_store8 h ea 0#64 v hw hR hscr hni

/-- An 8-byte read at offset `o ≥ 0xd` of the frame misses a byte store at offset `0xc`. -/
theorem st_r64w8 (m : Memory) (q : BitVec 64) (o : Nat) (v : BitVec 8) (h1 : 0xd ≤ o) (h2 : o ≤ 0x28) :
    (m.write8 (q + BitVec.ofNat 64 0xc) v).read64 (q + BitVec.ofNat 64 o) = m.read64 (q + BitVec.ofNat 64 o) :=
  read64_congr (P := fun y => y ≠ q + BitVec.ofNat 64 0xc) (fun y hy => by rw [read8_write8, if_neg hy]) _
    (fun i hi e => by
      have e' := congrArg BitVec.toNat e
      have := q.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      omega)

theorem st_sub4 (x : BitVec 64) : x + 0x10#64 - (4#12).zeroExtend 64 = x + 0xc#64 := by
  rw [show (4#12).zeroExtend 64 = (4#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `status`'s prologue, first half: `sub sp`, `stp x29, x30`, `add x29`, `cmp w0, #0`. -/
theorem st_h1 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x10036bc#64) (hsp : ∀ b, (Y b).sp = p.sp)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x10036cc#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b, (T b).regs.read 29#5 = p.sp - 0x30#64 + 0x10#64) →
      (∀ b (i : BitVec 5), i ≠ 29#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = (Y b).regs.read 29#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = (Y b).regs.read 30#5) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- sub sp, sp, #0x30
  refine wstepA htl 0x26bc (.addSubImm .W64 .SUB .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp - 0x30#64, pc := 0x10036c0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by
      rw [exec_subsp, hpc b, hsp b]
      simp only [show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl,
        show (0x10036bc#64 : BitVec 64) + 4#64 = 0x10036c0#64 by decide]) ?_
  have hW1 := wInv_set hW (fun b => (Y b).regs) (fun _ => p.sp - 0x30#64) (fun _ => 0x10036c0#64)
    (fun b => (Y b).pstate) pY
  -- stp x29, x30, [sp, #16]
  refine wstp htl 0x26c0 29#5 30#5 0x10 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW1 hRs hstk hlo hal (fun _ => rfl) (fun _ => rfl) ?_
  intro hW2
  -- add x29, sp, #16
  refine wstepA htl 0x26c4 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x10#12 false)
    (fun b s => { s with regs := s.regs.write 29#5 (p.sp - 0x30#64 + 0x10#64), pc := 0x10036c8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26c0) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x26c4) by decide)
    (fun b => by
      rw [exec_addspr _ _ _ rfl]
      simp only [show (0x10#12 : BitVec 12).setWidth 64 = 0x10#64 by rfl,
        show BitVec.ofNat 64 (0x1001000 + 0x26c0) + 4#64 + 4#64 = 0x10036c8#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 29#5 (p.sp - 0x30#64 + 0x10#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW3 := wInv_set hW2 R1 (fun _ => p.sp - 0x30#64) (fun _ => 0x10036c8#64) (fun b => (Y b).pstate) p1
  -- cmp w0, #0
  refine wstepA htl 0x26c8 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false)
    (fun b s => { s with pstate := flagsWI .SUBS ((Y b).regs.read 0#5) 0#12, pc := 0x10036cc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]
      have : ((Y b).regs.write 29#5 (p.sp - 0x30#64 + 0x10#64)).read 0#5 = (Y b).regs.read 0#5 := by
        simp [rd_write]
      simp only [this]
      rfl) ?_
  have hW4 := wInv_set hW3 R1 (fun _ => p.sp - 0x30#64) (fun _ => 0x10036cc#64)
    (fun b => flagsWI .SUBS ((Y b).regs.read 0#5) 0#12) p1
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8) := by
    rw [BitVec.add_assoc]; rfl
  refine h _ hW4 (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b i n29 => ?_)
    (fun b => ?_) (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R1 b).read 29#5 = _; simp [R1, rd_write]
  · show (R1 b).read i = _; simp only [R1, rd_write, n29, if_false]
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) ((Y b).regs.read 29#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8)) ((Y b).regs.read 30#5)).read64 (p.sp - 0x30#64 + 0x10#64) = _
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) ((Y b).regs.read 29#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8)) ((Y b).regs.read 30#5)).read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = _
    rw [e18]
    exact read64_write64_same _ _ _

/-- `status`'s prologue, second half: `stp x20, x19`, `sub x19`, `cset w8`, `mov w20`, `sturb w8`. -/
theorem st_h2 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x10036cc#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (hx29 : ∀ b, (Y b).regs.read 29#5 = p.sp - 0x30#64 + 0x10#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x10036e0#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b, (T b).regs.read 19#5 = p.sp - 0x30#64 + 0xc#64) → (∀ b, (T b).regs.read 20#5 = 1#64) →
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 19#5 → i ≠ 20#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64)) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) =
        (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64)) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = (Y b).regs.read 20#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = (Y b).regs.read 19#5) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- stp x20, x19, [sp, #32]
  refine wstp htl 0x26cc 20#5 19#5 0x20 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW hRs hstk hlo hal (fun b => by rw [hpc b] <;> rfl) hsp ?_
  intro hW1
  -- sub x19, x29, #4
  refine wstepA htl 0x26d0 (.addSubImm .W64 .SUB (.gpr 19#5) (.gpr 29#5) 4#12 false)
    (fun b s => { s with regs := s.regs.write 19#5 (p.sp - 0x30#64 + 0xc#64), pc := 0x10036d4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26cc) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x26d0) by decide)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]
      simp only [hx29 b, st_sub4,
        show BitVec.ofNat 64 (0x1001000 + 0x26cc) + 4#64 + 4#64 = 0x10036d4#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 19#5 (p.sp - 0x30#64 + 0xc#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x10036d4#64) (fun b => (Y b).pstate) p1
  -- cset w8, ne
  let cs : Bool → BitVec 64 := fun b => if (Y b).pstate.z = true then 0#64 else 1#64
  refine wstepA htl 0x26d4 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ)
    (fun b s => { s with regs := s.regs.write 8#5 (cs b), pc := 0x10036d8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      simp only [cs]
      cases hz : (Y b).pstate.z <;>
      simp [execInstPure, execCondSelect, ConditionHolds, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hz]) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (cs b)
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · next e => subst e; simp at hi
    · exact p1 i hi
  have hW3 := wInv_set hW2 R2 (fun b => (Y b).sp) (fun _ => 0x10036d8#64) (fun b => (Y b).pstate) p2
  -- mov w20, #1
  refine wstepA htl 0x26d8 (.moveWide .W32 .MOVZ (.gpr 20#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 20#5 1#64, pc := 0x10036dc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 20#5 1#64
  have p3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := fun i hi => by
    simp only [R3, rd_write]; split
    · rfl
    · exact p2 i hi
  have hW4 := wInv_set hW3 R3 (fun b => (Y b).sp) (fun _ => 0x10036dc#64) (fun b => (Y b).pstate) p3
  -- sturb w8, [x29, #-4]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x26dc)) 0x26dc .B8 (.gpr 8#5)
    (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) (p.sp - 0x30#64 + 0xc#64) cs rfl rfl
    (by decide) (by decide) (wInv_good hW4) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW4 b).2.1 (by show (0x10036dc#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x10036dc#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned])
    (fun b => by
      have e : p.sp - 0x30#64 + 0x10#64 + 0xfffffffffffffffc#64 = p.sp - 0x30#64 + 0xc#64 := by
        rw [BitVec.add_assoc]; rfl
      simp only [evalAddrMode, CpuState.readReg64]
      simp [rd_write, hx29 b, e])
    (fun b i hi => by
      have hi' : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst hi'
      simpa using rwN_q hW4 hstk hlo b 0xc (by decide) 0 (by decide))
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  have hscr : DrvScratch p (p.sp - 0x30#64 + 0xc#64) := by simpa using scr_q hlo 0xc 0 (by decide)
  have hW5 := st_wInv_store8 hW4 (p.sp - 0x30#64 + 0xc#64) (fun b => (cs b).truncate 8)
    (fun _ => BitVec.ofNat 64 (0x1001000 + 0x26dc) + 4#64)
    (fun b => by simpa using rwN_q hW4 hstk hlo b 0xc (by decide) 0 (by decide))
    (hRs _ hscr) hscr (hstk false _ hscr).2
  let M1 : Bool → Memory := fun b => ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x20)
    ((Y b).regs.read 20#5)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) ((Y b).regs.read 19#5)
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8) := by
    rw [BitVec.add_assoc]; rfl
  refine h _ hW5
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26dc) + 4#64 = 0x10036e0#64 by decide)
    (fun b => hsp b) (fun b => ?_) (fun b => ?_) (fun b i n8 n19 n20 => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R3 b).read 19#5 = _; simp [R3, R2, R1, rd_write]
  · show (R3 b).read 20#5 = _; simp [R3, rd_write]
  · show (R3 b).read i = _; simp only [R3, R2, R1, rd_write, n8, n19, n20, if_false]
  · show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
  · rw [e18]
    show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x18) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
  · show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x20) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · rw [e28]
    show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    exact read64_write64_same _ _ _

/-- From `0x10036e0` (first pass) to `write`'s entry. -/
theorem st_mid {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hpc : ∀ b, (Y b).pc = 0x10036e0#64)
    (hx19 : ∀ b, (Y b).regs.read 19#5 = p.sp - 0x30#64 + 0xc#64) (hx20 : ∀ b, (Y b).regs.read 20#5 = 1#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = writeAddr) →
      (∀ b, (T b).regs.read 0#5 = 1#64) → (∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 0xc#64) →
      (∀ b, (T b).regs.read 2#5 = 1#64) → (∀ b, (T b).regs.read 30#5 = 0x10036f4#64) →
      (∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem = (Y b).mem) → (∀ b, (T b).sp = (Y b).sp) → (∀ b, (T b).os = (Y b).os) →
      (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- mov w0, #1
  refine wstepA htl 0x26e0 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x10036e4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; rfl) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 0#5 1#64
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW1 := wInv_set hW R1 (fun b => (Y b).sp) (fun _ => 0x10036e4#64) (fun b => (Y b).pstate) p1
  -- cbz x20 (not taken)
  refine wstepA htl 0x26e4 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x10036e8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : ((Y b).regs.write 0#5 1#64).read 20#5 = 1#64 := by simp [rd_write, hx20 b]
      simp only [this, show (1#64 : BitVec 64) ≠ 0#64 by decide, if_false]
      rfl) ?_
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x10036e8#64) (fun b => (Y b).pstate) p1
  -- mov x1, x19
  refine wstepA htl 0x26e8 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 1#5 (p.sp - 0x30#64 + 0xc#64), pc := 0x10036ec#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : ((Y b).regs.write 0#5 1#64).read 19#5 = p.sp - 0x30#64 + 0xc#64 := by simp [rd_write, hx19 b]
      simp only [this]
      rfl) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 (p.sp - 0x30#64 + 0xc#64)
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · rfl
    · exact p1 i hi
  have hW3 := wInv_set hW2 R2 (fun b => (Y b).sp) (fun _ => 0x10036ec#64) (fun b => (Y b).pstate) p2
  -- mov x2, x20
  refine wstepA htl 0x26ec (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 2#5 1#64, pc := 0x10036f0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : (((Y b).regs.write 0#5 1#64).write 1#5 (p.sp - 0x30#64 + 0xc#64)).read 20#5 = 1#64 := by
        simp [rd_write, hx20 b]
      simp only [this]
      rfl) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 1#64
  have p3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := fun i hi => by
    simp only [R3, rd_write]; split
    · rfl
    · exact p2 i hi
  have hW4 := wInv_set hW3 R3 (fun b => (Y b).sp) (fun _ => 0x10036f0#64) (fun b => (Y b).pstate) p3
  -- bl write
  refine wstepA htl 0x26f0 (.bl 0xb6cc#64)
    (fun b s => { s with regs := s.regs.write 30#5 0x10036f4#64, pc := writeAddr })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]
      simp only [show (0x10036f0#64 : BitVec 64) + 4#64 = 0x10036f4#64 by decide,
        show (0x10036f0#64 : BitVec 64) + 0xb6cc#64 = writeAddr by decide]) ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 0x10036f4#64
  have p4 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R4 false).read i = (R4 true).read i := fun i hi => by
    simp only [R4, rd_write]; split
    · rfl
    · exact p3 i hi
  have hW5 := wInv_set hW4 R4 (fun b => (Y b).sp) (fun _ => writeAddr) (fun b => (Y b).pstate) p4
  refine h _ hW5 (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · show (R4 b).read 0#5 = _; simp [R4, R3, R2, R1, rd_write]
  · show (R4 b).read 1#5 = _; simp [R4, R3, R2, rd_write]
  · show (R4 b).read 2#5 = _; simp [R4, R3, rd_write]
  · show (R4 b).read 30#5 = _; simp [R4, rd_write]
  · show (R4 b).read i = _
    have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
    have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [R4, R3, R2, R1, rd_write, n0, n1, n2, n30, if_false]

/-- `status`'s epilogue from `0x1003708`. -/
theorem st_tail {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x1003708#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = 1#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (Y b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (Y b).os) →
      TReach k St V Q) :
    TReach k St Y Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  -- ldp x20, x19, [sp, #32]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x2708)) 0x2708 20#5 19#5 (.Offset .sp 0x20#64)
    (p.sp - 0x30#64 + 0x20#64) (fun _ => sv20) (fun _ => sv19) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW) (fun b => by rw [hpc b] <;> rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b] <;> decide) (by rw [hpc b] <;> decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b])
    (fun b => rwN_q hW hstk hlo b 0x20 (by decide))
    (fun b => by rw [e28]; exact rwN_q hW hstk hlo b 0x28 (by decide))
    (fun b => hm20 b) (fun b => hm19 b) ?_
  let RG7 : Bool → RegFile := fun b => (((Y b).regs).write 20#5 sv20).write 19#5 sv19
  have pRG7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG7 false).read i = (RG7 true).read i := fun i hi => by
    simp only [RG7, rd_write]; split
    · rfl
    split
    · rfl
    · exact pY i hi
  have hW7 := wInv_set hW RG7 (fun b => (Y b).sp) (fun _ => 0x100370c#64) (fun b => (Y b).pstate) pRG7
  -- ldp x29, x30, [sp, #16]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x270c)) 0x270c 29#5 30#5 (.Offset .sp 0x10#64)
    (p.sp - 0x30#64 + 0x10#64) (fun _ => sv29) (fun _ => r) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW7) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW7 b).2.1 (by show (0x100370c#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x100370c#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b, ldpS])
    (fun b => rwN_q hW hstk hlo b 0x10 (by decide))
    (fun b => by rw [e18]; exact rwN_q hW hstk hlo b 0x18 (by decide))
    (fun b => hm29 b) (fun b => hm30 b) ?_
  let RG8 : Bool → RegFile := fun b => ((RG7 b).write 29#5 sv29).write 30#5 r
  have pRG8 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG8 false).read i = (RG8 true).read i := fun i hi => by
    simp only [RG8, rd_write]; split
    · rfl
    split
    · rfl
    · exact pRG7 i hi
  have hW8 := wInv_set hW7 RG8 (fun b => (Y b).sp) (fun _ => 0x1003710#64) (fun b => (Y b).pstate) pRG8
  -- add sp, sp, #0x30
  refine wstepA htl 0x2710 (.addSubImm .W64 .ADD .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp, pc := 0x1003714#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW8 (fun _ => rfl)
    (fun b => by
      rw [exec_addsp]
      simp only [ldpS]
      rw [hsp b, show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl, BitVec.sub_add_cancel]
      rfl) ?_
  have hW9 := wInv_set hW8 RG8 (fun _ => p.sp) (fun _ => 0x1003714#64) (fun b => (Y b).pstate) pRG8
  -- ret
  refine wstepA htl 0x2714 (.ret (.gpr 30#5)) (fun b s => { s with pc := r })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW9 (fun _ => rfl)
    (fun b => by
      rw [exec_ret]
      simp [ldpS, rd_write]) ?_
  have hW10 := wInv_set hW9 RG8 (fun _ => p.sp) (fun _ => r) (fun b => (Y b).pstate) pRG8
  have hV := callInv_of_wInv hW10 r
  refine h _ hV (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun b => ?_) (fun b => rfl)
  · show (RG8 b).read 20#5 = sv20; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 19#5 = sv19; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 29#5 = sv29; simp [RG8, rd_write]
  · show (RG8 b).read 30#5 = r; simp [RG8, rd_write]
  · show (RG8 b).read i = _
    have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
    have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
    have n29 : i ≠ 29#5 := fun e => by rw [e] at h2; simp at h2
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [RG8, RG7, rd_write, n19, n20, n29, n30, if_false]
  · show (RG8 b).read 0#5 = 1#64; simp [RG8, RG7, rd_write, hx0 b]

/-- From `write`'s return (`0x10036f4`) to `status`'s return. -/
theorem st_after {p : DrvArgs} {s₀ U : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R U)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (U b).pc = 0x10036f4#64) (hsp : ∀ b, (U b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (U b).regs.read 0#5 = 1#64) (hx20 : ∀ b, (U b).regs.read 20#5 = 1#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (U b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (U b).os) →
      TReach k St V Q) :
    TReach k St U Q := by
  -- cmp x0, #0
  refine wstepA htl 0x26f4 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun _ s => { s with pstate := cmp64 1#64 0#64, pc := 0x10036f8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW hpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hx0 b, hpc b]; rfl) ?_
  have hW1 := wInv_set hW (fun b => (U b).regs) (fun b => (U b).sp) (fun _ => 0x10036f8#64)
    (fun _ => cmp64 1#64 0#64) (fun i hi => wInv_low hW i (by omega))
  -- add x19, x19, x0
  refine wstepA htl 0x26f8 (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 19#5 (s.regs.read 19#5 + 1#64), pc := 0x10036fc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl]; simp only [hx0 b]; rfl) ?_
  have hW2 := wInv_set hW1 (fun b => (U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64))
    (fun b => (U b).sp) (fun _ => 0x10036fc#64) (fun _ => cmp64 1#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- sub x20, x20, x0
  refine wstepA htl 0x26fc (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 20#5 0#64, pc := 0x1003700#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl]
      simp only [rd_write, show (20#5 : BitVec 5) ≠ 19#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
        if_false, hx0 b, hx20 b]
      rfl) ?_
  have hW3 := wInv_set hW2 (fun b => ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64)).write 20#5 0#64)
    (fun b => (U b).sp) (fun _ => 0x1003700#64) (fun _ => cmp64 1#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rfl
      split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- b.gt 0x10036e0
  refine wstepA htl 0x2700 (.bCond .GT 0xffffffffffffffe0#64) (fun b s => { s with pc := 0x10036e0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]
      simp only [show ConditionHolds .GT (cmp64 1#64 0#64) = true by decide, if_true,
        show (0x1003700#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0x10036e0#64 by decide]) ?_
  let RG : Bool → RegFile := fun b =>
    ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64)).write 20#5 0#64
  have pRG : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG false).read i = (RG true).read i := fun i hi => by
    simp only [RG, rd_write]; split
    · rfl
    split
    · rw [wInv_low hW 19#5 (by decide)]
    · exact wInv_low hW i (by omega)
  have hW4 := wInv_set hW3 RG (fun b => (U b).sp) (fun _ => 0x10036e0#64) (fun _ => cmp64 1#64 0#64) pRG
  -- mov w0, #1
  refine wstepA htl 0x26e0 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x10036e4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  let RG5 : Bool → RegFile := fun b => (RG b).write 0#5 1#64
  have pRG5 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG5 false).read i = (RG5 true).read i := fun i hi => by
    simp only [RG5, rd_write]; split
    · rfl
    · exact pRG i hi
  have hW5 := wInv_set hW4 RG5 (fun b => (U b).sp) (fun _ => 0x10036e4#64) (fun _ => cmp64 1#64 0#64) pRG5
  -- cbz x20, 0x1003708
  refine wstepA htl 0x26e4 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x1003708#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW5 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : (RG5 b).read 20#5 = 0#64 := by simp [RG5, RG, rd_write]
      simp only [this, if_true]
      rfl) ?_
  have hW6 := wInv_set hW5 RG5 (fun b => (U b).sp) (fun _ => 0x1003708#64) (fun _ => cmp64 1#64 0#64) pRG5
  refine st_tail htl hW6 hstk hlo hal (fun _ => rfl) (fun b => hsp b) (fun b => by simp [RG5, rd_write])
    sv20 sv19 sv29 r (fun b => hm20 b) (fun b => hm19 b) (fun b => hm29 b) (fun b => hm30 b) ?_
  intro V hV hpcV h20 h19 h29 h30 hcs h0 hos
  refine h V hV hpcV h20 h19 h29 h30 (fun b i h1 h2 => ?_) h0 hos
  rw [hcs b i h1 h2]
  have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
  have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
  have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
  show (RG5 b).read i = _
  simp only [RG5, RG, rd_write, n0, n19, n20, if_false]

theorem st_q_toNat {p : DrvArgs} (hlo : 0x30 ≤ p.sp.toNat) (o : Nat) (ho : o ≤ 0x30) :
    (p.sp - 0x30#64 + BitVec.ofNat 64 o).toNat = p.sp.toNat - 0x30 + o := by
  have := p.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The call `write(1, sp + 0xc, 1)` at `0x10036f0` (entry `writeAddr`). -/
theorem st_call {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hW : WInv p s₀ R T)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (T b))
    (hpc : ∀ b, (T b).pc = writeAddr) (hsp : ∀ b, (T b).sp = p.sp - 0x30#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = 1#64) (h1 : ∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 0xc#64)
    (h2 : ∀ b, (T b).regs.read 2#5 = 1#64) (h30 : ∀ b, (T b).regs.read 30#5 = 0x10036f4#64)
    (h : ∀ U : Bool → State, WInv p (fun b => { s₀ b with os := (U b).os }) R U →
      (∀ b, (U b).pc = 0x10036f4#64) → (∀ b, (U b).sp = p.sp - 0x30#64) →
      (∀ b, (U b).regs.read 0#5 = 1#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b (o : Nat), 8 ≤ o → o + 8 ≤ 0x30 →
        (U b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o) = (T b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o)) →
      (∀ b, ∃ t, (U b).os = { (T b).os with trace := t }) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hlo30 : 0x30 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal hlo30
  have hQ : (p.sp - 0x30#64).toNat = p.sp.toNat - 0x30 := by
    have := st_q_toNat hlo30 0 (by omega); simpa using this
  have hB : (p.sp - 0x30#64 + 0xc#64).toNat = p.sp.toNat - 0x30 + 0xc := st_q_toNat hlo30 0xc (by omega)
  let pp : PlainArgs IoArgs := ⟨secArgs p, p.stackLo, ⟨p.sp - 0x30#64 + 0xc#64, 1, 0⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hsp b, hQ]; simp only [drvStackNeed] at hlo; omega, by rw [hsp b, hQ]; omega,
      fun x hx => ?_⟩
    rw [hsp b] at hx
    have hx' : DrvScratch p x := by
      unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hQ] at hx; omega
    obtain ⟨hrw, hni⟩ := hstk b x hx'
    exact ⟨isRw_of_pv (hW.pv b x).1 (hW.pv b x).2 hrw, hni⟩
  have hbuf : ∀ b, RwN (T b).mem (p.sp - 0x30#64 + 0xc#64) 1 := fun b i hi =>
    rwN_q hW hstk hlo b 0xc (by decide) i (by omega)
  have hargs : ∀ b, ArgsAt (T b) (writeShape pp).args := fun b => by
    refine ⟨fun i hi _ => ?_, fun j hj => ?_⟩
    · simp only [writeShape, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
    · simp only [writeShape, List.length_cons, List.length_nil] at hj; omega
  have hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites writeAddr ∧
      (PlainPre pp.sec pp.stackLo (writeShape pp) (T b) ∧ StdoutOk (T b) ∧
        (T b).mem.canRead pp.arg.buf (min pp.arg.n maxRwCount) = true ∧
        pp.arg.buf.toNat + pp.arg.n ≤ 2 ^ 48) := fun b => by
    refine ⟨hW.envok b, (hW.good b).2.2, by rw [hsp b]; exact hqal, by show (T b).regs.read 30#5 ∈ _; rw [h30 b]; decide,
      ⟨hargs b, by simp [writeShape], by simp [writeShape], by simp [writeShape],
        fun i hi hs => hs.2 (bitvec5_cases i (by simpa [writeShape] using hi)),
        by simp [pp, secArgs, drvSec], ?_, ?_, by simp [writeShape], ?_, by simp [writeShape], hsk b⟩,
      hout b, ?_, ?_⟩
    · intro x hx
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      refine ⟨show (1 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (p.sp - 0x30#64 + 0xc#64).toNat + 1 ≤ 2 ^ 64
      rw [hB]; omega
    · intro x hx a ha
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, a2⟩ := ha
      have : a = p.sp - 0x30#64 + 0xc#64 + BitVec.ofNat 64 (a.toNat - (p.sp - 0x30#64 + 0xc#64).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
        have := a.isLt
        simp only at a1 a2
        rw [hB] at a1 a2
        omega
      have hrw := hbuf b (a.toNat - (p.sp - 0x30#64 + 0xc#64).toNat) (by simp only at a2; omega)
      rw [← this] at hrw
      exact ⟨⟨_, hrw.1, rfl⟩, hrw.2⟩
    · intro x hx a ha hsb
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, -⟩ := ha
      unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      simp only at a1
      rw [hB] at a1
      omega
    · show (T b).mem.canRead (p.sp - 0x30#64 + 0xc#64) (min 1 maxRwCount) = true
      rw [show min 1 maxRwCount = 1 by decide]
      exact canRead_rw (hbuf b)
    · show (p.sp - 0x30#64 + 0xc#64).toNat + 1 ≤ 2 ^ 48
      rw [hB]; omega
  have hlowT := lowEq_of_wInv hW (by rw [hsp, hsp]) (by rw [hpc, hpc])
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]
      · rw [h2, h2]) hlowT
  refine treach_call (Q := Q) hio.write pp hpc (fun b => (hW.good b).2.1) hW.il
    (fun b hc => ?_) hpre hlow (fun b => ?_) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, h30 b] at hc
      revert hc; decide
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hW.good b).2.1] at hc <;> cases hc
  · intro u hu hr
    rcases hst b u hu hr with hm | hm
    · exact Or.inl hm
    · right; rw [hsp b, hQ]; omega
  intro w U hcs hil hlowU hpost
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5) (stackBelow pp.stackLo (T false).sp)).Sub
      (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · exact h
      · simpa [drvSec] using h
    · rcases hx with h | h
      · exact h
      · right; unfold DrvScratch stackBelow; unfold stackBelow at h; rw [hsp false, hQ] at h
        obtain ⟨h1, h2⟩ := h; exact ⟨h1, by omega⟩
  have hlowU' := lowEq_mono hsub hlowU
  obtain ⟨_, hsyp, _⟩ := hpost false
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil, fun _ => rfl,
      fun b => envOk_of_kept (hW.envok b) (hpost b).1, fun b => ?_, fun b x => ?_, fun _ => rfl,
      fun b => ?_, lowEq_sppc hlowU' p.sp 0#64⟩
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2)
    (fun b o ho1 ho2 => ?_) (fun b => ⟨_, (hpost b).2.2.2.2⟩)
  · rw [(hpost b).2.1]; exact (hW.good b).2.2
  · have hf : MemFrame (fun a => DrvScratch p a ∨ R a) (s₀ b) (T b) := hW.fr b
    have := memFrame_trans hf (hpost b).2.2.1.2.1
    refine memFrame_mono this fun x hx => ?_
    rcases hx with hx | hx | hx
    · exact hx
    · exact hx.elim
    · left; unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hsp b, hQ] at hx
      obtain ⟨h1, h2⟩ := hx; exact ⟨h1, by omega⟩
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hW.pv b x).1, v1.trans (hW.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hW.tp b
  · exact (hpost b).2.2.1.1.2.1.trans (h30 b)
  · rw [(hpost b).2.2.1.1.2.2.1, hsp b]
  · exact (hpost b).2.2.2.1.trans (show len64 (min 1 maxRwCount) = 1#64 by decide)
  · refine read64_congr (P := fun a => ¬ (False ∨ stackBelow p.stackLo (T b).sp a))
      (fun a ha => ((hpost b).2.2.1.2.1 a ha).2.2) _ (fun i hi => ?_)
    rintro (hf | hsb)
    · exact hf
    · unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      have := st_q_toNat hlo30 o (by omega)
      have h3 : (p.sp - 0x30#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat
          = p.sp.toNat - 0x30 + o + i := by
        rw [BitVec.toNat_add, this, BitVec.toNat_ofNat]
        have : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
      rw [h3] at hsb
      omega

/-- `bl status` from `main`: the call at `0x10036bc` with `x30 = r` (and `x0 = v` in both runs)
writes one byte to standard output and returns `1` to `r`, with the callee-saved registers kept and
only the trace of the operating-system state changed. -/
theorem treach_status {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ S R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (S b))
    (hpc : ∀ b, (S b).pc = 0x10036bc#64) (r : BitVec 64) (hr : ∀ b, (S b).regs.read 30#5 = r)
    (v : BitVec 64) (hv : ∀ b, (S b).regs.read 0#5 = v)
    (h : ∀ V : Bool → State, CallInv p (fun b => { s₀ b with os := (V b).os }) V R →
      (∀ b, (V b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (S b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ∃ t, (V b).os = { (S b).os with trace := t }) →
      TReach k St V Q) :
    TReach k St S Q := by
  let R' : BitVec 64 → Prop := fun a => DrvScratch p a ∨ R a
  have hinv' : CallInv p s₀ S R' := callInv_frame hinv fun a ha => by
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hRs : ∀ x, DrvScratch p x → R' x := fun x hx => Or.inl hx
  have sv : ∀ i : BitVec 5, 18 < i.toNat → (S true).regs.read i = (S false).regs.read i :=
    fun i hi => (hinv.low.1 i (by simp [drvSec]; omega)).symm
  have hsv : ∀ (i : BitVec 5), 18 < i.toNat → ∀ b, (S b).regs.read i = (S false).regs.read i := by
    intro i hi b; cases b
    · rfl
    · exact sv i hi
  refine st_h1 htl (wInv_of hinv') hRs hstk hlo hal hpc hinv.sp ?_
  intro T1 hW1 hpc1 hsp1 h29 hr1 hm29 hm30 hos1 _
  refine st_h2 htl hW1 hRs hstk hlo hal hpc1 hsp1 h29 ?_
  intro T2 hW2 hpc2 hsp2 h19 h20 hr2 hm29' hm30' hm20 hm19 hos2 _
  refine st_mid htl hW2 hpc2 h19 h20 ?_
  intro T3 hW3 hpc3 h0 h1 h2 h30 hr3 hm3 hsp3 hos3 _
  have hos3' : ∀ b, (T3 b).os = (S b).os := fun b => by rw [hos3, hos2, hos1]
  refine st_call hio hst hW3 hstk hlo hsp48 hal
    (fun b => by unfold StdoutOk; rw [hos3' b]; exact hout b)
    hpc3 (fun b => by rw [hsp3, hsp2]) h0 h1 h2 h30 ?_
  intro U hWU hpcU hspU h0U hrU hmU hosU
  have hstk' : ∀ b a, DrvScratch p a → IsRw ({ s₀ b with os := (U b).os }).mem a ∧ ¬ InImage a := hstk
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e20 : p.sp - 0x30#64 + 0x20#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x20 := rfl
  have e10 : p.sp - 0x30#64 + 0x10#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x10 := rfl
  -- registers of `T3` back to `S`
  have r3 : ∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 20#5 → i ≠ 29#5 →
      (T3 b).regs.read i = (S b).regs.read i := fun b i a1 a2 n8 n19 n20 n29 => by
    rw [hr3 b i a1 a2, hr2 b i n8 n19 n20, hr1 b i n29]
  refine st_after htl hWU hstk' hlo hal hpcU hspU h0U
    (fun b => by rw [hrU b 20#5 (by decide) (by decide), hr3 b 20#5 (by decide) (by decide), h20 b])
    ((S false).regs.read 20#5) ((S false).regs.read 19#5) ((S false).regs.read 29#5) r
    (fun b => by
      rw [e20, hmU b 0x20 (by decide) (by decide), hm3 b, ← e20, hm20 b,
        hr1 b 20#5 (by decide), hsv 20#5 (by decide) b])
    (fun b => by
      rw [e28, hmU b 0x28 (by decide) (by decide), hm3 b, ← e28, hm19 b,
        hr1 b 19#5 (by decide), hsv 19#5 (by decide) b])
    (fun b => by
      rw [e10, hmU b 0x10 (by decide) (by decide), hm3 b, ← e10, hm29' b, hm29 b,
        hsv 29#5 (by decide) b])
    (fun b => by
      rw [e18, hmU b 0x18 (by decide) (by decide), hm3 b, ← e18, hm30' b, hm30 b, hr b])
    ?_
  intro V hV hpcV h20V h19V h29V _ hcsV h0V hosV
  have eo : (fun b => { s₀ b with os := (V b).os }) = (fun b => { s₀ b with os := (U b).os }) :=
    funext fun b => by rw [hosV b]
  refine h V ?_ hpcV (fun b i a1 a2 => ?_) h0V (fun b => ?_)
  · rw [eo]
    exact callInv_frame hV fun a ha => by
      rcases ha with h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
  · by_cases e19 : i = 19#5
    · subst e19; rw [h19V b, hsv 19#5 (by decide) b]
    by_cases e20 : i = 20#5
    · subst e20; rw [h20V b, hsv 20#5 (by decide) b]
    by_cases e29 : i = 29#5
    · subst e29; rw [h29V b, hsv 29#5 (by decide) b]
    have n19 : 19 ≠ i.toNat := fun e => e19 (BitVec.eq_of_toNat_eq e.symm)
    have n20 : 20 ≠ i.toNat := fun e => e20 (BitVec.eq_of_toNat_eq e.symm)
    have n29 : i.toNat ≠ 29 := fun e => e29 (BitVec.eq_of_toNat_eq e)
    have n8 : i ≠ 8#5 := fun e => by rw [e] at a1; simp at a1
    rw [hcsV b i (by omega) (by omega), hrU b i a1 a2, r3 b i (by omega) a2 n8 e19 e20 e29]
  · obtain ⟨t, ht⟩ := hosU b
    exact ⟨t, by rw [hosV b, ht, hos3' b]⟩

end Q796

end
end

section
section
/-!
# q796: crossing a context-API call (`CtxOk`) from `main`

`secA p na`: the token's secrets with the first `na` argument registers public. `apiOf p na x`: a
context call's parameter on slot object `x` (callers override the shape fields with `{ · with … }`).
`apiPre_of`: `ApiPre` from `DrvMem`, the token's credits and the shape's own obligations.
`apiPost_facts`: after the call, as `errPost_facts` for the error queue: the token's frame, the
credits, `DrvMem` and the interpreter view at `errNext p w.1 w.2`, and `main`'s frame off `R`.
`apiSecOut_sub`: the call's secrets out are among the token's at the next parameter.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The token's secrets with the argument registers `x0`, …, `x(na-1)` public. -/
def secA (p : DrvArgs) (na : Nat) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ i.toNat < na }

/-- A context call's parameter from `main` on the slot object `x`. -/
def apiOf (p : DrvArgs) (na : Nat) (x : SlotPub) : ApiArgs :=
  { sec := secA p na, L := p.L, R := p.R, b := p.b, n := p.n, t := p.t, O := p.O, Q := p.Q,
    q := x.q, ae := x.aead, tagLen := x.tagLen, zeroed := x.zeroed, key := (0#64, 0),
    nonce := (0#64, 0), ad := (0#64, 0), inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0),
    extra := (0#64, 0), cell := 0#64, cell2 := 0#64, iov := [], adv := [], iovAt := 0#64,
    advAt := 0#64, k1 := 0, k2 := 0, ok := false, idx := 0, stackLo := p.stackLo }

/-- The common fields of a call's parameter are the token's. -/
def ApiFrom (p : DrvArgs) (na : Nat) (pp : ApiArgs) : Prop :=
  pp.sec = secA p na ∧ pp.L = p.L ∧ pp.R = p.R ∧ pp.b = p.b ∧ pp.n = p.n ∧ pp.t = p.t ∧
    pp.O = p.O ∧ pp.Q = p.Q ∧ pp.stackLo = p.stackLo

/-- `ApiPre` for a call without allocator requests, from `DrvMem` at the entry state `s` (at
`main`'s stack pointer), the token's credits, and the shape's obligations. -/
theorem apiPre_of {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    (hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R)
    {na : Nat} {pp : ApiArgs} (hpp : ApiFrom p na pp) {sh : Shape}
    (hal : sh.allocs = []) (hfree : sh.free = []) (hneed : sh.need = ctxStackNeed)
    (hna : sh.args.length ≤ na) (hna8 : na ≤ 8)
    (hargs : ArgsAtExcept s sh.args sh.free)
    (hall : ∀ x ∈ sh.all, x.1.toNat + x.2 ≤ 2 ^ 48)
    (hin : ∀ x ∈ sh.ins ++ sh.arrays, ∀ a, InBuf x a → IsReadable s.mem a)
    (hout : ∀ x ∈ sh.outs ++ sh.cells.map cellBuf, ∀ a, InBuf x a → IsRw s.mem a)
    (hcm : ∀ x ∈ sh.all, ∀ a, InBuf x a →
      CallerMem env p.L p.O a ∧ ¬ stackBelow p.stackLo s.sp a ∧ ¬ CtxObj pp.q a)
    (d1 : sh.outs.Pairwise BufDisjoint)
    (d2 : ∀ (j : Nat) (hj : j < sh.outs.length) (k : Nat) (hk : k < sh.ins.length),
      BufDisjoint (sh.outs[j]'hj) (sh.ins[k]'hk) ∨
        ((j, k) ∈ sh.inplace ∧ (sh.outs[j]'hj).1 = (sh.ins[k]'hk).1))
    (d3 : ∀ o ∈ sh.outs ++ sh.ins, ∀ x ∈ sh.cells.map cellBuf ++ sh.arrays, BufDisjoint o x)
    (d4 : (sh.cells.map cellBuf).Pairwise BufDisjoint)
    (d5 : ∀ c ∈ sh.cells, ∀ x ∈ sh.arrays, BufDisjoint (cellBuf c) x)
    (hsc : ∀ x ∈ sh.cells.map cellBuf ++ sh.arrays, ∀ a, InBuf x a → ¬ (drvSec p false).mem a) :
    ApiPre H E env pp sh s := by
  obtain ⟨hs, hL, hR, hb, hn, ht, hO, hQ, hlo⟩ := hpp
  have hd' := hd
  obtain ⟨-, hsp, dH, dE, dB, -, dHk, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -, -, -, -, dLo,
    dHi⟩ := hd'
  obtain ⟨hscr, -, h48, -⟩ := stack_facts hd
  have hsab : ∀ a, ¬ StackArgBytes s (sh.args.length - 8) a := fun a h => by
    unfold StackArgBytes InRange at h
    have : sh.args.length - 8 = 0 := by omega
    rw [this] at h; omega
  have hfirst : apiFirst pp = errIfFirst p 1 := by
    simp only [apiFirst, errIfFirst, hO]
  unfold ApiPre
  rw [hs, hL, hR, hb, hn, ht, hO, hQ, hlo]
  simp only [apiPhys, apiCount, apiBytes, hal, List.map_nil, List.sum_nil, Nat.add_zero, hfirst]
  refine ⟨dH, dE, dB.2.2.1, ?_, ?_, ?_, hcr.2.2.2, fun r hr => by simp at hr, dHk, hargs,
    hall, hin, hout, fun x hx a ha => ?_, d1, d2, d3, d4, d5, fun a ha => ?_, hsc,
    fun a ha => absurd ha (hsab a), fun i hi _ hr => ?_, ?_, ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
  · have h := hcr.1
    simp only [drvNeedPhys, errIfFirst] at h ⊢
    split <;> split at h <;> omega
  · have h := hcr.2.1
    simp only [drvNeedCount, errIfFirst] at h ⊢
    split <;> split at h <;> omega
  · have h := hcr.2.2.1
    simp only [drvNeedBytes, errIfFirst] at h ⊢
    split <;> split at h <;> omega
  · obtain ⟨c1, c2, c3⟩ := hcm x hx a ha
    exact ⟨c1, c2, hsab a, c3⟩
  · rcases ha with ⟨x, hx, hq⟩ | ha
    · exact Or.inl (ctxObj_live hH hd hx hq)
    · exact Or.inr (dReg a (Or.inr ha)).1
  · exact hr.2 (by omega)
  · simp [secA, drvSec]
  · show p.stackLo.toNat + sh.need ≤ s.sp.toNat
    rw [hsp, hneed]; simp only [ctxStackNeed]; simp only [drvStackNeed] at dLo; omega
  · rw [hsp]; exact h48
  · intro a ha
    rw [hsp] at ha
    exact hscr a ha
  · rw [hsp] at ha
    exact (dReg a (Or.inr ha)).1

/-- A context object lies in its block, past the block's 8-byte size prefix. -/
theorem ctxObj_block {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : CtxObj y.q a) :
    InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ y.q.toNat ≤ a.toNat ∧
      (y.q - 8#64).toNat + 8 = y.q.toNat := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock at hb ⊢
  unfold InRange
  simp only at hb ⊢
  have hq8 : 8 ≤ y.q.toNat := by
    rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := y.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := y.q.isLt
    omega
  rw [he]
  refine ⟨⟨by omega, ?_⟩, a1, by omega⟩
  simp only [ctxSize] at a2 ⊢
  omega

/-- The size prefix of a context's block is not the context object. -/
theorem ctxBlock_pre {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : InRange (y.q - 8#64) 8 a) : ¬ CtxObj y.q a := fun h => by
  obtain ⟨-, h1, h2⟩ := ctxObj_block hb h
  unfold InRange at ha
  omega

/-- Another live block's bytes are not the context object. -/
theorem ctxObj_other {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {y : SlotPub} (hy : ctxBlock y ∈ L) (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {e : BitVec 64 × Nat} (he : e ∈ L) (hne : e ≠ ctxBlock y) {a : BitVec 64}
    (ha : InRange e.1 e.2 a) : ¬ CtxObj y.q a := fun h =>
  live_disj hp he hy hne a ha (ctxObj_block hb h).1

/-- `drvMem_gen` when the call may also change the context object at `y.q`. -/
theorem drvMem_genCtx {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) {y : SlotPub} (hy : y ∈ p.ctxs)
    (L' O' : Live) (b' n' t' : Nat) (Q' : List (BitVec 32))
    (hH' : H env L' p.R b' n' t' s) (hE' : E env O' Q' s)
    (hB' : DrvBlocks { p with L := L', b := b', n := n', t := t', O := O', Q := Q' })
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a ∨ (InLive p.L a ∧ ¬ InLive p.O a) →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KeptImg a → s.mem.read8 a = s₀.mem.read8 a)
    (hbl : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ CtxObj y.q a → s.mem.read8 a = s₀.mem.read8 a)
    (hfs : s.os.fs = s₀.os.fs) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env { p with L := L', b := b', n := n', t := t', O := O', Q := Q' } s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hyO := (dB.2.2.2.2.1 y hy).2
  have hyb := (hlive _ hyL).1
  have nLive : ∀ e ∈ p.L, e ∉ p.O → e ≠ ctxBlock y → ∀ a, InRange e.1 e.2 a →
      s.mem.read8 a = s₀.mem.read8 a :=
    fun e he hno hne a ha => hbl a ⟨e, he, ha⟩ (notInO dB hl.1 he hno ha)
      (ctxObj_other hl.1 hyL hyb he hne ha)
  have nPre : ∀ a, InRange (y.q - 8#64) 8 a → s.mem.read8 a = s₀.mem.read8 a := fun a ha => by
    have hin : InRange (ctxBlock y).1 (ctxBlock y).2 a := by
      unfold ctxBlock InRange at *; simp only at hyb ⊢; omega
    exact hbl a ⟨_, hyL, hin⟩ (notInO dB hl.1 hyL hyO hin) (ctxBlock_pre hyb ha)
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, hH', hE', hB', ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hfs ▸ dIn, hfs ▸ dOut, fun a ha => ⟨(dReg a ha).1, rwO a (dReg a ha).1 (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    by_cases hxy : ctxBlock x = ctxBlock y
    · have e : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst hxy
      rw [e]
      exact readLe_congr fun j hj => nPre _ (inRange_off _ _ _ hj
        (by simp only [ctxBlock] at hyb; omega))
    · exact readLe_congr fun j hj => nLive _ hL hnO hxy _ (inRange_off _ _ _
        (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kept_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kept_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · rw [← dSl]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dNs]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dCap]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by simp only at hj dLe ⊢; omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).1
    have hTO : (p.tab, 16 * p.cap) ∉ p.O := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).2
    have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT hTO hTy _ (inRange_off _ _ _ (by simp only at hb hj ⊢; omega)
        (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rdO a (dAo a ha) (a3 a ha)⟩
    · dsimp only at hj ⊢
      rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · dsimp only at hj ⊢
      refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => kept_le x n hbi h
    refine ⟨fun a ha => rdI a (exitBytes_image ha) (x1 a ha), fun a ha => rwI a ?_ (x2 a ha), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · revert ha; unfold InImage InRange oflLockAddr; simp only [BitVec.toNat_ofNat]; omega
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x3
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x4
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x5
    · rw [hbi _ ?_]
      · exact x6
      · exact kept_in (libcAddr + 3#64) 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x7
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x8
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x9
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x10
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x11
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x12

theorem mainLocals_mainFrame {a : BitVec 64} (h : MainLocals p a) : MainFrame p a := by
  unfold MainLocals MainFrame InRange at *
  simp only [mainLocalsSize, mainFrameSize] at *
  omega

/-- After a context call without allocator requests entered at `T` (reached from the token's
entry `s₀` through a frame of the scratch stack and `R ⊆` `main`'s locals), whose outputs and cells
lie in `R` and which keeps the slot object's context. -/
theorem apiPost_facts {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (hC : CtxOk prog H E C) {s₀ T U : State} {R : BitVec 64 → Prop}
    (hdT : DrvMem H E env p T)
    (hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R)
    (hfr0 : MemFrame (fun a => DrvScratch p a ∨ R a) s₀ T) (hR : ∀ a, R a → MainLocals p a)
    (hos0 : T.os = s₀.os) (htp0 : T.tpidrEl0 = s₀.tpidrEl0)
    {na : Nat} {pp : ApiArgs} (hpp : ApiFrom p na pp) {x : SlotPub} (hx : x ∈ p.ctxs)
    (hq : pp.q = x.q) {sh : Shape} (hal : sh.allocs = [])
    (hout : ∀ y ∈ sh.outs ++ sh.cells.map cellBuf, ∀ a, InBuf y a → R a)
    (hkeep : ∀ c, C env x.q c T → C env x.q c U)
    {w : Live × List (BitVec 32)} (hk : EnvKept T U) (hpost : ApiPost H E env pp sh [] w T U) :
    DrvFrame env p s₀ U ∧
    p.b + drvUsedPhys p ≤ (errNext p w.1 w.2).b + drvUsedPhys (errNext p w.1 w.2) ∧
    p.n + drvUsedCount p ≤ (errNext p w.1 w.2).n + drvUsedCount (errNext p w.1 w.2) ∧
    p.t + drvUsedBytes p ≤ (errNext p w.1 w.2).t + drvUsedBytes (errNext p w.1 w.2) ∧
    DrvMem H E env (errNext p w.1 w.2) U ∧
    (∀ st, DrvRep C env p T st → DrvRep C env (errNext p w.1 w.2) U st) ∧
    (∀ a, MainFrame p a → ¬ R a → U.mem.read8 a = T.mem.read8 a) := by
  obtain ⟨hs, hL, hR', hb, hn, ht, hO, hQ, hlo⟩ := hpp
  obtain ⟨⟨⟨aRun, -, aSp, -⟩, hmf, hpk, hbrk, hfs, -, hsa, hsas, hsm, hsg⟩, hNO, hfresh, hHN, hEN⟩ :=
    hpost
  rw [hL, hlo, hO, hq] at hmf
  rw [hL] at hpk
  rw [hO] at hNO hEN
  rw [hL] at hfresh
  rw [hL, hR', hb, hn, ht] at hHN
  simp only [List.append_nil, apiKeptPhys, apiKeptCount, apiKeptBytes, List.map_nil,
    List.sum_nil, Nat.add_zero] at hfresh hHN
  have fp := fun a => errFp_facts (a := a) hH hdT
  have hreg := hdT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl := hH.live env p.L p.R p.b p.n p.t T hdT.2.2.1
  have liveNO : ∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    let h := (hl.2 e he).2 a ha
    ⟨h.2.1, h.2.2⟩
  have cLive : ∀ a, CtxObj x.q a → InLive p.L a ∧ ¬ InLive p.O a := fun a h =>
    ctxObj_live hH hdT hx h
  have Roth : ∀ a, R a → env.others a := fun a h =>
    (hreg a (Or.inl (mainLocals_mainFrame (hR a h)))).1
  have cNoR : ∀ a, CtxObj x.q a → ¬ R a := fun a h hr =>
    (liveNO a (cLive a h).1).1 (Roth a hr)
  have split : ∀ a, HeapCallFp env p.L p.stackLo T (fun a => ErrStatic a ∨ InLive p.O a ∨
      CtxObj x.q a ∨ ∃ y ∈ sh.outs ++ sh.cells.map cellBuf, InBuf y a) a →
      HeapCallFp env p.L p.stackLo T (fun a => ErrStatic a ∨ InLive p.O a) a ∨
        CtxObj x.q a ∨ R a := by
    intro a h
    rcases h with h | h | h | h | h | h | h | ⟨y, hy, hya⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hout y hy a hya))
  have kept3 : ∀ a, ¬ HeapCallFp env p.L p.stackLo T (fun a => ErrStatic a ∨ InLive p.O a) a →
      ¬ CtxObj x.q a → ¬ R a →
      U.mem.perm a = T.mem.perm a ∧ U.mem.vmMeta a = T.mem.vmMeta a ∧
        U.mem.read8 a = T.mem.read8 a := fun a h1 h2 h3 =>
    hmf a fun h => by rcases split a h with h | h | h <;> contradiction
  have kept := fun a h1 h2 h3 => (kept3 a h1 h2 h3).2.2
  have hmain : ∀ a, MainFrame p a → ¬ R a → U.mem.read8 a = T.mem.read8 a := fun a ha hr =>
    kept a ((fp a).1 (hreg a (Or.inl ha)).1 (mainFrame_not_scratch ha))
      (fun h => (liveNO a (cLive a h).1).1 (hreg a (Or.inl ha)).1) hr
  have hpw := (hH.live env _ _ _ _ _ U hHN).1
  have hB' : DrvBlocks (errNext p w.1 w.2) := drvBlocks_errNext hdT.2.2.2.2.1 hpw hfresh
  have hcrd : p.b + drvUsedPhys p ≤ (errNext p w.1 w.2).b + drvUsedPhys (errNext p w.1 w.2) ∧
      p.n + drvUsedCount p ≤ (errNext p w.1 w.2).n + drvUsedCount (errNext p w.1 w.2) ∧
      p.t + drvUsedBytes p ≤ (errNext p w.1 w.2).t + drvUsedBytes (errNext p w.1 w.2) := by
    by_cases hN : w.1 = []
    · rw [hN]
      simp [errNext, firstOf, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock,
        DrvArgs.ctxs]
    · have hO' : p.O = [] := Classical.byContradiction fun h => hN (hNO h)
      simp only [drvNeedPhys, drvNeedCount, drvNeedBytes, errIfFirst, hO', if_true] at hcr
      simp only [errNext, firstOf, hN, if_false, drvUsedPhys, drvUsedCount, drvUsedBytes, hO',
        List.nil_append, if_true, DrvArgs.tableBlock, DrvArgs.ctxs]
      omega
  refine ⟨⟨?_, hk.1.trans htp0, hbrk.trans (by rw [hos0]), by rw [hfs, hos0],
    by rw [hfs, hos0], fun fd _ _ => by rw [hfs, hos0], by rw [hsa, hos0], by rw [hsas, hos0],
    by rw [hsm, hos0], by rw [hsg, hos0]⟩, hcrd.1, hcrd.2.1, hcrd.2.2, ?_, ?_, hmain⟩
  · refine memFrame_mono (memFrame_trans hfr0 hmf) fun a ha => ?_
    rcases ha with (h | h) | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hR a h))))
    · rcases split a h with h | h | h
      · exact (fp a).2.2.2 h
      · exact Or.inl (liveNO a (cLive a h).1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hR a h))))
  · refine drvMem_genCtx hH hdT hx (p.L ++ w.1) (p.O ++ w.1) _ _ _ w.2 hHN hEN hB' aRun
      aSp (fun a ha => ?_) (fun a ho hn => kept a ((fp a).1 ho ?_) ?_ ?_)
      (fun a ha => kept a ((fp a).2.1 ha) ?_ ?_)
      (fun a h1 h2 h3 => kept a ((fp a).2.2.1 h1 h2) h3 ?_) hfs hk.1
    · rcases ha with h | h | ⟨h, -⟩
      · exact hpk a (Or.inl h)
      · exact hk.2.1 a h
      · exact hpk a (Or.inr ⟨h, id⟩)
    · exact fun h => hn (Or.inr h)
    · exact fun h => (liveNO a (cLive a h).1).1 ho
    · exact fun h => hn (Or.inl (mainLocals_mainFrame (hR a h)))
    · exact fun h => (liveNO a (cLive a h).1).2 ha.1
    · exact fun h => env.others_offImage a (Roth a h) ha.1
    · exact fun h => (liveNO a h1).1 (Roth a h)
  · intro st ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun z hz => ?_⟩
    have hr := h3 z hz
    obtain ⟨x1, x2⟩ := z
    cases x1 with
    | none => cases x2 <;> simpa [SlotRep] using hr
    | some y =>
      cases x2 with
      | none => simp [SlotRep] at hr
      | some c =>
        obtain ⟨hc, r2, r3, r4⟩ := hr
        refine ⟨?_, r2, r3, r4⟩
        by_cases hqq : y.q = x.q
        · rw [hqq] at hc ⊢
          exact hkeep c hc
        have hy : y ∈ p.ctxs := mem_ctxs (List.of_mem_zip hz).1
        have hB := hdT.2.2.2.2.1
        have hyL := (hB.2.2.2.2.1 y hy).1
        have hxL := (hB.2.2.2.2.1 x hx).1
        have hne : ctxBlock y ≠ ctxBlock x := fun h => by
          have e : y.q - 8#64 = x.q - 8#64 := congrArg Prod.fst h
          exact hqq (by simpa using e)
        refine hC.frame env y.q c T U hc fun a ha => kept3 a ?_ ?_ ?_
        · obtain ⟨hin, hno⟩ := ctxObj_live hH hdT hy ha
          exact (fp a).2.2.1 hin hno
        · exact fun hxa => live_disj hl.1 hyL hxL hne a
            (ctxObj_block (hl.2 _ hyL).1 ha).1 (ctxObj_block (hl.2 _ hxL).1 hxa).1
        · exact fun hr => (liveNO a (ctxObj_live hH hdT hy ha).1).1 (Roth a hr)

/-- The call's secrets out are among the token's at the next parameter `p'`, when its outputs are
scratch stack. -/
theorem apiSecOut_sub {T : State} (hT : T.sp = p.sp) {na : Nat} {pp : ApiArgs}
    (hpp : ApiFrom p na pp) {x : SlotPub} (hx : x ∈ p.ctxs) (hq : pp.q = x.q) {sh : Shape}
    (houts : ∀ y ∈ sh.outs, ∀ a, InBuf y a → DrvScratch p a)
    {p' : DrvArgs} (hc : p'.ctxs = p.ctxs) (hlo : p'.stackLo = p.stackLo) (hsp : p'.sp = p.sp) :
    (apiSecOut pp sh (fun _ => False) T).Sub (drvSec p' false) := by
  obtain ⟨hs, -, -, -, -, -, -, -, hlo'⟩ := hpp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · simp only [apiSecOut, Secrets.afterCall, hs, secA, drvSec] at hi ⊢
    rcases hi with h | ⟨h, -⟩
    · exact ⟨h.1.1, fun h' => absurd h'.1 (by decide)⟩
    · exact ⟨h, fun h' => absurd h'.1 (by decide)⟩
  · simp only [apiSecOut, Secrets.afterCall, hs, secA, drvSec] at hi ⊢
    rcases hi with h | h <;> exact h
  · simp only [apiSecOut, Secrets.afterCall, hs, secA, drvSec] at ha
    show (∃ y ∈ p'.ctxs, CtxObj y.q a) ∨ DrvScratch p' a
    rw [hc]
    have hS : DrvScratch p a → DrvScratch p' a := fun h => by
      unfold DrvScratch at h ⊢; rw [hlo, hsp]; exact h
    rcases ha with (h | h) | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (hS h)
    · obtain ⟨y, hy, hya⟩ := h
      exact Or.inr (hS (houts y hy a hya))
    · rw [hlo', hT] at h; exact Or.inr (hS h)
    · rw [hq] at h; exact Or.inl ⟨x, hx, h⟩
    · exact h.elim

end Q796

end
end

section
section
/-!
# q796: `taglen:`'s success path from `0x1002908`

```
1002908 adrp x8, 0x1011000          100291c ldr  x0, [x8, x9]
100290c lsl  x9, x19, #4            1002920 bl   EVP_AEAD_CTX_tag_len
1002910 sub  x1, x29, #0x20         1002924 bl   status
1002914 ldr  x8, [x8, #0x8]         1002928 cbz  w0, 0x100296c
1002918 ldp  x3, x2, [x29, #-0x18]  100292c ldur x0, [x29, #-0x20]
                                    1002930 bl   write_u64
                                    1002934 cbz  w0, 0x100296c
                                    1002938 mov  w0, #0x1
                                    100293c b    0x1001bb0   (cbnz w0 → 0x1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `taglen:`'s frame: the loop index's slot and the four locals `sp + 0x80 … sp + 0xa0`. -/
def tagR (p : DrvArgs) (a : BitVec 64) : Prop := slot p a ∨ InRange (p.sp + 0x80#64) 0x20 a

theorem tagR_locals (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : tagR p a) :
    MainLocals p a := by
  rcases h with h | h
  · exact slot_mainLocals h48 h
  · unfold InRange at h; unfold MainLocals InRange mainLocalsSize; simp only [mainFrameSize] at h48
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

theorem exec_lsl4 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 4), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem shl4' (v : Nat) (h : v < 2 ^ 59) : BitVec.ofNat 64 v <<< 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  omega

theorem sp_a0_sub20 (x : BitVec 64) : x + 0xa0#64 - (0x20#12).zeroExtend 64 = x + 0x80#64 := by
  rw [show (0x20#12).zeroExtend 64 = (0x20#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The slot `v` holds a context in every interpreter state the machine represents. -/
theorem drvRep_slot {s : State} {st : St} (hr : DrvRep C env p s st) {v : Nat} {y : SlotPub}
    (hy : p.slots[v]? = some (some y)) :
    ∃ c, C env y.q c s ∧ c.aead = y.aead ∧ c.tagLen = y.tagLen ∧ c.zeroed = y.zeroed := by
  obtain ⟨-, hlen, hrep⟩ := hr
  have hv : v < p.slots.length := by
    rcases Nat.lt_or_ge v p.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  have hv' : v < st.slots.length := by omega
  rw [List.getElem?_eq_getElem hv] at hy
  have hx := hrep (p.slots[v], st.slots[v]) (by
    rw [List.mem_iff_getElem]
    exact ⟨v, by simp; omega, by simp⟩)
  revert hx
  rw [Option.some.inj hy]
  rcases st.slots[v] with _ | c
  · intro hx; exact hx.elim
  · intro hx; exact ⟨c, hx⟩

/-- A table entry's first doubleword is read-write. -/
theorem tab_rw {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s) {v : Nat}
    (hv : v < p.slots.length) : RwN s.mem (p.tab + BitVec.ofNat 64 (16 * v)) 8 := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  have hcap : p.cap ≠ 0 := by omega
  have hT : (p.tab, 16 * p.cap) ∈ p.L :=
    (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
  have hb := (hlive _ hT).1
  intro i hi
  have ea : p.tab + BitVec.ofNat 64 (16 * v) + BitVec.ofNat 64 i =
      p.tab + BitVec.ofNat 64 (16 * v + i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hin : InRange p.tab (16 * p.cap) (p.tab + BitVec.ofNat 64 (16 * v + i)) :=
    inRange_off _ _ _ (by omega) (by simp only at hb; omega)
  rw [ea]; exact ((hlive _ hT).2 _ hin).1

/-- A doubleword of `main`'s frame is read-write. -/
theorem main_rw {s : State} (hd : DrvMem H E env p s) (c : Nat) (hc : c + 8 ≤ 0x100) :
    RwN s.mem (p.sp + BitVec.ofNat 64 c) 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hd
  intro i hi
  refine (hreg _ (Or.inl ?_)).2
  unfold MainFrame InRange
  simp only [mainFrameSize] at h48 ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A scratch-only memory change and an output-trace change keep `TokPostM`. -/
theorem tokPostM_trace {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {p' : DrvArgs}
    {s₀ u w : State} (h : TokPostM H E env p p' s₀ u) (hf : MemFrame (DrvScratch p) u w)
    (hos : ∃ t, w.os = { u.os with trace := t }) (htp : w.tpidrEl0 = u.tpidrEl0) (hdit : w.dit = u.dit)
    (hrun : w.status = .Running) (hsp : w.sp = u.sp)
    (hpv : ∀ a, w.mem.perm a = u.mem.perm a ∧ w.mem.vmMeta a = u.mem.vmMeta a) :
    TokPostM H E env p p' s₀ w := by
  obtain ⟨⟨mf, tp, e1, e2, e3, e4, e5, e6, e7, e8⟩, a1, a2, a3, a4, a5, a6, a7, a8, c1, c2, c3, hd⟩ := h
  obtain ⟨t, ht⟩ := hos
  have hsc : ∀ a, DrvScratch p a → DrvScratch p' a := fun a ha => by
    unfold DrvScratch at ha ⊢; rw [a4, a5]; exact ha
  refine ⟨⟨memFrame_mono (memFrame_trans mf hf) (fun a ha => ?_), htp.trans tp,
    by rw [ht]; exact e1, by rw [ht]; exact e2, by rw [ht]; exact e3,
    fun fd h0 h1 => by rw [ht]; exact e4 fd h0 h1, by rw [ht]; exact e5, by rw [ht]; exact e6,
    by rw [ht]; exact e7, by rw [ht]; exact e8⟩, a1, a2, a3, a4, a5, a6, hdit.trans a7, a8, c1, c2, c3,
    drvMem_trace hH hE hd hrun hsp hpv
      (fun a ha => (hf a (fun h => ha (Or.inr (hsc a h)))).2.2) ⟨t, ht⟩ htp⟩
  rcases ha with ha | ha
  · exact ha
  · exact Or.inr (Or.inr (Or.inl ha))

/-- An API call keeps `main`'s frame outside its outputs and cells. -/
theorem apiFp_main {prog : Program} (hH : HeapOk_v2 prog H) {T U : State} (hdT : DrvMem H E env p T)
    {pp : ApiArgs} {sh : Shape} (hL : pp.L = p.L) (hO : pp.O = p.O) (hlo : pp.stackLo = p.stackLo)
    (hq : ∀ a, CtxObj pp.q a → ¬ env.others a)
    (hmf : MemFrame (HeapCallFp env pp.L pp.stackLo T (fun a => ErrStatic a ∨ InLive pp.O a ∨
      CtxObj pp.q a ∨ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a)) T U)
    {a : BitVec 64} (hm : MainFrame p a) (hno : ¬ ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) :
    U.mem.read8 a = T.mem.read8 a := by
  have hreg := hdT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho := (hreg a (Or.inl hm)).1
  have hne := (errFp_facts (a := a) hH hdT).1 ho (mainFrame_not_scratch hm)
  refine (hmf a fun hf => ?_).2.2
  rw [hL, hO, hlo] at hf
  rcases hf with h | h | h | h | h | h | h | h
  · exact hne (Or.inl h)
  · exact hne (Or.inr (Or.inl h))
  · exact hne (Or.inr (Or.inr (Or.inl h)))
  · exact hne (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact hne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact hq a h ho
  · exact hno h

/-- A live slot's object: non-null, in its live block outside the queue's. -/
theorem slot_obj {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) :
    y.q ≠ 0#64 ∧ ctxBlock y ∈ p.L ∧ ctxBlock y ∉ p.O ∧
      (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 ∧
      ∀ a, CtxObj y.q a → InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ ¬ env.others a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 y hy
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 := (hl.2 _ hL).1
  refine ⟨fun h0 => ?_, hL, hnO, hb, fun a ha => ?_⟩
  · unfold ctxBlock at hb
    rw [h0] at hb
    simp only [ctxSize] at hb
    have : ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 := by decide
    rw [this] at hb
    omega
  · have hin := (ctxObj_block hb ha).1
    exact ⟨hin, ((hl.2 _ hL).2 a hin).2.1⟩

/-- From `bl status` (`0x1002924`, after `EVP_AEAD_CTX_tag_len`) to the next token. -/
theorem tag_after {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {p1 : DrvArgs} {U : Bool → State} (hCU : CallInv p1 U U (fun _ => False))
    (hDU : ∀ b, DrvMem H E env p1 (U b)) (hsp1 : p1.sp = p.sp) (hlo1 : p1.stackLo = p.stackLo)
    (hpcU : ∀ b, (U b).pc = 0x1002924#64)
    (hx0U : (U false).regs.read 0#5 = (U true).regs.read 0#5)
    (hcsU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (U b).regs.read i = (s b).regs.read i)
    (hslotU : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargcU : ∀ b, readLe (U b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpmU : ∀ b, TokPostM H E env p { p1 with i := p.i + 1 } (s b) (U b))
    (hrepU : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env { p1 with i := p.i + 1 } (U b) st') :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p1.sp
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hDU false)
  have hout : ∀ b, StdoutOk (U b) := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := hDU b
    exact ho
  have h29 : ∀ b, (U b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcsU b 29#5 (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  -- bl status
  refine bl_step htl 0x1924 0xd98#64 0x10036bc#64 rfl (by decide) (by decide) (by decide)
    (by decide) hCU.good (fun b => by rw [hpcU b]) ?_
  have hT1 := callInv_bl hCU (BitVec.ofNat 64 (0x1001000 + 0x1924 + 4)) 0x10036bc#64
  refine treach_status hio htl hst hT1 (fun b a ha => (stack_facts (hDU b)).1 a ha) hlo hsp48 hal
    (fun b => hout b) (fun _ => rfl) _ (fun b => rws _ _ _) ((U false).regs.read 0#5)
    (fun b => by cases b
                 · exact rwn _ _ (by decide)
                 · exact (rwn _ _ (by decide)).trans hx0U.symm) ?_
  intro V hV hpcV hcsV h0V hosV
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  have hV29 : ∀ b, (V b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcsV b 29#5 (by decide) (by decide)]
    show ((U b).regs.write 30#5 _).read 29#5 = _
    rw [rwn _ _ (by decide), h29 b]
  -- cbz w0 (not taken)
  refine cstep htl 0x1928 (.cbz .W32 false (.gpr 0#5) 0x44#64) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x192c)) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV (fun b => by rw [hpcV b])
    (fun b => by
      rw [exec_cbz32, w32_zero _ _ _ (h0V b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false, hpcV b]
      rfl) pV ?_
  intro h1
  -- ldur x0, [x29, #-0x20]
  have hreg1 := fun b => (hDU b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcellM : ∀ a, InRange (p.sp + 0x80#64) 8 a → MainFrame p1 a := fun a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hDU false
    unfold InRange at ha; unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [hsp1] at h48 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  have hpub80 : ∀ a, InRange (p.sp + 0x80#64) 8 a → ¬ (drvSec p1 false).mem a := by
    intro a ha
    rintro (⟨x, hx, hc⟩ | h)
    · exact ((slot_obj hH (hDU false) hx).2.2.2.2 a hc).2 (hreg1 false a (Or.inl (hcellM a ha))).1
    · exact mainFrame_not_scratch (hcellM a ha) h
  have hrw80 : ∀ b, RwN (V b).mem (p.sp + 0x80#64) 8 := fun b i hi =>
    isRw_of_pv (hV.pv b _).1 (hV.pv b _).2 (by
      have := main_rw (hDU b) 0x80 (by decide) i hi
      rw [hsp1] at this; exact this)
  have h80 : (p.sp + 0x80#64).toNat + 8 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hDU false
    simp only [mainFrameSize] at h48; rw [hsp1] at h48
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine cldr htl 0x192c .W64 .X64 0#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64)
    (p.sp + 0x80#64) ((V false).mem.read64 (p.sp + 0x80#64)) rfl (by decide) (by decide) rfl
    (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((V b).regs.read 29#5 + _, _) = _
      rw [hV29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (hrw80 b))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      show (V b).mem.read64 _ = _
      cases b
      · rfl
      · exact read64_congr (P := fun a => InRange (p.sp + 0x80#64) 8 a)
          (fun a ha => (hV.low.2.2.2.2.2.2.1 a (hpub80 a ha)).symm) _
          (fun i hi => inRange_off _ 8 i hi h80)) ?_
  intro h2
  -- bl write_u64
  refine bl_step htl 0x1930 0xde8#64 0x1003718#64 rfl (by decide) (by decide) (by decide)
    (by decide) h2.good (fun _ => rfl) ?_
  have hT2 := callInv_bl h2 (BitVec.ofNat 64 (0x1001000 + 0x1930 + 4)) 0x1003718#64
  refine treach_write_u64' hio htl hst hT2 (fun b a ha => (stack_facts (hDU b)).1 a ha) hlo hsp48 hal
    (fun b => ?_) (fun _ => rfl) _ (fun b => rws _ _ _) ?_
  · obtain ⟨t, ht⟩ := hosV b
    show ∃ e, (V b).os.fs.fds 1#64 = some e ∧ _
    rw [ht]; exact hout b
  intro V2 hV2 hpcV2 hcsV2 h0V2 hosV2 _
  have pV2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V2 false).regs.read i = (V2 true).regs.read i :=
    fun i hi => hV2.low.1 i (by simpa [drvSec] using hi)
  -- cbz w0 (not taken)
  refine cstep htl 0x1934 (.cbz .W32 false (.gpr 0#5) 0x38#64) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x1938)) (fun b => (V2 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV2 (fun b => by rw [hpcV2 b])
    (fun b => by
      rw [exec_cbz32, w32_zero _ _ _ (h0V2 b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false, hpcV2 b]
      rfl) pV2 ?_
  intro h3
  -- mov w0, #1
  let R1 : Bool → RegFile := fun b => (V2 b).regs.write 0#5 1#64
  refine cstep htl 0x1938 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + 0x193c)) (fun b => (V2 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl)
    (pub_write (R := fun b => (V2 b).regs) pV2 0#5 _ (by decide)) ?_
  intro h4
  have pR1 := pub_write (R := fun b => (V2 b).regs) pV2 0#5 1#64 (by decide)
  -- b 0x1001bb0
  refine cstep htl 0x193c (.b 0xfffffffffffff274#64) R1 0x1001bb0#64 (fun b => (V2 b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0x193c) + 0xfffffffffffff274#64 = 0x1001bb0#64 by decide]) pR1 ?_
  intro h5
  -- cbnz w0, 0x1001c24
  refine cstep htl 0xbb0 (.cbz .W32 true (.gpr 0#5) 0x74#64) R1 0x1001c24#64 (fun b => (V2 b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [Q788.exec_cbnz32, w32_zero _ _ _ (rws _ _ _) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false]
      rfl) pR1 ?_
  intro hF
  have hsc1 : ∀ a, DrvScratch p1 a → DrvScratch p a := fun a h => by
    unfold DrvScratch at h ⊢; rw [hsp1, hlo1] at h; exact h
  have hkeep : ∀ b a, ¬ DrvScratch p1 a → (V2 b).mem.read8 a = (U b).mem.read8 a :=
    fun b a ha => (hV2.fr b a (fun h => h.elim ha id)).2.2
  have hmf1 : ∀ a, MainFrame p a → MainFrame p1 a := fun a h => by
    unfold MainFrame at h ⊢; rw [hsp1]; exact h
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hDU false
    rw [hsp1] at h48; exact h48
  refine next_tail19 hH hE hC he { p1 with i := p.i + 1 } rfl hF.good hF.il (fun _ => rfl) hF.low
    (fun b i a1 a2 a24 a27 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b st hst => ?_)
  · have n0 : i ≠ 0#5 := fun e => by rw [e] at a1; simp at a1
    have n30 : i ≠ 30#5 := fun e => by rw [e] at a2; simp at a2
    show (R1 b).read i = _
    rw [rwn _ _ n0, hcsV2 b i (by omega) a2]
    show (((V b).regs.write 0#5 _).write 30#5 _).read i = _
    rw [rwn _ _ n30, rwn _ _ n0, hcsV b i (by omega) a2]
    show ((U b).regs.write 30#5 _).read i = _
    rw [rwn _ _ n30, hcsU b i a1 a2 a24 a27]
  · show (V2 b).mem.read64 _ = _
    rw [← hslotU b]
    refine read64_congr (P := fun a => MainFrame p a)
      (fun a ha => hkeep b a (mainFrame_not_scratch (hmf1 a ha))) _ (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · show readLe (V2 b).mem _ 8 = _
    rw [← hargcU b]
    refine readLe_congr fun j hj => hkeep b _ (mainFrame_not_scratch (hmf1 _ ?_))
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · obtain ⟨t1, ht1⟩ := hosV b
    obtain ⟨t2, ht2⟩ := hosV2 b
    exact tokPostM_trace hH hE (hpmU b)
      (fun a ha => hV2.fr b a (fun h => h.elim (fun h' => ha (hsc1 a h')) id))
      ⟨t2, by show (V2 b).os = _; rw [ht2]; show { (V b).os with trace := t2 } = _; rw [ht1]; rfl⟩
      (hV2.tp b) ((hF.good b).2.2.trans (hCU.good b).2.2.symm) (hF.good b).2.1
      ((hF.sp b).trans (hCU.sp b).symm) (fun a => hV2.pv b a)
  · obtain ⟨st', v, h1', h2'⟩ := hrepU b st hst
    refine ⟨st', v, h1', ?_⟩
    have h3 := drvRep_frame hH hC (hpmU b).2.2.2.2.2.2.2.2.2.2.2.2 (fun a => hV2.pv b a)
      (fun a ha => hkeep b a (fun h => ha (Or.inr h))) h2'
    refine drvRep_mem (s := V2 b) hC ?_ h3
    rfl

/-- `bl EVP_AEAD_CTX_tag_len(ctx, sp + 0x80, in, extra_in)` (entered at `T`) and the rest of the
success path. -/
theorem tag_call {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {T : Bool → State} (hT : CallInv p s T (tagR p)) (hpcT : ∀ b, (T b).pc = ctxTagLenAddr)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) (hz : y.zeroed = false)
    (iv ex : Nat) (hiv : iv < 2 ^ 64) (hex : ex < 2 ^ 64)
    (h0 : ∀ b, (T b).regs.read 0#5 = y.q) (h1 : ∀ b, (T b).regs.read 1#5 = p.sp + 0x80#64)
    (h2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 iv)
    (h3 : ∀ b, (T b).regs.read 3#5 = BitVec.ofNat 64 ex)
    (h30 : ∀ b, (T b).regs.read 30#5 = 0x1002924#64)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (T b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hok : ∀ b st, DrvRep C env p (s b) st → tokStep (s b).os.fs.stdin st p.tok = some (st, none)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R :=
    let h := he.2.2.2.2.1 false; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  have hbyW : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hT.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2
  have hdW : ∀ b, DrvMem H E env p (T b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hT.good b).2.1 ((hT.sp b).trans (hd b).2.1.symm) (hT.pv b)
      (hbyW b) (hT.os b) (hT.tp b)
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  have hW := hT
  let pp : ApiArgs := { apiOf p 4 y with cell := p.sp + 0x80#64, k1 := iv, k2 := ex }
  have hppF : ApiFrom p 4 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine treach_call (hC.tagLen env) pp hpcT (fun b => (hT.good b).2.1) hT.il
    (fun b hc => ?_) (fun b => ⟨hT.envok b, (hT.good b).2.2, ?_, ?_, ?_⟩) ?_
    (fun b => by have := hst b; rwa [← hT.sp b] at this) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · have e : (T b).regs.read 30 = 0x1002924#64 := h30 b
      rw [hpcT b, e] at hc; exact absurd hc (by decide)
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
  · show (T b).sp.toNat % 16 = 0
    rw [hT.sp b]; exact hal
  · have e : (T b).regs.read 30 = 0x1002924#64 := h30 b
    rw [e]; decide
  · -- the precondition
    have hdT : DrvMem H E env p (T b) := hdW b
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hdW b
    have hcell : ∀ a, InRange (p.sp + 0x80#64) 8 a → MainFrame p a ∧ ¬ DrvScratch p a := by
      intro a ha
      have hm : MainFrame p a := by
        unfold InRange at ha; unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
      exact ⟨hm, mainFrame_not_scratch hm⟩
    have hnobj : ∀ a, MainFrame p a → ∀ x ∈ p.ctxs, ¬ CtxObj x.q a := fun a hm x hx hc =>
      ((slot_obj hH (hd false) hx).2.2.2.2 a hc).2 (hreg a (Or.inl hm)).1
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    have hbyT : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
      hbyW b
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT.pv b) hbyT hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := tagLenShape pp) hdT hcr hppF rfl rfl rfl (by simp [tagLenShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [tagLenShape]; omega)⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hq0, ctxBlock y, hbL, hbO, fun a h => (hobj a h).1⟩, hz, hiv, hex,
      c, hc1, hc2, hc3, hc4⟩
    · simp only [tagLenShape, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
      · exact h3 b
    · intro x hx; simp [tagLenShape, Shape.all, cellBuf, pp] at hx; subst hx
      show (p.sp + 0x80#64).toNat + 8 ≤ 2 ^ 48
      simp only [mainFrameSize] at h48
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · intro x hx; simp [tagLenShape] at hx
    · intro x hx a ha; simp [tagLenShape, cellBuf, pp] at hx; subst hx
      exact (hreg a (Or.inl (hcell a ha).1)).2
    · intro x hx a ha; simp [tagLenShape, Shape.all, cellBuf, pp] at hx; subst hx
      refine ⟨Or.inr (hreg a (Or.inl (hcell a ha).1)).1, fun h => (hcell a ha).2 ?_,
        hnobj a (hcell a ha).1 y hy'⟩
      unfold DrvScratch; rw [← hT.sp b]; exact h
    · simp [tagLenShape]
    · intro j hj; simp [tagLenShape] at hj
    · intro o ho; simp [tagLenShape] at ho
    · simp [tagLenShape]
    · intro c hc x hx; simp [tagLenShape] at hx
    · intro x hx a ha; simp [tagLenShape, cellBuf, pp] at hx; subst hx
      rintro (⟨x, hx, hc⟩ | h)
      · exact hnobj a (hcell a ha).1 x hx hc
      · exact (hcell a ha).2 h
  · show LowEq (secA p 4) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 4) (fun i hi => ?_) hT.low
    have e : i = BitVec.ofNat 5 i.toNat := by simp
    generalize i.toNat = n at e hi
    subst e
    rcases n with _ | _ | _ | _ | n
    · rw [show BitVec.ofNat 5 0 = 0#5 from rfl, h0, h0]
    · rw [show BitVec.ofNat 5 1 = 1#5 from rfl, h1, h1]
    · rw [show BitVec.ofNat 5 2 = 2#5 from rfl, h2, h2]
    · rw [show BitVec.ofNat 5 3 = 3#5 from rfl, h3, h3]
    · exact absurd hi (by omega)
  intro w U hcsU hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1.1
  have hcell8 : ∀ a, InBuf (cellBuf (p.sp + 0x80#64)) a → tagR p a := fun a h => Or.inr (by
    unfold InBuf cellBuf at h; unfold InRange at h ⊢; simp only at h; omega)
  have hF := fun b => apiPost_facts hH hE hC (hdW b) hcr (hT.fr b)
    (fun a ha => tagR_locals h48 ha) (hT.os b) (hT.tp b) hppF hy' rfl (sh := tagLenShape pp) rfl
    (fun x hx a ha => by
      simp [tagLenShape, pp] at hx; subst hx; exact hcell8 a ha)
    (hpost b).2.2.2 (hpost b).1 (hpost b).2.2.1
  let p1 : DrvArgs := errNext p w.1 w.2
  have hDU : ∀ b, DrvMem H E env p1 (U b) := fun b => (hF b).2.2.2.2.1
  have hgU : Good U := fun b => ⟨code_of_loaded (hilU b), (hab b).1,
    by rw [(hpost b).2.1]; exact (hT.good b).2.2⟩
  have lowU : LowEq (drvSec p1 false) (U false) (U true) :=
    lowEq_mono (apiSecOut_sub (hT.sp false) hppF hy' rfl
      (fun x hx => by simp [tagLenShape] at hx) rfl rfl rfl) hlowU
  have hCU : CallInv p1 U U (fun _ => False) :=
    ⟨hgU, hilU, fun b => (hDU b).2.1, fun b => (hDU b).2.2.2.2.2.2.2.1, fun b => memFrame_refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, lowU⟩
  have hnoC : ∀ a, InRange (p.sp + 0x70#64) 16 a →
      ¬ ∃ x ∈ (tagLenShape pp).outs ++ (tagLenShape pp).cells.map cellBuf, InBuf x a := by
    rintro a ha ⟨x, hx, hb⟩
    simp [tagLenShape, pp] at hx; subst hx
    unfold InBuf cellBuf at hb; unfold InRange at hb ha; simp only at hb
    simp only [mainFrameSize] at h48
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb ha
    omega
  have hmain : ∀ b a, InRange (p.sp + 0x70#64) 16 a → (U b).mem.read8 a = (T b).mem.read8 a :=
    fun b a ha => apiFp_main hH (hdW b) (pp := pp) rfl rfl rfl
      (fun a h => ((hobj a h).2)) (hpost b).2.2.1.1.2.1
      (by unfold MainFrame InRange at *; simp only [mainFrameSize] at h48 ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega)
      (hnoC a ha)
  refine tag_after hio hH hE hC he (p1 := p1) hCU hDU rfl rfl
    (fun b => by
      have e : (T b).regs.read 30 = 0x1002924#64 := h30 b
      rw [(hab b).2.1, e])
    (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, pp, apiOf, secA]))
    (fun b i a1 a2 a24 a27 => by
      rw [(hab b).2.2.2.1 i (by omega) a2]; exact hcs b i a1 a2 a24 a27)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b st hst => ?_)
  · rw [← hslot b]
    refine read64_congr (P := fun a => InRange (p.sp + 0x70#64) 16 a) (hmain b) _ (fun i hi => ?_)
    unfold InRange; simp only [mainFrameSize] at h48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hr : InRange (p.sp + 0x70#64) 16 (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold InRange; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmain b _ hr]
    refine (hT.fr b _ ?_).2.2
    rintro (h | h | h)
    · refine mainFrame_not_scratch ?_ h
      unfold MainFrame InRange; unfold InRange at hr; simp only [mainFrameSize] at h48 ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr; omega
    · unfold slot InRange at h; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
    · unfold InRange at h; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
  · exact ⟨(hF b).1, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [(hpost b).2.1]; exact (hT.good b).2.2.trans (hda b).2.1.symm,
      Or.inl rfl, (hF b).2.1, (hF b).2.2.1, (hF b).2.2.2.1, (hF b).2.2.2.2.1⟩
  · refine ⟨st, none, hok b st hst, ?_⟩
    exact (hF b).2.2.2.2.2.1 st (drvRep_frame hH hC (hd b) (hT.pv b) (hbyW b) hst)


/-- **`taglen:`'s success path** from `0x1002908`: slot `v` live, `in` and `extra_in` parsed into
`sp + 0x90` and `sp + 0x88`, the token's interpreter step `(st, none)`. -/
theorem tag_tail {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {W : Bool → State} (hW : CallInv p s W (tagR p)) (hpc : ∀ b, (W b).pc = 0x1002908#64)
    (v : Nat) (hv : v < 2 ^ 59) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (hz : y.zeroed = false) (h19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 v)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (iv ex : Nat) (hiv : iv < 2 ^ 64) (hex : ex < 2 ^ 64)
    (hmi : ∀ b, (W b).mem.read64 (p.sp + 0x90#64) = BitVec.ofNat 64 iv)
    (hme : ∀ b, (W b).mem.read64 (p.sp + 0x88#64) = BitVec.ofNat 64 ex)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hok : ∀ b st, DrvRep C env p (s b) st → tokStep (s b).os.fs.stdin st p.tok = some (st, none)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R :=
    let h := he.2.2.2.2.1 false; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  have hbyW : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (W b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hW.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2
  have hdW : ∀ b, DrvMem H E env p (W b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hW.good b).2.1 ((hW.sp b).trans (hd b).2.1.symm) (hW.pv b)
      (hbyW b) (hW.os b) (hW.tp b)
  have pW : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hW.low.1 i (by simpa [drvSec] using hi)
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have hvl : v < p.slots.length := by
    rcases Nat.lt_or_ge v p.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy; cases hy
  have hent : ∀ b, (W b).mem.read64 (p.tab + BitVec.ofNat 64 (16 * v)) = y.q := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, dEnt, -⟩ := hdW b
    have e := dEnt v hvl
    rw [List.getElem?_eq_getElem hvl] at hy
    rw [Option.some.inj hy] at e
    apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, e.1]
  -- adrp x8, 0x1011000
  let R1 : Bool → RegFile := fun b => (W b).regs.write 8#5 0x1011000#64
  refine cstep htl 0x1908 (.adr true (.gpr 8#5) 0xf000#64) R1 (BitVec.ofNat 64 (0x1001000 + 0x190c))
    (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW
    (fun b => by rw [hpc b])
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hpc b]; decide), hpc b,
        show (0x1002908#64 : BitVec 64) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x190c) by decide])
    (pub_write (R := fun b => (W b).regs) pW 8#5 _ (by decide)) ?_
  intro h1
  have pR1 := pub_write (R := fun b => (W b).regs) pW 8#5 0x1011000#64 (by decide)
  -- lsl x9, x19, #4
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (BitVec.ofNat 64 (16 * v))
  refine cstep htl 0x190c (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 19#5) 60 59) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1910)) (fun b => (W b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_lsl4 _ _ _ rfl rfl]
      dsimp only
      rw [rwn _ _ (by decide), h19 b, shl4' v hv]
      rfl)
    (pub_write (R := R1) pR1 9#5 _ (by decide)) ?_
  intro h2
  have pR2 := pub_write (R := R1) pR1 9#5 (BitVec.ofNat 64 (16 * v)) (by decide)
  -- sub x1, x29, #0x20
  let R3 : Bool → RegFile := fun b => (R2 b).write 1#5 (p.sp + 0x80#64)
  refine cstep htl 0x1910 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 0x20#12 false) R3
    (BitVec.ofNat 64 (0x1001000 + 0x1914)) (fun b => (W b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), h29 b, sp_a0_sub20]
      rfl)
    (pub_write (R := R2) pR2 1#5 _ (by decide)) ?_
  intro h3
  have pR3 := pub_write (R := R2) pR2 1#5 (p.sp + 0x80#64) (by decide)
  -- ldr x8, [x8, #0x8]
  have hsf := fun b => sf_facts hH (hdW b) p.sp (fun i hi => by
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine cldr htl 0x1914 .W64 .X64 8#5 (.Offset (.gpr 8#5) 8#64) (0x1011000#64 + 8#64) p.tab rfl
    (by decide) (by decide) rfl (by decide) (by decide) h3 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws])
    (fun b => (hsf b).2.2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hsf b).2.2.2.1) ?_
  intro h4
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 p.tab
  have pR4 := pub_write (R := R3) pR3 8#5 p.tab (by decide)
  -- ldp x3, x2, [x29, #-0x18]
  have e88 : p.sp + 0xa0#64 + 0xffffffffffffffe8#64 = p.sp + BitVec.ofNat 64 0x88 := by
    rw [BitVec.add_assoc]; rfl
  have e90 : p.sp + BitVec.ofNat 64 0x88 + 8#64 = p.sp + BitVec.ofNat 64 0x90 := by
    rw [BitVec.add_assoc]; rfl
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x1918)) 0x1918 3#5 2#5
    (.Offset (.gpr 29#5) 0xffffffffffffffe8#64) (p.sp + BitVec.ofNat 64 0x88)
    (fun _ => BitVec.ofNat 64 ex) (fun _ => BitVec.ofNat 64 iv) rfl rfl (by decide) (by decide) rfl rfl
    h4.good (fun _ => rfl)
    (fun b => not_stop htl (h4.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0x1914 + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0x1914 + 4)) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 29#5 + _, _) = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), h29 b, e88])
    (fun b => main_rw (hdW b) 0x88 (by decide))
    (fun b => by rw [e90]; exact main_rw (hdW b) 0x90 (by decide))
    (fun b => hme b) (fun b => by rw [e90]; exact hmi b) ?_
  let R5 : Bool → RegFile := fun b => ((R4 b).write 3#5 (BitVec.ofNat 64 ex)).write 2#5 (BitVec.ofNat 64 iv)
  have pR5 := pub_write (R := fun b => (R4 b).write 3#5 (BitVec.ofNat 64 ex))
    (pub_write (R := R4) pR4 3#5 (BitVec.ofNat 64 ex) (by decide)) 2#5 (BitVec.ofNat 64 iv) (by decide)
  have h5 := callInv_regs h4 R5 (BitVec.ofNat 64 (0x1001000 + 0x1918) + 4#64) pR5
  -- ldr x0, [x8, x9]
  refine cldr htl 0x191c .W64 .X64 0#5 (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0)
    (p.tab + BitVec.ofNat 64 (16 * v)) y.q rfl (by decide) (by decide) rfl (by decide) (by decide) h5
    (fun _ => by
      show BitVec.ofNat 64 (0x1001000 + 0x1918) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x191c); decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp [ldpS, rd_write, R3, R2])
    (fun b => canRead_rw (tab_rw hH (hdW b) hvl))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hent b) ?_

  intro h6
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  -- bl EVP_AEAD_CTX_tag_len
  refine bl_step htl 0x1920 0x36b0#64 ctxTagLenAddr rfl (by decide) (by decide) (by decide)
    (by decide) h6.good (fun _ => rfl) ?_
  have hT := callInv_bl h6 (BitVec.ofNat 64 (0x1001000 + 0x1920 + 4)) ctxTagLenAddr
  refine tag_call hio hH hE hC he hT (fun _ => rfl) v y hy hz iv ex hiv hex
    (fun b => by simp [blS, ldpS, rd_write]) (fun b => by simp [blS, ldpS, rd_write, R3, R2])
    (fun b => by simp [blS, ldpS, rd_write]) (fun b => by simp [blS, ldpS, rd_write])
    (fun b => by simp [blS, ldpS, rd_write]) (fun b i h1 h2 h24 h27 => ?_) (fun b => hslot b) hok
  have hne : ∀ j : BitVec 5, j.toNat < 20 ∨ j.toNat = 30 → i ≠ j := fun j hj e => by
    subst e; omega
  have l := fun j hj => hne j hj
  simp [blS, ldpS, rd_write, R5, R4, R3, R2, R1, l 30#5 (by decide), l 0#5 (by decide),
    l 1#5 (by decide), l 2#5 (by decide), l 3#5 (by decide), l 8#5 (by decide), l 9#5 (by decide),
    Ne.symm (l 30#5 (by decide)), Ne.symm (l 0#5 (by decide)), Ne.symm (l 1#5 (by decide)),
    Ne.symm (l 2#5 (by decide)), Ne.symm (l 3#5 (by decide)), Ne.symm (l 8#5 (by decide)),
    Ne.symm (l 9#5 (by decide))]
  exact hcs b i h1 h2 h24 h27

end Q796

end
end

section
section
/-!
# q796: `taglen:` from its first instruction (`0x1002318`)

```
1002318 add  x8, x27, #6           ; the cursor, at the token's ':'
100231c sub  x0, x29, #8
1002320 mov  w1, wzr
1002324 stur x8, [x29, #-8]
1002328 bl   slot_field
100232c stur xzr, [x29, #-0x20]
1002330 tbnz x0, #63, 0x100236c
1002334 mov  x19, x0
1002338 sub  x0, x29, #8           ; field(&cursor, &in, SIZE_MAX)
100233c sub  x1, x29, #0x10
1002340 mov  x2, #-1
1002344 bl   field
1002348 cbz  w0, 0x1001bb0
100234c sub  x0, x29, #8           ; field(&cursor, &extra_in, SIZE_MAX)
1002350 sub  x1, x29, #0x18
1002354 mov  x2, #-1
1002358 bl   field
100235c cbz  w0, 0x1001bb0
1002360 ldur x8, [x29, #-8]
1002364 ldrb w8, [x8]
1002368 cbz  w8, 0x1002908         ; the success path (`tag_tail`)
100236c mov  w0, wzr
1002370 b    0x1001bb0
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem drvMem_tagR {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {X : Bool → State}
    (hX : CallInv p s X (tagR p)) (b : Bool) : DrvMem H E env p (X b) := by
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  exact drvMem_of_frame hH hE (hd b) (hX.good b).2.1 ((hX.sp b).trans (hd b).2.1.symm) (hX.pv b)
    (fun a ha => (hX.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2)
    (hX.os b) (hX.tp b)

theorem rOk_tagR {u : State} (hd : DrvMem H E env p u) : ROk p (tagR p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := locals_frame h48 (tagR_locals h48 ha)
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

/-- The token's bytes, in any state of the dispatch with frame `tagR`. -/
theorem tok_mem {s X : Bool → State} (he : TokEntry H E C env p s) (hX : CallInv p s X (tagR p))
    (b : Bool) (i : Nat) (hi : i ≤ (tokStr p).length) :
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hc := tok_at he (rOk_tagR (tokEntry_drvMem he false)) hX b
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

/-- A doubleword at `sp + c` inside `[sp + 0x80, sp + 0xa0)` is in `tagR`, off the image. -/
theorem tagR_dw (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (c : Nat) (hc1 : 0x80 ≤ c)
    (hc2 : c + 8 ≤ 0xa0) (i : Nat) (hi : i < 8) : tagR p (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  refine Or.inr ?_
  unfold InRange; simp only [mainFrameSize] at h48
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem tagR_noimg {u : State} (hd : DrvMem H E env p u) {a : BitVec 64} (ha : tagR p a) :
    ¬ InImage a := ((rOk_tagR hd) a ha).2

theorem sub_c (x : BitVec 64) (c : Nat) (hc : c ≤ 0xa0) :
    x + 0xa0#64 - (BitVec.ofNat 12 c).zeroExtend 64 = x + BitVec.ofNat 64 (0xa0 - c) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have e : ((BitVec.ofNat 12 c).zeroExtend 64).toNat = c := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_sub, e, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `sub x0, x29, #8; sub x1, x29, #c; mov x2, #-1; bl field; cbz w0, 0x1001bb0` at `o`: `field`
fails to the malformed exit, or parses `(v, r)` into `sp + 0xa0 - c` and moves the cursor. -/
theorem fd_seg {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {X : Bool → State}
    (hX : CallInv p s X (tagR p)) (o c : Nat) (offbl offcb : BitVec 64)
    (hd0 : decode (word o) = some (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 8#12 false))
    (hd1 : decode (word (o + 4)) = some (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) (BitVec.ofNat 12 c) false))
    (hd2 : decode (word (o + 8)) = some (.moveWide .W64 .MOVN (.gpr 2#5) 0#16 0))
    (hd3 : decode (word (o + 12)) = some (.bl offbl))
    (hbl : BitVec.ofNat 64 (0x1001000 + (o + 12)) + offbl = BitVec.ofNat 64 (0x1001000 + 0x276c))
    (hd4 : decode (word (o + 16)) = some (.cbz .W32 false (.gpr 0#5) offcb))
    (hcb : BitVec.ofNat 64 (0x1001000 + (o + 16)) + offcb = 0x1001bb0#64)
    (ho : o + 20 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : ∀ n, n < 5 → BitVec.ofNat 64 (0x1001000 + (o + 4 * n)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + 4 * n)) ≠ mainEpilogue)
    (hc1 : 0x10 ≤ c) (hc2 : c ≤ 0x20)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h29 : ∀ b, (X b).regs.read 29#5 = p.sp + 0xa0#64)
    (j : Nat) (hj : j ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 (p.sp + 0x98#64) = tokAddr p + BitVec.ofNat 64 j)
    (h : ∀ (v : Nat) (r : Bytes) (Y : Bool → State), field sizeMax ((tokStr p).drop j) = some (v, r) →
      CallInv p s Y (tagR p) → (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + (o + 20))) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Y b).regs.read i = (X b).regs.read i) →
      (∀ b, (Y b).mem = ((X b).mem.write64 (p.sp + BitVec.ofNat 64 (0xa0 - c)) (BitVec.ofNat 64 v)).write64
        (p.sp + 0x98#64) (tokAddr p + BitVec.ofNat 64 ((tokStr p).length - r.length))) →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hdX := drvMem_tagR hH hE he hX
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  have hn := fun n hn' => hnl n hn'
  -- sub x0, x29, #8
  let R0 : Bool → RegFile := fun b => (X b).regs.write 0#5 (p.sp + 0x98#64)
  have pR0 := pub_write (R := fun b => (X b).regs) pX 0#5 (p.sp + 0x98#64) (by decide)
  refine cstep htl o (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 8#12 false) R0
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) (fun b => (X b).pstate) hd0 (by omega) h4 (by simp) rfl
    (fun _ _ => rfl) (hn 0 (by omega)) hX hpc
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ o (hpc b)]
      dsimp only
      rw [h29 b, sp_a0_sub8]) pR0 ?_
  intro h1
  -- sub x1, x29, #c
  let O : BitVec 64 := p.sp + BitVec.ofNat 64 (0xa0 - c)
  let R1 : Bool → RegFile := fun b => (R0 b).write 1#5 O
  have pR1 := pub_write (R := R0) pR0 1#5 O (by decide)
  refine cstep htl (o + 4) (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) (BitVec.ofNat 12 c) false) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) (fun b => (X b).pstate) hd1 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by simpa using hn 1 (by omega)) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ (o + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), h29 b, sub_c _ c (by omega)]) pR1 ?_
  intro h2
  -- mov x2, #-1
  let R2 : Bool → RegFile := fun b => (R1 b).write 2#5 (~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0))
  have pR2 := pub_write (R := R1) pR1 2#5 (~~~((0#16 : BitVec 16).zeroExtend 64 <<< 0)) (by decide)
  refine cstep htl (o + 8) (.moveWide .W64 .MOVN (.gpr 2#5) 0#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 12))) (fun b => (X b).pstate) hd2 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by simpa using hn 2 (by omega)) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movn64 _ _ _ _ rfl, pc_add4 _ (o + 8) rfl]) pR2 ?_
  intro h3
  -- bl field
  refine bl_step htl (o + 12) offbl _ hd3 (by omega) (by omega) (by simpa using hn 3 (by omega)) hbl
    h3.good (fun _ => rfl) ?_
  have hT := callInv_bl h3 (BitVec.ofNat 64 (0x1001000 + (o + 12) + 4)) (BitVec.ofNat 64 (0x1001000 + 0x276c))
  have hPR : ∀ i, i < 8 → tagR p (p.sp + 0x98#64 + BitVec.ofNat 64 i) := tagR_dw h48 0x98 (by omega) (by omega)
  have hOR : ∀ i, i < 8 → tagR p (O + BitVec.ofNat 64 i) := tagR_dw h48 (0xa0 - c) (by omega) (by omega)
  refine fd_call htl hT (fun _ => rfl) (BitVec.ofNat 64 (0x1001000 + (o + 12) + 4))
    (fun b => by simp [blS, rd_write]) (p.sp + 0x98#64)
    (fun b => by simp [blS, rd_write, R2, R1, R0]) (fun b => main_rw (hdX b) 0x98 (by decide)) hPR
    (fun i hi => tagR_noimg (hd false) (hPR i hi)) O (fun b => by simp [blS, rd_write, R2, R1, R0])
    (fun b => main_rw (hdX b) (0xa0 - c) (by omega)) hOR (fun i hi => tagR_noimg (hd false) (hOR i hi))
    sizeMax (by decide) (by decide) (fun b => by simp [blS, rd_write, R2, R1, R0]; rfl) j hj hcur
    (fun b => canRead_rw (main_rw (hdX b) 0x98 (by decide))) (fun b i hi => tok_mem he hX b i hi) ?_
  intro Y hY hpY agY hmY h0Y
  have hpY' : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + (o + 16)) := fun b => by
    rw [hpY b]; congr 1
  have rY : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Y b).regs.read i = (X b).regs.read i :=
    fun b i a1 a2 => by
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
      have n1 : i ≠ 1#5 := fun e => by subst e; simp at a1
      have n2 : i ≠ 2#5 := fun e => by subst e; simp at a1
      have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
      rw [agY b i (fun hm => by
        simp only [fdRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e | e | e | e | e | e <;> (subst e; simp at a1))]
      simp [blS, rd_write, R2, R1, R0, n0, n1, n2, n30]
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.low.1 i (by simpa [drvSec] using hi)
  rcases hf : field sizeMax ((tokStr p).drop j) with _ | ⟨v, r⟩
  · -- `field` failed: `cbz w0` to the failure tail
    rw [hf] at h0Y
    refine cstep htl (o + 16) (.cbz .W32 false (.gpr 0#5) offcb) (fun b => (Y b).regs) 0x1001bb0#64
      (fun b => (Y b).pstate) hd4 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by simpa using hn 4 (by omega)) hY hpY'
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ _ (h0Y b) rfl, hpY' b]
        simp only [fdRes, show ((0#64 : BitVec 64).setWidth 32 == 0#32) = true by decide, if_true, hcb])
      pY ?_
    intro hZ
    exact tag_fail hH hE he (fun a h => tagR_locals h48 h) hZ (fun _ => rfl) (fun b => h0Y b)
  · rw [hf] at h0Y hmY
    refine cstep htl (o + 16) (.cbz .W32 false (.gpr 0#5) offcb) (fun b => (Y b).regs)
      (BitVec.ofNat 64 (0x1001000 + (o + 20))) (fun b => (Y b).pstate) hd4 (by omega) (by omega) (by simp)
      rfl (fun _ _ => rfl) (by simpa using hn 4 (by omega)) hY hpY'
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ _ (h0Y b) rfl, hpY' b]
        simp only [fdRes, show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide,
          Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 16) rfl])
      pY ?_
    intro hZ
    exact h v r _ hf hZ (fun _ => rfl) (fun b i a1 a2 => rY b i a1 a2) (fun b => hmY b)

theorem apart_sp (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (c d : Nat) (hc : c + 8 ≤ 0x100)
    (hd : d + 8 ≤ 0x100) (hcd : c + 8 ≤ d ∨ d + 8 ≤ c) :
    Apart (p.sp + BitVec.ofNat 64 c) 8 (p.sp + BitVec.ofNat 64 d) 8 := by
  intro i hi
  unfold Off
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := p.sp.toNat + c) (by omega),
    Nat.mod_eq_of_lt (a := p.sp.toNat + d) (by omega), Nat.mod_eq_of_lt (a := p.sp.toNat + c + i) (by omega)]
  omega

theorem digits_le {mx : Nat} : ∀ (bs : Bytes) (x : Nat) (a : Bool) (x' : Nat) (a' : Bool) (r : Bytes),
    digits mx x a bs = some (x', a', r) → x ≤ mx → x' ≤ mx
  | [], x, a, x', a', r, h, hx => by
    simp only [digits, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | b :: bs, x, a, x', a', r, h, hx => by
    simp only [digits] at h
    split at h
    · split at h
      · cases h
      · exact digits_le bs _ _ _ _ _ h (by omega)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega

theorem field_le {mx : Nat} {bs r : Bytes} {v : Nat} (h : field mx bs = some (v, r)) : v ≤ mx := by
  rcases bs with _ | ⟨c, bs⟩
  · simp [field] at h
  · simp only [field] at h
    split at h
    · unfold num at h
      rcases hd : digits mx 0 false bs with _ | ⟨x, a, r'⟩
      · rw [hd] at h; cases h
      · have hx := digits_le bs 0 false x a r' hd (Nat.zero_le _)
        rw [hd] at h
        rcases a with _ | _
        · cases h
        · rcases r' with _ | ⟨b, bs'⟩
          · cases h; exact hx
          · simp only at h
            split at h
            · cases h; exact hx
            · cases h
    · cases h

theorem field_drop {mx : Nat} {L : Bytes} {j v : Nat} {r : Bytes} (h : field mx (L.drop j) = some (v, r)) :
    r = L.drop (L.length - r.length) := by
  obtain ⟨k, hk⟩ := field_suffix h
  rw [List.drop_drop] at hk
  exact drop_suffix ⟨_, hk⟩

/-- `taglen:` from `0x1002338` (slot `v` live in `x19`, the cursor at token index `j1`): the two
`field`s, the end-of-token test, and the success path. -/
theorem tag_fields {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {X : Bool → State} (hX : CallInv p s X (tagR p))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x1338))
    (v : Nat) (hv : v < 2 ^ 59) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (hz : y.zeroed = false) (h19 : ∀ b, (X b).regs.read 19#5 = BitVec.ofNat 64 v)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (X b).regs.read i = (s b).regs.read i)
    (j1 : Nat) (hj1 : j1 ≤ (tokStr p).length)
    (hcur : ∀ b, (X b).mem.read64 (p.sp + 0x98#64) = tokAddr p + BitVec.ofNat 64 j1)
    (hslot : ∀ b, (X b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hspec : ∀ iv r2 ex, field sizeMax ((tokStr p).drop j1) = some (iv, r2) →
      field sizeMax r2 = some (ex, []) →
      ∀ b st, DrvRep C env p (s b) st → tokStep (s b).os.fs.stdin st p.tok = some (st, none)) :
    TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have h29 : ∀ b, (X b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  refine fd_seg hH hE he hX 0x1338 0x10 0x1428#64 0xfffffffffffff868#64 rfl rfl rfl rfl (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc h29 j1 hj1 hcur ?_
  intro iv r2 Y hf1 hY hpY rY hmY
  have hr2 := field_drop hf1
  have e90 : p.sp + BitVec.ofNat 64 (0xa0 - 0x10) = p.sp + BitVec.ofNat 64 0x90 := rfl
  rw [e90] at hmY
  refine fd_seg hH hE he hY 0x134c 0x18 0x1414#64 0xfffffffffffff854#64 rfl rfl rfl rfl (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpY
    (fun b => (rY b 29#5 (by decide) (by decide)).trans (h29 b)) ((tokStr p).length - r2.length)
    (Nat.sub_le _ _) (fun b => by rw [hmY b, read64_write64_same]) ?_
  intro ex r3 Z hf2 hZ hpZ rZ hmZ
  rw [← hr2] at hf2
  have hr3 := field_drop (j := (tokStr p).length - r2.length) (by rw [← hr2]; exact hf2)
  have e88 : p.sp + BitVec.ofNat 64 (0xa0 - 0x18) = p.sp + BitVec.ofNat 64 0x88 := rfl
  rw [e88] at hmZ
  have hdZ := drvMem_tagR hH hE he hZ
  have rZX : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Z b).regs.read i = (X b).regs.read i :=
    fun b i a1 a2 => (rZ b i a1 a2).trans (rY b i a1 a2)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.low.1 i (by simpa [drvSec] using hi)
  let j3 := (tokStr p).length - r3.length
  have hj3 : j3 ≤ (tokStr p).length := Nat.sub_le _ _
  -- ldur x8, [x29, #-8]
  refine cldr htl 0x1360 .W64 .X64 8#5 (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64)
    (p.sp + 0x98#64) (tokAddr p + BitVec.ofNat 64 j3) rfl (by decide) (by decide) rfl
    (by decide) (by decide) hZ hpZ
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rZX b 29#5 (by decide) (by decide), h29 b, sp_a0_m8])
    (fun b => canRead_rw (main_rw (hdZ b) 0x98 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [hmZ b, read64_write64_same]) ?_
  intro h1
  -- ldrb w8, [x8]
  have htb := fun b => tok_mem he hZ b j3 hj3
  refine cldr htl 0x1364 .W32 .B8 8#5 (.Offset (.gpr 8#5) 0#64)
    (tokAddr p + BitVec.ofNat 64 j3) ((tb p j3).setWidth 64) rfl (by decide) (by decide) rfl
    (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp [rd_write])
    (fun b => (htb b).2)
    (fun b => by
      simp only [ldVal, Mem.readSized, (htb b).1]
      apply BitVec.eq_of_toNat_eq
      have := (tb p j3).isLt
      simp [BitVec.toNat_setWidth]) ?_
  intro h2
  have pR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 →
      ((((Z false).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64))).read i =
      ((((Z true).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64))).read i :=
    fun i hi => by
      have n8 : i ≠ 8#5 := fun e => by subst e; simp at hi
      rw [rwn _ _ n8, rwn _ _ n8, rwn _ _ n8, rwn _ _ n8]; exact pZ i hi
  rcases r3 with _ | ⟨c, rest⟩
  · -- end of token: `cbz w8` to the success path
    have e3 : j3 = (tokStr p).length := by simp [j3]
    have t0 : tb p j3 = 0#8 := by rw [e3]; unfold tb; simp
    refine cstep htl 0x1368 (.cbz .W32 false (.gpr 8#5) 0x5a0#64)
      (fun b => (((Z b).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64)))
      0x1002908#64 (fun b => (Z b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ ((tb p j3).setWidth 64) (by simp [rd_write]) rfl, t0]
        simp only [show ((BitVec.setWidth 64 (0#8 : BitVec 8)).setWidth 32 == 0#32) = true by decide, if_true]
        rfl) pR ?_
    intro hW
    have hiv : iv < 2 ^ 64 := by have := field_le hf1; unfold sizeMax at this; omega
    have hex : ex < 2 ^ 64 := by have := field_le hf2; unfold sizeMax at this; omega
    have ap := fun c d hc hd hcd => apart_sp (p := p) h48 c d hc hd hcd
    refine tag_tail hio hH hE hC he hW (fun _ => rfl) v hv y hy hz
      (fun b => by
        show ((((Z b).regs.write 8#5 _).write 8#5 _)).read 19#5 = _
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rZX b 19#5 (by decide) (by decide), h19 b])
      (fun b i a1 a2 a24 a27 => by
        have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
        show ((((Z b).regs.write 8#5 _).write 8#5 _)).read i = _
        rw [rwn _ _ n8, rwn _ _ n8, rZX b i (by omega) a2, hcs b i a1 a2 a24 a27])
      iv ex hiv hex
      (fun b => by
        show (Z b).mem.read64 _ = _
        rw [hmZ b, read64_write64_apart _ _ _ _ (ap 0x90 0x98 (by omega) (by omega) (by omega)),
          read64_write64_apart _ _ _ _ (ap 0x90 0x88 (by omega) (by omega) (by omega)), hmY b,
          read64_write64_apart _ _ _ _ (ap 0x90 0x98 (by omega) (by omega) (by omega)), read64_write64_same])
      (fun b => by
        show (Z b).mem.read64 _ = _
        rw [hmZ b, read64_write64_apart _ _ _ _ (ap 0x88 0x98 (by omega) (by omega) (by omega)),
          read64_write64_same])
      (fun b => by
        show (Z b).mem.read64 _ = _
        rw [hmZ b, read64_write64_apart _ _ _ _ (ap 0x70 0x98 (by omega) (by omega) (by omega)),
          read64_write64_apart _ _ _ _ (ap 0x70 0x88 (by omega) (by omega) (by omega)), hmY b,
          read64_write64_apart _ _ _ _ (ap 0x70 0x98 (by omega) (by omega) (by omega)),
          read64_write64_apart _ _ _ _ (ap 0x70 0x90 (by omega) (by omega) (by omega)), hslot b])
      (hspec iv r2 ex hf1 hf2)
  · -- bytes left: `cbz w8` falls through to the failure tail
    have hL : (tokStr p)[j3]? = some c := by
      have := congrArg List.head? hr3
      simpa [List.head?_drop, j3] using this.symm
    have hc0 : c ≠ 0#8 := tokStr_nz p c (List.mem_of_getElem? hL)
    have tc : tb p j3 = c := by
      unfold tb
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hL).1, hL]
      rfl
    refine cstep htl 0x1368 (.cbz .W32 false (.gpr 8#5) 0x5a0#64)
      (fun b => (((Z b).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64)))
      (BitVec.ofNat 64 (0x1001000 + 0x136c)) (fun b => (Z b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ ((tb p j3).setWidth 64) (by simp [rd_write]) rfl, tc]
        have : ((c.setWidth 64).setWidth 32 == 0#32) = false :=
          beq_eq_false_iff_ne.2 (fun h => hc0 ((setWidth8_32 c).1 h))
        simp only [this, Bool.false_eq_true, if_false]
        rfl) pR ?_
    intro h3
    -- mov w0, wzr
    let R4 : Bool → RegFile := fun b =>
      ((((Z b).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64))).write 0#5 0#64
    have pR4 := pub_write (R := fun b =>
      ((((Z b).regs.write 8#5 (tokAddr p + BitVec.ofNat 64 j3)).write 8#5 ((tb p j3).setWidth 64)))) pR 0#5 0#64
      (by decide)
    refine cstep htl 0x136c (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R4
      (BitVec.ofNat 64 (0x1001000 + 0x1370)) (fun b => (Z b).pstate) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by rw [exec_movwzr _ _ rfl]; rfl) pR4 ?_
    intro h4
    -- b 0x1001bb0
    refine cstep htl 0x1370 (.b 0xfffffffffffff840#64) R4 0x1001bb0#64 (fun b => (Z b).pstate) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [Q786.exec_b]; dsimp only
        rw [show BitVec.ofNat 64 (0x1001000 + 0x1370) + 0xfffffffffffff840#64 = 0x1001bb0#64 by decide])
      pR4 ?_
    intro h5
    exact tag_fail hH hE he (fun a h => tagR_locals h48 h) h5 (fun _ => rfl) (fun b => rws _ _ _)

theorem exec_tbnz64 (s : State) (off : BitVec 64) (d : BitVec 5) (n : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.tbz .W64 true (.gpr d) n off) s
      = { s with pc := if (s.regs.read d).getLsbD n = true then s.pc + off else s.pc + 4#64 } := by
  show (if ((s.readReg64 (.gpr d)).getLsbD n == true) = true then s.setPC (s.pc + off) else s.advancePC) = _
  simp only [CpuState.readReg64, hd, Bool.false_eq_true, if_false, beq_true]
  by_cases h : (s.regs.read d).getLsbD n = true
  · simp only [h, if_true]; rfl
  · simp only [h, if_false, Bool.false_eq_true]; rfl

theorem slots_le {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s) :
    p.slots.length ≤ 2 ^ 44 := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  rcases Nat.eq_zero_or_pos p.cap with hc | hc
  · omega
  · have hT : (p.tab, 16 * p.cap) ∈ p.L :=
      (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, Nat.pos_iff_ne_zero.1 hc])).1
    have hb := (hlive _ hT).1
    simp only at hb
    omega

theorem entB_one {v : Nat} (h : entB p v = 1#8) : ∃ y, p.slots[v]? = some (some y) ∧ y.zeroed = false := by
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_⟩
    cases hz : y.zeroed
    · rfl
    · rw [hz] at h; exact absurd h (by decide)
  · exact absurd h (by decide)

/-- `0x100236c`: `mov w0, wzr; b 0x1001bb0`, the failure tail. -/
theorem tag_236c {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {U : Bool → State} (hU : CallInv p s U (tagR p))
    (hpc : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x136c)) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
      tokEntry_drvMem he false
    exact h48
  let R4 : Bool → RegFile := fun b => (U b).regs.write 0#5 0#64
  have pR4 := pub_write (R := fun b => (U b).regs)
    (fun i hi => hU.low.1 i (by simpa [drvSec] using hi)) 0#5 0#64 (by decide)
  refine cstep htl 0x136c (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R4
    (BitVec.ofNat 64 (0x1001000 + 0x1370)) (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hU hpc
    (fun b => by rw [exec_movwzr _ _ rfl, hpc b]; rfl) pR4 ?_
  intro h4
  refine cstep htl 0x1370 (.b 0xfffffffffffff840#64) R4 0x1001bb0#64 (fun b => (U b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0x1370) + 0xfffffffffffff840#64 = 0x1001bb0#64 by decide])
    pR4 ?_
  intro h5
  exact tag_fail hH hE he (fun a h => tagR_locals h48 h) h5 (fun _ => rfl) (fun b => rws _ _ _)

/-- `taglen:` from `0x100232c`, after `slot_field`. -/
theorem tag_sf {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {Y : Bool → State} (hY : CallInv p s Y (tagR p))
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x132c))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      (Y b).regs.read i = (s b).regs.read i)
    (r : Bytes) (hr : tokStr p = litTaglen ++ r)
    (h0 : ∀ b, (Y b).regs.read 0#5 =
      sfRes (field maxLen ((tokStr p).drop 6)) p.slots.length (entB p) false)
    (hcur : ∀ v r1, field maxLen ((tokStr p).drop 6) = some (v, r1) → ∀ b,
      (Y b).mem.read64 (p.sp + 0x98#64) = tokAddr p + BitVec.ofNat 64 ((tokStr p).length - r1.length))
    (hslot : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have h29 : ∀ b, (Y b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have hdY := drvMem_tagR hH hE he hY
  have hns := slots_le hH (hd false)
  -- stur xzr, [x29, #-0x20]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x132c)) 0x132c .X64 .xzr
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64) (p.sp + 0x80#64) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hY.good hpc
    (fun b => not_stop htl (hY.good b).2.1 (by rw [hpc b]; decide) (by rw [hpc b]; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((Y b).regs.read 29#5 + _, _) = _
      rw [h29 b, BitVec.add_assoc]; rfl)
    (fun b => main_rw (hdY b) 0x80 (by decide)) (fun b => rfl) ?_
  have hR80 := tagR_dw h48 0x80 (by omega) (by omega)
  have hW := callInv_store hY (p.sp + 0x80#64) 0#64 (BitVec.ofNat 64 (0x1001000 + 0x1330))
    (fun b => main_rw (hdY b) 0x80 (by decide)) hR80 (fun i hi => tagR_noimg (hd false) (hR80 i hi))
  let W : Bool → State := fun b =>
    { Y b with mem := (Y b).mem.write64 (p.sp + 0x80#64) (0#64 : BitVec 64), pc := BitVec.ofNat 64 (0x1001000 + 0x1330) }
  refine TReach.congr (S' := W) (fun b => by dsimp only; rw [pc_add4 _ 0x132c rfl]; rfl) ?_
  have hWi : CallInv p s W (tagR p) := hW
  have ap := fun c d hc hd hcd => apart_sp (p := p) h48 c d hc hd hcd
  have pW : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hWi.low.1 i (by simpa [drvSec] using hi)
  have e6 : (tokStr p).drop 6 = ascii ':' :: r := by rw [hr]; rfl
  rw [e6] at h0 hcur
  -- tbnz x0, #63, 0x100236c
  have tb_fail : ∀ (x : BitVec 64), x.getLsbD 63 = true → (∀ b, (W b).regs.read 0#5 = x) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := fun x hx hx0 => by
    refine cstep htl 0x1330 (.tbz .W64 true (.gpr 0#5) 63 0x3c#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x136c)) (fun b => (W b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hWi (fun _ => rfl)
      (fun b => by
        rw [exec_tbnz64 _ _ _ _ rfl, hx0 b, if_pos hx]
        rw [show BitVec.ofNat 64 (0x1001000 + 0x1330) + 0x3c#64 = BitVec.ofNat 64 (0x1001000 + 0x136c) by decide])
      pW ?_
    intro h1
    exact tag_236c hH hE he h1 (fun _ => rfl)
  rcases hf : field maxLen (ascii ':' :: r) with _ | ⟨v, r1⟩
  · rw [hf] at h0
    exact tb_fail neg1 (by decide) h0
  · rw [hf] at h0
    by_cases hc : v < p.slots.length ∧ (entB p v = 1#8 ∨ (false = true ∧ entB p v = 2#8))
    · simp only [sfRes, if_pos hc] at h0
      have he1 : entB p v = 1#8 := hc.2.elim id (fun h => absurd h.1 (by decide))
      obtain ⟨y, hy, hz⟩ := entB_one he1
      have hv : v < 2 ^ 59 := by omega
      have hb63 : (BitVec.ofNat 64 v).getLsbD 63 = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [show (63 : Nat) < 64 by decide, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (by omega)
      refine cstep htl 0x1330 (.tbz .W64 true (.gpr 0#5) 63 0x3c#64) (fun b => (W b).regs)
        (BitVec.ofNat 64 (0x1001000 + 0x1334)) (fun b => (W b).pstate) rfl (by decide) (by decide)
        (by simp) rfl (fun _ _ => rfl) (by decide) hWi (fun _ => rfl)
        (fun b => by
          rw [exec_tbnz64 _ _ _ _ rfl, h0 b, hb63]
          simp only [Bool.false_eq_true, if_false]
          rw [pc_add4 _ 0x1330 rfl])
        pW ?_
      intro h1
      -- mov x19, x0
      let R5 : Bool → RegFile := fun b => (W b).regs.write 19#5 (BitVec.ofNat 64 v)
      have pR5 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R5 false).read i = (R5 true).read i := fun i hi => by
        simp only [R5, rd_write]; split
        · rfl
        · exact pW i hi
      refine cstep htl 0x1334 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) R5
        (BitVec.ofNat 64 (0x1001000 + 0x1338)) (fun b => (W b).pstate) rfl (by decide) (by decide)
        (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
        (fun b => by
          rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0x1334 rfl]
          rw [h0 b]) pR5 ?_
      intro h2
      have hr1 := field_drop (L := tokStr p) (j := 6) (by rw [e6]; exact hf)
      refine tag_fields hio hH hE hC he h2 (fun _ => rfl) v hv y hy hz
        (fun b => by simp [R5, rd_write])
        (fun b i a1 a2 a24 a27 => by
          have n19 : i ≠ 19#5 := fun e => by subst e; simp at a1
          show (R5 b).read i = _
          simp only [R5, rd_write, n19, if_false]
          exact hcs b i a1 a2 a24 a27)
        ((tokStr p).length - r1.length) (Nat.sub_le _ _)
        (fun b => by
          show ((Y b).mem.write64 (p.sp + 0x80#64) 0#64).read64 _ = _
          rw [read64_write64_apart _ _ _ _ (ap 0x98 0x80 (by omega) (by omega) (by omega))]
          exact hcur v r1 hf b)
        (fun b => by
          show ((Y b).mem.write64 (p.sp + 0x80#64) 0#64).read64 _ = _
          rw [read64_write64_apart _ _ _ _ (ap 0x70 0x80 (by omega) (by omega) (by omega))]
          exact hslot b)
        ?_
      intro iv r2 ex hf1 hf2 b st hst
      unfold tokStep
      rw [parse_taglen hr]
      have hsl := (entB_slot hst v).1 ⟨hc.1, he1⟩
      rw [← hr1] at hf1
      show (taglenParse r).bind (stepTok (s b).os.fs.stdin st) = _
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hsl
      have hf1' : field sizeMax r1 = some (iv, r2) := hf1
      simp [taglenParse, hf, hf1', hf2, stepTok, hc']
    · simp only [sfRes, if_neg hc] at h0
      exact tb_fail neg1 (by decide) h0

/-- **`taglen:`** from `0x1002318`, given the loop index in its slot. -/
theorem cmd_taglen_slot {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    (V : Bool → State) (hV : DAt p s (slot p) 0x1002318#64 V)
    (hslot : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hM : Pre p 7 litTaglen) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  obtain ⟨r, hr⟩ := tokStr_pre (n := 7) (lit := litTaglen) rfl (by decide) hM
  have hj6 : 6 ≤ (tokStr p).length := by rw [hr]; simp [litTaglen]
  have hV' : CallInv p s V (tagR p) := callInv_monoR hV.inv (fun a h => Or.inl h)
  have h29V : ∀ b, (V b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hV.cs b 29#5 (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV'.low.1 i (by simpa [drvSec] using hi)
  -- add x8, x27, #6
  let R0 : Bool → RegFile := fun b => (V b).regs.write 8#5 (tokAddr p + 6#64)
  have pR0 := pub_write (R := fun b => (V b).regs) pV 8#5 (tokAddr p + 6#64) (by decide)
  refine cstep htl 0x1318 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 27#5) 6#12 false) R0
    (BitVec.ofNat 64 (0x1001000 + 0x131c)) (fun b => (V b).pstate) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hV' (fun b => by rw [hV.pc b])
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, hV.pc b, hV.x27 b,
        show ((6#12 : BitVec 12).zeroExtend 64) = 6#64 by decide,
        show (0x1002318#64 : BitVec 64) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x131c) by decide]) pR0 ?_
  intro h1
  -- sub x0, x29, #8
  let R1 : Bool → RegFile := fun b => (R0 b).write 0#5 (p.sp + 0x98#64)
  have pR1 := pub_write (R := R0) pR0 0#5 (p.sp + 0x98#64) (by decide)
  refine cstep htl 0x131c (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 8#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + 0x1320)) (fun b => (V b).pstate) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ 0x131c rfl]
      dsimp only
      rw [rwn _ _ (by decide), h29V b, sp_a0_sub8]) pR1 ?_
  intro h2
  -- mov w1, wzr
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 0#64
  have pR2 := pub_write (R := R1) pR1 1#5 0#64 (by decide)
  refine cstep htl 0x1320 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1324)) (fun b => (V b).pstate) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by rw [exec_movwzr _ _ rfl, pc_add4 _ 0x1320 rfl]) pR2 ?_
  intro h3
  -- stur x8, [x29, #-8]
  have hdV := drvMem_tagR hH hE he hV'
  have hR98 := tagR_dw h48 0x98 (by omega) (by omega)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x1324)) 0x1324 .X64 (.gpr 8#5)
    (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) (p.sp + 0x98#64) (fun _ => tokAddr p + 6#64)
    rfl rfl (by decide) (by decide) h3.good (fun _ => rfl)
    (fun b => not_stop htl (h3.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + 0x1324) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0x1324) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 29#5 + _, _) = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), h29V b, sp_a0_m8])
    (fun b => main_rw (hdV b) 0x98 (by decide))
    (fun b => by
      simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R2 b).read 8#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]) ?_
  have hW := callInv_store h3 (p.sp + 0x98#64) (tokAddr p + 6#64) (BitVec.ofNat 64 (0x1001000 + 0x1328))
    (fun b => main_rw (hdV b) 0x98 (by decide)) hR98 (fun i hi => tagR_noimg (hd false) (hR98 i hi))
  let W : Bool → State := fun b =>
    { V b with regs := R2 b, pstate := (V b).pstate, mem := (V b).mem.write64 (p.sp + 0x98#64) (tokAddr p + 6#64), pc := BitVec.ofNat 64 (0x1001000 + 0x1328) }
  refine TReach.congr (S' := W) (fun b => by dsimp only; rw [pc_add4 _ 0x1324 rfl]; rfl) ?_
  have hWi : CallInv p s W (tagR p) := hW
  have hdW := drvMem_tagR hH hE he hWi
  -- bl slot_field
  refine bl_step htl 0x1328 0x12c0#64 (BitVec.ofNat 64 (0x1001000 + 0x25e8)) rfl (by decide) (by decide)
    (by decide) (by decide) hWi.good (fun _ => rfl) ?_
  have hT := callInv_bl hWi (BitVec.ofNat 64 (0x1001000 + 0x1328 + 4)) (BitVec.ofNat 64 (0x1001000 + 0x25e8))
  have hP : ∀ i, i < 8 → MainFrame p (p.sp + 0x98#64 + BitVec.ofNat 64 i) := fun i hi =>
    locals_frame h48 (tagR_locals h48 (hR98 i hi))
  have hsf := fun b => sf_facts hH (hdW b) (p.sp + 0x98#64) hP
  refine sf_call htl hT (fun _ => rfl) (BitVec.ofNat 64 (0x1001000 + 0x1328 + 4))
    (fun b => by simp [blS, rd_write]) false (fun b => by simp [blS, rd_write, W, R2])
    (p.sp + 0x98#64) (fun b => by simp [blS, rd_write, W, R2, R1])
    (fun b => main_rw (hdW b) 0x98 (by decide)) hR98 (fun i hi => tagR_noimg (hd false) (hR98 i hi))
    6 hj6 (fun b => read64_write64_same _ _ _)
    (fun b => canRead_rw (main_rw (hdW b) 0x98 (by decide))) (fun b i hi => tok_mem he hT b i hi)
    p.slots.length (hsf false).2.2.2.2.2.2.1 (fun b => (hsf b).1) (fun b => (hsf b).2.1) (hsf false).2.2.1
    p.tab (fun b => (hsf b).2.2.2.1) (fun b => (hsf b).2.2.2.2.1) (hsf false).2.2.2.2.2.1 (entB p)
    (fun v hv => ⟨((hsf false).2.2.2.2.2.2.2 v hv).1, fun b =>
      ⟨((hsf b).2.2.2.2.2.2.2 v hv).2.1, ((hsf b).2.2.2.2.2.2.2 v hv).2.2⟩⟩) ?_
  intro Y hY hpY agY hmY h0Y
  have ap := fun c d hc hd hcd => apart_sp (p := p) h48 c d hc hd hcd
  refine tag_sf hio hH hE hC he hY (fun b => hpY b)
    (fun b i a1 a2 a24 a27 => by
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
      have n1 : i ≠ 1#5 := fun e => by subst e; simp at a1
      have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
      have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
      rw [agY b i (fun hm => by
        simp only [sfRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e | e | e | e | e | e | e <;> (subst e; simp at a1))]
      simp only [blS, W, R2, R1, R0, rd_write, n0, n1, n8, n30, if_false]
      exact hV.cs b i (by omega) a2 a27)
    r hr h0Y
    (fun v r1 hf b => by
      rw [hmY b, hf]
      exact read64_write64_same _ _ _)
    (fun b => by
      rw [hmY b]
      have e0 : ((V b).mem.write64 (p.sp + 0x98#64) (tokAddr p + 6#64)).read64 (p.sp + 0x70#64) =
          BitVec.ofNat 64 p.i := by
        rw [read64_write64_apart _ _ _ _ (ap 0x70 0x98 (by omega) (by omega) (by omega))]
        exact hslot b
      cases field maxLen ((tokStr p).drop 6) with
      | none => exact e0
      | some x =>
        simp only [sfMem]
        rw [read64_write64_apart _ _ _ _ (ap 0x70 0x98 (by omega) (by omega) (by omega))]
        exact e0)

/-- **`taglen:`** in q788's `Q810D.CmdSX` form. -/
theorem cmd_taglen {k : State → State} (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (_hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s) :
    Q810D.CmdSX k H E C env p s 0x1002318#64 (Pre p 7 litTaglen) :=
  fun V hV hslot hM => cmd_taglen_slot (ChachaPolyCt.ioOk k hk) hH hE hC he V hV hslot hM

end Q796

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

theorem ChachaPolyCt.DrvTok.cmd_taglen_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry HInv EInv CInv env p s →
          Q810D.CmdSX k HInv EInv CInv env p s 0x1002318#64 (Pre p 7 litTaglen) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he => Q796.cmd_taglen hk hH hE hO hC he

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

/-- `cmd_taglen_v3` from the first-form proof with the goal `TokGoalX` (`Q810D.cmdS_v2_of_X`). -/
theorem ChachaPolyCt.DrvTok.cmd_taglen_v2_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          CmdS_v2 k HInv EInv CInv env p s 0x1002318#64 (Pre p 7 litTaglen) :=
  fun k hk H E C hH hE hO hC env p s he =>
    Q810D.cmdS_v2_of_X he (ChachaPolyCt.DrvTok.cmd_taglen_dev k hk H E C hH hE hO hC env p s (Q810D.toV1 he))

end
end

section
open ChachaPolyCt.DrvTok

open ChachaPolyCt


theorem solution :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          CmdS_v2 k HInv EInv CInv env p s 0x1002318#64 (Pre p 7 litTaglen) := by
  apply ChachaPolyCt.DrvTok.cmd_taglen_v2_dev <;> assumption

end
