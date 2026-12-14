-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_query_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:04:14.5145+00:00
-- url     : https://prove2.me/submissions/722b5f70-07bb-4197-9289-3c05d3d00018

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

theorem cs_write30 {S : State} {r : BitVec 64} (i : BitVec 5) (h2 : i.toNat ≤ 29) :
    (S.regs.write 30#5 r).read i = S.regs.read i := by
  have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
  simp only [rd_write, n30, if_false]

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

/-- `DAt` after callee-saved registers were kept. -/
theorem dAt_of {s U V : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    (hU : DAt p s R pc U) (hV : CallInv p s V R) (hpc : ∀ b, (V b).pc = pc')
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (U b).regs.read i) :
    DAt p s R pc' V :=
  ⟨hV, hpc, fun b i h1 h2 h27 => (hcs b i h1 h2).trans (hU.cs b i h1 h2 h27),
    fun b => (hcs b 27#5 (by decide) (by decide)).trans (hU.x27 b)⟩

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

theorem dAt_pc {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    {U : Bool → State} (h : DAt p s R pc U) (e : pc = pc') : DAt p s R pc' U := e ▸ h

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

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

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

/-- One register write and `pc` change. -/
def wrS (d : BitVec 5) (v pc : BitVec 64) (s : State) : State := { s with regs := s.regs.write d v, pc := pc }

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem dstep (htl : TokLike St) (o : Nat) (i : Instr) (d : BitVec 5) (hd : d.toNat ≤ 18)
    (val : Bool → BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (hx : ∀ b, execInstPure i (U b) = wrS d (val b) ((U b).pc + 4#64) (U b))
    (h : DAt p s R (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) →
      TReach k St (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) Q) :
    TReach k St U Q := by
  have epc : ∀ b, (U b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := fun b => by
    rw [hU.pc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      Nat.add_assoc]
  refine tstepA _ o i (fun b u => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) u)
    hdec rfl ho h4 hi hcov hbase (fun b => hU.inv.good b) hU.pc
    (fun b => not_stop htl (hU.inv.good b).2.1 (by rw [hU.pc b]; exact hnl.1)
      (by rw [hU.pc b]; exact hnl.2)) (fun b => by rw [hx b, epc b]) (h ?_)
  have n27 : d ≠ 27#5 := fun e => by rw [e] at hd; simp at hd
  refine ⟨?_, fun b => rfl, fun b j h1 h2 h27 => ?_, fun b => ?_⟩
  · exact callInv_regs hU.inv (fun b => (U b).regs.write d (val b)) _ (fun j hj => by
      have nd : j ≠ d := fun e => hj (by rw [e]; exact hd)
      simp only [rd_write, nd, if_false]
      exact hU.inv.low.1 j (by simpa [drvSec] using hj))
  · have nd : j ≠ d := fun e => by rw [e] at h1; omega
    simp only [wrS, rd_write, nd, if_false]; exact hU.cs b j h1 h2 h27
  · simp only [wrS, rd_write, Ne.symm n27, if_false]; exact hU.x27 b

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainFrame p a := by
  have := slot_mainLocals h48 h
  unfold MainLocals InRange mainLocalsSize at this
  unfold MainFrame InRange mainFrameSize
  omega

theorem rOk_slot {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {u : State}
    (hd : DrvMem H E env p u) : ROk p (slot p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := slot_mainFrame h48 ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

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

/-- The token's goal at `main`'s epilogue, with `p' = p`. -/
theorem epi_goal {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s V : Bool → State}
    (he : TokEntry H E C env p s) (hV : CallInv p s V (slot p))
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
      · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 ha))))
    · rw [(hV.good b).2.2, (tokEntry_drvAt he b).2.1]
    · refine drvMem_of_frame hH hE hd (run b) (by rw [hV.sp b, hd.2.1]) (hV.pv b)
        (fun a ha => ((hV.fr b) a (fun h => ha ?_)).2.2) hos (hV.tp b)
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (slot_mainFrame h48 h)
  refine ⟨hV.il false, hV.il true, p, ?_, post false, post true, fun _ _ => Or.inr (Or.inl rfl)⟩
  unfold drvSecOut
  rw [if_pos (run false), hpc false, decide_eq_true rfl]
  exact lowEq_exit hV.low h0

/-- The malformed-token exit: `mov w0, #2` at `0x1002948`, then `main`'s epilogue. -/
theorem malformed {prog : Program} {k : State → State} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {U : Bool → State} (hU : DAt p s (slot p) 0x1002948#64 U) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  refine dstep (tokLike_tokStop s) 0x1948 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) 0#5
    (by decide) (fun _ => (2#16 : BitVec 16).zeroExtend 64) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) (dAt_pc hU (by decide))
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  intro hV
  have epc : ∀ b, (wrS 0#5 ((2#16 : BitVec 16).zeroExtend 64)
      (BitVec.ofNat 64 (0x1001000 + (0x1948 + 4))) (U b)).pc = mainEpilogue := fun b =>
    show BitVec.ofNat 64 (0x1001000 + (0x1948 + 4)) = mainEpilogue by decide
  refine TReach.done (fun b => Or.inl ⟨(hV.inv.good b).2.1, ?_, Or.inr (epc b)⟩)
    (epi_goal hH hE he hV.inv epc (by simp [wrS, rd_write]))
  rw [hV.inv.sp b, (tokEntry_drvMem he b).2.1]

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

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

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

/-- The next-token tail. -/
theorem next_tail {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (p' : DrvArgs) (hi' : p'.i = p.i + 1)
    {W : Bool → State} (hg : Good W) (hil : ∀ b, ImageLoaded (W b))
    (hpc : ∀ b, (W b).pc = 0x1001c24#64)
    (hlow : LowEq (drvSec p' false) (W false) (W true))
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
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
      (fun b => by rw [exec_b]; rfl) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inr rfl⟩) (goal mainEpilogue (fun h => absurd h (by decide)) (Or.inr rfl))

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

/-- The token's secrets with `x0` public. -/
def secX0 (p : DrvArgs) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ i = 0#5 }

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

/-- A leaf call (`CtCall` with the caller's secrets in, `leafSecOut` out, `LeafPost`) from `main`. -/
theorem treach_leaf {entry : BitVec 64} {Pre : ApiArgs → State → Prop}
    {Post : ApiArgs → State → State → Prop} {p : DrvArgs} {s₀ T : Bool → State}
    {R : BitVec 64 → Prop}
    (hc : CtCall (kernelProgram k) entry Pre (fun (q : ApiArgs) => q.sec) (fun q _ _ => leafSecOut q) Post)
    (hPost : ∀ q u v, Post q u v → LeafPost u v)
    (hst : ∀ b, MainStop (St b) p.sp) (hinv : CallInv p s₀ T R)
    (hpc : ∀ b, (T b).pc = entry) (r : BitVec 64) (hr30 : ∀ b, (T b).regs.read 30#5 = r)
    (hrs : r ∈ returnSites entry) (hne : r ≠ entry) (hal : p.sp.toNat % 16 = 0)
    (pp : ApiArgs) (hsec : pp.sec = secX0 p) (hpre : ∀ b, Pre pp (T b))
    (hx0 : (T false).regs.read 0#5 = (T true).regs.read 0#5)
    (h : ∀ U : Bool → State, CallInv p s₀ U R → (∀ b, (U b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      (∀ b, Post pp (T b) (U b)) → (∀ b, (U b).mem = (U b).mem ∧ MemFrame (fun _ => False) (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hpre' : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre pp (T b) := fun b =>
    ⟨hinv.envok b, (hinv.good b).2.2, by rw [hinv.sp b]; exact hal,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩
  have hlow : LowEq pp.sec (T false) (T true) := by
    rw [hsec]
    exact lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; exact hx0) hinv.low
  refine treach_call (Q := Q) hc pp hpc (fun b => (hinv.good b).2.1) hinv.il
    (fun b hc => ?_) hpre' hlow (fun b => by rw [hinv.sp b]; exact hst b) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
      exact hne hc.symm
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hinv.good b).2.1] at hc <;> cases hc
  intro w U hcs hil hlowU hpost
  have hsub : (leafSecOut pp).Sub (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · rw [hsec] at h; exact h.1
      · simpa [drvSec] using h
    · rcases hi with h | h
      · rw [hsec] at h; exact h
      · simpa [drvSec] using h
    · rcases hx with h | h
      · rw [hsec] at h; exact h
      · exact h.elim
  have hx0U : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · rw [hsec] at h; exact h.2 rfl
      · exact h rfl)
  have lp : ∀ b, LeafPost (T b) (U b) := fun b => hPost _ _ _ (hpost b).2.2
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (lp b).1.1, ?_⟩, hil,
      fun b => ?_, fun b => envOk_of_kept (hinv.envok b) (hpost b).1, fun b => ?_,
      fun b x => ?_, fun b => ?_, fun b => ?_, lowEq_mono hsub hlowU⟩
    (fun b => ?_) (fun b i h1 h2 => (lp b).1.2.2.2.1 i h1 h2) hx0U (fun b => (hpost b).2.2)
    (fun b => ⟨rfl, (lp b).2.1⟩)
  · rw [(hpost b).2.1]; exact (hinv.good b).2.2
  · rw [(lp b).1.2.2.1]; exact hinv.sp b
  · have := memFrame_trans (hinv.fr b) (lp b).2.1
    exact memFrame_mono this fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact hx.elim
  · have := (lp b).2.1 x (fun h => h)
    exact ⟨this.1.trans (hinv.pv b x).1, this.2.1.trans (hinv.pv b x).2⟩
  · rw [(lp b).2.2.1]; exact hinv.os b
  · rw [(lp b).2.2.2]; exact hinv.tp b
  · exact (lp b).1.2.1.trans (hr30 b)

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

/-- The token `query:c` / `query:x`. -/
theorem parse_query {t0 : Bytes} {c : BitVec 8} {a : Aead}
    (h : t0.takeWhile (· ≠ 0#8) = litQuery ++ [c]) (ha : aeadOf c = some a) :
    parseTok t0 = some (.query a) := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litQuery ++ [c] := h
  unfold aeadOf at ha
  by_cases hc : c = ascii 'c'
  · rw [if_pos hc] at ha
    cases ha
    unfold parseTok
    rw [h', hc]
    rfl
  · rw [if_neg hc] at ha
    by_cases hx : c = ascii 'x'
    · rw [if_pos hx] at ha
      cases ha
      unfold parseTok
      rw [h', hx]
      rfl
    · rw [if_neg hx] at ha; cases ha

/-- After `Pre p 6 litQuery`, the token starts with `query:`. -/
theorem tokStr_query {p : DrvArgs} (hpre : (tokStr p ++ [0#8]).take 6 = (litQuery ++ [0#8]).take 6) :
    ∃ r, tokStr p = litQuery ++ r := by
  have e6 : (litQuery ++ [0#8]).take 6 = litQuery := by decide
  rw [e6] at hpre
  rcases Nat.lt_or_ge (tokStr p).length 6 with hl | hl
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, 6 - (tokStr p).length = m + 1 := ⟨6 - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    have : (0#8 : BitVec 8) ∈ litQuery := by
      rw [← hpre]; simp
    revert this; decide
  · rw [List.take_append_of_le_length hl] at hpre
    exact ⟨(tokStr p).drop 6, by rw [← hpre, List.take_append_drop]⟩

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

theorem exec_and8 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x000000ff000000ff#64) s
      = { s with regs := s.regs.write d (((s.regs.read n).setWidth 32).setWidth 64 &&& 255#64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalImm, evalLogical, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
    CpuState.advancePC, hd, hn]

theorem and8_val (c : BitVec 8) : ((c.setWidth 64).setWidth 32).setWidth 64 &&& 255#64 = c.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth]
  have := c.isLt
  omega

/-- `cmp wn, #imm`. -/
theorem exec_cmp32 (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry32 ((s.regs.read n).setWidth 32) (~~~(imm.setWidth 32)) true).2, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    CpuState.setPState, hn]

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have e1 : (AddWithCarry32 x (~~~y) true).1 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32]
    omega
  have : (AddWithCarry32 x (~~~y) true).2.z = (x - y == 0#32) := by
    rw [← e1]; rfl
  rw [this]
  by_cases hx : x = y
  · subst hx; simp
  · rw [decide_eq_false hx, beq_eq_false_iff_ne]
    intro h; apply hx; bv_omega

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.setPC]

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

/-- An `ApiArgs` with the given secrets (the leaf calls read only `sec`). -/
def leafArgs (S : Secrets) (lo : BitVec 64) : ApiArgs :=
  { sec := S, L := [], R := 0, b := 0, n := 0, t := 0, O := [], Q := [], q := 0#64, ae := .chacha,
    tagLen := 0, zeroed := false, key := (0#64, 0), nonce := (0#64, 0), ad := (0#64, 0),
    inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0), extra := (0#64, 0), cell := 0#64,
    cell2 := 0#64, iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := 0, k2 := 0,
    ok := false, idx := 0, stackLo := lo }

/-- The value `aead_of` returns for the letter `c`. -/
def aeadOfVal (c : BitVec 8) : BitVec 64 :=
  match aeadOf c with
  | some a => aeadAddr a
  | none => 0#64

theorem pub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) (hd : d.toNat ≤ 18) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  have : i ≠ d := fun e => hi (e ▸ hd)
  simp only [rd_write, this, if_false]
  exact hR i hi

/-- `bl aead_of` returns, from `0x1003808` with `x0` the zero-extended letter `c` and
`x30 = 0x1002380`, to `0x1002380` with `x0 = aeadOfVal c`; memory, the operating system and the
callee-saved registers unchanged. -/
theorem treach_aeadOf {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hC : CtxOk (kernelProgram k) H E C) (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ T R) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (T b).pc = 0x1003808#64) (c : BitVec 8)
    (hx0 : ∀ b, (T b).regs.read 0#5 = c.setWidth 64) (hx30 : ∀ b, (T b).regs.read 30#5 = 0x1002380#64)
    (h : ∀ U : Bool → State, CallInv p s₀ U R → (∀ b, (U b).pc = 0x1002380#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, (U b).regs.read 0#5 = aeadOfVal c) →
      (∀ b, MemFrame (fun _ => False) (T b) (U b) ∧ (U b).os = (T b).os) →
      TReach k St U Q) :
    TReach k St T Q := by
  have pT : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (T false).regs.read i = (T true).regs.read i :=
    fun i hi => hinv.low.1 i (by simpa [drvSec] using hi)
  -- and w8, w0, #0xff
  let R1 : Bool → RegFile := fun b => (T b).regs.write 8#5 (c.setWidth 64)
  refine cstep htl 0x2808 (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 0#5) 0x000000ff000000ff#64) R1 0x100380c#64 (fun b => (T b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hinv (fun b => by rw [hpc b] <;> rfl)
    (fun b => by
      rw [exec_and8 _ _ _ rfl rfl, hx0 b, and8_val, hpc b]
      simp only [show (0x1003808#64 : BitVec 64) + 4#64 = 0x100380c#64 by decide]
      rfl) (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
  intro h1
  have r8 : ∀ b, (R1 b).read 8#5 = c.setWidth 64 := fun b => by simp [R1, rd_write]
  have zc : ∀ y : BitVec 12, ((c.setWidth 64).setWidth 32 = y.setWidth 32) ↔ c.toNat = y.toNat := by
    intro y
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth] at this
      have := c.isLt; have := y.isLt
      omega
    · intro e
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega
  -- cmp w8, #0x78
  let ps1 : PState := (AddWithCarry32 ((c.setWidth 64).setWidth 32) (~~~((0x78#12 : BitVec 12).setWidth 32)) true).2
  refine cstep htl 0x280c (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x078#12 false) R1 0x1003810#64 (fun _ => ps1) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_cmp32 _ _ _ rfl]
      dsimp only
      rw [r8 b]
      rfl) (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
  intro h2
  have z1 : ps1.z = decide (c.toNat = 0x78) := by
    simp only [ps1]; rw [cmp32_z]
    exact decide_eq_decide.2 (zc 0x78#12)
  -- the call of `EVP_aead_*_poly1305` (a tail call: it returns to `0x1002380`)
  have tailFn : ∀ (a : Aead) (X : Bool → State), CallInv p s₀ X R → (∀ b, (X b).pc = aeadFnAddr a) →
      (∀ b, (X b).regs.read 30#5 = 0x1002380#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (X b).regs.read i = (T b).regs.read i) →
      (∀ b, (X b).mem = (T b).mem) → (∀ b, (X b).os = (T b).os) →
      (X false).regs.read 0#5 = (X true).regs.read 0#5 → aeadOfVal c = aeadAddr a →
      TReach k St X Q := by
    intro a X hX hpcX h30X hcsX hmX hosX hx0X hval
    refine treach_leaf (hC.aeadFn a) (fun _ _ _ hp => hp.1) hst hX hpcX 0x1002380#64 h30X
      (by cases a <;> decide) (by cases a <;> decide) hal (leafArgs (secX0 p) p.stackLo) rfl
      (fun b => by simp [leafArgs, secX0, drvSec]) hx0X ?_
    intro U hU hpcU hcsU _ hpost hfr
    refine h U hU hpcU (fun b i h1 h2 => (hcsU b i h1 h2).trans (hcsX b i h1 h2))
      (fun b => (hpost b).2.trans hval.symm) (fun b => ⟨fun x hx => ?_, ?_⟩)
    · rw [← hmX b]; exact (hfr b).2 x hx
    · rw [(hpost b).1.2.2.1, hosX b]
  by_cases hcx : c.toNat = 0x78
  · -- `x`: b.eq taken, then `b EVP_aead_xchacha20_poly1305`
    have ec : c = 0x78#8 := BitVec.eq_of_toNat_eq hcx
    have zt : ConditionHolds .EQ ps1 = true := by
      show ps1.z = true; rw [z1]; exact decide_eq_true hcx
    refine cstep htl 0x2810 (.bCond .EQ 0x10#64) R1 0x1003820#64 (fun _ => ps1) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only; rw [zt]
        simp only [if_true, show (0x1003810#64 : BitVec 64) + 0x10#64 = 0x1003820#64 by decide])
      (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
    intro h3
    refine cstep htl 0x2820 (.b 0x268#64) R1 (aeadFnAddr .xchacha) (fun _ => ps1) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_b]; dsimp only
        simp only [show (0x1003820#64 : BitVec 64) + 0x268#64 = aeadFnAddr .xchacha by decide])
      (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
    intro h4
    refine tailFn .xchacha _ h4 (fun _ => rfl) (fun b => by
        show (R1 b).read 30#5 = _; simp [R1, rd_write, hx30 b])
      (fun b i h1 h2 => by
        show (R1 b).read i = _
        have : i ≠ 8#5 := fun e => by rw [e] at h1; simp at h1
        simp [R1, rd_write, this]) (fun _ => rfl) (fun _ => rfl)
      (by show (R1 false).read 0#5 = (R1 true).read 0#5; simp [R1, rd_write, hx0])
      (by rw [ec]; rfl)
  · have zf : ConditionHolds .EQ ps1 = false := by
      show ps1.z = false; rw [z1]; exact decide_eq_false hcx
    refine cstep htl 0x2810 (.bCond .EQ 0x10#64) R1 0x1003814#64 (fun _ => ps1) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only; rw [zf]
        simp only [Bool.false_eq_true, if_false, show (0x1003810#64 : BitVec 64) + 4#64 = 0x1003814#64 by decide])
      (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
    intro h3
    -- cmp w8, #0x63
    let ps2 : PState := (AddWithCarry32 ((c.setWidth 64).setWidth 32) (~~~((0x63#12 : BitVec 12).setWidth 32)) true).2
    refine cstep htl 0x2814 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x063#12 false) R1 0x1003818#64
      (fun _ => ps2) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_cmp32 _ _ _ rfl]
        dsimp only
        rw [r8 b]
        rfl) (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
    intro h4
    have z2 : ps2.z = decide (c.toNat = 0x63) := by
      simp only [ps2]; rw [cmp32_z]
      exact decide_eq_decide.2 (zc 0x63#12)
    by_cases hcc : c.toNat = 0x63
    · -- `c`: b.ne not taken, then `b EVP_aead_chacha20_poly1305`
      have ec : c = 0x63#8 := BitVec.eq_of_toNat_eq hcc
      have nt : ConditionHolds .NE ps2 = false := by
        show (!ps2.z) = false; rw [z2, decide_eq_true hcc]; rfl
      refine cstep htl 0x2818 (.bCond .NE 0xc#64) R1 0x100381c#64 (fun _ => ps2) rfl (by decide)
        (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only; rw [nt]
          simp only [Bool.false_eq_true, if_false, show (0x1003818#64 : BitVec 64) + 4#64 = 0x100381c#64 by decide])
        (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
      intro h5
      refine cstep htl 0x281c (.b 0x260#64) R1 (aeadFnAddr .chacha) (fun _ => ps2) rfl (by decide)
        (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
        (fun b => by
          rw [exec_b]; dsimp only
          simp only [show (0x100381c#64 : BitVec 64) + 0x260#64 = aeadFnAddr .chacha by decide])
        (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
      intro h6
      refine tailFn .chacha _ h6 (fun _ => rfl) (fun b => by
          show (R1 b).read 30#5 = _; simp [R1, rd_write, hx30 b])
        (fun b i h1 h2 => by
          show (R1 b).read i = _
          have : i ≠ 8#5 := fun e => by rw [e] at h1; simp at h1
          simp [R1, rd_write, this]) (fun _ => rfl) (fun _ => rfl)
        (by show (R1 false).read 0#5 = (R1 true).read 0#5; simp [R1, rd_write, hx0])
        (by rw [ec]; rfl)
    · -- another letter: b.ne taken, `mov x0, xzr`, `ret`
      have nt : ConditionHolds .NE ps2 = true := by
        show (!ps2.z) = true; rw [z2, decide_eq_false hcc]; rfl
      refine cstep htl 0x2818 (.bCond .NE 0xc#64) R1 0x1003824#64 (fun _ => ps2) rfl (by decide)
        (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only; rw [nt]
          simp only [if_true, show (0x1003818#64 : BitVec 64) + 0xc#64 = 0x1003824#64 by decide])
        (fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi) ?_
      intro h5
      let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 0#64
      have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i :=
        fun i hi => pub_write (R := fun b => (T b).regs) pT 8#5 (c.setWidth 64) (by decide) i hi
      refine cstep htl 0x2824 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R2 0x1003828#64
        (fun _ => ps2) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
        (fun b => by
          rw [exec_movxzr _ _ rfl]; dsimp only
          simp only [show (0x1003824#64 : BitVec 64) + 4#64 = 0x1003828#64 by decide]
          rfl)
        (fun i hi => pub_write (R := R1) p1 0#5 0#64 (by decide) i hi) ?_
      intro h6
      have r30 : ∀ b, (R2 b).read 30#5 = 0x1002380#64 := fun b => by simp [R2, R1, rd_write, hx30 b]
      refine cstep htl 0x2828 (.ret (.gpr 30#5)) R2 0x1002380#64 (fun _ => ps2) rfl (by decide)
        (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
        (fun b => by
          rw [exec_ret]; dsimp only; rw [r30 b])
        (fun i hi => pub_write (R := R1) p1 0#5 0#64 (by decide) i hi) ?_
      intro h7
      have hval : aeadOfVal c = 0#64 := by
        unfold aeadOfVal aeadOf
        have n1 : c ≠ ascii 'c' := fun e => hcc (by rw [e]; rfl)
        have n2 : c ≠ ascii 'x' := fun e => hcx (by rw [e]; rfl)
        rw [if_neg n1, if_neg n2]
      refine h _ h7 (fun _ => rfl) (fun b i h1 h2 => ?_) (fun b => ?_) (fun b => ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩)
      · show (R2 b).read i = _
        have n8 : i ≠ 8#5 := fun e => by rw [e] at h1; simp at h1
        have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
        simp [R2, R1, rd_write, n8, n0]
      · show (R2 b).read 0#5 = _; rw [hval]; simp [R2, rd_write]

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

/-- Between the rounds: `CallInv` from the entry with the output trace rebased, the callee-saved
registers of the entry except `x24` and `x27`, the AEAD in `x24`, the loop index in its slot, and the
operating-system state of the entry up to its output trace. -/
structure QI (p : DrvArgs) (s : Bool → State) (a : Aead) (V : Bool → State) : Prop where
  inv : CallInv p (fun b => { s b with os := (V b).os }) V (slot p)
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
    (V b).regs.read i = (s b).regs.read i
  x24 : ∀ b, (V b).regs.read 24#5 = aeadAddr a
  slot : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  os : ∀ b, ∃ t, (V b).os = { (s b).os with trace := t }

theorem slot_not_scr (h48 : p.sp.toNat + 0x80 ≤ 2 ^ 64) (i : Nat) (hi : i < 8) :
    ¬ DrvScratch p (p.sp + 0x70#64 + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow
  have : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [this]; omega

/-- A round: `bl getter` at `o`, `bl write_u64` at `o + 4`, back at `o + 8` with `x0 = 1`. -/
theorem qround {s V : Bool → State} {a : Aead} (w : Fin 4)
    (hio : IoOk (kernelProgram k)) (hC : CtxOk (kernelProgram k) H E C)
    (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hd : ∀ b, DrvMem H E env p (s b)) (hq : QI p s a V)
    (o : Nat) (offg offw : BitVec 64)
    (hdec0 : decode (word o) = some (.bl offg)) (hdec1 : decode (word (o + 4)) = some (.bl offw))
    (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl0 : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hnl1 : BitVec.ofNat 64 (0x1001000 + (o + 4)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + 4)) ≠ mainEpilogue)
    (hg : BitVec.ofNat 64 (0x1001000 + o) + offg = aeadQueryAddr w)
    (hw : BitVec.ofNat 64 (0x1001000 + (o + 4)) + offw = 0x1003718#64)
    (hrs : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites (aeadQueryAddr w))
    (hne : BitVec.ofNat 64 (0x1001000 + o + 4) ≠ aeadQueryAddr w)
    (hpc : ∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx0 : ∀ b, (V b).regs.read 0#5 = aeadAddr a)
    (h : ∀ W : Bool → State, QI p s a W → (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + (o + 8))) →
      (∀ b, (W b).regs.read 0#5 = 1#64) → TReach k St W Q) :
    TReach k St V Q := by
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have h48 : p.sp.toNat + 0x80 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    simp only [mainFrameSize] at h48; omega
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hq.inv.low.1 i (by simpa [drvSec] using hi)
  let r1 := BitVec.ofNat 64 (0x1001000 + o + 4)
  -- bl getter
  refine bl_step htl o offg (aeadQueryAddr w) hdec0 (by omega) h4 hnl0 hg hq.inv.good hpc ?_
  have i1 : CallInv p (fun b => { s b with os := (V b).os })
      (fun b => blS r1 (aeadQueryAddr w) (V b)) (slot p) :=
    callInv_regs hq.inv (fun b => (V b).regs.write 30#5 r1) (aeadQueryAddr w)
      (fun i hi => by
        simp only [rd_write]; split
        · rfl
        · exact pV i hi)
  refine treach_leaf (hC.query a w) (fun _ _ _ hp => hp) hst i1 (fun _ => rfl) r1
    (fun b => by show ((V b).regs.write 30#5 r1).read 30#5 = r1; simp [rd_write]) hrs hne hal
    (leafArgs (secX0 p) p.stackLo) rfl
    (fun b => ⟨by show ((V b).regs.write 30#5 r1).read 0#5 = _; rw [cs_write30 0#5 (by decide)]; exact hx0 b,
      by simp [leafArgs, secX0, drvSec], by simp [leafArgs, secX0, drvSec]⟩)
    (by simp only [blS]; rw [cs_write30 0#5 (by decide), cs_write30 0#5 (by decide), hx0, hx0]) ?_
  intro U hU hpcU hcsU _ hpost hfrU
  have hosU : ∀ b, (U b).os = (V b).os := fun b => (hpost b).2.2.1
  have eU : (fun b => { s b with os := (V b).os }) = (fun b => { s b with os := (U b).os }) :=
    funext fun b => by rw [hosU b]
  rw [eU] at hU
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hU.low.1 i (by simpa [drvSec] using hi)
  let r2 := BitVec.ofNat 64 (0x1001000 + (o + 4) + 4)
  -- bl write_u64
  refine bl_step htl (o + 4) offw 0x1003718#64 hdec1 (by omega) (by omega) hnl1 hw hU.good
    (fun b => by rw [hpcU b]; show BitVec.ofNat 64 (0x1001000 + o + 4) = _; rw [Nat.add_assoc]) ?_
  have i2 : CallInv p (fun b => { s b with os := (U b).os })
      (fun b => blS r2 0x1003718#64 (U b)) (slot p) :=
    callInv_regs hU (fun b => (U b).regs.write 30#5 r2) 0x1003718#64 (fun i hi => by
        simp only [rd_write]; split
        · rfl
        · exact pU i hi)
  refine treach_write_u64' hio htl hst i2 (fun b a ha => hstk' b a ha) hlo hsp48 hal (fun b => ?_)
    (fun _ => rfl) r2 (fun b => by show ((U b).regs.write 30#5 r2).read 30#5 = r2; simp [rd_write]) ?_
  · -- standard output, from the entry
    obtain ⟨t, ht⟩ := hq.os b
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dOut, -⟩ := hd b
    show ∃ e, (U b).os.fs.fds 1#64 = some e ∧ _
    rw [hosU b, ht]; exact dOut
  intro W hW hpcW hcsW h0W hosW hfrW
  refine h W ⟨hW, fun b i h1 h2 h24 h27 => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ hpcW h0W
  · rw [hcsW b i h1 h2]; show (blS r2 _ (U b)).regs.read i = _
    simp only [blS]; rw [cs_write30 i h2, hcsU b i h1 h2]; simp only [blS]
    rw [cs_write30 i h2]; exact hq.cs b i h1 h2 h24 h27
  · rw [hcsW b 24#5 (by decide) (by decide)]; simp only [blS]; rw [cs_write30 24#5 (by decide),
      hcsU b 24#5 (by decide) (by decide)]; simp only [blS]; rw [cs_write30 24#5 (by decide)]
    exact hq.x24 b
  · have e1 : (W b).mem.read64 (p.sp + 0x70#64) = (U b).mem.read64 (p.sp + 0x70#64) :=
      read64_congr (P := fun a => ¬ DrvScratch p a) (fun a ha => ((hfrW b) a ha).2.2) _
        (fun i hi => slot_not_scr h48 i hi)
    have e2 : (U b).mem.read64 (p.sp + 0x70#64) = (V b).mem.read64 (p.sp + 0x70#64) :=
      read64_congr (P := fun _ => True) (fun a _ => ((hfrU b).2 a (fun h => h)).2.2) _ (fun _ _ => trivial)
    rw [e1, e2]; exact hq.slot b
  · obtain ⟨t, ht⟩ := hosW b
    obtain ⟨t', ht'⟩ := hq.os b
    refine ⟨t, ?_⟩
    rw [ht]; show { (U b).os with trace := t } = _; rw [hosU b, ht']
where
  hstk' (b : Bool) (a : BitVec 64) (ha : DrvScratch p a) : IsRw (s b).mem a ∧ ¬ InImage a :=
    (stack_facts (hd b)).1 a ha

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

/-- `ldrb wd, [x27, #j]`: the token's byte `j`. -/
theorem qldrb {s U : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (hU : CallInv p s U (slot p)) (hx27 : ∀ b, (U b).regs.read 27#5 = tokAddr p)
    (o : Nat) (d : BitVec 5) (j : Nat) (hj : j ≤ (tokStr p).length) (c : BitVec 8)
    (hc : (tokStr p ++ [0#8])[j]? = some c)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr 27#5) (BitVec.ofNat 64 j))))
    (hd : (d == 31#5) = false) (hd18 : d.toNat ≤ 18) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hpc : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : CallInv p s (fun b => { U b with regs := (U b).regs.write d (c.setWidth 64), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) (slot p) →
      TReach k St (fun b => { U b with regs := (U b).regs.write d (c.setWidth 64), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St U Q := by
  have hcs := fun b => tok_at he (rOk_slot (tokEntry_drvMem he false)) hU b
  have hrd : ∀ b, (U b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = c := fun b => by
    have := cstr_byte (hcs b) j hj
    rw [hc] at this
    exact (Option.some.inj this).symm
  refine tstepLdr _ o .W32 .B8 d (.Offset (.gpr 27#5) (BitVec.ofNat 64 j)) (tokAddr p + BitVec.ofNat 64 j)
    (fun _ => c.setWidth 64) hdec rfl ho h4 hd hU.good hpc
    (fun b => not_stop htl (hU.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (h ?_)
  · simp only [evalAddrMode, CpuState.readReg64, show ((27#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false, hx27 b]
  · exact canRead_of 1 _ (fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using (hcs b).2.2.2 j hj)
  · simp only [ldVal, Mem.readSized, hrd b]
    apply BitVec.eq_of_toNat_eq
    have := c.isLt
    simp [BitVec.toNat_setWidth]
  · exact callInv_regs hU (fun b => (U b).regs.write d (c.setWidth 64)) _ (fun i hi => by
      have : i ≠ d := fun e => hi (e ▸ hd18)
      simp only [rd_write, this, if_false]
      exact hU.low.1 i (by simpa [drvSec] using hi))

/-- Between rounds: `cbz w0, exit(2)` (not taken: `x0 = 1`) and `mov x0, x24`. -/
theorem qmid {s V : Bool → State} {a : Aead} (htl : TokLike St) (hq : QI p s a V) (o : Nat)
    (offc : BitVec 64)
    (hdec0 : decode (word o) = some (.cbz .W32 false (.gpr 0#5) offc))
    (hdec1 : decode (word (o + 4)) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0))
    (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl0 : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hnl1 : BitVec.ofNat 64 (0x1001000 + (o + 4)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + 4)) ≠ mainEpilogue)
    (hpc : ∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + o)) (hx0 : ∀ b, (V b).regs.read 0#5 = 1#64)
    (h : ∀ W : Bool → State, QI p s a W → (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + (o + 8))) →
      (∀ b, (W b).regs.read 0#5 = aeadAddr a) → TReach k St W Q) :
    TReach k St V Q := by
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hq.inv.low.1 i (by simpa [drvSec] using hi)
  refine cstep htl o (.cbz .W32 false (.gpr 0#5) offc) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) (fun b => (V b).pstate) hdec0 (by omega) h4 (by simp) rfl
    (fun _ _ => rfl) hnl0 hq.inv hpc
    (fun b => by
      rw [exec_cbz32, w32_zero _ _ _ (hx0 b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false, hpc b]
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]) pV ?_
  intro h1
  let R1 : Bool → RegFile := fun b => (V b).regs.write 0#5 (aeadAddr a)
  refine cstep htl (o + 4) (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) (fun b => (V b).pstate) hdec1 (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) hnl1 h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      dsimp only
      rw [hq.x24 b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc])
    (fun i hi => by
      simp only [R1, rd_write]; split
      · rfl
      · exact pV i hi) ?_
  intro h2
  refine h _ ⟨h2, fun b i h1 h2 h24 h27 => ?_, fun b => ?_, fun b => hq.slot b, fun b => hq.os b⟩
    (fun _ => rfl) (fun b => by show (R1 b).read 0#5 = _; simp [R1, rd_write])
  · show (R1 b).read i = _
    have : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    simp only [R1, rd_write, this, if_false]; exact hq.cs b i h1 h2 h24 h27
  · show (R1 b).read 24#5 = _; simp only [R1, rd_write, show (24#5 : BitVec 5) ≠ 0#5 by decide,
      if_false]; exact hq.x24 b

/-- The last test, `cbnz w0` to the loop's tail (`0x1001c24`), and the next token. -/
theorem qend {s W : Bool → State} {a : Aead} {c : BitVec 8}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) (he : TokEntry H E C env p s) (hq : QI p s a W)
    (hpc : ∀ b, (W b).pc = 0x10023c8#64) (hx0 : ∀ b, (W b).regs.read 0#5 = 1#64)
    (htok : tokStr p = litQuery ++ [c]) (ha : aeadOf c = some a) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have pW : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hq.inv.low.1 i (by simpa [drvSec] using hi)
  refine cstep htl 0x13c8 (.cbz .W32 true (.gpr 0#5) 0xfffffffffffff85c#64) (fun b => (W b).regs)
    0x1001c24#64 (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hq.inv (fun b => by rw [hpc b] <;> rfl)
    (fun b => by
      rw [exec_cbnz32, w32_zero _ _ _ (hx0 b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false, hpc b, show (0x10023c8#64 : BitVec 64) + 0xfffffffffffff85c#64 = 0x1001c24#64 by decide])
    pW ?_
  intro hF
  -- what the token's memory and operating-system changes keep
  have hby : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (W b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hq.inv.fr b a (fun h => ha (h.elim Or.inr (fun hs => Or.inl (slot_mainFrame h48 hs))))).2.2
  have hpv : ∀ b a, (W b).mem.perm a = (s b).mem.perm a ∧ (W b).mem.vmMeta a = (s b).mem.vmMeta a :=
    fun b a => hq.inv.pv b a
  refine next_tail hH hE hC he { p with i := p.i + 1 } rfl hF.good hF.il (fun _ => rfl) hF.low
    (fun b i h1 h2 h24 h27 => hq.cs b i h1 h2 h24 h27) (fun b => hq.slot b) (fun b => ?_)
    (fun b => ?_) (fun b st hst => ?_)
  · -- `argc` in `main`'s frame
    rw [← (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => (hq.inv.fr b _ ?_).2.2
    have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      simp only [mainFrameSize] at h48; omega
    rintro (hs | hs)
    · unfold DrvScratch stackBelow at hs; rw [e] at hs; omega
    · unfold slot InRange at hs
      rw [e] at hs
      have : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; simp only [mainFrameSize] at h48; omega
      rw [this] at hs; omega
  · obtain ⟨t, ht⟩ := hq.os b
    refine ⟨⟨memFrame_mono (hq.inv.fr b) (fun a ha => ?_), hq.inv.tp b, by rw [ht], by rw [ht],
      by rw [ht], fun fd _ _ => by rw [ht], by rw [ht], by rw [ht], by rw [ht], by rw [ht]⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
    · rcases ha with ha | ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 ha))))
    · show (W b).dit = (s b).dit
      rw [(hq.inv.good b).2.2, (tokEntry_drvAt he b).2.1]
    · exact drvMem_trace hH hE (hd b) (hq.inv.good b).2.1 ((hq.inv.sp b).trans (hd b).2.1.symm)
        (hpv b) (hby b) ⟨t, ht⟩ (hq.inv.tp b)
  · refine ⟨st, none, ?_, ?_⟩
    · unfold tokStep
      rw [parse_query (t0 := p.tok) htok ha]
      rfl
    · refine drvRep_mem (s := W b) (p := p) hC ?_ (drvRep_frame hH hC (hd b) (hpv b) (hby b) hst)
      rfl

/-- The four rounds from `0x1002390` (the AEAD in `x0` and `x24`) to the next token. -/
theorem qrounds {s V : Bool → State} {a : Aead} {c : BitVec 8}
    (hio : IoOk (kernelProgram k)) (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) (he : TokEntry H E C env p s) (hq : QI p s a V)
    (hpc : ∀ b, (V b).pc = 0x1002390#64) (hx0 : ∀ b, (V b).regs.read 0#5 = aeadAddr a)
    (htok : tokStr p = litQuery ++ [c]) (ha : aeadOf c = some a) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  refine qround 0 hio hC htl hst hd hq 0x1390 0x2db8#64 0x1384#64 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun b => by rw [hpc b] <;> rfl) hx0 ?_
  intro W1 hq1 hpc1 h01
  refine qmid htl hq1 0x1398 0x5d4#64 rfl rfl (by decide) (by decide) (by decide) (by decide) hpc1 h01 ?_
  intro W2 hq2 hpc2 h02
  refine qround 1 hio hC htl hst hd hq2 0x13a0 0x2db0#64 0x1374#64 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc2 h02 ?_
  intro W3 hq3 hpc3 h03
  refine qmid htl hq3 0x13a8 0x5c4#64 rfl rfl (by decide) (by decide) (by decide) (by decide) hpc3 h03 ?_
  intro W4 hq4 hpc4 h04
  refine qround 2 hio hC htl hst hd hq4 0x13b0 0x2da8#64 0x1364#64 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc4 h04 ?_
  intro W5 hq5 hpc5 h05
  refine qmid htl hq5 0x13b8 0x5b4#64 rfl rfl (by decide) (by decide) (by decide) (by decide) hpc5 h05 ?_
  intro W6 hq6 hpc6 h06
  refine qround 3 hio hC htl hst hd hq6 0x13c0 0x2da0#64 0x1354#64 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc6 h06 ?_
  intro W7 hq7 hpc7 h07
  exact qend hH hE hC he hq7 (fun b => by rw [hpc7 b]) h07 htok ha

/-- A malformed token: from a state at `0x1002948` with `CallInv` from the entry and the
callee-saved registers of `V`. -/
theorem qmal {s V U : Bool → State} {pc : BitVec 64}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E) (he : TokEntry H E C env p s)
    (hV : DAt p s (slot p) pc V) (hU : CallInv p s U (slot p)) (hpc : ∀ b, (U b).pc = 0x1002948#64)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (V b).regs.read i) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) :=
  malformed hH hE he (dAt_of hV hU hpc hcs)

/-- **`query:`**, given the loop index in its slot (`p.sp + 0x70`), which `Q810D.CmdX` does not carry. -/
theorem cmd_query_slot {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    (V : Bool → State) (hV : DAt p s (slot p) 0x1002374#64 V)
    (hslot : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hM : Pre p 6 litQuery) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  obtain ⟨-, -, -, hal⟩ := stack_facts (hd false)
  obtain ⟨r, hr⟩ := tokStr_query hM
  have hnz := tokStr_nz p
  have hlen : (tokStr p).length = 6 + r.length := by rw [hr]; simp [litQuery]; omega
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.inv.low.1 i (by simpa [drvSec] using hi)
  -- the token's byte 6
  let c6 : BitVec 8 := (r ++ [0#8]).headD 0#8
  have hc6 : (tokStr p ++ [0#8])[6]? = some c6 := by
    rw [hr]; cases r <;> rfl
  refine qldrb he htl hV.inv hV.x27 0x1374 0#5 6 (by omega) c6 hc6 rfl rfl (by decide) (by decide)
    (by decide) (by decide) (fun b => by rw [hV.pc b] <;> rfl) ?_
  intro hA
  have rA : ∀ b (i : BitVec 5), 19 ≤ i.toNat → ((V b).regs.write 0#5 (c6.setWidth 64)).read i = (V b).regs.read i :=
    fun b i h1 => by
      have : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
      simp only [rd_write, this, if_false]
  have pA : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 →
      ((V false).regs.write 0#5 (c6.setWidth 64)).read i = ((V true).regs.write 0#5 (c6.setWidth 64)).read i :=
    fun i hi => by rw [rA false i (by omega), rA true i (by omega)]; exact pV i hi
  cases r with
  | nil =>
    -- `query:` with no letter: `cbz w0` to the malformed exit
    have e6 : c6 = 0#8 := rfl
    refine cstep htl 0x1378 (.cbz .W32 false (.gpr 0#5) 0x5d0#64) (fun b => (V b).regs.write 0#5 (c6.setWidth 64))
      0x1002948#64 (fun b => (V b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (by decide) hA (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ (c6.setWidth 64) (by simp [rd_write]) rfl]
        dsimp only
        rw [e6]
        simp only [show ((BitVec.setWidth 64 (0#8 : BitVec 8)).setWidth 32 == 0#32) = true by decide, if_true,
          show BitVec.ofNat 64 (0x1001000 + 0x1374) + 4#64 + 0x5d0#64 = 0x1002948#64 by decide]) pA ?_
    intro hB
    exact qmal hH hE he hV hB (fun _ => rfl) (fun b i h1 _ => rA b i h1)
  | cons c r' =>
    have hc0 : c ≠ 0#8 := hnz c (by rw [hr]; simp)
    have e6 : c6 = c := rfl
    -- `cbz w0` falls through
    refine cstep htl 0x1378 (.cbz .W32 false (.gpr 0#5) 0x5d0#64) (fun b => (V b).regs.write 0#5 (c6.setWidth 64))
      0x100237c#64 (fun b => (V b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (by decide) hA (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ (c6.setWidth 64) (by simp [rd_write]) rfl]
        dsimp only
        have : ((c6.setWidth 64).setWidth 32 == 0#32) = false :=
          beq_eq_false_iff_ne.2 (fun h => hc0 ((setWidth8_32 c).1 (e6 ▸ h)))
        simp only [this, Bool.false_eq_true, if_false,
          show BitVec.ofNat 64 (0x1001000 + 0x1374) + 4#64 + 4#64 = 0x100237c#64 by decide]) pA ?_
    intro hB
    -- bl aead_of
    refine bl_step htl 0x137c 0x148c#64 0x1003808#64 rfl (by decide) (by decide) (by decide) (by decide)
      hB.good (fun _ => rfl) ?_
    let R2 : Bool → RegFile := fun b => ((V b).regs.write 0#5 (c6.setWidth 64)).write 30#5 0x1002380#64
    have pR2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
      simp only [R2, rd_write]; split
      · rfl
      · exact pA i hi
    have hC2 : CallInv p s (fun b => blS (BitVec.ofNat 64 (0x1001000 + 0x137c + 4)) 0x1003808#64
        { V b with regs := (V b).regs.write 0#5 (c6.setWidth 64), pc := 0x100237c#64, pstate := (V b).pstate }) (slot p) :=
      callInv_regs hB R2 0x1003808#64 pR2
    refine treach_aeadOf hC htl hst hC2 hal (fun _ => rfl) c
      (fun b => by show (R2 b).read 0#5 = _; simp [R2, rd_write, e6])
      (fun b => by show (R2 b).read 30#5 = _; simp [R2, rd_write]) ?_
    intro U hU hpcU hcsU hx0U hfrU
    have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (V b).regs.read i :=
      fun b i h1 h2 => by
        rw [hcsU b i h1 h2]; show (R2 b).read i = _
        have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
        have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
        simp only [R2, rd_write, n30, n0, if_false]
    have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
      fun i hi => hU.low.1 i (by simpa [drvSec] using hi)
    cases hac : aeadOf c with
    | none =>
      -- `aead_of` returned `NULL`: `cbz x0` to the malformed exit
      have hv : ∀ b, (U b).regs.read 0#5 = 0#64 := fun b => by
        rw [hx0U b]; unfold aeadOfVal; rw [hac]
      refine cstep htl 0x1380 (.cbz .W64 false (.gpr 0#5) 0x5c8#64) (fun b => (U b).regs)
        0x1002948#64 (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
        (by decide) hU (fun b => by rw [hpcU b] <;> rfl)
        (fun b => by
          rw [exec_cbz64 _ _ _ rfl, hv b, hpcU b]
          simp only [if_true, show (0x1002380#64 : BitVec 64) + 0x5c8#64 = 0x1002948#64 by decide]) pU ?_
      intro hD
      exact qmal hH hE he hV hD (fun _ => rfl) csU
    | some a =>
      have hv : ∀ b, (U b).regs.read 0#5 = aeadAddr a := fun b => by
        rw [hx0U b]; unfold aeadOfVal; rw [hac]
      have hna : aeadAddr a ≠ 0#64 := by cases a <;> decide
      refine cstep htl 0x1380 (.cbz .W64 false (.gpr 0#5) 0x5c8#64) (fun b => (U b).regs)
        0x1002384#64 (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
        (by decide) hU (fun b => by rw [hpcU b] <;> rfl)
        (fun b => by
          rw [exec_cbz64 _ _ _ rfl, hv b, hpcU b]
          simp only [hna, if_false, show (0x1002380#64 : BitVec 64) + 4#64 = 0x1002384#64 by decide]) pU ?_
      intro hD
      -- the token's byte 7
      let c7 : BitVec 8 := (r' ++ [0#8]).headD 0#8
      have hc7 : (tokStr p ++ [0#8])[7]? = some c7 := by
        rw [hr]; cases r' <;> rfl
      refine qldrb he htl hD (fun b => by rw [csU b 27#5 (by decide) (by decide)]; exact hV.x27 b)
        0x1384 8#5 7 (by rw [hlen, List.length_cons]; omega) c7 hc7 rfl rfl (by decide) (by decide) (by decide) (by decide)
        (fun _ => rfl) ?_
      intro hE7
      have rE : ∀ b (i : BitVec 5), 19 ≤ i.toNat → ((U b).regs.write 8#5 (c7.setWidth 64)).read i = (U b).regs.read i :=
        fun b i h1 => by
          have : i ≠ 8#5 := fun e => by rw [e] at h1; simp at h1
          simp only [rd_write, this, if_false]
      have pE : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 →
          ((U false).regs.write 8#5 (c7.setWidth 64)).read i = ((U true).regs.write 8#5 (c7.setWidth 64)).read i :=
        fun i hi => by rw [rE false i (by omega), rE true i (by omega)]; exact pU i hi
      cases r' with
      | cons c' r'' =>
        -- a longer token: `cbnz w8` to the malformed exit
        have hc' : c' ≠ 0#8 := hnz c' (by rw [hr]; simp)
        have e7 : c7 = c' := rfl
        refine cstep htl 0x1388 (.cbz .W32 true (.gpr 8#5) 0x5c0#64) (fun b => (U b).regs.write 8#5 (c7.setWidth 64))
          0x1002948#64 (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
          (by decide) hE7 (fun _ => rfl)
          (fun b => by
            rw [exec_cbnz32, w32_zero _ _ (c7.setWidth 64) (by simp [rd_write]) rfl]
            dsimp only
            have : ((c7.setWidth 64).setWidth 32 == 0#32) = false :=
              beq_eq_false_iff_ne.2 (fun h => hc' ((setWidth8_32 c').1 (e7 ▸ h)))
            simp only [this, Bool.false_eq_true, if_false,
              show BitVec.ofNat 64 (0x1001000 + 0x1384) + 4#64 + 0x5c0#64 = 0x1002948#64 by decide]) pE ?_
        intro hF
        exact qmal hH hE he hV hF (fun _ => rfl) (fun b i h1 h2 => (rE b i h1).trans (csU b i h1 h2))
      | nil =>
        have e7 : c7 = 0#8 := rfl
        refine cstep htl 0x1388 (.cbz .W32 true (.gpr 8#5) 0x5c0#64) (fun b => (U b).regs.write 8#5 (c7.setWidth 64))
          0x100238c#64 (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
          (by decide) hE7 (fun _ => rfl)
          (fun b => by
            rw [exec_cbnz32, w32_zero _ _ (c7.setWidth 64) (by simp [rd_write]) rfl]
            dsimp only
            rw [e7]
            simp only [show ((BitVec.setWidth 64 (0#8 : BitVec 8)).setWidth 32 == 0#32) = true by decide, if_true,
              show BitVec.ofNat 64 (0x1001000 + 0x1384) + 4#64 + 4#64 = 0x100238c#64 by decide]) pE ?_
        intro hF
        -- mov x24, x0
        let R4 : Bool → RegFile := fun b => ((U b).regs.write 8#5 (c7.setWidth 64)).write 24#5 (aeadAddr a)
        refine cstep htl 0x138c (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) R4
          0x1002390#64 (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
          (by decide) hF (fun _ => rfl)
          (fun b => by
            rw [exec_movx _ _ _ rfl rfl]
            dsimp only
            have : ((U b).regs.write 8#5 (c7.setWidth 64)).read 0#5 = aeadAddr a := by
              simp only [rd_write, show (0#5 : BitVec 5) ≠ 8#5 by decide, if_false]; exact hv b
            rw [this]
            simp only [show (0x100238c#64 : BitVec 64) + 4#64 = 0x1002390#64 by decide]
            rfl)
          (fun i hi => by
            simp only [R4, rd_write]; split
            · rfl
            · exact pE i hi) ?_
        intro hG
        -- the rounds
        have hosG : ∀ b, (U b).os = (s b).os := fun b => hU.os b
        have eG : (fun b => { s b with os := (U b).os }) = s := funext fun b => by rw [hosG b]
        refine qrounds hio hH hE hC he ⟨by rw [show (fun b => { s b with os := ({ U b with regs := R4 b, pc := 0x1002390#64, pstate := (U b).pstate } : State).os }) = s from eG]; exact hG,
            fun b i h1 h2 h24 h27 => ?_, fun b => ?_, fun b => ?_, fun b => ⟨(s b).os.trace, ?_⟩⟩
          (fun _ => rfl) (fun b => ?_) (by rw [hr]) hac
        · show (R4 b).read i = _
          have n8 : i ≠ 8#5 := fun e => by rw [e] at h1; simp at h1
          simp only [R4, rd_write, h24, n8, if_false]
          rw [csU b i h1 h2]; exact hV.cs b i h1 h2 h27
        · show (R4 b).read 24#5 = _; simp [R4, rd_write]
        · -- the slot: `aead_of` and the steps keep memory
          show (U b).mem.read64 _ = _
          rw [← hslot b]
          exact read64_congr (P := fun _ => True) (fun a _ => ((hfrU b).1 a (fun h => h)).2.2) _
            (fun _ _ => trivial)
        · show (U b).os = _; rw [hosG b]
        · show (U b).regs.read 0#5 = _; exact hv b

end Q788

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788

theorem ChachaPolyCt.DrvTok.cmd_query_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry HInv EInv CInv env p s →
          Q810D.CmdSX k HInv EInv CInv env p s 0x1002374#64 (Pre p 6 litQuery) :=
  fun k hk _ _ _ _ hE _ hC _ _ _ he V hV hslot hM =>
    cmd_query_slot (ChachaPolyCt.ioOk k hk) ‹_› hE hC he V hV hslot hM

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

/-- `cmd_query_v3` from the first-form proof with the goal `TokGoalX` (`Q810D.cmdS_v2_of_X`). -/
theorem ChachaPolyCt.DrvTok.cmd_query_v2_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          CmdS_v2 k HInv EInv CInv env p s 0x1002374#64 (Pre p 6 litQuery) :=
  fun k hk H E C hH hE hO hC env p s he =>
    Q810D.cmdS_v2_of_X he (ChachaPolyCt.DrvTok.cmd_query_dev k hk H E C hH hE hO hC env p s (Q810D.toV1 he))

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
          CmdS_v2 k HInv EInv CInv env p s 0x1002374#64 (Pre p 6 litQuery) := by
  apply ChachaPolyCt.DrvTok.cmd_query_v2_dev <;> assumption

end
