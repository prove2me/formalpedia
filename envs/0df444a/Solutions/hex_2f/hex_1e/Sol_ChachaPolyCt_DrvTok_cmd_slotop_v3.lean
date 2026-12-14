-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_slotop_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:15:06.442025+00:00
-- url     : https://prove2.me/submissions/3200af7d-2cc3-4e5e-9274-3e23e5be68d0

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

/-- `Cmd` with the goal `TokGoalX`. -/
def CmdX (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V → M →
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

theorem cmd_v2_of_X {k : State → State} {s : Bool → State} {T : BitVec 64} {M : Prop}
    (he : TokEntry_v2 H E C env p s) (h : CmdX k H E C env p s T M) : Cmd_v2 k H E C env p s T M :=
  fun V hV hM => treach_mono' (h V hV hM) (fun _ hq => goal_v2_of_X he hq)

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

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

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



theorem rwN_write64 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 64)
    (h : RwN m x n) : RwN (m.write64 a v) x n := by
  unfold Mem.write64
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _
    (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))))))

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

/-- The state after an 8-byte store. -/
def stS (ea v pc : BitVec 64) (s : State) : State := { s with mem := s.mem.write64 ea v, pc := pc }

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

/-- An `ApiArgs` with the given secrets (the leaf calls read only `sec`). -/
def leafArgs (S : Secrets) (lo : BitVec 64) : ApiArgs :=
  { sec := S, L := [], R := 0, b := 0, n := 0, t := 0, O := [], Q := [], q := 0#64, ae := .chacha,
    tagLen := 0, zeroed := false, key := (0#64, 0), nonce := (0#64, 0), ad := (0#64, 0),
    inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0), extra := (0#64, 0), cell := 0#64,
    cell2 := 0#64, iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := 0, k2 := 0,
    ok := false, idx := 0, stackLo := lo }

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

/-- The next-token tail. -/
theorem next_tail' {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (p' : DrvArgs) (hi' : p'.i = p.i + 1)
    {W : Bool → State} (hg : Good W) (hil : ∀ b, ImageLoaded (W b))
    (hpc : ∀ b, (W b).pc = 0x1001c24#64)
    (hlow : LowEq (drvSec p' false) (W false) (W true))
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      i ≠ 19#5 → i ≠ 23#5 → i ≠ 28#5 → (W b).regs.read i = (s b).regs.read i)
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
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h29, BitVec.add_assoc]; rfl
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
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.1
      · show (R3 b).read 21#5 = _
        rw [rhi b 21#5 (by decide) (by decide), hcs b 21#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.1
      · show (R3 b).read 22#5 = _
        rw [rhi b 22#5 (by decide) (by decide), hcs b 22#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.1
      · show (R3 b).read 24#5 = _
        rw [r24 b, hi']; simp only [i1]; rw [BitVec.ofNat_add]
      · show (R3 b).read 25#5 = _
        rw [rhi b 25#5 (by decide) (by decide), hcs b 25#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e1]; exact d.2.2.2.2.2.2.1
      · show (R3 b).read 26#5 = _
        rw [rhi b 26#5 (by decide) (by decide), hcs b 26#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.2.2.2.1
      · show (R3 b).read 29#5 = _
        rw [rhi b 29#5 (by decide) (by decide), hcs b 29#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e4]; exact d.2.2.2.2.2.2.2.2.1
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

theorem read8_write8_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 8) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write8 a v).read8 x = (m'.write8 a v).read8 x := by
  simp only [read8_write8, h]

/-- A memory update of both runs that keeps `CallInv`. -/
theorem callInv_mem {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (m' : Bool → Memory) (pc' : BitVec 64)
    (hcode : ∀ b, Code (m' b))
    (hpv : ∀ b x, (m' b).perm x = (S b).mem.perm x ∧ (m' b).vmMeta x = (S b).mem.vmMeta x)
    (hoff : ∀ b x, ¬ R x → (m' b).read8 x = (S b).mem.read8 x)
    (hni : ∀ x, R x → ¬ InImage x)
    (hRrw : ∀ b x, R x → (S b).mem.perm x = some Perm.rw)
    (hlow : ∀ x, ¬ (drvSec p false).mem x → (m' false).read8 x = (m' true).read8 x) :
    CallInv p s₀ (fun b => { S b with mem := m' b, pc := pc' }) R := by
  have img : ∀ b x, InImage x → (m' b).read8 x = (S b).mem.read8 x := fun b x hx =>
    hoff b x (fun h => hni x h hx)
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨hcode b, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hoff b _ (fun hR => ?_)]
        · exact a3
        · have hrw := hRrw b _ hR
          rw [a1] at hrw
          have hp : r.perm = Perm.rw := Option.some.inj hrw
          rw [hp] at hf; revert hf; decide
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [img b _ hin]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [img b _ hin]; exact e3 a ha
  · obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (hoff b x (fun h => hx (Or.inr h))).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      hlow, l8, rfl, l10, l11, l12, l13, l14, l15⟩

/-- An 8-bit store of the same value in both runs, its byte `R`, keeps `CallInv`. -/
theorem callInv_store8 {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea : BitVec 64) (v : BitVec 8) (pc' : BitVec 64)
    (hw : ∀ b, IsRw (S b).mem ea) (hR : ∀ x, R x ↔ x = ea) (hni : ∀ x, R x → ¬ InImage x) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write8 ea v, pc := pc' }) R := by
  refine callInv_mem hinv _ pc' (fun b => code_write8 v (hinv.good b).1 (hw b))
    (fun b x => write8_pv v (hw b) x) (fun b x hx => ?_) hni (fun b x hx => ?_)
    (fun x hx => read8_write8_congr ea v x (hinv.low.2.2.2.2.2.2.1 x hx))
  · rw [read8_write8, if_neg (fun e => hx ((hR x).2 e))]
  · rw [(hR x).1 hx]; exact (hw b).1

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

/-- The local buffer at `sp + 0x98`. -/
def bufAt (p : DrvArgs) : BitVec 64 := p.sp + 0x98#64

theorem bufAt_toNat {p : DrvArgs} (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) :
    (bufAt p).toNat = p.sp.toNat + 0x98 := by
  unfold bufAt; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem bufAt_off_toNat {p : DrvArgs} (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (i : Nat) (hi : i < 8) :
    (bufAt p + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x98 + i := by
  rw [BitVec.toNat_add, bufAt_toNat h48]; simp only [BitVec.toNat_ofNat]; omega

theorem bufAt_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (i : Nat) (hi : i < 8) :
    MainFrame p (bufAt p + BitVec.ofNat 64 i) := by
  unfold MainFrame InRange mainFrameSize; rw [bufAt_off_toNat h48 i hi]; omega

theorem bufAt_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (i : Nat) (hi : i < 8) :
    MainLocals p (bufAt p + BitVec.ofNat 64 i) := by
  unfold MainLocals InRange mainLocalsSize; rw [bufAt_off_toNat h48 i hi]; omega

/-- `bl write` with `x0 = 1`, `x1 = sp + 0x98`, `x2 = n ≤ 8` from `main`, `x30 = r`. -/
theorem wm_call {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hW : CallInv p s₀ T R)
    (hmf : ∀ b a, MainFrame p a → IsRw (s₀ b).mem a)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (T b))
    (hpc : ∀ b, (T b).pc = writeAddr) (n : Nat) (hn : n ≤ 8)
    (h0 : ∀ b, (T b).regs.read 0#5 = 1#64) (h1 : ∀ b, (T b).regs.read 1#5 = bufAt p)
    (h2 : ∀ b, (T b).regs.read 2#5 = BitVec.ofNat 64 n)
    (r : BitVec 64) (h30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites writeAddr)
    (hrne : r ≠ writeAddr)
    (h : ∀ U : Bool → State, CallInv p (fun b => { s₀ b with os := (U b).os }) U R →
      (∀ b, (U b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 n) →
      (∀ b, ∃ t, (U b).os = { (T b).os with trace := t }) →
      (∀ b, MemFrame (DrvScratch p) (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hB := bufAt_toNat h48
  let pp : PlainArgs IoArgs := ⟨secArgs p, p.stackLo, ⟨bufAt p, n, 0⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hW.sp b]; simp only [drvStackNeed] at hlo; omega, by rw [hW.sp b]; omega,
      fun x hx => ?_⟩
    rw [hW.sp b] at hx
    obtain ⟨hrw, hni⟩ := hstk b x hx
    exact ⟨isRw_of_pv (hW.pv b x).1 (hW.pv b x).2 hrw, hni⟩
  have hbuf : ∀ b, RwN (T b).mem (bufAt p) n := fun b i hi =>
    isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hmf b _ (bufAt_mainFrame h48 i (by omega)))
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
    refine ⟨hW.envok b, (hW.good b).2.2, by rw [hW.sp b]; exact hal,
      by show (T b).regs.read 30#5 ∈ _; rw [h30 b]; exact hrs,
      ⟨hargs b, by simp [writeShape], by simp [writeShape], by simp [writeShape],
        fun i hi hs => hs.2 (bitvec5_cases i (by simpa [writeShape] using hi)),
        by simp [pp, secArgs, drvSec], ?_, ?_, by simp [writeShape], ?_, by simp [writeShape], hsk b⟩,
      hout b, ?_, ?_⟩
    · intro x hx
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      refine ⟨show n < 2 ^ 64 by omega, ?_⟩
      show (bufAt p).toNat + n ≤ 2 ^ 64
      rw [hB]; omega
    · intro x hx a ha
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, a2⟩ := ha
      have a1 : (bufAt p).toNat ≤ a.toNat := a1
      have a2 : a.toNat < (bufAt p).toNat + n := a2
      have : a = bufAt p + BitVec.ofNat 64 (a.toNat - (bufAt p).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
        have := a.isLt
        rw [hB] at a1 a2
        omega
      have hrw := hbuf b (a.toNat - (bufAt p).toNat) (by omega)
      rw [← this] at hrw
      exact ⟨⟨_, hrw.1, rfl⟩, hrw.2⟩
    · intro x hx a ha hsb
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, -⟩ := ha
      have a1' : (bufAt p).toNat ≤ a.toNat := a1
      unfold stackBelow at hsb
      rw [hW.sp b] at hsb
      rw [hB] at a1'
      omega
    · show (T b).mem.canRead (bufAt p) (min n maxRwCount) = true
      rw [show min n maxRwCount = n by simp only [maxRwCount]; omega]
      exact canRead_rw (hbuf b)
    · show (bufAt p).toNat + n ≤ 2 ^ 48
      rw [hB]; omega
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]
      · rw [h2, h2]) hW.low
  refine treach_call (Q := Q) hio.write pp hpc (fun b => (hW.good b).2.1) hW.il
    (fun b hc => ?_) hpre hlow (fun b => by rw [hW.sp b]; exact hst b) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, h30 b] at hc
      exact hrne hc.symm
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hW.good b).2.1] at hc <;> cases hc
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
      · right; unfold DrvScratch; rw [← hW.sp false]; exact h
  have hlowU' := lowEq_mono hsub hlowU
  have fU : ∀ b, MemFrame (DrvScratch p) (T b) (U b) := fun b =>
    memFrame_mono (hpost b).2.2.1.2.1 fun x hx => by
      rcases hx with hx | hx
      · exact hx.elim
      · unfold DrvScratch; rw [← hW.sp b]; exact hx
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil,
      fun b => ((hpost b).2.2.1.1.2.2.1).trans (hW.sp b),
      fun b => envOk_of_kept (hW.envok b) (hpost b).1, fun b => ?_, fun b x => ?_, fun _ => rfl,
      fun b => ?_, hlowU'⟩
    (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2) (fun b => ?_)
    (fun b => ⟨_, (hpost b).2.2.2.2⟩) fU
  · rw [(hpost b).2.1]; exact (hW.good b).2.2
  · have := memFrame_trans (hW.fr b) (fU b)
    refine memFrame_mono this fun x hx => ?_
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr hx
    · exact Or.inl hx
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hW.pv b x).1, v1.trans (hW.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hW.tp b
  · exact (hpost b).2.2.1.1.2.1.trans (h30 b)
  · refine (hpost b).2.2.2.1.trans ?_
    show BitVec.ofNat 64 (min n maxRwCount) = _
    rw [show min n maxRwCount = n by simp only [maxRwCount]; omega]

/-- A `pc` in the window `[0x1002500, 0x1002700)` is neither the loop head nor the epilogue. -/
theorem pc_ok (j : Nat) (h : 0x1500 ≤ j ∧ j < 0x1700) :
    BitVec.ofNat 64 (0x1001000 + j) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + j) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp only [loopHead, mainEpilogue, BitVec.toNat_ofNat] at this <;> omega

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

theorem gt_small (n : Nat) (h0 : 0 < n) (hn : n ≤ 8) :
    ConditionHolds .GT (cmp64 (BitVec.ofNat 64 n) 0#64) = true := by
  have : ∀ m, m < 9 → 0 < m → ConditionHolds .GT (cmp64 (BitVec.ofNat 64 m) 0#64) = true := by
    decide
  exact this n (by omega) h0

/-- The inline `write_all(sp + 0x98, n)` loop of `main` at offset `o` (`cbz x25, E; mov w0, #1;
mov x1, x24; mov x2, x25; bl write; cmp x0, #0; add x24, x24, x0; sub x25, x25, x0; b.gt o`), with
`x24 = sp + 0x98` and `x25 = n`, `0 < n ≤ 8`: one `write` of all `n` bytes, then the exit to `E`. -/
theorem wloop {p : DrvArgs} {s₀ X : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St)
    (hW : CallInv p s₀ X R)
    (hmf : ∀ b a, MainFrame p a → IsRw (s₀ b).mem a)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (X b))
    (o : Nat) (hwin : 0x1500 ≤ o ∧ o + 36 ≤ 0x1700) (h4 : o % 4 = 0) (offc offw E : BitVec 64)
    (d0 : decode (word o) = some (.cbz .W64 false (.gpr 25#5) offc))
    (d1 : decode (word (o + 4)) = some (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0))
    (d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0))
    (d3 : decode (word (o + 12)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0))
    (d4 : decode (word (o + 16)) = some (.bl offw))
    (d5 : decode (word (o + 20)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false))
    (d6 : decode (word (o + 24)) = some (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 0#5) .LSL 0))
    (d7 : decode (word (o + 28)) = some (.addSubShift .W64 .SUB (.gpr 25#5) (.gpr 25#5) (.gpr 0#5) .LSL 0))
    (d8 : decode (word (o + 32)) = some (.bCond .GT 0xffffffffffffffe0#64))
    (hE : BitVec.ofNat 64 (0x1001000 + o) + offc = E)
    (hwt : BitVec.ofNat 64 (0x1001000 + (o + 16)) + offw = writeAddr)
    (hrs : BitVec.ofNat 64 (0x1001000 + (o + 16) + 4) ∈ returnSites writeAddr)
    (hback : BitVec.ofNat 64 (0x1001000 + (o + 32)) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (0x1001000 + o))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (n : Nat) (hn0 : 0 < n) (hn : n ≤ 8)
    (h24 : ∀ b, (X b).regs.read 24#5 = bufAt p) (h25 : ∀ b, (X b).regs.read 25#5 = BitVec.ofNat 64 n)
    (h : ∀ Y : Bool → State, CallInv p (fun b => { s₀ b with os := (Y b).os }) Y R →
      (∀ b, (Y b).pc = E) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
        (Y b).regs.read i = (X b).regs.read i) →
      (∀ b, ∃ t, (Y b).os = { (X b).os with trace := t }) →
      (∀ b, MemFrame (DrvScratch p) (X b) (Y b)) →
      TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hW.low.1 i (by simpa [drvSec] using hi)
  have hn64 : BitVec.ofNat 64 n ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  -- cbz x25 (not taken)
  refine cstep htl o (.cbz .W64 false (.gpr 25#5) offc) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) (fun b => (X b).pstate) d0 (by omega) h4 (by simp) rfl
    (fun _ _ => rfl) (pc_ok o (by omega)) hW hpc
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, h25 b, if_neg hn64, pc_add4 _ o (hpc b)]) pX ?_
  intro h1
  -- mov w0, #1
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 1#64
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := pub_write (R := fun b => (X b).regs) pX 0#5 1#64 (by decide)
  refine cstep htl (o + 4) (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) (fun b => (X b).pstate) d1 (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 4) (by omega)) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ (o + 4) rfl]; rfl)
    pR1 ?_
  intro h2
  -- mov x1, x24
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 (bufAt p)
  have pR2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := pub_write (R := R1) pR1 1#5 (bufAt p) (by decide)
  refine cstep htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 12))) (fun b => (X b).pstate) d2 (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 8) (by omega)) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 8) rfl]
      have e : (R1 b).read 24#5 = bufAt p := by
        rw [show (R1 b).read 24#5 = (X b).regs.read 24#5 by simp [R1, rd_write], h24 b]
      dsimp only
      rw [e])
    pR2 ?_
  intro h3
  -- mov x2, x25
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 (BitVec.ofNat 64 n)
  have pR3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := pub_write (R := R2) pR2 2#5 (BitVec.ofNat 64 n) (by decide)
  refine cstep htl (o + 12) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 16))) (fun b => (X b).pstate) d3 (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 12) (by omega)) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 12) rfl]
      have e : (R2 b).read 25#5 = BitVec.ofNat 64 n := by
        rw [show (R2 b).read 25#5 = (X b).regs.read 25#5 by simp [R2, R1, rd_write], h25 b]
      dsimp only
      rw [e])
    pR3 ?_
  intro h3'
  -- bl write
  refine bl_step htl (o + 16) offw writeAddr d4 (by omega) (by omega) (pc_ok (o + 16) (by omega))
    hwt h3'.good (fun _ => rfl) ?_
  have hT := callInv_bl h3' (BitVec.ofNat 64 (0x1001000 + (o + 16) + 4)) writeAddr
  have rT : ∀ b (i : BitVec 5), i ≠ 30#5 →
      ((R3 b).write 30#5 (BitVec.ofNat 64 (0x1001000 + (o + 16) + 4))).read i = (R3 b).read i :=
    fun b i hi => by simp only [rd_write, hi, if_false]
  refine wm_call (St := St) hio (mainStop_of_tokLike htl p.sp) hT hmf hstk hlo h48 hal
    (fun b => hout b) (fun _ => rfl) n hn
    (fun b => by show ((R3 b).write 30#5 _).read 0#5 = _; rw [rT b _ (by decide)]; simp [R3, R2, R1, rd_write])
    (fun b => by show ((R3 b).write 30#5 _).read 1#5 = _; rw [rT b _ (by decide)]; simp [R3, R2, R1, rd_write])
    (fun b => by show ((R3 b).write 30#5 _).read 2#5 = _; rw [rT b _ (by decide)]; simp [R3, rd_write])
    _ (fun b => by show ((R3 b).write 30#5 _).read 30#5 = _; simp [rd_write]) hrs
    (fun e => by
      have := congrArg BitVec.toNat e
      simp only [writeAddr, BitVec.toNat_ofNat] at this; omega) ?_
  intro U hU hpcU hcsU hx0U hosU hfrU
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hU.low.1 i (by simpa [drvSec] using hi)
  -- the callee-saved registers of `U` are those of `X`
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (X b).regs.read i :=
    fun b i h1 h2 => by
      rw [hcsU b i h1 h2]
      show ((R3 b).write 30#5 _).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
      have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
      have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
      have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
      simp only [R3, R2, R1, rd_write, n30, n0, n1, n2, if_false]
  have hpcU' : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + (o + 20)) := fun b => by
    rw [hpcU b, Nat.add_assoc]
  -- cmp x0, #0
  refine cstep htl (o + 20) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 24))) (fun _ => cmp64 (BitVec.ofNat 64 n) 0#64) d5 (by omega)
    (by omega) (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 20) (by omega)) hU hpcU'
    (fun b => by rw [exec_cmpi0 _ _ rfl, hx0U b, pc_add4 _ (o + 20) (hpcU' b)]) pU ?_
  intro h5
  -- add x24, x24, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write 24#5 (bufAt p + BitVec.ofNat 64 n)
  refine cstep htl (o + 24) (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 24#5) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 28))) (fun _ => cmp64 (BitVec.ofNat 64 n) 0#64) d6
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 24) (by omega)) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl, pc_add4 _ (o + 24) rfl]
      dsimp only
      rw [hx0U b, csU b 24#5 (by decide) (by decide), h24 b])
    (fun i hi => by
      simp only [R6, rd_write]; split
      · rfl
      · exact pU i hi) ?_
  intro h6
  -- sub x25, x25, x0
  let R7 : Bool → RegFile := fun b => (R6 b).write 25#5 0#64
  refine cstep htl (o + 28) (.addSubShift .W64 .SUB (.gpr 25#5) (.gpr 25#5) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 32))) (fun _ => cmp64 (BitVec.ofNat 64 n) 0#64) d7
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 28) (by omega)) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ (o + 28) rfl]
      have e0 : (R6 b).read 0#5 = BitVec.ofNat 64 n := by simp [R6, rd_write]; exact hx0U b
      have e25 : (R6 b).read 25#5 = BitVec.ofNat 64 n := by
        simp [R6, rd_write]; rw [csU b 25#5 (by decide) (by decide), h25 b]
      dsimp only
      rw [e0, e25, BitVec.sub_self])
    (fun i hi => by
      simp only [R7, R6, rd_write]; split
      · rfl
      · split
        · rfl
        · exact pU i hi) ?_
  intro h7
  -- b.gt back to `o`
  refine cstep htl (o + 32) (.bCond .GT 0xffffffffffffffe0#64) (fun b => R7 b)
    (BitVec.ofNat 64 (0x1001000 + o)) (fun _ => cmp64 (BitVec.ofNat 64 n) 0#64) d8
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (pc_ok (o + 32) (by omega)) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]
      simp only [gt_small n hn0 hn, if_true, hback]) (fun i hi => by
      simp only [R7, R6, rd_write]; split
      · rfl
      · split
        · rfl
        · exact pU i hi) ?_
  intro h8
  -- cbz x25 (taken)
  refine cstep htl o (.cbz .W64 false (.gpr 25#5) offc) (fun b => R7 b) E
    (fun _ => cmp64 (BitVec.ofNat 64 n) 0#64) d0 (by omega) h4 (by simp) rfl
    (fun _ _ => rfl) (pc_ok o (by omega)) h8 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      simp only [show (R7 b).read 25#5 = 0#64 by simp [R7, rd_write], if_true, hE]) (fun i hi => by
      simp only [R7, R6, rd_write]; split
      · rfl
      · split
        · rfl
        · exact pU i hi) ?_
  intro h9
  refine h _ h9 (fun _ => rfl) (fun b i h1 h2 n24 n25 => ?_) (fun b => hosU b) (fun b => hfrU b)
  show (R7 b).read i = _
  simp only [R7, R6, rd_write, n24, n25, if_false]
  exact csU b i h1 h2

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

/-- The `n`-byte buffer at `sp + 0x98`. -/
def bufR (p : DrvArgs) (n : Nat) (x : BitVec 64) : Prop := ∃ i, i < n ∧ x = bufAt p + BitVec.ofNat 64 i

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

theorem slot_not_buf (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : slot p a) :
    ¬ bufR p 4 a := by
  rintro ⟨i, hi, rfl⟩
  unfold slot InRange at h
  rw [bufAt_off_toNat (by simp only [mainFrameSize] at h48; omega) i (by omega)] at h
  rw [BitVec.toNat_add] at h; simp only [BitVec.toNat_ofNat] at h
  simp only [mainFrameSize] at h48; omega

theorem argc_not_buf (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (j : Nat) (hj : j < 8) :
    ¬ bufR p 4 (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
  rintro ⟨i, hi, e⟩
  have := congrArg BitVec.toNat e
  rw [bufAt_off_toNat (by simp only [mainFrameSize] at h48; omega) i (by omega)] at this
  rw [BitVec.toNat_add, BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this
  simp only [mainFrameSize] at h48; omega

theorem bufR_mainFrame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : bufR p 4 a) :
    MainFrame p a := by
  obtain ⟨i, hi, rfl⟩ := h
  exact bufAt_mainFrame (by simp only [mainFrameSize] at h48; omega) i (by omega)

theorem bufR_mainLocals (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : bufR p 4 a) :
    MainLocals p a := by
  obtain ⟨i, hi, rfl⟩ := h
  exact bufAt_mainLocals (by simp only [mainFrameSize] at h48; omega) i (by omega)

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

theorem exec_movz64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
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

theorem exec_addlsl' (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with regs := s.regs.write d (s.regs.read n + shift64 (s.regs.read m) .LSL sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false, evalAddSub,
    shiftVal]
  simp only [addWC_add]
  try rfl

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

theorem tb_nz {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) : tb p i ≠ 0#8 := by
  have h := tok_drop_cons hi
  exact tokStr_nz p _ (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self))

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

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem maxLen_eq : maxLen = 0x10000000000 := by unfold maxLen; rfl

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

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

theorem shl4 (v : Nat) (h : v < 2 ^ 59) : shift64 (BitVec.ofNat 64 v) .LSL 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), show 2 ^ (4 % 64) = 16 from rfl]
  omega

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

/-- A delimiter after a number: the end of the token, `,` or `:`. -/
abbrev Dl (c : BitVec 8) : Prop := c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8

theorem cond_eq_z (q : PState) : ConditionHolds .EQ q = q.z := rfl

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

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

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

end Q796

end
end

section
section
/-!
# q804 `slotop`: the specification side of `zero:`, `free:`, `aead:`, `getiv:`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

/-- The body of `parseTok` for a one-field command followed by `r`. -/
def oneField (mk : Nat → Tok) (r : Bytes) : Option Tok :=
  match fields 1 (ascii ':' :: r) with
  | some ([s], []) => some (mk s)
  | _ => none

theorem parse_zero {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litZero ++ r) :
    parseTok t0 = oneField .zero r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litZero ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem parse_free {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litFree ++ r) :
    parseTok t0 = oneField .free r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litFree ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem parse_aead {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litAead ++ r) :
    parseTok t0 = oneField .aead r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litAead ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem parse_getiv {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litGetiv ++ r) :
    parseTok t0 = oneField .getiv r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litGetiv ++ r := h
  unfold parseTok
  rw [h']
  rfl

/-- A digit, then digits to the end with value `v`: the one field is `v`. -/
theorem oneField_of (mk : Nat → Tok) {b : BitVec 8} {bs : Bytes} {v : Nat} (hb : isDig b)
    (h : digits maxLen 0 true (b :: bs) = some (v, true, [])) :
    oneField mk (b :: bs) = some (mk v) := by
  have hdg := digit?_of hb
  have hle : ¬ 0 * 10 + (b.toNat - 48) > maxLen := by rw [maxLen_eq]; unfold isDig at hb; omega
  have e : digits maxLen 0 false (b :: bs) = some (v, true, []) := by
    rw [digits_cons_dig hdg hle]; rw [digits_cons_dig hdg hle] at h; exact h
  unfold oneField
  simp [fields, field, num, e]

/-- The rest after the digits is empty when the byte there is the terminator. -/
theorem rest_nil {p : DrvArgs} {rest : Bytes} (hs : ∃ k, rest = (tokStr p).drop k)
    (h0 : tb p ((tokStr p).length - rest.length) = 0#8) : rest = [] := by
  rcases rest with _ | ⟨c, cs⟩
  · rfl
  · exfalso
    obtain ⟨k, hk⟩ := hs
    have hl : (c :: cs).length ≤ (tokStr p).length := by rw [hk, List.length_drop]; omega
    have hlt : (tokStr p).length - (c :: cs).length < (tokStr p).length := by
      simp only [List.length_cons] at hl ⊢; omega
    exact tb_nz hlt h0

/-- The state byte of a slot. -/
theorem entB_some {p : DrvArgs} {v : Nat} (h : entB p v ≠ 0#8) :
    ∃ y, p.slots[v]? = some (some y) ∧ entB p v = if y.zeroed then 2#8 else 1#8 := by
  unfold entB at h ⊢
  split at h
  · rename_i y hy
    exact ⟨y, hy, rfl⟩
  · exact absurd rfl h

/-! ## Byte tests -/

theorem b_eq67 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x67#12) = decide (c = 0x67#8) :=
  byte_all (by decide +kernel)
theorem b_ne67 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x67#12) = decide (c ≠ 0x67#8) :=
  byte_all (by decide +kernel)
theorem b_eq7a : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x7a#12) = decide (c = 0x7a#8) :=
  byte_all (by decide +kernel)
theorem b_ne7a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x7a#12) = decide (c ≠ 0x7a#8) :=
  byte_all (by decide +kernel)
theorem b_eq61 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x61#12) = decide (c = 0x61#8) :=
  byte_all (by decide +kernel)
theorem b_eq66 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x66#12) = decide (c = 0x66#8) :=
  byte_all (by decide +kernel)
theorem b_eq01 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x001#12) = decide (c = 1#8) :=
  byte_all (by decide +kernel)
theorem b_ne02 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x002#12) = decide (c ≠ 2#8) :=
  byte_all (by decide +kernel)
theorem b_ccd : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)
theorem b_andff : ∀ c : BitVec 8, andwI (zb8 c) 0x000000ff000000ff#64 = zb8 c :=
  byte_all (by decide +kernel)

/-- The command's token after `lit` parses to `mk v`. -/
theorem parse_one {p : DrvArgs} {lit r : Bytes} {n : Nat} (hl : lit.length = n)
    (hr : tokStr p = lit ++ r) (mk : Nat → Tok) (hp : parseTok p.tok = oneField mk r)
    (hd : isDig (tb p n)) {v : Nat}
    (hdig : digits maxLen 0 true ((tokStr p).drop n) = some (v, true, [])) :
    parseTok p.tok = some (mk v) := by
  have hrr : (tokStr p).drop n = r := by rw [hr, ← hl, List.drop_left]
  have hn : n ≤ (tokStr p).length := by rw [hr, List.length_append]; omega
  have hlt : n < (tokStr p).length := tb_lt_of_nz hn (isDig_nz hd)
  rw [tok_drop_cons hlt] at hdig
  rw [hp, ← hrr, tok_drop_cons hlt]
  exact oneField_of mk hd hdig

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the slot number's digit loop (`0x100218c`-`0x10021b0`)

```
100218c and   w12, w9, #0xf
1002190 sub   x9, x21, x12          ; x21 = 2^40 (MAXLEN)
1002194 umulh x9, x9, x22           ; x22 = 0x199999999999999a: (2^40 - d) / 10
1002198 cmp   x10, x9
100219c b.hi  1002948               ; overflow: malformed
10021a0 madd  x10, x10, x20, x12    ; x20 = 10
10021a4 ldrb  w9, [x11], #1
10021a8 sub   w12, w9, #0x30
10021ac cmp   w12, #0xa
10021b0 b.lo  100218c
```
The port of q796's `sf_loop` (registers renamed, the cursor post-indexed).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem exec_ldrbPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

/-- `ldrb wd, [xn], #off` from the token, the same address and byte in both runs. -/
theorem cldrbPost {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hd18 : d.toNat ≤ 18) (hn18 : n.toNat ≤ 18)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (a : BitVec 64) (ha : ∀ b, (T b).regs.read n = a) (c : BitVec 8)
    (hc : ∀ b, (T b).mem.read8 a = c) (hr : ∀ b, (T b).mem.canRead a 1 = true)
    (h : CallInv p s₀ (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  have hns : ∀ b, ¬ St b (T b) := fun b =>
    not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2)
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead a 1]
    (fun b s => { s with regs := (s.regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
    hdec rfl ho h4 (by simp) hinv.good hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrbPost _ _ _ _ hd hn (by rw [ha b]; exact hr b), ha b, hc b, hpc b, pc_add4 _ o rfl]
  · have := eff_ldr (T b) ({ T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
      .W32 .B8 (.gpr d) (.PostIndex (.gpr n) off) a (hinv.good b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) (hr b)
    simpa [MemWidth.bytes] using this
  · refine h (callInv_regs hinv _ _ (fun i hi => ?_))
    have h1 : i ≠ d := fun e => hi (e ▸ hd18)
    have h2 : i ≠ n := fun e => hi (e ▸ hn18)
    simp only [rd_write, h1, h2, if_false]
    exact hinv.low.1 i (by simpa [drvSec] using hi)

/-- The state at the head of the digit loop (`0x100218c`). -/
structure SlHead (p : DrvArgs) (s₀ X : Bool → State) (R : BitVec 64 → Prop) (i x : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x118c)
  mem : ∀ b j, j ≤ (tokStr p).length →
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true
  dig : isDig (tb p i)
  ilt : i < (tokStr p).length
  xle : x ≤ maxLen
  x10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 x
  x11 : ∀ b, (X b).regs.read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 1)
  x9 : ∀ b, (X b).regs.read 9#5 = zb8 (tb p i)
  x21 : ∀ b, (X b).regs.read 21#5 = 0x10000000000#64
  x22 : ∀ b, (X b).regs.read 22#5 = 0x199999999999999a#64
  x20 : ∀ b, (X b).regs.read 20#5 = 10#64

/-- The digit loop: overflow to `0x1002948`, or the end of the digits at `0x10021b4` with the
value and the position the spec's `digits` gives. -/
theorem sl_loop {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) :
    ∀ (n i x : Nat) (X : Bool → State), (tokStr p).length - i ≤ n → SlHead p s₀ X R i x →
    (digits maxLen x true ((tokStr p).drop i) = none → ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x1948)) → Agree [9#5, 10#5, 11#5, 12#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → TReach k St Y Q) →
    (∀ x' r, digits maxLen x true ((tokStr p).drop i) = some (x', true, r) →
      ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x11b4)) → Agree [9#5, 10#5, 11#5, 12#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) → r.length ≤ (tokStr p).length →
      (∀ b, (Y b).regs.read 10#5 = BitVec.ofNat 64 x') →
      (∀ b, (Y b).regs.read 11#5 = tokAddr p + BitVec.ofNat 64 ((tokStr p).length - r.length + 1)) →
      (∀ b, (Y b).regs.read 9#5 = zb8 (tb p ((tokStr p).length - r.length))) →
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
  -- and w12, w9, #0xf
  let R1 : Bool → RegFile := fun b => (X b).regs.write 12#5 (BitVec.ofNat 64 d)
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i :=
    pub_write (R := fun b => (X b).regs) (fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)) 12#5 _ (by decide)
  refine cstep htl 0x118c (.logicalImm .W32 .AND (.gpr 12#5) (.gpr 9#5) 0x0000000f0000000f#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x118c + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX.inv hX.pc
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, hX.x9 b, b_and _ hdig, hd, hX.pc b, pc_add4 _ 0x118c rfl]) pR1 ?_
  intro h1
  -- sub x9, x21, x12
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i :=
    pub_write (R := R1) pR1 9#5 _ (by decide)
  refine cstep htl 0x1190 (.addSubShift .W64 .SUB (.gpr 9#5) (.gpr 21#5) (.gpr 12#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x1190 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x1190 rfl]
      have e21 : (R1 b).read 21#5 = 0x10000000000#64 := by
        simp only [R1]; rw [rwn _ _ (by decide)]; exact hX.x21 b
      have e12 : (R1 b).read 12#5 = BitVec.ofNat 64 d := rws _ _ _
      dsimp only
      rw [e21, e12]) pR2 ?_
  intro h2
  -- umulh x9, x9, x22
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write 9#5 (BitVec.ofNat 64 q)
  have pR3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i :=
    pub_write (R := R2) pR2 9#5 _ (by decide)
  refine cstep htl 0x1194 (.dataProc3 .W64 .UMULH (.gpr 9#5) (.gpr 9#5) (.gpr 22#5) .xzr) R3
    (BitVec.ofNat 64 (0x1001000 + (0x1194 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_umulh _ _ _ _ rfl rfl rfl, pc_add4 _ 0x1194 rfl]
      have e9 : (R2 b).read 9#5 = 0x10000000000#64 - BitVec.ofNat 64 d := rws _ _ _
      have e22 : (R2 b).read 22#5 = 0x199999999999999a#64 := by
        simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x22 b
      dsimp only
      rw [e9, e22]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this]) pR3 ?_
  intro h3
  -- cmp x10, x9
  refine cstep htl 0x1198 (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 9#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x1198 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0x1198 rfl]
      have e10 : (R3 b).read 10#5 = BitVec.ofNat 64 x := by
        simp only [R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x10 b
      have e9 : (R3 b).read 9#5 = BitVec.ofNat 64 q := rws _ _ _
      dsimp only
      rw [e10, e9]) pR3 ?_
  intro h4
  have hcond : ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) =
      decide (x * 10 + d > maxLen) := by
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  have ag3 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 12#5] → (R3 b).read j = (X b).regs.read j := by
    intro b j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [R3, R2, R1]
    rw [rwn _ _ hj.1, rwn _ _ hj.1, rwn _ _ hj.2.2.2]
  by_cases hov : x * 10 + d > maxLen
  · -- b.hi taken: overflow
    refine cstep htl 0x119c (.bCond .HI 0x00000000000007ac#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x1948))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_true hov, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x1198 + 4)) + 0x00000000000007ac#64 = BitVec.ofNat 64 (0x1001000 + 0x1948) by decide]) pR3 ?_
    intro h5
    refine hF ?_ _ h5 (fun _ => rfl) (fun b j hj => ag3 b j hj) (fun _ => rfl)
    rw [hdrop, digits_cons_over hdg hov]
  · -- falls through
    refine cstep htl 0x119c (.bCond .HI 0x00000000000007ac#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x11a0))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_false hov]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x1198 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x11a0) by decide]) pR3 ?_
    intro h5
    have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    -- madd x10, x10, x20, x12
    let R6 : Bool → RegFile := fun b => (R3 b).write 10#5 (BitVec.ofNat 64 (x * 10 + d))
    have pR6 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R6 false).read i = (R6 true).read i :=
      pub_write (R := R3) pR3 10#5 _ (by decide)
    refine cstep htl 0x11a0 (.dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 10#5) (.gpr 20#5) (.gpr 12#5)) R6
      (BitVec.ofNat 64 (0x1001000 + (0x11a0 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, pc_add4 _ 0x11a0 rfl]
        have e12 : (R3 b).read 12#5 = BitVec.ofNat 64 d := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        have e10 : (R3 b).read 10#5 = BitVec.ofNat 64 x := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x10 b
        have e20 : (R3 b).read 20#5 = 10#64 := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x20 b
        dsimp only
        rw [e12, e10, e20, madd_val x d hxd']) pR6 ?_
    intro h6
    -- ldrb w9, [x11], #1
    have hi1 : i + 1 ≤ (tokStr p).length := hX.ilt
    have e11 : ∀ b, (R6 b).read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
      simp only [R6, R3, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hX.x11 b
    refine cldrbPost htl 0x11a4 9#5 11#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
      (by decide) h6 (fun _ => rfl) (tokAddr p + BitVec.ofNat 64 (i + 1)) e11 (tb p (i + 1))
      (fun b => (hX.mem b (i + 1) hi1).1) (fun b => (hX.mem b (i + 1) hi1).2) ?_
    intro h7
    let c := tb p (i + 1)
    let R7 : Bool → RegFile := fun b =>
      ((R6 b).write 11#5 (tokAddr p + BitVec.ofNat 64 (i + 1) + 1#64)).write 9#5 (zb8 c)
    have pR7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R7 false).read i = (R7 true).read i :=
      pub_write (R := fun b => (R6 b).write 11#5 (tokAddr p + BitVec.ofNat 64 (i + 1) + 1#64))
        (pub_write (R := R6) pR6 11#5 _ (by decide)) 9#5 _ (by decide)
    -- sub w12, w9, #0x30
    let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 (subwI (zb8 c) 0x30#12)
    have pR8 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R8 false).read i = (R8 true).read i :=
      pub_write (R := R7) pR7 12#5 _ (by decide)
    refine cstep htl 0x11a8 (.addSubImm .W32 .SUB (.gpr 12#5) (.gpr 9#5) 0x30#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x11a8 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x11a8 rfl]
        have e9 : (R7 b).read 9#5 = zb8 c := rws _ _ _
        dsimp only
        rw [e9]) pR8 ?_
    intro h8
    -- cmp w12, #10
    refine cstep htl 0x11ac (.addSubImm .W32 .SUBS .xzr (.gpr 12#5) 0xa#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0x11ac + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x11ac rfl]
        have e12 : (R8 b).read 12#5 = subwI (zb8 c) 0x30#12 := rws _ _ _
        dsimp only
        rw [e12]) pR8 ?_
    intro h9
    have ag8 : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 11#5, 12#5] → (R8 b).read j = (X b).regs.read j := by
      intro b j hj
      have hj' := hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [R8, R7, R6]
      rw [rwn _ _ hj.2.2.2, rwn _ _ hj.1, rwn _ _ hj.2.2.1, rwn _ _ hj.2.1]
      exact ag3 b j hj'
    have e10' : ∀ b, (R8 b).read 10#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
      simp only [R8, R7, R6]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e11' : ∀ b, (R8 b).read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 1) := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, addr_succ]
    have e9' : ∀ b, (R8 b).read 9#5 = zb8 c := fun b => by
      simp only [R8, R7]
      rw [rwn _ _ (by decide), rws]
    have hstep : digits maxLen x true ((tokStr p).drop i) =
        digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
      rw [hdrop, digits_cons_dig hdg hov]
    by_cases hdc : isDig c
    · -- b.lo taken: the next digit
      refine cstep htl 0x11b0 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x118c))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_true hdc, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0x11ac + 4)) + 0xffffffffffffffdc#64 = BitVec.ofNat 64 (0x1001000 + 0x118c) by decide]) pR8 ?_
      intro h10
      have hlt : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
      refine ih (i + 1) (x * 10 + d) _ (by omega)
        ⟨h10, fun _ => rfl, fun b j hj => hX.mem b j hj, hdc, hlt, hxd, e10', e11', e9',
          fun b => by
            show (R8 b).read 21#5 = _
            rw [ag8 b 21#5 (by decide)]; exact hX.x21 b,
          fun b => by
            show (R8 b).read 22#5 = _
            rw [ag8 b 22#5 (by decide)]; exact hX.x22 b,
          fun b => by
            show (R8 b).read 20#5 = _
            rw [ag8 b 20#5 (by decide)]; exact hX.x20 b⟩
        (fun hn Y hY hpY agY hmY => hF (hstep.trans hn) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
        (fun x' r hr Y hY hpY agY hmY => hD x' r (hstep.trans hr) Y hY hpY
          (agree_trans (fun b j hj => ag8 b j hj) agY) hmY)
    · -- falls through: the digits end
      refine cstep htl 0x11b0 (.bCond .CC 0xffffffffffffffdc#64) R8 (BitVec.ofNat 64 (0x1001000 + 0x11b4))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_false hdc]
          simp only [Bool.false_eq_true, if_false]
          rw [show BitVec.ofNat 64 (0x1001000 + (0x11ac + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x11b4) by decide]) pR8 ?_
      intro h10
      have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
          some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
        · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
        · rw [List.drop_eq_nil_of_le hl, digits_nil']
      have hlen : (tokStr p).length - ((tokStr p).drop (i + 1)).length = i + 1 := by
        rw [List.length_drop]; omega
      refine hD (x * 10 + d) _ (hstep.trans hend) _ h10 (fun _ => rfl) (fun b j hj => ag8 b j hj)
        (fun _ => rfl) (by rw [List.length_drop]; omega) e10' (fun b => by rw [hlen]; exact e11' b)
        (fun b => by rw [hlen]; exact e9' b) hxd

end Q804.Slotop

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

end Q796

end
end

section
section
/-!
# q804 `slotop`: from the end of the digits (`0x10021b4`) to the command's branch

```
10021b4 cmp  w9, #0x3a ; mov w0, #2 ; b.hi 100294c         ; the delimiter: NUL, ',' or ':'
10021c0 mov  w11, #1 ; mov x12, #1 ; lsl x11, x11, x9 ; movk x12 ... ; tst x11, x12 ; b.eq 100294c
10021dc adrp x11 ; ldr x11, [x11, #16] ; cmp x10, x11 ; b.hs 100294c      ; slot < nslots
10021ec adrp x11 ; ldr x11, [x11, #8] ; add x19, x11, x10, lsl #4
10021f8 ldrb w10, [x19, #9] ; and w10, w10, #0xff                       ; the state byte
1002200 cmp w10, #1 ; b.eq 1002220
1002208 cmp w10, #2 ; b.ne 100294c ; cmp w8, #'g' ; b.eq 100294c ; cmp w8, #'z' ; b.eq 100294c
1002220 cbnz w9, 100294c                                                ; the delimiter is NUL
1002224 cmp w8, #'a' ; stur x24, [x29, #-48] ; b.eq aead
1002230 cmp w8, #'f' ; b.eq free ; cmp w8, #'z' ; b.ne getiv           ; zero falls through
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem pub_write' {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

/-- The branch target of the command letter `ch`. -/
def brPc (ch : BitVec 8) : BitVec 64 :=
  if ch = 0x61#8 then 0x100227c#64 else if ch = 0x66#8 then 0x1002268#64
  else if ch = 0x7a#8 then 0x1002240#64 else 0x10022b0#64

/-- The epilogue with `w0 = 2` (the malformed-token exit). -/
theorem exit2 {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {U : Bool → State} (hU : CallInv p s U (tagR p))
    (hpc : ∀ b, (U b).pc = mainEpilogue) (h0 : ∀ b, (U b).regs.read 0#5 = 2#64) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
      tokEntry_drvMem he false
    exact h48
  refine TReach.done (fun b => Or.inl ⟨(hU.good b).2.1, ?_, Or.inr (hpc b)⟩)
    (epi_goal_R hH hE he (fun a h => tagR_locals h48 h) hU hpc ((h0 false).trans (h0 true).symm))
  rw [hU.sp b, (tokEntry_drvMem he b).2.1]

/-- The continuation at a command's branch. -/
def BrK (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (s : Bool → State)
    (ch : BitVec 8) (v : Nat) : Prop :=
  ∀ W : Bool → State, CallInv p s W (tagR p) → (∀ b, (W b).pc = brPc ch) →
    (∀ b, (W b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v)) →
    (∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 → (W b).regs.read i = (s b).regs.read i) →
    (∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) →
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)

/-- `0x1002224`: the slot store and the dispatch on the command letter. -/
theorem chk_tail {k : State → State} {s : Bool → State} (he : TokEntry H E C env p s)
    {Y : Bool → State} (hY : CallInv p s Y (tagR p))
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x1224))
    (ch : BitVec 8) (h8 : ∀ b, (Y b).regs.read 8#5 = zb8 ch)
    (hch : ch = 0x61#8 ∨ ch = 0x66#8 ∨ ch = 0x7a#8 ∨ ch = 0x67#8)
    (v : Nat) (h19 : ∀ b, (Y b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (Y b).regs.read i = (s b).regs.read i)
    (hK : BrK k H E C env p s ch v) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hda := tokEntry_drvAt he
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.low.1 i (by simpa [drvSec] using hi)
  -- cmp w8, #'a'
  refine cstep htl 0x1224 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x061#12 false) (fun b => (Y b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x1224 + 4))) (fun _ => flagsWI .SUBS (zb8 ch) 0x61#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hY hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hpc b, pc_add4 _ 0x1224 rfl, h8 b]) pY ?_
  intro h1
  -- stur x24, [x29, #-48]
  let ea := p.sp + 0x70#64
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hean : ea.toNat = p.sp.toNat + 0x70 := by
    simp only [ea, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [mainFrameSize] at h48
    omega
  have hea : ∀ i, i < 8 → slot p (ea + BitVec.ofNat 64 i) := fun i hi => by
    have e1 : (ea + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
      rw [toNat_add_ofNat ea i (by rw [hean]; simp only [mainFrameSize] at h48; omega), hean]
    have hb : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := hean
    unfold slot InRange
    rw [e1, hb]
    omega
  have hR := rOk_slot (tokEntry_drvMem he false)
  have hw : ∀ b, RwN (Y b).mem ea 8 := fun b i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
    have := (hreg _ (Or.inl (slot_mainFrame h48 (hea i hi)))).2
    exact isRw_of_pv (h1.pv b _).1 (h1.pv b _).2 this
  let Z : Bool → State := fun b =>
    { Y b with pc := BitVec.ofNat 64 (0x1001000 + (0x1224 + 4)), pstate := flagsWI .SUBS (zb8 ch) 0x61#12 }
  have hZ : CallInv p s Z (tagR p) := h1
  have hW := callInv_store hZ ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0x1228) + 4#64) hw (fun i hi => Or.inl (hea i hi))
    (fun i hi => (hR _ (hea i hi)).2)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x1228)) 0x1228 .X64 (.gpr 24#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) ea (fun _ => BitVec.ofNat 64 p.i)
    rfl rfl (by decide) (by decide) hZ.good (fun _ => rfl)
    (fun b => not_stop htl (hZ.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0x1224 + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0x1224 + 4)) ≠ mainEpilogue; decide))
    (fun _ => rfl) (fun b => ?_) hw (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    show ((Y b).regs.read 29#5 + _, _) = _
    rw [hcs b 29#5 (by decide) (by decide) (by decide),
      show (s b).regs.read 29#5 = p.sp + 0xa0#64 from (hda b).2.2.2.2.2.2.2.2.1, BitVec.add_assoc]; rfl
  · simp only [CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    show (Y b).regs.read 24#5 = _
    rw [hcs b 24#5 (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.1
  let W : Bool → State := fun b => stS ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0x1228) + 4#64) (Z b)
  refine TReach.congr (S' := W) (fun b => rfl) ?_
  have hWi : CallInv p s W (tagR p) := hW
  have hsW : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i :=
    fun b => read64_write64_same _ _ _
  have pW : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W false).regs.read i = (W true).regs.read i := pY
  have hpW : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + 0x122c) := fun b => by
    show BitVec.ofNat 64 (0x1001000 + 0x1228) + 4#64 = _; decide
  have hK' := fun (X : Bool → State) (hX : CallInv p s X (tagR p)) (hpX : ∀ b, (X b).pc = brPc ch)
      (hr : ∀ b, (X b).regs = (Y b).regs) (hm : ∀ b, (X b).mem = (W b).mem) =>
    hK X hX hpX (fun b => by rw [hr b]; exact h19 b)
      (fun b i a1 a2 a3 => by rw [hr b]; exact hcs b i a1 a2 a3)
      (fun b => by rw [hm b]; exact hsW b)
  -- b.eq aead
  by_cases ha : ch = 0x61#8
  · refine cstep htl 0x122c (.bCond .EQ 0x50#64) (fun b => (Y b).regs) 0x100227c#64
      (fun _ => flagsWI .SUBS (zb8 ch) 0x61#12) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (by decide) hWi hpW
      (fun b => by
        rw [exec_bcond, hpW b]; dsimp only
        rw [show (W b).pstate = flagsWI .SUBS (zb8 ch) 0x61#12 from rfl, b_eq61, decide_eq_true ha, if_pos rfl]
        rfl) pY ?_
    intro hX
    exact hK' _ hX (fun b => by unfold brPc; rw [if_pos ha]) (fun _ => rfl) (fun _ => rfl)
  refine cstep htl 0x122c (.bCond .EQ 0x50#64) (fun b => (Y b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x122c + 4)))
    (fun _ => flagsWI .SUBS (zb8 ch) 0x61#12) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hWi hpW
    (fun b => by
      rw [exec_bcond, hpW b]; dsimp only
      rw [show (W b).pstate = flagsWI .SUBS (zb8 ch) 0x61#12 from rfl, b_eq61, decide_eq_false ha]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x122c rfl]
      rfl) pY ?_
  intro h2
  -- cmp w8, #'f'
  refine cstep htl 0x1230 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x066#12 false) (fun b => (Y b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x1230 + 4))) (fun _ => flagsWI .SUBS (zb8 ch) 0x66#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1230 rfl]
      dsimp only
      rw [h8 b]) pY ?_
  intro h3
  by_cases hf : ch = 0x66#8
  · refine cstep htl 0x1234 (.bCond .EQ 0x34#64) (fun b => (Y b).regs) 0x1002268#64
      (fun _ => flagsWI .SUBS (zb8 ch) 0x66#12) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq66, decide_eq_true hf, if_pos rfl]
        rfl) pY ?_
    intro hX
    exact hK' _ hX (fun b => by unfold brPc; rw [if_neg ha, if_pos hf]) (fun _ => rfl) (fun _ => rfl)
  refine cstep htl 0x1234 (.bCond .EQ 0x34#64) (fun b => (Y b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x1234 + 4)))
    (fun _ => flagsWI .SUBS (zb8 ch) 0x66#12) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq66, decide_eq_false hf]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x1234 rfl]) pY ?_
  intro h4
  -- cmp w8, #'z'
  refine cstep htl 0x1238 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x07a#12 false) (fun b => (Y b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x1238 + 4))) (fun _ => flagsWI .SUBS (zb8 ch) 0x7a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1238 rfl]
      dsimp only
      rw [h8 b]) pY ?_
  intro h5
  by_cases hz : ch = 0x7a#8
  · refine cstep htl 0x123c (.bCond .NE 0x74#64) (fun b => (Y b).regs) 0x1002240#64
      (fun _ => flagsWI .SUBS (zb8 ch) 0x7a#12) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne7a, decide_eq_false (fun h => h hz)]
        simp only [Bool.false_eq_true, if_false]
        rfl) pY ?_
    intro hX
    exact hK' _ hX (fun b => by unfold brPc; rw [if_neg ha, if_neg hf, if_pos hz]) (fun _ => rfl)
      (fun _ => rfl)
  · refine cstep htl 0x123c (.bCond .NE 0x74#64) (fun b => (Y b).regs) 0x10022b0#64
      (fun _ => flagsWI .SUBS (zb8 ch) 0x7a#12) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne7a, decide_eq_true hz, if_pos rfl]
        rfl) pY ?_
    intro hX
    exact hK' _ hX (fun b => by unfold brPc; rw [if_neg ha, if_neg hf, if_neg hz]) (fun _ => rfl)
      (fun _ => rfl)

theorem b_z32 : ∀ c : BitVec 8, ((zb8 c).setWidth 32 == 0#32) = decide (c = 0#8) :=
  byte_all (by decide +kernel)

/-- `0x1002220`: `cbnz w9` (the delimiter must be the terminator). -/
theorem chk_1220 {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {Y : Bool → State} (hY : CallInv p s Y (tagR p))
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x1220))
    (c : BitVec 8) (h9 : ∀ b, (Y b).regs.read 9#5 = zb8 c) (h0 : ∀ b, (Y b).regs.read 0#5 = 2#64)
    (ch : BitVec 8) (h8 : ∀ b, (Y b).regs.read 8#5 = zb8 ch)
    (hch : ch = 0x61#8 ∨ ch = 0x66#8 ∨ ch = 0x7a#8 ∨ ch = 0x67#8)
    (v : Nat) (h19 : ∀ b, (Y b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (Y b).regs.read i = (s b).regs.read i)
    (hK : c = 0#8 → BrK k H E C env p s ch v) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.low.1 i (by simpa [drvSec] using hi)
  by_cases hc : c = 0#8
  · refine cstep htl 0x1220 (.cbz .W32 true (.gpr 9#5) 0x72c#64) (fun b => (Y b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x1220 + 4))) (fun b => (Y b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hY hpc
      (fun b => by
        rw [Q788.exec_cbnz32, w32_zero _ _ _ (h9 b) rfl, b_z32, decide_eq_true hc, hpc b]
        simp only [if_true]
        rw [pc_add4 _ 0x1220 rfl]) pY ?_
    intro h1
    exact chk_tail he h1 (fun _ => rfl) ch h8 hch v h19 hcs (hK hc)
  · refine cstep htl 0x1220 (.cbz .W32 true (.gpr 9#5) 0x72c#64) (fun b => (Y b).regs)
      mainEpilogue (fun b => (Y b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hY hpc
      (fun b => by
        rw [Q788.exec_cbnz32, w32_zero _ _ _ (h9 b) rfl, b_z32, decide_eq_false hc, hpc b]
        simp only [Bool.false_eq_true, if_false]
        rfl) pY ?_
    intro h1
    exact exit2 hH hE he h1 (fun _ => rfl) h0

/-- `0x10021dc`: the slot number against `nslots`, the entry's address in `x19`, the state byte. -/
theorem chk_ent {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {X : Bool → State} (hX : CallInv p s X (tagR p))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x11dc))
    (v : Nat) (hv : v ≤ maxLen) (h10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 v)
    (c : BitVec 8) (h9 : ∀ b, (X b).regs.read 9#5 = zb8 c) (h0 : ∀ b, (X b).regs.read 0#5 = 2#64)
    (ch : BitVec 8) (h8 : ∀ b, (X b).regs.read 8#5 = zb8 ch)
    (hch : ch = 0x61#8 ∨ ch = 0x66#8 ∨ ch = 0x7a#8 ∨ ch = 0x67#8)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (X b).regs.read i = (s b).regs.read i)
    (hK : v < p.slots.length → (entB p v = 1#8 ∨ (entB p v = 2#8 ∧ ch ≠ 0x67#8 ∧ ch ≠ 0x7a#8)) →
      c = 0#8 → BrK k H E C env p s ch v) :
    TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hbyX : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (X b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hX.fr b a (fun h => ha (h.elim Or.inr
      (fun h' => Or.inl (locals_frame h48 (tagR_locals h48 h')))))).2.2
  have hdX : ∀ b, DrvMem H E env p (X b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hX.good b).2.1 ((hX.sp b).trans (hd b).2.1.symm) (hX.pv b)
      (hbyX b) (hX.os b) (hX.tp b)
  have hsf := fun b => sf_facts hH (hdX b) p.sp (fun i hi => by
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hvm : v < 2 ^ 59 := by rw [maxLen_eq] at hv; omega
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  -- adrp x11, 0x1011000
  let R1 : Bool → RegFile := fun b => (X b).regs.write 11#5 0x1011000#64
  have pR1 := pub_write (R := fun b => (X b).regs) pX 11#5 0x1011000#64 (by decide)
  refine cstep htl 0x11dc (.adr true (.gpr 11#5) 0x000000000000f000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x11dc + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hpc b]; decide), hpc b, pc_add4 _ 0x11dc rfl]) pR1 ?_
  intro h1
  -- ldr x11, [x11, #16]
  let ns := BitVec.ofNat 64 p.slots.length
  refine cldr htl 0x11e0 .W64 .X64 11#5 (.Offset (.gpr 11#5) 0x10#64) (0x1011000#64 + 0x10#64) ns rfl
    (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((11#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 11#5 + 0x10#64, none) = _
      rw [rws])
    (fun b => (hsf b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hsf b).1) ?_
  intro h2
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 ns
  have pR2 := pub_write (R := R1) pR1 11#5 ns (by decide)
  have hlen := (hsf false).2.2.2.2.2.2.1
  -- cmp x10, x11
  refine cstep htl 0x11e4 (.addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x11e4 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 v) ns)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0x11e4 rfl]
      have e10 : (R2 b).read 10#5 = BitVec.ofNat 64 v := by
        simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h10 b
      have e11 : (R2 b).read 11#5 = ns := rws _ _ _
      dsimp only
      rw [e10, e11]) pR2 ?_
  intro h3
  have e0 : ∀ b, (R2 b).read 0#5 = 2#64 := fun b => by
    simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h0 b
  have hcnd : ConditionHolds .CS (cmp64 (BitVec.ofNat 64 v) ns) = decide (p.slots.length ≤ v) := by
    rw [cond_cs', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by rw [maxLen_eq] at hv; omega)]
  by_cases hge : p.slots.length ≤ v
  · refine cstep htl 0x11e8 (.bCond .CS 0x764#64) R2 mainEpilogue
      (fun _ => cmp64 (BitVec.ofNat 64 v) ns) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcnd, decide_eq_true hge, if_pos rfl]; rfl) pR2 ?_
    intro h4
    exact exit2 hH hE he h4 (fun _ => rfl) e0
  have hvl : v < p.slots.length := by omega
  refine cstep htl 0x11e8 (.bCond .CS 0x764#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x11e8 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 v) ns) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hcnd, decide_eq_false hge]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x11e8 rfl]) pR2 ?_
  intro h4
  -- adrp x11, 0x1011000
  let R3 : Bool → RegFile := fun b => (R2 b).write 11#5 0x1011000#64
  have pR3 := pub_write (R := R2) pR2 11#5 0x1011000#64 (by decide)
  refine cstep htl 0x11ec (.adr true (.gpr 11#5) 0x000000000000f000#64) R3
    (BitVec.ofNat 64 (0x1001000 + (0x11ec + 4))) (fun _ => cmp64 (BitVec.ofNat 64 v) ns) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
        show (BitVec.ofNat 64 (0x1001000 + (0x11e8 + 4)) &&& 0xfffffffffffff000#64) + 0xf000#64 = 0x1011000#64
        decide), pc_add4 _ 0x11ec rfl]) pR3 ?_
  intro h5
  -- ldr x11, [x11, #8]
  refine cldr htl 0x11f0 .W64 .X64 11#5 (.Offset (.gpr 11#5) 8#64) (0x1011000#64 + 8#64) p.tab rfl
    (by decide) (by decide) rfl (by decide) (by decide) h5 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((11#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R3 b).read 11#5 + 8#64, none) = _
      rw [rws])
    (fun b => (hsf b).2.2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hsf b).2.2.2.1) ?_
  intro h6
  let R4 : Bool → RegFile := fun b => (R3 b).write 11#5 p.tab
  have pR4 := pub_write (R := R3) pR3 11#5 p.tab (by decide)
  -- add x19, x11, x10, lsl #4
  let A : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * v)
  let R5 : Bool → RegFile := fun b => (R4 b).write 19#5 A
  have pR5 := pub_write' (R := R4) pR4 19#5 A
  refine cstep htl 0x11f4 (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 11#5) (.gpr 10#5) .LSL 4) R5
    (BitVec.ofNat 64 (0x1001000 + (0x11f4 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 v) ns) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0x11f4 rfl]
      have e11 : (R4 b).read 11#5 = p.tab := rws _ _ _
      have e10 : (R4 b).read 10#5 = BitVec.ofNat 64 v := by
        simp only [R4, R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact h10 b
      dsimp only
      rw [e11, e10, shl4 v hvm]) pR5 ?_
  intro h7
  -- ldrb w10, [x19, #9]
  have hent := fun b => (hsf b).2.2.2.2.2.2.2 v hvl
  let e := entB p v
  refine cldr htl 0x11f8 .W32 .B8 10#5 (.Offset (.gpr 19#5) 9#64) (A + 9#64) (zb8 e) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h7 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R5 b).read 19#5 + 9#64, none) = _
      rw [rws])
    (fun b => (hent b).2.2) (fun b => by simp only [ldVal, Mem.readSized]; rw [(hent b).2.1]; exact zx_ldb e) ?_
  intro h8'
  let R6 : Bool → RegFile := fun b => (R5 b).write 10#5 (zb8 e)
  have pR6 := pub_write (R := R5) pR5 10#5 (zb8 e) (by decide)
  -- and w10, w10, #0xff
  let R7 : Bool → RegFile := fun b => (R6 b).write 10#5 (zb8 e)
  have pR7 := pub_write (R := R6) pR6 10#5 (zb8 e) (by decide)
  refine cstep htl 0x11fc (.logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0x000000ff000000ff#64) R7
    (BitVec.ofNat 64 (0x1001000 + (0x11fc + 4))) (fun _ => cmp64 (BitVec.ofNat 64 v) ns) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h8' (fun _ => rfl)
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, pc_add4 _ 0x11fc rfl]
      have e10 : (R6 b).read 10#5 = zb8 e := rws _ _ _
      dsimp only
      rw [e10, b_andff]) pR7 ?_
  intro h9'
  have ag7 : ∀ b (j : BitVec 5), j ≠ 10#5 → j ≠ 11#5 → j ≠ 19#5 → (R7 b).read j = (X b).regs.read j := by
    intro b j n10 n11 n19
    simp only [R7, R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ n10, rwn _ _ n10, rwn _ _ n19, rwn _ _ n11, rwn _ _ n11, rwn _ _ n11, rwn _ _ n11]
  have g9 : ∀ b, (R7 b).read 9#5 = zb8 c := fun b =>
    (ag7 b 9#5 (by decide) (by decide) (by decide)).trans (h9 b)
  have g0 : ∀ b, (R7 b).read 0#5 = 2#64 := fun b =>
    (ag7 b 0#5 (by decide) (by decide) (by decide)).trans (h0 b)
  have g8 : ∀ b, (R7 b).read 8#5 = zb8 ch := fun b =>
    (ag7 b 8#5 (by decide) (by decide) (by decide)).trans (h8 b)
  have g19 : ∀ b, (R7 b).read 19#5 = A := fun b => by
    simp only [R7, R6, R5]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  have gcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (R7 b).read i = (s b).regs.read i := fun b i a1 a2 a3 => by
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at a1
    have n11 : i ≠ 11#5 := fun e => by subst e; simp at a1
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at a1
    rw [ag7 b i n10 n11 n19]; exact hcs b i a1 a2 a3
  -- the continuation at 0x1002220
  have k1220 : ∀ Y : Bool → State, CallInv p s Y (tagR p) →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x1220)) → (∀ b, (Y b).regs = R7 b) →
      (e = 1#8 ∨ (e = 2#8 ∧ ch ≠ 0x67#8 ∧ ch ≠ 0x7a#8)) →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := fun Y hY hpY hrY he' =>
    chk_1220 hH hE he hY hpY c (fun b => by rw [hrY b]; exact g9 b) (fun b => by rw [hrY b]; exact g0 b)
      ch (fun b => by rw [hrY b]; exact g8 b) hch v (fun b => by rw [hrY b]; exact g19 b)
      (fun b i a1 a2 a3 => by rw [hrY b]; exact gcs b i a1 a2 a3) (hK hvl he')
  -- cmp w10, #1
  refine cstep htl 0x1200 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x001#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0x1200 + 4))) (fun _ => flagsWI .SUBS (zb8 e) 0x001#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9' (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1200 rfl]
      dsimp only
      rw [show (R7 b).read 10#5 = zb8 e from rws _ _ _]) pR7 ?_
  intro hA
  by_cases he1 : e = 1#8
  · refine cstep htl 0x1204 (.bCond .EQ 0x1c#64) R7 (BitVec.ofNat 64 (0x1001000 + 0x1220))
      (fun _ => flagsWI .SUBS (zb8 e) 0x001#12) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) hA (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq01, decide_eq_true he1, if_pos rfl,
          show BitVec.ofNat 64 (0x1001000 + (0x1200 + 4)) + 0x1c#64 = BitVec.ofNat 64 (0x1001000 + 0x1220) by decide])
      pR7 ?_
    intro hB
    exact k1220 _ hB (fun _ => rfl) (fun _ => rfl) (Or.inl he1)
  refine cstep htl 0x1204 (.bCond .EQ 0x1c#64) R7 (BitVec.ofNat 64 (0x1001000 + (0x1204 + 4)))
    (fun _ => flagsWI .SUBS (zb8 e) 0x001#12) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hA (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq01, decide_eq_false he1]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x1204 rfl]) pR7 ?_
  intro hB
  -- cmp w10, #2
  refine cstep htl 0x1208 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x002#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0x1208 + 4))) (fun _ => flagsWI .SUBS (zb8 e) 0x002#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1208 rfl]
      dsimp only
      rw [show (R7 b).read 10#5 = zb8 e from rws _ _ _]) pR7 ?_
  intro hC
  by_cases he2 : e = 2#8
  case neg =>
    refine cstep htl 0x120c (.bCond .NE 0x740#64) R7 mainEpilogue
      (fun _ => flagsWI .SUBS (zb8 e) 0x002#12) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) hC (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne02, decide_eq_true he2, if_pos rfl]; rfl) pR7 ?_
    intro hD
    exact exit2 hH hE he hD (fun _ => rfl) g0
  refine cstep htl 0x120c (.bCond .NE 0x740#64) R7 (BitVec.ofNat 64 (0x1001000 + (0x120c + 4)))
    (fun _ => flagsWI .SUBS (zb8 e) 0x002#12) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hC (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne02, decide_eq_false (fun h => h he2)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x120c rfl]) pR7 ?_
  intro hD
  -- cmp w8, #'g'
  refine cstep htl 0x1210 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x067#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0x1210 + 4))) (fun _ => flagsWI .SUBS (zb8 ch) 0x067#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hD (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1210 rfl]
      dsimp only
      rw [g8 b]) pR7 ?_
  intro hE'
  by_cases hg : ch = 0x67#8
  · refine cstep htl 0x1214 (.bCond .EQ 0x738#64) R7 mainEpilogue
      (fun _ => flagsWI .SUBS (zb8 ch) 0x067#12) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) hE' (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq67, decide_eq_true hg, if_pos rfl]; rfl) pR7 ?_
    intro hF
    exact exit2 hH hE he hF (fun _ => rfl) g0
  refine cstep htl 0x1214 (.bCond .EQ 0x738#64) R7 (BitVec.ofNat 64 (0x1001000 + (0x1214 + 4)))
    (fun _ => flagsWI .SUBS (zb8 ch) 0x067#12) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hE' (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq67, decide_eq_false hg]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x1214 rfl]) pR7 ?_
  intro hF
  -- cmp w8, #'z'
  refine cstep htl 0x1218 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x07a#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0x1218 + 4))) (fun _ => flagsWI .SUBS (zb8 ch) 0x07a#12) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hF (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1218 rfl]
      dsimp only
      rw [g8 b]) pR7 ?_
  intro hG
  by_cases hz : ch = 0x7a#8
  · refine cstep htl 0x121c (.bCond .EQ 0x730#64) R7 mainEpilogue
      (fun _ => flagsWI .SUBS (zb8 ch) 0x07a#12) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) hG (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq7a, decide_eq_true hz, if_pos rfl]; rfl) pR7 ?_
    intro hI
    exact exit2 hH hE he hI (fun _ => rfl) g0
  refine cstep htl 0x121c (.bCond .EQ 0x730#64) R7 (BitVec.ofNat 64 (0x1001000 + 0x1220))
    (fun _ => flagsWI .SUBS (zb8 ch) 0x07a#12) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) hG (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq7a, decide_eq_false hz]
      simp only [Bool.false_eq_true, if_false]
      rw [show BitVec.ofNat 64 (0x1001000 + (0x1218 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x1220) by decide])
    pR7 ?_
  intro hI
  exact k1220 _ hI (fun _ => rfl) (fun _ => rfl) (Or.inr ⟨he2, hg, hz⟩)

/-- `0x10021b4`: the delimiter after the digits (`NUL`, `,` or `:`), `w0 = 2`, then `chk_ent`. -/
theorem chk_delim {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {X : Bool → State} (hX : CallInv p s X (tagR p))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x11b4))
    (v : Nat) (hv : v ≤ maxLen) (h10 : ∀ b, (X b).regs.read 10#5 = BitVec.ofNat 64 v)
    (c : BitVec 8) (h9 : ∀ b, (X b).regs.read 9#5 = zb8 c)
    (ch : BitVec 8) (h8 : ∀ b, (X b).regs.read 8#5 = zb8 ch)
    (hch : ch = 0x61#8 ∨ ch = 0x66#8 ∨ ch = 0x7a#8 ∨ ch = 0x67#8)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (X b).regs.read i = (s b).regs.read i)
    (hK : v < p.slots.length → (entB p v = 1#8 ∨ (entB p v = 2#8 ∧ ch ≠ 0x67#8 ∧ ch ≠ 0x7a#8)) →
      c = 0#8 → BrK k H E C env p s ch v) :
    TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let fl := flagsWI .SUBS (zb8 c) 0x3a#12
  -- cmp w9, #0x3a
  refine cstep htl 0x11b4 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x11b4 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hpc b, pc_add4 _ 0x11b4 rfl, h9 b]) pX ?_
  intro hA
  -- mov w0, #2
  let R1 : Bool → RegFile := fun b => (X b).regs.write 0#5 2#64
  have pR1 := pub_write (R := fun b => (X b).regs) pX 0#5 2#64 (by decide)
  refine cstep htl 0x11b8 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0002#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x11b8 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hA (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x11b8 rfl,
        show (0x0002#16 : BitVec 16).zeroExtend 64 = 2#64 by decide]) pR1 ?_
  intro hB
  have e0 : ∀ b, (R1 b).read 0#5 = 2#64 := fun b => rws _ _ _
  by_cases hhi : 58 < c.toNat
  · refine cstep htl 0x11bc (.bCond .HI 0x790#64) R1 mainEpilogue (fun _ => fl) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_hi3a, decide_eq_true hhi, if_pos rfl]; rfl) pR1 ?_
    intro hC
    exact exit2 hH hE he hC (fun _ => rfl) e0
  have hc58 : c.toNat ≤ 58 := by omega
  refine cstep htl 0x11bc (.bCond .HI 0x790#64) R1 (BitVec.ofNat 64 (0x1001000 + (0x11bc + 4)))
    (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_hi3a, decide_eq_false hhi]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x11bc rfl]) pR1 ?_
  intro hC
  -- mov w11, #1
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 1#64
  have pR2 := pub_write (R := R1) pR1 11#5 1#64 (by decide)
  refine cstep htl 0x11c0 (.moveWide .W32 .MOVZ (.gpr 11#5) 0x0001#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x11c0 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hC (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x11c0 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR2 ?_
  intro hD
  -- mov x12, #1
  let R3 : Bool → RegFile := fun b => (R2 b).write 12#5 1#64
  have pR3 := pub_write (R := R2) pR2 12#5 1#64 (by decide)
  refine cstep htl 0x11c4 (.moveWide .W64 .MOVZ (.gpr 12#5) 0x0001#16 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x11c4 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hD (fun _ => rfl)
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl, pc_add4 _ 0x11c4 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 <<< 0 = 1#64 by decide]) pR3 ?_
  intro hF
  -- lsl x11, x11, x9
  let M : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R4 : Bool → RegFile := fun b => (R3 b).write 11#5 M
  have pR4 := pub_write (R := R3) pR3 11#5 M (by decide)
  refine cstep htl 0x11c8 (.dataProc2 .W64 .LSLV (.gpr 11#5) (.gpr 11#5) (.gpr 9#5)) R4
    (BitVec.ofNat 64 (0x1001000 + (0x11c8 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hF (fun _ => rfl)
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl, pc_add4 _ 0x11c8 rfl]
      have e11 : (R3 b).read 11#5 = 1#64 := by simp only [R3, R2]; rw [rwn _ _ (by decide), rws]
      have e9 : (R3 b).read 9#5 = zb8 c := by
        simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact h9 b
      dsimp only
      rw [e11, e9]) pR4 ?_
  intro hG
  -- the mask 0x0400100000000001
  let R5 : Bool → RegFile := fun b => (R4 b).write 12#5 0x0000100000000001#64
  have pR5 := pub_write (R := R4) pR4 12#5 0x0000100000000001#64 (by decide)
  refine cstep htl 0x11cc (.moveWide .W64 .MOVK (.gpr 12#5) 0x1000#16 32) R5
    (BitVec.ofNat 64 (0x1001000 + (0x11cc + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hG (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x11cc rfl]
      have e12 : (R4 b).read 12#5 = 1#64 := by simp only [R4, R3]; rw [rwn _ _ (by decide), rws]
      dsimp only
      rw [e12, show ((1#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
        = 0x0000100000000001#64 by decide]) pR5 ?_
  intro hI
  let R6 : Bool → RegFile := fun b => (R5 b).write 12#5 0x0400100000000001#64
  have pR6 := pub_write (R := R5) pR5 12#5 0x0400100000000001#64 (by decide)
  refine cstep htl 0x11d0 (.moveWide .W64 .MOVK (.gpr 12#5) 0x0400#16 48) R6
    (BitVec.ofNat 64 (0x1001000 + (0x11d0 + 4))) (fun _ => fl) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hI (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0x11d0 rfl]
      have e12 : (R5 b).read 12#5 = 0x0000100000000001#64 := rws _ _ _
      dsimp only
      rw [e12, show ((0x0000100000000001#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48
        = 0x0400100000000001#64 by decide]) pR6 ?_
  intro hJ
  -- tst x11, x12
  let N : BitVec 64 := M &&& 0x0400100000000001#64
  let ps : PState := { n := N.msb, z := N == 0#64, c := false, v := false }
  refine cstep htl 0x11d4 (.logicalShift .W64 .ANDS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (0x11d4 + 4))) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hJ (fun _ => rfl)
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl, pc_add4 _ 0x11d4 rfl]
      have e12 : (R6 b).read 12#5 = 0x0400100000000001#64 := rws _ _ _
      have e11 : (R6 b).read 11#5 = M := by
        simp only [R6, R5, R4]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
      dsimp only
      rw [e12, e11]) pR6 ?_
  intro hL
  have hz : ConditionHolds .EQ ps = decide (¬ Dl c) := by
    rw [cond_eq_z]; exact b_delim c hc58
  have ag6 : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 11#5 → j ≠ 12#5 → (R6 b).read j = (X b).regs.read j := by
    intro b j n0 n11 n12
    simp only [R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ n12, rwn _ _ n12, rwn _ _ n11, rwn _ _ n12, rwn _ _ n11, rwn _ _ n0]
  have g0 : ∀ b, (R6 b).read 0#5 = 2#64 := fun b => by
    simp only [R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rws]
  by_cases hdl : Dl c
  case neg =>
    refine cstep htl 0x11d8 (.bCond .EQ 0x774#64) R6 mainEpilogue (fun _ => ps) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hL (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hz, decide_eq_true hdl, if_pos rfl]; rfl) pR6 ?_
    intro hM
    exact exit2 hH hE he hM (fun _ => rfl) g0
  refine cstep htl 0x11d8 (.bCond .EQ 0x774#64) R6 (BitVec.ofNat 64 (0x1001000 + 0x11dc)) (fun _ => ps) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hL (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hz, decide_eq_false (fun h => h hdl)]
      simp only [Bool.false_eq_true, if_false]
      rw [show BitVec.ofNat 64 (0x1001000 + (0x11d4 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x11dc) by decide])
    pR6 ?_
  intro hM
  refine chk_ent hH hE he hM (fun _ => rfl) v hv
    (fun b => (ag6 b 10#5 (by decide) (by decide) (by decide)).trans (h10 b)) c
    (fun b => (ag6 b 9#5 (by decide) (by decide) (by decide)).trans (h9 b)) g0 ch
    (fun b => (ag6 b 8#5 (by decide) (by decide) (by decide)).trans (h8 b)) hch
    (fun b i a1 a2 a3 => by
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
      have n11 : i ≠ 11#5 := fun e => by subst e; simp at a1
      have n12 : i ≠ 12#5 := fun e => by subst e; simp at a1
      exact (ag6 b i n0 n11 n12).trans (hcs b i a1 a2 a3)) hK

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: from the command's entry (`0x1002150`) to the command's branch

```
1002150 ldrb w8, [x27] ; mov w9, #4 ; cmp w8, #'g' ; cinc x11, x9, eq   ; the ':' after the keyword
1002160 add  x9, x27, x11 ; ldrb w10, [x9] ; cmp w10, #':' ; b.ne 1002948
1002170 ldrb w9, [x9, #1] ; sub w10, w9, #0x3a ; cmn w10, #10 ; b.lo 1002948   ; a digit
1002180 add  x11, x27, x11 ; mov x10, xzr ; add x11, x11, #2
100218c the digit loop (`sl_loop`), then `chk_delim`
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_csinc (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m + 1#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

theorem ofNat_add2 (A : BitVec 64) (o : Nat) :
    A + BitVec.ofNat 64 o + (2#12 : BitVec 12).zeroExtend 64 = A + BitVec.ofNat 64 (o + 1 + 1) := by
  rw [show ((2#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 2 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]

/-- **The parse** of `zero:`/`free:`/`aead:`/`getiv:` from the command's entry: the keyword of
`off` letters starting with `ch`, `:`, then the slot number `v` (the spec's `digits`), its end, and
the slot's state. -/
theorem slotop_parse {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) {s : Bool → State} (he : TokEntry H E C env p s)
    (V : Bool → State) (hV : DAt p s (slot p) 0x1002150#64 V)
    (ch : BitVec 8) (hch : ch = 0x61#8 ∨ ch = 0x66#8 ∨ ch = 0x7a#8 ∨ ch = 0x67#8)
    (off : Nat) (hoff : off = if ch = 0x67#8 then 5 else 4)
    (hc0 : tb p 0 = ch) (hcol : tb p off = 0x3a#8) (hlen : off + 1 ≤ (tokStr p).length)
    (hK : ∀ v, isDig (tb p (off + 1)) →
      digits maxLen 0 true ((tokStr p).drop (off + 1)) = some (v, true, []) →
      v < p.slots.length → (entB p v = 1#8 ∨ (entB p v = 2#8 ∧ ch ≠ 0x67#8 ∧ ch ≠ 0x7a#8)) →
      BrK k H E C env p s ch v) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hda := tokEntry_drvAt he
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hRL : ∀ a, tagR p a → MainLocals p a := fun a h => tagR_locals h48 h
  have hV' : CallInv p s V (tagR p) := callInv_monoR hV.inv (fun a h => Or.inl h)
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV'.low.1 i (by simpa [drvSec] using hi)
  have hoff45 : off ≤ 5 := by rw [hoff]; split <;> omega
  let T := tokAddr p
  -- ldrb w8, [x27]
  refine cldr htl 0x1150 .W32 .B8 8#5 (.Offset (.gpr 27#5) 0#64) (T + BitVec.ofNat 64 0) (zb8 ch) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hV' (fun b => by rw [hV.pc b])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((27#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hV.x27 b])
    (fun b => (tok_mem he hV' b 0 (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he hV' b 0 (by omega)).1, hc0]; exact zx_ldb _) ?_
  intro h1
  let R0 : Bool → RegFile := fun b => (V b).regs.write 8#5 (zb8 ch)
  have pR0 := pub_write (R := fun b => (V b).regs) pV 8#5 (zb8 ch) (by decide)
  -- mov w9, #4
  let R1 : Bool → RegFile := fun b => (R0 b).write 9#5 4#64
  have pR1 := pub_write (R := R0) pR0 9#5 4#64 (by decide)
  refine cstep htl 0x1154 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0004#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x1154 + 4))) (fun b => (V b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x1154 rfl,
        show (0x0004#16 : BitVec 16).zeroExtend 64 = 4#64 by decide]) pR1 ?_
  intro h2
  -- cmp w8, #'g'
  let fg := flagsWI .SUBS (zb8 ch) 0x67#12
  refine cstep htl 0x1158 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x067#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + (0x1158 + 4))) (fun _ => fg) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1158 rfl]
      dsimp only
      rw [show (R1 b).read 8#5 = zb8 ch by simp only [R1, R0]; rw [rwn _ _ (by decide), rws]]) pR1 ?_
  intro h3
  -- cinc x11, x9, eq
  have hval : (if ConditionHolds .NE (flagsWI .SUBS (zb8 ch) 0x67#12) = true then (4#64 : BitVec 64)
      else 4#64 + 1#64) = BitVec.ofNat 64 off := by
    rw [b_ne67]
    by_cases hg : ch = 0x67#8
    · rw [decide_eq_false (fun h => h hg), hoff, if_pos hg]
      simp only [Bool.false_eq_true, if_false]
      decide
    · rw [decide_eq_true hg, hoff, if_neg hg]
      simp only [if_true]
  let R2 : Bool → RegFile := fun b => (R1 b).write 11#5 (BitVec.ofNat 64 off)
  have pR2 := pub_write (R := R1) pR1 11#5 (BitVec.ofNat 64 off) (by decide)
  refine cstep htl 0x115c (.condSelect .W64 .CSINC (.gpr 11#5) (.gpr 9#5) (.gpr 9#5) .NE) R2
    (BitVec.ofNat 64 (0x1001000 + (0x115c + 4))) (fun _ => fg) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_csinc _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0x115c rfl]
      have e9 : (R1 b).read 9#5 = 4#64 := rws _ _ _
      dsimp only
      rw [e9, hval]) pR2 ?_
  intro h4
  -- add x9, x27, x11
  have e27 : ∀ b, (V b).regs.read 27#5 = T := hV.x27
  let R3 : Bool → RegFile := fun b => (R2 b).write 9#5 (T + BitVec.ofNat 64 off)
  have pR3 := pub_write (R := R2) pR2 9#5 (T + BitVec.ofNat 64 off) (by decide)
  refine cstep htl 0x1160 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 27#5) (.gpr 11#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x1160 + 4))) (fun _ => fg) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x1160 rfl]
      have e11 : (R2 b).read 11#5 = BitVec.ofNat 64 off := rws _ _ _
      have e27' : (R2 b).read 27#5 = T := by
        simp only [R2, R1, R0]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact e27 b
      dsimp only
      rw [e11, e27']) pR3 ?_
  intro h5
  -- ldrb w10, [x9]
  refine cldr htl 0x1164 .W32 .B8 10#5 (.Offset (.gpr 9#5) 0#64) (T + BitVec.ofNat 64 off)
    (zb8 (0x3a#8)) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h5 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R3 b).read 9#5 + 0#64, none) = _
      rw [rws, BitVec.add_zero])
    (fun b => (tok_mem he h5 b off (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h5 b off (by omega)).1, hcol]; exact zx_ldb _) ?_
  intro h6
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 (zb8 0x3a#8)
  have pR4 := pub_write (R := R3) pR3 10#5 (zb8 0x3a#8) (by decide)
  -- cmp w10, #':'
  let fc := flagsWI .SUBS (zb8 0x3a#8) 0x3a#12
  refine cstep htl 0x1168 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x1168 + 4))) (fun _ => fc) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x1168 rfl]
      dsimp only
      rw [show (R4 b).read 10#5 = zb8 0x3a#8 from rws _ _ _]) pR4 ?_
  intro h7
  -- b.ne (not taken)
  refine cstep htl 0x116c (.bCond .NE 0x7dc#64) R4 (BitVec.ofNat 64 (0x1001000 + (0x116c + 4)))
    (fun _ => fc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [show ConditionHolds .NE fc = false by decide]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x116c rfl]) pR4 ?_
  intro h8
  -- ldrb w9, [x9, #1]
  have hl1 : off + 1 ≤ (tokStr p).length := hlen
  let d1 := tb p (off + 1)
  refine cldr htl 0x1170 .W32 .B8 9#5 (.Offset (.gpr 9#5) 1#64) (T + BitVec.ofNat 64 (off + 1))
    (zb8 d1) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h8 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 9#5 + 1#64, none) = _
      rw [rwn _ _ (by decide), rws, addr_succ])
    (fun b => (tok_mem he h8 b (off + 1) hl1).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h8 b (off + 1) hl1).1]; exact zx_ldb _) ?_
  intro h9
  let R5 : Bool → RegFile := fun b => (R4 b).write 9#5 (zb8 d1)
  have pR5 := pub_write (R := R4) pR4 9#5 (zb8 d1) (by decide)
  -- sub w10, w9, #0x3a
  let R6 : Bool → RegFile := fun b => (R5 b).write 10#5 (subwI (zb8 d1) 0x3a#12)
  have pR6 := pub_write (R := R5) pR5 10#5 (subwI (zb8 d1) 0x3a#12) (by decide)
  refine cstep htl 0x1174 (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 0x03a#12 false) R6
    (BitVec.ofNat 64 (0x1001000 + (0x1174 + 4))) (fun _ => fc) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x1174 rfl]
      dsimp only
      rw [show (R5 b).read 9#5 = zb8 d1 from rws _ _ _]) pR6 ?_
  intro h10
  -- cmn w10, #10
  let fd := flagsWI .ADDS (subwI (zb8 d1) 0x3a#12) 0xa#12
  refine cstep htl 0x1178 (.addSubImm .W32 .ADDS .xzr (.gpr 10#5) 0x00a#12 false) R6
    (BitVec.ofNat 64 (0x1001000 + (0x1178 + 4))) (fun _ => fd) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl, pc_add4 _ 0x1178 rfl]
      dsimp only
      rw [show (R6 b).read 10#5 = subwI (zb8 d1) 0x3a#12 from rws _ _ _]) pR6 ?_
  intro h11
  by_cases hdg : isDig d1
  case neg =>
    refine cstep htl 0x117c (.bCond .CC 0x7cc#64) R6 0x1002948#64
      (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ccd, decide_eq_true hdg, if_pos rfl]; rfl) pR6 ?_
    intro h12
    exact malformed_R hH hE he hRL h12 (fun _ => rfl)
  refine cstep htl 0x117c (.bCond .CC 0x7cc#64) R6 (BitVec.ofNat 64 (0x1001000 + (0x117c + 4)))
    (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ccd, decide_eq_false (fun h => h hdg)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x117c rfl]) pR6 ?_
  intro h12
  -- add x11, x27, x11
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 (T + BitVec.ofNat 64 off)
  have pR7 := pub_write (R := R6) pR6 11#5 (T + BitVec.ofNat 64 off) (by decide)
  refine cstep htl 0x1180 (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 27#5) (.gpr 11#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (0x1180 + 4))) (fun _ => fd) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h12 (fun _ => rfl)
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x1180 rfl]
      have e11 : (R6 b).read 11#5 = BitVec.ofNat 64 off := by
        simp only [R6, R5, R4, R3]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
      have e27' : (R6 b).read 27#5 = T := by
        simp only [R6, R5, R4, R3, R2, R1, R0]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact e27 b
      dsimp only
      rw [e11, e27']) pR7 ?_
  intro h13
  -- mov x10, xzr
  let R8 : Bool → RegFile := fun b => (R7 b).write 10#5 0#64
  have pR8 := pub_write (R := R7) pR7 10#5 0#64 (by decide)
  refine cstep htl 0x1184 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) R8
    (BitVec.ofNat 64 (0x1001000 + (0x1184 + 4))) (fun _ => fd) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h13 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0x1184 rfl]) pR8 ?_
  intro h14
  -- add x11, x11, #2
  let R9 : Bool → RegFile := fun b => (R8 b).write 11#5 (T + BitVec.ofNat 64 (off + 1 + 1))
  have pR9 := pub_write (R := R8) pR8 11#5 (T + BitVec.ofNat 64 (off + 1 + 1)) (by decide)
  refine cstep htl 0x1188 (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 11#5) 0x002#12 false) R9
    (BitVec.ofNat 64 (0x1001000 + (0x1188 + 4))) (fun _ => fd) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h14 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0x1188 rfl]
      have e11 : (R8 b).read 11#5 = T + BitVec.ofNat 64 off := by
        simp only [R8, R7]; rw [rwn _ _ (by decide), rws]
      dsimp only
      rw [e11, ofNat_add2]) pR9 ?_
  intro h15
  -- the registers at the loop head
  have ag9 : ∀ b (j : BitVec 5), j.toNat ≥ 12 → (R9 b).read j = (V b).regs.read j := by
    intro b j hj
    have n8 : j ≠ 8#5 := fun e => by subst e; simp at hj
    have n9 : j ≠ 9#5 := fun e => by subst e; simp at hj
    have n10 : j ≠ 10#5 := fun e => by subst e; simp at hj
    have n11 : j ≠ 11#5 := fun e => by subst e; simp at hj
    simp only [R9, R8, R7, R6, R5, R4, R3, R2, R1, R0]
    rw [rwn _ _ n11, rwn _ _ n10, rwn _ _ n11, rwn _ _ n10, rwn _ _ n9, rwn _ _ n10, rwn _ _ n9,
      rwn _ _ n11, rwn _ _ n9, rwn _ _ n8]
  have csV : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (R9 b).read i = (s b).regs.read i := fun b i a1 a2 a3 =>
    (ag9 b i (by omega)).trans (hV.cs b i a1 a2 a3)
  have hlt : off + 1 < (tokStr p).length := tb_lt_of_nz hl1 (isDig_nz hdg)
  have hhead : SlHead p s (fun b => { V b with regs := R9 b, pc := BitVec.ofNat 64 (0x1001000 + (0x1188 + 4)), pstate := fd }) (tagR p) (off + 1) 0 :=
    ⟨h15, fun _ => rfl, fun b j hj => tok_mem he h15 b j hj, hdg, hlt, Nat.zero_le _,
      fun b => by show (R9 b).read 10#5 = _; simp only [R9, R8]; rw [rwn _ _ (by decide), rws],
      fun b => rws _ _ _,
      fun b => by
        show (R9 b).read 9#5 = _
        simp only [R9, R8, R7, R6, R5]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws],
      fun b => by
        rw [show ({ V b with regs := R9 b, pc := BitVec.ofNat 64 (0x1001000 + (0x1188 + 4)), pstate := fd } : State).regs = R9 b from rfl,
          csV b 21#5 (by decide) (by decide) (by decide)]
        exact (hda b).2.2.2.1.trans (by rw [maxLen_eq]),
      fun b => by
        rw [show ({ V b with regs := R9 b, pc := BitVec.ofNat 64 (0x1001000 + (0x1188 + 4)), pstate := fd } : State).regs = R9 b from rfl,
          csV b 22#5 (by decide) (by decide) (by decide)]
        exact (hda b).2.2.2.2.1,
      fun b => by
        rw [show ({ V b with regs := R9 b, pc := BitVec.ofNat 64 (0x1001000 + (0x1188 + 4)), pstate := fd } : State).regs = R9 b from rfl,
          csV b 20#5 (by decide) (by decide) (by decide)]
        exact (hda b).2.2.1⟩
  refine sl_loop htl ((tokStr p).length) (off + 1) 0 _ (by omega) hhead
    (fun _ Y hY hpY _ _ => malformed_R hH hE he hRL hY (fun b => by rw [hpY b])) ?_
  intro x' r hdig Y hY hpY agY hmY hrl h10Y h11Y h9Y hxle
  have agY' : ∀ b (j : BitVec 5), j.toNat ≥ 13 → (Y b).regs.read j = (R9 b).read j := fun b j hj =>
    agY b j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at hj))
  refine chk_delim hH hE he hY hpY x' hxle h10Y _ h9Y ch
    (fun b => by
      rw [agY b 8#5 (by decide)]
      show (R9 b).read 8#5 = _
      simp only [R9, R8, R7, R6, R5, R4, R3, R2, R1, R0]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rws]) hch
    (fun b i a1 a2 a3 => (agY' b i (by omega)).trans (csV b i (by omega) a2 a3)) ?_
  intro hvl hent hc
  obtain ⟨kk, hkk⟩ := digits_suffix _ _ _ _ _ _ hdig
  have hr : r = [] := rest_nil ⟨off + 1 + kk, by rw [hkk, List.drop_drop]⟩ hc
  subst hr
  exact hK x' hdg hdig hvl hent

end Q804.Slotop

end
end

section
section
/-!
# q796: M17 (`drvOk_of_families`) with `query:` (q788), `clear`, `err` and `taglen:` (q796) proved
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
# q804 `slotop`: list facts about the slot table (`List.set` and `filterMap`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

/-- The contexts of a table after replacing a context by one with the same object. -/
theorem fm_set_q : ∀ (l : List (Option SlotPub)) (v : Nat) (y y' : SlotPub),
    l[v]? = some (some y) → y'.q = y.q →
    ((l.set v (some y')).filterMap id).map SlotPub.q = (l.filterMap id).map SlotPub.q
  | [], v, y, y', h, _ => by simp at h
  | a :: l, 0, y, y', h, hq => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hq]
  | a :: l, v + 1, y, y', h, hq => by
    simp only [List.getElem?_cons_succ] at h
    have ih := fm_set_q l v y y' h hq
    cases a with
    | none => simpa using ih
    | some z => simpa using ih

/-- The contexts of a table after freeing slot `v`. -/
theorem fm_set_none : ∀ (l : List (Option SlotPub)) (v : Nat) (y : SlotPub),
    l[v]? = some (some y) →
    ∃ A B, l.filterMap id = A ++ y :: B ∧ (l.set v none).filterMap id = A ++ B
  | [], v, y, h => by simp at h
  | a :: l, 0, y, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], l.filterMap id, by simp, by simp⟩
  | a :: l, v + 1, y, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := fm_set_none l v y h
    cases a with
    | none => exact ⟨A, B, by simpa using h1, by simpa using h2⟩
    | some z => exact ⟨z :: A, B, by simp [h1], by simp [h2]⟩

/-- Two different slots holding contexts hold different objects. -/
theorem slots_q_ne : ∀ (l : List (Option SlotPub)) (j v : Nat) (x y : SlotPub),
    ((l.filterMap id).map SlotPub.q).Nodup → l[j]? = some (some x) → l[v]? = some (some y) →
    j ≠ v → x.q ≠ y.q
  | [], j, v, x, y, _, h, _, _ => by simp at h
  | a :: l, 0, 0, x, y, _, _, _, hne => absurd rfl hne
  | a :: l, 0, v + 1, x, y, hn, hj, hv, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [List.getElem?_cons_succ] at hv
    simp only [List.filterMap_cons, id, List.map_cons, List.nodup_cons] at hn
    intro e
    apply hn.1
    rw [e]
    exact List.mem_map.2 ⟨y, List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hv, rfl⟩, rfl⟩
  | a :: l, j + 1, 0, x, y, hn, hj, hv, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    simp only [List.getElem?_cons_succ] at hj
    simp only [List.filterMap_cons, id, List.map_cons, List.nodup_cons] at hn
    intro e
    apply hn.1
    rw [← e]
    exact List.mem_map.2 ⟨x, List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hj, rfl⟩, rfl⟩
  | a :: l, j + 1, v + 1, x, y, hn, hj, hv, hne => by
    simp only [List.getElem?_cons_succ] at hj hv
    refine slots_q_ne l j v x y ?_ hj hv (fun e => hne (by rw [e]))
    cases a with
    | none => simpa using hn
    | some z => simp only [List.filterMap_cons, id, List.map_cons, List.nodup_cons] at hn; exact hn.2

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: `DrvMem` after a store into one entry of the slot table

`drvMem_tab`: from `DrvMem` at `s₀`, a later state whose bytes differ only in table entry `v`
(16 bytes at `tab + 16 v`), same permissions, operating system, `sp`, gives `DrvMem` for the
parameter whose slots are `sl` (entry `v` as the new memory holds it, the others unchanged),
given its `DrvBlocks` and that its contexts' objects are old ones.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The 16 bytes of table entry `v`. -/
def EntK (p : DrvArgs) (v : Nat) (a : BitVec 64) : Prop :=
  InRange (p.tab + BitVec.ofNat 64 (16 * v)) 16 a

/-- Facts on the table block. -/
theorem tab_facts {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {v : Nat} (hv : v < p.slots.length) :
    (p.tab, 16 * p.cap) ∈ p.L ∧ (p.tab, 16 * p.cap) ∉ p.O ∧ p.tab.toNat + 16 * p.cap ≤ 2 ^ 48 ∧
    v < p.cap ∧ (∀ a, InRange p.tab (16 * p.cap) a → IsRw s.mem a ∧ ¬ env.others a ∧ ¬ InImage a) := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  have hcap : p.cap ≠ 0 := by omega
  have hT := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  exact ⟨hT.1, hT.2, (hlive _ hT.1).1, by omega, (hlive _ hT.1).2⟩

theorem entK_tab {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {v : Nat} (hv : v < p.slots.length) {a : BitVec 64} (ha : EntK p v a) :
    InRange p.tab (16 * p.cap) a := by
  obtain ⟨-, -, hb, hvc, -⟩ := tab_facts hH hd hv
  unfold EntK InRange at *
  rw [toNat_add_ofNat _ _ (by omega)] at ha
  omega

/-- Byte `o` of entry `j` is in entry `v` only if `j = v`. -/
theorem entK_off {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {v j o : Nat} (hv : v < p.slots.length) (hj : j < p.slots.length) (ho : o < 16)
    (h : EntK p v (p.tab + BitVec.ofNat 64 (16 * j + o))) : j = v := by
  obtain ⟨-, -, hb, hvc, -⟩ := tab_facts hH hd hv
  have hjc := (tab_facts hH hd hj).2.2.2.1
  unfold EntK InRange at h
  have e1 : (p.tab + BitVec.ofNat 64 (16 * j + o)).toNat = p.tab.toNat + (16 * j + o) :=
    toNat_add_ofNat _ _ (by omega)
  have e2 : (p.tab + BitVec.ofNat 64 (16 * v)).toNat = p.tab.toNat + 16 * v :=
    toNat_add_ofNat _ _ (by omega)
  rw [e1, e2] at h
  omega

theorem drvMem_tab {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s₀ s : State}
    (hd : DrvMem H E env p s₀) (v : Nat) (hv : v < p.slots.length)
    (sl : List (Option SlotPub)) (hlen : sl.length = p.slots.length)
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ EntK p v a → s.mem.read8 a = s₀.mem.read8 a)
    (hos : s.os = s₀.os) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hent : ∀ j (h : j < sl.length), j ≠ v → sl[j] = p.slots[j]'(by omega))
    (hentv : ∀ (h : v < sl.length), SlotEntryAt s.mem p.tab v (sl[v]'h))
    (hB' : DrvBlocks { p with slots := sl })
    (hq : ∀ x ∈ ({ p with slots := sl } : DrvArgs).ctxs, ∃ y ∈ p.ctxs, y.q = x.q) :
    DrvMem H E env { p with slots := sl } s := by
  have hd' := hd
  obtain ⟨tL, tO, tb48, tvc, tlive⟩ := tab_facts hH hd hv
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have kT : ∀ a, EntK p v a → InRange p.tab (16 * p.cap) a := fun a ha => entK_tab hH hd' hv ha
  have nOth : ∀ a, env.others a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => (tlive a (kT a h)).2.1 ha)
  have nImg : ∀ a, InImage a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => (tlive a (kT a h)).2.2 ha)
  have nLive : ∀ e ∈ p.L, e ≠ (p.tab, 16 * p.cap) → ∀ a, InRange e.1 e.2 a →
      s.mem.read8 a = s₀.mem.read8 a := fun e he hne a ha =>
    hby a (fun h => live_disj hl.1 he tL hne a ha (kT a h))
  have rd : ∀ a, IsReadable s₀.mem a → IsReadable s.mem a := fun a h =>
    isReadable_of_pv (hpv a).1 (hpv a).2 h
  have rw' : ∀ a, IsRw s₀.mem a → IsRw s.mem a := fun a h => isRw_of_pv (hpv a).1 (hpv a).2 h
  have imgLe : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → InImage (x + BitVec.ofNat 64 j)) →
      readLe s.mem x n = readLe s₀.mem x n := fun x n h =>
    readLe_congr fun j hj => nImg _ (h j hj)
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha => nOth a (dAo a ha)
  refine ⟨hst, hsp.trans d2, ?_, ?_, hB', ?_, ?_, ?_, ?_, ?_, ?_, by show sl.length ≤ p.cap; omega, dC0,
    ?_, ?_, dAb, dPb, hos ▸ dIn, hos ▸ dOut, fun a ha => ⟨(dReg a ha).1, rw' a (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the allocator's representation
    refine hH.frame env p.L p.R p.b p.n p.t s₀ s dH ⟨fun a => hpv a, fun a hnl _ _ => ?_,
      by rw [hos], by rw [hos], by show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos], htp⟩
    exact hby a (fun h => hnl ⟨_, tL, kT a h⟩)
  · -- the error queue's
    refine hE.frame env p.O p.Q s₀ s dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact nImg a (errStatic_image ha)
    · exact nLive e (dB.2.2.1 e he) (fun h => tO (h ▸ he)) a ha
  · -- the contexts' size prefixes
    intro x hx
    obtain ⟨y, hy, hyq⟩ := hq x hx
    rw [← hyq, ← dPre y hy]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 y hy
    have hb := (hlive _ hL).1
    have hne : ctxBlock y ≠ (p.tab, 16 * p.cap) := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    refine readLe_congr fun j hj => nLive _ hL hne _ (inRange_off _ _ _ (by simp [ctxBlock]; omega)
      (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rd a (dHk a ha).1, (nImg a (hooks_image ha)).trans (dHk a ha).2⟩
  · refine ⟨htp.trans dEnv.1, fun a ha => rw' a (dEnv.2.1 a ha), fun a ha => ?_⟩
    refine (nImg a ?_).trans (dEnv.2.2 a ha)
    simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
    omega
  · rw [← dSl]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals; exact (inRange_off slotsAddr 24 j (by omega) (by decide)))
  · show readLe s.mem nslotsAddr 8 = sl.length
    rw [hlen, ← dNs]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (8 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · rw [← dCap]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (16 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · -- the table's entries
    intro j hj
    by_cases hjv : j = v
    · subst hjv; exact hentv hj
    have hj' : j < p.slots.length := by simp only at hj; omega
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      hby _ (fun h => hjv (entK_off hH hd' hv hj' ho h))
    have h0 := dEnt j hj'
    show SlotEntryAt s.mem p.tab j (sl[j]'hj)
    rw [hent j hj hjv]
    revert h0
    cases p.slots[j]'hj' with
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

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: crossing a context-API call that may change the slot's own context

`apiPost_gen`: q796's `apiPost_facts` without its `hkeep` (the call keeps the slot's context);
instead of the interpreter view it gives that every other context is kept.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- After a context call without allocator requests entered at `T` (reached from the token's
entry `s₀` through a frame of the scratch stack and `R ⊆` `main`'s locals), whose outputs and cells
lie in `R` and which keeps the slot object's context. -/
theorem apiPost_gen {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    (hC : CtxOk prog H E C) {s₀ T U : State} {R : BitVec 64 → Prop}
    (hdT : DrvMem H E env p T)
    (hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R)
    (hfr0 : MemFrame (fun a => DrvScratch p a ∨ R a) s₀ T) (hR : ∀ a, R a → MainLocals p a)
    (hos0 : T.os = s₀.os) (htp0 : T.tpidrEl0 = s₀.tpidrEl0)
    {na : Nat} {pp : ApiArgs} (hpp : ApiFrom p na pp) {x : SlotPub} (hx : x ∈ p.ctxs)
    (hq : pp.q = x.q) {sh : Shape} (hal : sh.allocs = [])
    (hout : ∀ y ∈ sh.outs ++ sh.cells.map cellBuf, ∀ a, InBuf y a → R a)
    {w : Live × List (BitVec 32)} (hk : EnvKept T U) (hpost : ApiPost H E env pp sh [] w T U) :
    DrvFrame env p s₀ U ∧
    p.b + drvUsedPhys p ≤ (errNext p w.1 w.2).b + drvUsedPhys (errNext p w.1 w.2) ∧
    p.n + drvUsedCount p ≤ (errNext p w.1 w.2).n + drvUsedCount (errNext p w.1 w.2) ∧
    p.t + drvUsedBytes p ≤ (errNext p w.1 w.2).t + drvUsedBytes (errNext p w.1 w.2) ∧
    DrvMem H E env (errNext p w.1 w.2) U ∧
    (∀ y ∈ p.ctxs, y.q ≠ x.q → ∀ c, C env y.q c T → C env y.q c U) ∧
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
  · intro y hy hqq c hc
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

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the interpreter view and the secrets when one slot changes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `DrvRep` slot by slot. -/
theorem drvRep_get {s : State} {st : St} (hr : DrvRep C env p s st) (j : Nat) (h1 : j < p.slots.length)
    (h2 : j < st.slots.length) : SlotRep C env s (p.slots[j]'h1) (st.slots[j]'h2) :=
  hr.2.2 (p.slots[j], st.slots[j]) (by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩)

theorem drvRep_of_get {p' : DrvArgs} {s : State} {st : St} (hpos : st.pos = p'.pos)
    (hlen : st.slots.length = p'.slots.length)
    (h : ∀ j (h1 : j < p'.slots.length) (h2 : j < st.slots.length),
      SlotRep C env s (p'.slots[j]'h1) (st.slots[j]'h2)) : DrvRep C env p' s st := by
  refine ⟨hpos, hlen, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [List.length_zip] at hj
  simp only [List.getElem_zip]
  exact h j (by omega) (by omega)

/-- One slot replaced, the others' contexts kept from `s` to `s'`. -/
theorem drvRep_set (hN : (p.ctxs.map SlotPub.q).Nodup) {s s' : State} {st : St}
    (hr : DrvRep C env p s st) {v : Nat} {x : SlotPub} (hx : p.slots[v]? = some (some x))
    (hk : ∀ y ∈ p.ctxs, y.q ≠ x.q → ∀ c, C env y.q c s → C env y.q c s')
    (x' : Option SlotPub) (c' : Option Ctx) (hv' : SlotRep C env s' x' c')
    (p' : DrvArgs) (hp' : p'.slots = p.slots.set v x') (hpos : p'.pos = p.pos) :
    DrvRep C env p' s' { st with slots := st.slots.set v c' } := by
  have hlen := hr.2.1
  refine drvRep_of_get (by rw [hpos]; exact hr.1) (by simp [hp', hlen]) fun j h1 h2 => ?_
  have h1' : j < p.slots.length := by rw [hp'] at h1; simpa using h1
  have h2' : j < st.slots.length := by simpa using h2
  by_cases hjv : j = v
  · subst hjv
    simp only [hp', List.getElem_set_self]
    exact hv'
  · have e1 : p'.slots[j]'h1 = p.slots[j]'h1' := by
      simp only [hp']; rw [List.getElem_set_ne (fun e => hjv e.symm)]
    have e2 : ({ st with slots := st.slots.set v c' } : St).slots[j]'h2 = st.slots[j]'h2' := by
      simp only; rw [List.getElem_set_ne (fun e => hjv e.symm)]
    rw [e1, e2]
    have hrj := drvRep_get hr j h1' h2'
    revert hrj
    cases hpj : p.slots[j]'h1' with
    | none => cases st.slots[j]'h2' <;> simp [SlotRep]
    | some y =>
      cases st.slots[j]'h2' with
      | none => simp [SlotRep]
      | some c =>
        rintro ⟨hc, r2, r3, r4⟩
        refine ⟨hk y (mem_ctxs (List.mem_of_getElem? (by rw [List.getElem?_eq_getElem h1', hpj])))
          (slots_q_ne p.slots j v y x hN (by rw [List.getElem?_eq_getElem h1', hpj]) hx hjv) c hc,
          r2, r3, r4⟩

/-- `drvSec` grows with the contexts' objects. -/
theorem drvSec_sub {p' : DrvArgs} (hq : ∀ x ∈ p.ctxs, ∃ y ∈ p'.ctxs, y.q = x.q)
    (hlo : p'.stackLo = p.stackLo) (hsp : p'.sp = p.sp) :
    (drvSec p false).Sub (drvSec p' false) := by
  refine ⟨fun i hi => hi, fun i hi => hi, fun _ _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  rcases ha with ⟨x, hx, hc⟩ | h
  · obtain ⟨y, hy, hyq⟩ := hq x hx
    exact Or.inl ⟨y, hy, by rw [hyq]; exact hc⟩
  · right; unfold DrvScratch at h ⊢; rw [hlo, hsp]; exact h

theorem mem_q_of_map {l l' : List SlotPub} (h : l'.map SlotPub.q = l.map SlotPub.q) :
    ∀ x ∈ l, ∃ y ∈ l', y.q = x.q := fun x hx => by
  have : x.q ∈ l'.map SlotPub.q := by rw [h]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  exact ⟨y, hy, e⟩

/-- `DrvBlocks` depends on the contexts only through their objects. -/
theorem drvBlocks_q {p' : DrvArgs} (hB : DrvBlocks p) (hq : p'.ctxs.map SlotPub.q = p.ctxs.map SlotPub.q)
    (hL : p'.L = p.L) (hO : p'.O = p.O) (hT : p'.tableBlock = p.tableBlock) : DrvBlocks p' := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have cb : ∀ x : SlotPub, ctxBlock x = (x.q - 8#64, ctxSize + 8) := fun _ => rfl
  refine ⟨hL ▸ b1, hq ▸ b2, fun e he => ?_, fun e he => ?_, fun x hx => ?_, fun e he => ?_⟩
  · rw [hL]; rw [hO] at he; exact b3 e he
  · rw [hT] at he; rw [hL, hO]; exact b4 e he
  · obtain ⟨y, hy, hyq⟩ := mem_q_of_map hq.symm x hx
    rw [hL, hO, cb, ← hyq]; exact b5 y hy
  · rw [hL] at he
    rcases b6 e he with h | h | ⟨y, hy, rfl⟩
    · exact Or.inl (hO ▸ h)
    · exact Or.inr (Or.inl (hT ▸ h))
    · obtain ⟨z, hz, hzq⟩ := mem_q_of_map hq y hy
      exact Or.inr (Or.inr ⟨z, hz, by rw [cb, cb, hzq]⟩)

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `zero:` branch (`0x1002240`)

```
1002240 ldr  x0, [x19]              ; the slot's context
1002244 bl   EVP_AEAD_CTX_zero
1002248 mov  w8, #2
100224c strb w8, [x19, #9]          ; live := ZEROED
1002250 b    0x1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem slot_lt {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) : v < p.slots.length := by
  rcases Nat.lt_or_ge v p.slots.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hy; cases hy

/-- A context object is off the table. -/
theorem ctxObj_not_tab {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {v : Nat} (hv : v < p.slots.length) {y : SlotPub} (hy : y ∈ p.ctxs) {a : BitVec 64}
    (ha : CtxObj y.q a) : ¬ InRange p.tab (16 * p.cap) a := by
  obtain ⟨tL, -, -, -, -⟩ := tab_facts hH hd hv
  have hl := hH.live env p.L p.R p.b p.n p.t s hd.2.2.1
  have hyL := (hd.2.2.2.2.1.2.2.2.2.1 y hy).1
  have hne : ctxBlock y ≠ (p.tab, 16 * p.cap) := fun h => by
    have := congrArg Prod.snd h
    simp only [ctxBlock, ctxSize] at this
    omega
  exact live_disj hl.1 hyL tL hne a (ctxObj_block (hl.2 _ hyL).1 ha).1

/-- A context object is off `main`'s frame and the scratch stack. -/
theorem ctxObj_not_main {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj y.q a) :
    ¬ (MainFrame p a ∨ DrvScratch p a) := fun h => by
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ((slot_obj hH hd hy).2.2.2.2 a ha).2 (hreg a h).1

/-- `drvUsed*` depend on the contexts only through their number. -/
theorem drvUsed_eq {p p' : DrvArgs} (hO : p'.O = p.O) (hc : p'.cap = p.cap) (ht : p'.tab = p.tab)
    (hl : p'.ctxs.length = p.ctxs.length) :
    drvUsedPhys p' = drvUsedPhys p ∧ drvUsedCount p' = drvUsedCount p ∧
      drvUsedBytes p' = drvUsedBytes p := by
  simp only [drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock, hO, hc, ht, hl]
  exact ⟨trivial, trivial, trivial⟩

theorem ea9 (x : BitVec 64) (v : Nat) : x + BitVec.ofNat 64 (16 * v) + 9#64 = x + BitVec.ofNat 64 (16 * v + 9) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `ldr x0, [x19]`: the slot's context pointer. -/
theorem slot_q {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) :
    s.mem.read64 (p.tab + BitVec.ofNat 64 (16 * v)) = y.q ∧
    s.mem.canRead (p.tab + BitVec.ofNat 64 (16 * v)) 8 = true := by
  have hvl := slot_lt hy
  refine ⟨?_, canRead_rw (tab_rw hH hd hvl)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, dEnt, -⟩ := hd
  have e := dEnt v hvl
  rw [List.getElem?_eq_getElem hvl] at hy
  rw [Option.some.inj hy] at e
  apply BitVec.eq_of_toNat_eq
  rw [readLe_read64, e.1]

/-- The interpreter's slot `v` from `DrvRep`. -/
theorem drvRep_slot' {s : State} {st : St} (hr : DrvRep C env p s st) {v : Nat} {y : SlotPub}
    (hy : p.slots[v]? = some (some y)) :
    ∃ c, st.slots[v]? = some (some c) ∧
      C env y.q c s ∧ c.aead = y.aead ∧ c.tagLen = y.tagLen ∧ c.zeroed = y.zeroed := by
  have hvl := slot_lt hy
  have hv2 : v < st.slots.length := by rw [hr.2.1]; exact hvl
  have h := drvRep_get hr v hvl hv2
  have e1 : p.slots[v]'hvl = some y := by
    rw [List.getElem?_eq_getElem hvl] at hy; exact Option.some.inj hy
  rw [e1] at h
  rw [List.getElem?_eq_getElem hv2]
  revert h
  cases st.slots[v]'hv2 with
  | none => simp [SlotRep]
  | some c => intro h; exact ⟨c, rfl, h⟩

theorem ne_of_toNat_ne {a b : BitVec 64} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-- **`zero:`** from `bl EVP_AEAD_CTX_zero` (entered at `T`). -/
theorem zero_call {k : State → State}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {T : Bool → State} (hT : CallInv p s T (tagR p)) (hpcT : ∀ b, (T b).pc = ctxZeroAddr)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) (hz : y.zeroed = false)
    (h0 : ∀ b, (T b).regs.read 0#5 = y.q)
    (h30 : ∀ b, (T b).regs.read 30#5 = 0x1002248#64)
    (h19 : ∀ b, (T b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (T b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.zero v)) :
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
  have hbyT : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hT.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2
  have hdT : ∀ b, DrvMem H E env p (T b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hT.good b).2.1 ((hT.sp b).trans (hd b).2.1.symm) (hT.pv b)
      (hbyT b) (hT.os b) (hT.tp b)
  have hvl : v < p.slots.length := slot_lt hy
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  let pp : ApiArgs := apiOf p 1 y
  have hppF : ApiFrom p 1 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine treach_call (hC.zero env) pp hpcT (fun b => (hT.good b).2.1) hT.il
    (fun b hc => ?_) (fun b => ⟨hT.envok b, (hT.good b).2.2, ?_, ?_, ?_⟩) ?_
    (fun b => by have := hst b; rwa [← hT.sp b] at this) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · have e : (T b).regs.read 30 = 0x1002248#64 := h30 b
      rw [hpcT b, e] at hc; exact absurd hc (by decide)
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
  · show (T b).sp.toNat % 16 = 0
    rw [hT.sp b]; exact hal
  · have e : (T b).regs.read 30 = 0x1002248#64 := h30 b
    rw [e]; decide
  · -- the precondition
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT.pv b) (hbyT b) hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := ctxOnlyShape pp) (hdT b) hcr hppF rfl rfl rfl
      (by simp [ctxOnlyShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [ctxOnlyShape])⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hq0, ctxBlock y, hbL, hbO, fun a h => (hobj a h).1⟩, c, hc1, hc2, hc3, hc4⟩
    · simp only [ctxOnlyShape, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      exact h0 b
    all_goals (try simp [ctxOnlyShape, Shape.all])
  · show LowEq (secA p 1) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 1) (fun i hi => ?_) hT.low
    have e : i = 0#5 := by
      apply BitVec.eq_of_toNat_eq; show i.toNat = 0; omega
    rw [e, h0, h0]
  intro w U hcsU hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1.1
  have hF := fun b => apiPost_gen hH hE hC (hdT b) hcr (hT.fr b)
    (fun a ha => tagR_locals h48 ha) (hT.os b) (hT.tp b) hppF hy' rfl (sh := ctxOnlyShape pp) rfl
    (fun x hx => by simp [ctxOnlyShape] at hx) (hpost b).1 (hpost b).2.2.1
  let p1 : DrvArgs := errNext p w.1 w.2
  have hDU : ∀ b, DrvMem H E env p1 (U b) := fun b => (hF b).2.2.2.2.1
  have hgU : Good U := fun b => ⟨code_of_loaded (hilU b), (hab b).1,
    by rw [(hpost b).2.1]; exact (hT.good b).2.2⟩
  have hsub : ((apiSecOut pp (ctxOnlyShape pp) (fun _ => False) (T false)).minusMem
      (CtxObj pp.q)).Sub (drvSec p1 false) := by
    have h := apiSecOut_sub (hT.sp false) hppF hy' rfl (sh := ctxOnlyShape pp)
      (fun x hx => by simp [ctxOnlyShape] at hx) (p' := p1) rfl rfl rfl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => h.2.2.2.2 a ha.1⟩
  have lowU : LowEq (drvSec p1 false) (U false) (U true) := lowEq_mono hsub hlowU
  have hCU : CallInv p1 U U (fun _ => False) :=
    ⟨hgU, hilU, fun b => (hDU b).2.1, fun b => (hDU b).2.2.2.2.2.2.2.1, fun b => memFrame_refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, lowU⟩
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x1248) := fun b => by
    have e : (T b).regs.read 30 = 0x1002248#64 := h30 b
    rw [(hab b).2.1, e]
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => (hab b).2.2.2.1 i h1 h2
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => lowU.1 i (by simpa [drvSec] using hi)
  -- mov w8, #2
  let R1 : Bool → RegFile := fun b => (U b).regs.write 8#5 2#64
  have pR1 := pub_write (R := fun b => (U b).regs) pU 8#5 2#64 (by decide)
  refine cstep htl 0x1248 (.moveWide .W32 .MOVZ (.gpr 8#5) 2#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + 0x124c)) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hCU hpcU
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpcU b]; rfl) pR1 ?_
  intro h1
  -- strb w8, [x19, #9]
  let ea : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * v + 9)
  obtain ⟨tL, tO, tb48, tvc, tlive⟩ := tab_facts hH (hdT false) hvl
  have hea : InRange p.tab (16 * p.cap) ea := inRange_off _ _ _ (by omega) (by omega)
  have hrwE : ∀ b, IsRw (U b).mem ea := fun b => ((tab_facts (p := p1) hH (hDU b) hvl).2.2.2.2 ea hea).1
  have hniE : ¬ InImage ea := (tlive ea hea).2.2
  have h1' := callInv_monoR h1 (R' := fun x => x = ea) (fun _ h => h.elim)
  have hX := callInv_store8 h1' ea 2#8 0x1002250#64 (fun b => hrwE b) (fun x => Iff.rfl)
    (fun x hx => hx ▸ hniE)
  let X : Bool → State := fun b =>
    { U b with regs := R1 b, pc := 0x1002250#64, pstate := (U b).pstate, mem := (U b).mem.write8 ea 2#8 }
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x124c)) 0x124c .B8 (.gpr 8#5)
    (.Offset (.gpr 19#5) 9#64) ea (fun _ => 2#64) rfl rfl (by decide) (by decide) h1.good (fun _ => rfl)
    (fun b => not_stop htl (h1.good b).2.1 (by show BitVec.ofNat 64 (0x1001000 + 0x124c) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0x124c) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 19#5 + 9#64, none) = _
      rw [rwn _ _ (by decide), csU b 19#5 (by decide) (by decide), h19 b, ea9])
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hrwE b)
    (fun b => by simp [CpuState.readReg64, R1, rd_write]) ?_
  refine TReach.congr (S' := X) (fun b => rfl) ?_
  have hXi : CallInv p1 U X (fun x => x = ea) := hX
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i := pR1
  -- b 0x1001c24
  refine cstep htl 0x1250 (.b 0xfffffffffffff9d4#64) R1 0x1001c24#64 (fun b => (U b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hXi (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only [X]
      rw [show (0x1002250#64 : BitVec 64) + 0xfffffffffffff9d4#64 = 0x1001c24#64 by decide]) pR1 ?_
  intro hF2
  -- the facts for the tail
  let y' : SlotPub := { y with zeroed := true }
  let sl : List (Option SlotPub) := p.slots.set v (some y')
  let p' : DrvArgs := { p1 with i := p.i + 1, slots := sl }
  have hfm : (sl.filterMap id).map SlotPub.q = (p.slots.filterMap id).map SlotPub.q :=
    fm_set_q p.slots v y y' hy rfl
  have hq1 : ∀ x ∈ p1.ctxs, ∃ z ∈ p'.ctxs, z.q = x.q := mem_q_of_map hfm
  have hq2 : ∀ x ∈ p'.ctxs, ∃ z ∈ p1.ctxs, z.q = x.q := mem_q_of_map hfm.symm
  have hlc : p'.ctxs.length = p1.ctxs.length := by
    have := congrArg List.length hfm
    simp only [List.length_map] at this
    exact this
  have hT16 : (p.tab + BitVec.ofNat 64 (16 * v)).toNat = p.tab.toNat + 16 * v :=
    toNat_add_ofNat _ _ (by omega)
  have hEa : ea.toNat = p.tab.toNat + (16 * v + 9) := toNat_add_ofNat _ _ (by omega)
  have hregU := fun b => (hDU b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmfE : ∀ b a, MainFrame p a → a ≠ ea := fun b a hm e => by
    have h1 := (hregU b a (Or.inl hm)).1
    rw [e] at h1
    exact (tlive ea hea).2.1 h1
  have hWU' : ∀ b a, a ≠ ea → ¬ DrvScratch p a →
      ((U b).mem.write8 ea 2#8).read8 a = (U b).mem.read8 a := fun b a h _ => by
    rw [read8_write8, if_neg h]
  have hUT : ∀ b a, MainFrame p a → (U b).mem.read8 a = (T b).mem.read8 a := fun b a hm =>
    apiFp_main hH (hdT b) (pp := pp) rfl rfl rfl (fun a h => (hobj a h).2)
      (hpost b).2.2.1.1.2.1 hm (by simp [ctxOnlyShape])
  have hWT : ∀ b a, MainFrame p a → ((U b).mem.write8 ea 2#8).read8 a = (T b).mem.read8 a :=
    fun b a hm => (hWU' b a (hmfE b a hm) (mainFrame_not_scratch hm)).trans (hUT b a hm)
  have hentU : ∀ b, SlotEntryAt (U b).mem p.tab v (some y) := fun b => by
    have e := (hDU b).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hvl
    have e1 : p1.slots[v]'hvl = some y := by
      rw [List.getElem?_eq_getElem hvl] at hy; exact Option.some.inj hy
    rw [e1] at e; exact e
  let W : Bool → State := fun b =>
    { U b with regs := R1 b, pc := 0x1001c24#64, pstate := (U b).pstate, mem := (U b).mem.write8 ea 2#8 }
  have hkW : ∀ b z, z ∈ p.ctxs → ∀ c, C env z.q c (U b) → C env z.q c (W b) := fun b z hz c hc =>
    hC.frame env z.q c (U b) _ hc fun a ha => ⟨(hF2.pv b a).1, (hF2.pv b a).2, by
      show ((U b).mem.write8 ea 2#8).read8 a = _
      rw [read8_write8, if_neg]
      intro e; subst e
      exact ctxObj_not_tab hH (hDU b) hvl hz ha hea⟩
  refine next_tail' hH hE hC he p' rfl hF2.good hF2.il (fun _ => rfl)
    (lowEq_mono (drvSec_sub hq1 rfl rfl) hF2.low)
    (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b st hst => ?_)
  · -- callee-saved registers
    have n8 : i ≠ 8#5 := fun e => by rw [e] at a1; simp at a1
    show (R1 b).read i = _
    rw [rwn _ _ n8, csU b i a1 a2]
    have : 20 ≤ i.toNat := by
      rcases Nat.lt_or_ge i.toNat 20 with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) a19
      · exact h
    exact hcs b i this a2 a27
  · -- the slot
    show Mem.read64 ((U b).mem.write8 ea 2#8) _ = _
    rw [← hslot b]
    refine read64_congr (P := fun a => MainFrame p a) (hWT b) _ (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · -- `argc` in `main`'s frame
    show readLe ((U b).mem.write8 ea 2#8) _ 8 = _
    rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hr : InRange (p.sp + 0x70#64) 16 (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold InRange; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hmf : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange; unfold InRange at hr; simp only [mainFrameSize] at h48 ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr; omega
    rw [hWT b _ hmf]
    refine (hT.fr b _ ?_).2.2
    rintro (h | h | h)
    · exact mainFrame_not_scratch hmf h
    · unfold slot InRange at h; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
    · unfold InRange at h; simp only [mainFrameSize] at h48
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
  · -- the token's postcondition
    obtain ⟨⟨mf, tp, e1, e2, e3, e4, e5, e6, e7, e8⟩, c1, c2, c3, -, -, -⟩ := hF b
    have hos2 := hF2.os b
    have hdu := drvUsed_eq (p := p1) (p' := p') rfl rfl rfl hlc
    refine ⟨⟨memFrame_mono (memFrame_trans mf (hF2.fr b)) (fun a ha => ?_), (hF2.tp b).trans tp,
      by rw [hos2]; exact e1, by rw [hos2]; exact e2, by rw [hos2]; exact e3,
      fun fd h0 h1 => by rw [hos2]; exact e4 fd h0 h1, by rw [hos2]; exact e5, by rw [hos2]; exact e6,
      by rw [hos2]; exact e7, by rw [hos2]; exact e8⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, by rw [hdu.1]; exact c1, by rw [hdu.2.1]; exact c2,
      by rw [hdu.2.2]; exact c3, ?_⟩
    · rcases ha with ha | ha | ha
      · exact ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · subst ha; exact Or.inl ⟨(tlive _ hea).2.1, hniE⟩
    · show (U b).dit = (s b).dit
      rw [(hpost b).2.1]; exact (hT.good b).2.2.trans (hda b).2.1.symm
    · -- the table entry
      have hvl1 : v < p1.slots.length := hvl
      refine drvMem_tab hH hE (hDU b) v hvl1 sl (by simp [sl]; rfl) (hF2.good b).2.1
        ((hF2.sp b).trans (hCU.sp b).symm) (fun a => hF2.pv b a) (fun a ha => ?_) hos2 (hF2.tp b)
        (fun j hj hjv => ?_) (fun h => ?_) ?_ hq2
      · show ((U b).mem.write8 ea 2#8).read8 a = _
        rw [read8_write8, if_neg]
        intro e; subst e; apply ha
        unfold EntK InRange
        show (p.tab + BitVec.ofNat 64 (16 * v)).toNat ≤ ea.toNat ∧
          ea.toNat < (p.tab + BitVec.ofNat 64 (16 * v)).toNat + 16
        rw [hT16, hEa]; omega
      · show (p.slots.set v (some y'))[j] = _
        rw [List.getElem_set_ne (fun e => hjv e.symm)]; rfl
      · show SlotEntryAt ((U b).mem.write8 ea 2#8) p.tab v ((p.slots.set v (some y'))[v])
        rw [List.getElem_set_self]
        obtain ⟨u1, u2, u3⟩ := hentU b
        have hne8 : p.tab + BitVec.ofNat 64 (16 * v + 8) ≠ ea := ne_of_toNat_ne (by
          rw [hEa, toNat_add_ofNat _ _ (by omega)]; omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [← u1]
          refine readLe_congr fun j hj => ?_
          rw [read8_write8, if_neg]
          refine ne_of_toNat_ne ?_
          rw [hEa, BitVec.toNat_add, hT16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [read8_write8, if_neg hne8]; exact u2
        · rw [read8_write8, if_pos rfl]; rfl
      · exact drvBlocks_q (hDU b).2.2.2.2.1 hfm rfl rfl rfl
  · -- the interpreter
    have hr0 : DrvRep C env p (T b) st := drvRep_frame hH hC (hd b) (hT.pv b) (hbyT b) hst
    obtain ⟨c, hcv, hcC, hca, hct, hcz⟩ := drvRep_slot' hr0 hy
    refine ⟨{ st with slots := st.slots.set v (some { c with zeroed := true }) }, none, ?_, ?_⟩
    · unfold tokStep
      rw [hparse]
      simp [stepTok, slot?, hcv, hcz, hz]
    · have hN : (p.ctxs.map SlotPub.q).Nodup := (hd false).2.2.2.2.1.2.1
      refine drvRep_set hN hr0 hy (fun z hz hne c hc => hkW b z hz c ((hF b).2.2.2.2.2.1 z hz hne c hc))
        (some y') (some { c with zeroed := true }) ?_ p' rfl rfl
      exact ⟨hkW b y hy' _ ((hpost b).2.2.2 c hcC), hca, hct, rfl⟩

/-- **`zero:`** from `0x1002240` (slot `v` live and not cleared, its entry's address in `x19`). -/
theorem zero_br {k : State → State}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {W : Bool → State} (hW : CallInv p s W (tagR p))
    (hpc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + 0x1240))
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) (hz : y.zeroed = false)
    (h19 : ∀ b, (W b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.zero v)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hrm : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (W b).mem.read8 a = (s b).mem.read8 a := by
    have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
      exact h48
    exact fun b a ha => (hW.fr b a (fun h => ha (h.elim Or.inr
      (fun h' => Or.inl (locals_frame h48 (tagR_locals h48 h')))))).2.2
  have hdW : ∀ b, DrvMem H E env p (W b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hW.good b).2.1 ((hW.sp b).trans (hd b).2.1.symm) (hW.pv b)
      (hrm b) (hW.os b) (hW.tp b)
  -- ldr x0, [x19]
  refine cldr htl 0x1240 .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64)
    (p.tab + BitVec.ofNat 64 (16 * v)) y.q rfl (by decide) (by decide) rfl (by decide) (by decide) hW
    hpc (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h19 b, BitVec.add_zero])
    (fun b => (slot_q hH (hdW b) hy).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (slot_q hH (hdW b) hy).1) ?_
  intro h1
  -- bl EVP_AEAD_CTX_zero
  refine bl_step htl 0x1244 0x2f24#64 ctxZeroAddr rfl (by decide) (by decide) (by decide)
    (by decide) h1.good (fun _ => rfl) ?_
  have hT := callInv_bl h1 (BitVec.ofNat 64 (0x1001000 + 0x1244 + 4)) ctxZeroAddr
  refine zero_call hH hE hC he hT (fun _ => rfl) v y hy hz (fun b => by simp [blS, rd_write])
    (fun b => by simp [blS, rd_write]) (fun b => by simp [blS, rd_write]; exact h19 b)
    (fun b i a1 a2 a27 => ?_) (fun b => hslot b) hparse
  have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
  have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
  show (((W b).regs.write 0#5 y.q).write 30#5 _).read i = _
  rw [rwn _ _ n30, rwn _ _ n0]
  exact hcs b i a1 a2 a27

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `getiv:` branch after `EVP_AEAD_CTX_get_iv` (`0x10022c8`)

```
10022c8 mov  w24, w0                ; get_iv's result (0 for ChaCha20-Poly1305)
10022cc bl   status
10022d0 cbz  w0, ...                ; status returns 1
10022d4 cbz  w24, 0x1002310         ; taken
1002310 mov  x25, x23
1002314 b    0x1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem sp_toNat (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (c : Nat) (hc : c ≤ 0x100) :
    (p.sp + BitVec.ofNat 64 c).toNat = p.sp.toNat + c := by
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pub_mov {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d m : BitVec 5) (hm : ¬ m.toNat ≤ 18) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 →
      ((R false).write d ((R false).read m)).read i = ((R true).write d ((R true).read m)).read i := by
  intro i hi
  simp only [rd_write]
  split
  · exact hR m hm
  · exact hR i hi

/-- From `mov w24, w0` (`0x10022c8`, after `EVP_AEAD_CTX_get_iv`) to the next token. -/
theorem getiv_after {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {p1 : DrvArgs} {U : Bool → State} (hCU : CallInv p1 U U (fun _ => False))
    (hDU : ∀ b, DrvMem H E env p1 (U b)) (hsp1 : p1.sp = p.sp) (hlo1 : p1.stackLo = p.stackLo)
    (hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x12c8))
    (hx0U : (U false).regs.read 0#5 = (U true).regs.read 0#5)
    (hw0 : ∀ b, ((U b).regs.read 0#5).setWidth 32 = 0#32)
    (h23U : ∀ b, (U b).regs.read 23#5 = (s b).regs.read 25#5)
    (hcsU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 27#5 →
      (U b).regs.read i = (s b).regs.read i)
    (hslotU : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargcU : ∀ b, readLe (U b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpmU : ∀ b, TokPostM H E env p { p1 with i := p.i + 1 } (s b) (U b))
    (hrepU : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env { p1 with i := p.i + 1 } (U b) st') :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p1.sp
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hDU false)
  have hout : ∀ b, StdoutOk (U b) := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := hDU b
    exact ho
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hCU.low.1 i (by simpa [drvSec] using hi)
  -- mov w24, w0
  let R1 : Bool → RegFile := fun b => (U b).regs.write 24#5 0#64
  have pR1 := pub_write' (R := fun b => (U b).regs) pU 24#5 0#64
  refine cstep htl 0x12c8 (.logicalShift .W32 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + 0x12cc)) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hCU hpcU
    (fun b => by
      rw [exec_movw _ _ _ rfl rfl, hpcU b]
      have e : ((U b).regs.read 0#5).truncate 32 = 0#32 := hw0 b
      rw [e]; rfl) pR1 ?_
  intro h1
  -- bl status
  refine bl_step htl 0x12cc 0x13f0#64 0x10036bc#64 rfl (by decide) (by decide) (by decide)
    (by decide) h1.good (fun _ => rfl) ?_
  have hT1 := callInv_bl h1 (BitVec.ofNat 64 (0x1001000 + 0x12cc + 4)) 0x10036bc#64
  refine treach_status hio htl hst hT1 (fun b a ha => (stack_facts (hDU b)).1 a ha) hlo hsp48 hal
    (fun b => hout b) (fun _ => rfl) _ (fun b => rws _ _ _) ((U false).regs.read 0#5)
    (fun b => by cases b
                 · exact (rwn _ _ (by decide)).trans (rwn _ _ (by decide))
                 · exact ((rwn _ _ (by decide)).trans (rwn _ _ (by decide))).trans hx0U.symm) ?_
  intro V hV hpcV hcsV h0V hosV
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  have hV24 : ∀ b, (V b).regs.read 24#5 = 0#64 := fun b => by
    rw [hcsV b 24#5 (by decide) (by decide)]
    show (((U b).regs.write 24#5 0#64).write 30#5 _).read 24#5 = _
    rw [rwn _ _ (by decide), rws]
  -- cbz w0 (not taken)
  refine cstep htl 0x12d0 (.cbz .W32 false (.gpr 0#5) 0x69c#64) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x12d4)) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV (fun b => by rw [hpcV b])
    (fun b => by
      rw [exec_cbz32, w32_zero _ _ _ (h0V b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false, hpcV b]
      rfl) pV ?_
  intro h2
  -- cbz w24 (taken)
  refine cstep htl 0x12d4 (.cbz .W32 false (.gpr 24#5) 0x3c#64) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x1310)) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz32, w32_zero (s := { V b with regs := (V b).regs, pc := BitVec.ofNat 64 (0x1001000 + 0x12d4), pstate := (V b).pstate }) _ _ (hV24 b) rfl]
      simp only [show ((0#64 : BitVec 64).setWidth 32 == 0#32) = true by decide, if_true]
      rfl) pV ?_
  intro h3
  -- mov x25, x23
  let R2 : Bool → RegFile := fun b => (V b).regs.write 25#5 ((V b).regs.read 23#5)
  have pR2 := pub_mov (R := fun b => (V b).regs) pV 25#5 23#5 (by decide)
  refine cstep htl 0x1310 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 23#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1314)) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR2 ?_
  intro h4
  -- b 0x1001c24
  refine cstep htl 0x1314 (.b 0xfffffffffffff910#64) R2 0x1001c24#64 (fun b => (V b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0x1314) + 0xfffffffffffff910#64 = 0x1001c24#64 by decide]) pR2 ?_
  intro hF
  have hsc1 : ∀ a, DrvScratch p1 a → DrvScratch p a := fun a h => by
    unfold DrvScratch at h ⊢; rw [hsp1, hlo1] at h; exact h
  have hkeep : ∀ b a, ¬ DrvScratch p1 a → (V b).mem.read8 a = (U b).mem.read8 a :=
    fun b a ha => (hV.fr b a (fun h => h.elim ha id)).2.2
  have hmf1 : ∀ a, MainFrame p a → MainFrame p1 a := fun a h => by
    unfold MainFrame at h ⊢; rw [hsp1]; exact h
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hDU false
    rw [hsp1] at h48; exact h48
  have hVU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 →
      (V b).regs.read i = (U b).regs.read i := fun b i a1 a2 a24 => by
    have n30 : i ≠ 30#5 := fun e => by rw [e] at a2; simp at a2
    rw [hcsV b i a1 a2]
    show (((U b).regs.write 24#5 0#64).write 30#5 _).read i = _
    rw [rwn _ _ n30, rwn _ _ a24]
  refine next_tail' hH hE hC he { p1 with i := p.i + 1 } rfl hF.good hF.il (fun _ => rfl) hF.low
    (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b st hst => ?_)
  · show (R2 b).read i = _
    have i20 : 20 ≤ i.toNat := by
      rcases Nat.lt_or_ge i.toNat 20 with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) a19
      · exact h
    by_cases h25 : i = 25#5
    · subst h25
      rw [rws, hVU b 23#5 (by decide) (by decide) (by decide), h23U b]
    · rw [rwn _ _ h25, hVU b i a1 a2 a24]
      exact hcsU b i i20 a2 a23 a24 a27
  · show (V b).mem.read64 _ = _
    rw [← hslotU b]
    refine read64_congr (P := fun a => MainFrame p a)
      (fun a ha => hkeep b a (mainFrame_not_scratch (hmf1 a ha))) _ (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · show readLe (V b).mem _ 8 = _
    rw [← hargcU b]
    refine readLe_congr fun j hj => hkeep b _ (mainFrame_not_scratch (hmf1 _ ?_))
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · obtain ⟨t1, ht1⟩ := hosV b
    exact tokPostM_trace hH hE (hpmU b)
      (fun a ha => hV.fr b a (fun h => h.elim (fun h' => ha (hsc1 a h')) id))
      ⟨t1, by show (V b).os = _; rw [ht1]; rfl⟩
      (hV.tp b) ((hF.good b).2.2.trans (hCU.good b).2.2.symm) (hF.good b).2.1
      ((hF.sp b).trans (hCU.sp b).symm) (fun a => hV.pv b a)
  · obtain ⟨st', v, h1', h2'⟩ := hrepU b st hst
    refine ⟨st', v, h1', ?_⟩
    have h3 := drvRep_frame hH hC (hpmU b).2.2.2.2.2.2.2.2.2.2.2.2 (fun a => hV.pv b a)
      (fun a ha => hkeep b a (fun h => ha (Or.inr h))) h2'
    refine drvRep_mem (s := V b) hC ?_ h3
    rfl

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `aead:` branch's status byte (`0x1002650` to the next token)

```
1002650 sub  x24, x29, #8
1002654 mov  w25, #1
1002658 sturb w8, [x29, #-8]       ; the AEAD's code: 0 none, 1 ChaCha20-Poly1305, 2 XChaCha, 3 other
100265c cbz  x25, 1002684          ; write_all(sp + 0x98, 1)
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, Bool.false_eq_true, if_false,
    evalAddSub, shiftVal, cmp64, if_true, shift64, Nat.zero_mod, BitVec.shiftLeft_zero]

theorem exec_csinc2 (s : State) (h8 : s.regs.read 8#5 = 2#64) :
    execInstPure (.condSelect .W32 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .EQ) s
      = { s with regs := s.regs.write 8#5 (if ConditionHolds .EQ s.pstate then 2#64 else 3#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds .EQ s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hc, h8] <;> decide

/-- A memory change in the scratch stack and `main`'s locals and an output-trace change keep
`TokPostM`. -/
theorem tokPostM_loc {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {p' : DrvArgs}
    {s₀ u w : State} (h : TokPostM H E env p p' s₀ u)
    (hf : MemFrame (fun a => DrvScratch p a ∨ MainLocals p a) u w)
    (hos : ∃ t, w.os = { u.os with trace := t }) (htp : w.tpidrEl0 = u.tpidrEl0) (hdit : w.dit = u.dit)
    (hrun : w.status = .Running) (hsp : w.sp = u.sp)
    (hpv : ∀ a, w.mem.perm a = u.mem.perm a ∧ w.mem.vmMeta a = u.mem.vmMeta a) :
    TokPostM H E env p p' s₀ w := by
  obtain ⟨⟨mf, tp, e1, e2, e3, e4, e5, e6, e7, e8⟩, a1, a2, a3, a4, a5, a6, a7, a8, c1, c2, c3, hd⟩ := h
  obtain ⟨t, ht⟩ := hos
  have hsc : ∀ a, DrvScratch p a → DrvScratch p' a := fun a ha => by
    unfold DrvScratch at ha ⊢; rw [a4, a5]; exact ha
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd
    rw [a4] at h48; exact h48
  have hml : ∀ a, MainLocals p a → MainFrame p' a := fun a ha => by
    have := locals_frame h48 ha
    unfold MainFrame at this ⊢; rw [a4]; exact this
  refine ⟨⟨memFrame_mono (memFrame_trans mf hf) (fun a ha => ?_), htp.trans tp,
    by rw [ht]; exact e1, by rw [ht]; exact e2, by rw [ht]; exact e3,
    fun fd h0 h1 => by rw [ht]; exact e4 fd h0 h1, by rw [ht]; exact e5, by rw [ht]; exact e6,
    by rw [ht]; exact e7, by rw [ht]; exact e8⟩, a1, a2, a3, a4, a5, a6, hdit.trans a7, a8, c1, c2, c3,
    drvMem_trace hH hE hd hrun hsp hpv
      (fun a ha => (hf a (fun h => h.elim (fun h' => ha (Or.inr (hsc a h')))
        (fun h' => ha (Or.inl (hml a h'))))).2.2) ⟨t, ht⟩ htp⟩
  rcases ha with ha | ha | ha
  · exact ha
  · exact Or.inr (Or.inr (Or.inl ha))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))

theorem bufR1_iff (q : DrvArgs) (x : BitVec 64) : bufR q 1 x ↔ x = bufAt q := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 := by omega
    subst this; exact BitVec.add_zero _
  · rintro rfl; exact ⟨0, by omega, (BitVec.add_zero _).symm⟩

/-- **`aead:`'s status byte** from `0x1002650` (the code `c` in `x8`, the context's call crossed
into `U` with the next parameter `p1`). -/
theorem aead_fin {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {p1 : DrvArgs} {U X : Bool → State} (hX : CallInv p1 U X (fun _ => False))
    (hDU : ∀ b, DrvMem H E env p1 (U b)) (hsp1 : p1.sp = p.sp) (hlo1 : p1.stackLo = p.stackLo)
    (hditU : ∀ b, (U b).dit = true)
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x1650))
    (c : BitVec 64) (h8 : ∀ b, (X b).regs.read 8#5 = c)
    (h19 : ∀ b, (X b).regs.read 19#5 = (s b).regs.read 25#5)
    (hcsX : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 → i ≠ 27#5 →
      (X b).regs.read i = (s b).regs.read i)
    (hslotU : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargcU : ∀ b, readLe (U b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpmU : ∀ b, TokPostM H E env p { p1 with i := p.i + 1 } (s b) (U b))
    (hrepU : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env { p1 with i := p.i + 1 } (U b) st') :
    TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hDU false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hDU false
    rw [hsp1] at h48; exact h48
  have h48' : p1.sp.toNat + 0x100 ≤ 2 ^ 48 := by
    rw [hsp1]; simp only [mainFrameSize] at h48; exact h48
  have hreg : ∀ b a, MainFrame p1 a ∨ DrvScratch p1 a → env.others a ∧ IsRw (U b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, -⟩ := hDU b
    exact hreg
  have hout : ∀ b, StdoutOk (U b) := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -, -, -, -, -, -, -⟩ := hDU b
    exact ho
  have hmi : ∀ a, MainFrame p1 a → ¬ InImage a := fun a h =>
    env.others_offImage a (hreg false a (Or.inl h)).1
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  have hX' : CallInv p1 U X (bufR p1 1) := callInv_monoR hX (fun _ (h : False) => h.elim)
  have hda := tokEntry_drvAt he
  have h29 : ∀ b, (X b).regs.read 29#5 = p1.sp + 0xa0#64 := fun b => by
    rw [hcsX b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide), hsp1]
    exact (hda b).2.2.2.2.2.2.2.2.1
  -- sub x24, x29, #8
  let R1 : Bool → RegFile := fun b => (X b).regs.write 24#5 (bufAt p1)
  refine cstep htl 0x1650 (.addSubImm .W64 .SUB (.gpr 24#5) (.gpr 29#5) 8#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + 0x1654)) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX' hpc
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, h29 b, sp_a0_sub8, hpc b]; rfl)
    (pub_write' (R := fun b => (X b).regs) pX 24#5 (bufAt p1)) ?_
  intro h1
  -- mov w25, #1
  let R2 : Bool → RegFile := fun b => (R1 b).write 25#5 (BitVec.ofNat 64 1)
  have pR2 := pub_write' (R := R1) (pub_write' (R := fun b => (X b).regs) pX 24#5 (bufAt p1))
    25#5 (BitVec.ofNat 64 1)
  refine cstep htl 0x1654 (.moveWide .W32 .MOVZ (.gpr 25#5) 1#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1658)) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR2 ?_
  intro h2
  -- sturb w8, [x29, #-8]
  have rd2 : ∀ b (i : BitVec 5), i ≠ 24#5 → i ≠ 25#5 → (R2 b).read i = (X b).regs.read i :=
    fun b i n24 n25 => by simp only [R2, R1, rd_write, n24, n25, if_false]
  have hw : ∀ b, IsRw (X b).mem (bufAt p1) := fun b => by
    have := (hreg b _ (Or.inl (bufAt_mainFrame h48' 0 (by omega)))).2
    rw [BitVec.add_zero] at this
    exact isRw_of_pv (hX.pv b _).1 (hX.pv b _).2 this
  have hW := callInv_store8 h2 (bufAt p1) (c.setWidth 8) (BitVec.ofNat 64 (0x1001000 + 0x165c)) hw
    (bufR1_iff p1) (fun x hx => by
      rw [bufR1_iff] at hx; subst hx
      have := hmi _ (bufAt_mainFrame h48' 0 (by omega))
      rwa [BitVec.add_zero] at this)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x1658)) 0x1658 .B8 (.gpr 8#5)
    (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64) (bufAt p1) (fun _ => c)
    rfl rfl (by decide) (by decide) h2.good (fun _ => rfl)
    (fun b => not_stop htl (h2.good b).2.1 (by show BitVec.ofNat 64 (0x1001000 + 0x1658) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0x1658) ≠ mainEpilogue; decide)) (fun _ => rfl) (fun b => ?_)
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hw b)
    (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    show ((R2 b).read 29#5 + _, none) = _
    rw [rd2 b 29#5 (by decide) (by decide), h29 b, sp_a0_m8]; rfl
  · simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    show (R2 b).read 8#5 = _
    rw [rd2 b 8#5 (by decide) (by decide), h8 b]
  let X2 : Bool → State := fun b => { X b with regs := R2 b, pc := BitVec.ofNat 64 (0x1001000 + 0x165c), pstate := (X b).pstate, mem := (X b).mem.write8 (bufAt p1) (c.setWidth 8) }
  refine TReach.congr (S' := X2) (fun b => rfl) ?_
  have hX2 : CallInv p1 U X2 (bufR p1 1) := hW
  refine wloop hio htl hX2 (fun b a h => (hreg b a (Or.inl h)).2) (fun b a ha => (stack_facts (hDU b)).1 a ha)
    hlo h48' hal
    (fun b => by show ∃ e, (X2 b).os.fs.fds 1#64 = some e ∧ _; rw [show (X2 b).os = (U b).os from hX.os b]; exact hout b) 0x165c
    (by omega) (by omega) 0x28#64 0xc750#64 0x1002684#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (fun _ => rfl) 1 (by omega) (by omega)
    (fun b => by show (R2 b).read 24#5 = _; simp [R2, R1, rd_write])
    (fun b => by show (R2 b).read 25#5 = _; simp [R2, rd_write]) ?_
  intro Y hY hpcY hcsY hosY hfrY
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.low.1 i (by simpa [drvSec] using hi)
  -- mov x25, x19
  let R5 : Bool → RegFile := fun b => (Y b).regs.write 25#5 ((Y b).regs.read 19#5)
  have pR5 := pub_mov (R := fun b => (Y b).regs) pY 25#5 19#5 (by decide)
  refine cstep htl 0x1684 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 19#5) .LSL 0) R5
    (BitVec.ofNat 64 (0x1001000 + 0x1688)) (fun b => (Y b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hY (fun b => by rw [hpcY b])
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hpcY b]; rfl) pR5 ?_
  intro h5
  -- b 0x1001c24
  refine cstep htl 0x1688 (.b 0xfffffffffffff59c#64) R5 0x1001c24#64 (fun b => (Y b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + 0x1688) + 0xfffffffffffff59c#64 = 0x1001c24#64 by decide]) pR5 ?_
  intro hF
  -- memory: `Y` differs from `U` only on the scratch and the byte
  have hbuf : ∀ a, bufR p1 1 a → bufR p 4 a := fun a ⟨i, hi, e⟩ =>
    ⟨i, by omega, by rw [e]; unfold bufAt; rw [hsp1]⟩
  have hsc1 : ∀ a, DrvScratch p1 a → DrvScratch p a := fun a h => by
    unfold DrvScratch at h ⊢; rw [hsp1, hlo1] at h; exact h
  have hkeepY : ∀ b a, ¬ DrvScratch p a → ¬ bufR p 4 a → (Y b).mem.read8 a = (U b).mem.read8 a :=
    fun b a h1 h2 => (hY.fr b a (fun h => h.elim (fun h' => h1 (hsc1 a h')) (fun h' => h2 (hbuf a h')))).2.2
  refine next_tail' hH hE hC he { p1 with i := p.i + 1 } rfl hF.good hF.il (fun _ => rfl) hF.low
    (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b st hst => ?_)
  · show (R5 b).read i = _
    have i20 : 20 ≤ i.toNat := by
      rcases Nat.lt_or_ge i.toNat 20 with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) a19
      · exact h
    by_cases h25 : i = 25#5
    · subst h25
      rw [rws, hcsY b 19#5 (by decide) (by decide) (by decide) (by decide),
        rd2 b 19#5 (by decide) (by decide), h19 b]
    · rw [rwn _ _ h25, hcsY b i a1 a2 a24 h25, rd2 b i a24 h25]
      exact hcsX b i i20 a2 a24 h25 a27
  · show (Y b).mem.read64 _ = _
    rw [← hslotU b]
    refine read64_congr (P := fun a => slot p a) (fun a ha => ?_) _ (fun i hi => ?_)
    · exact hkeepY b a (mainFrame_not_scratch (slot_mainFrame h48 ha)) (slot_not_buf h48 ha)
    · have hx : (p.sp + 0x70#64).toNat + 8 ≤ 2 ^ 64 := by
        simp only [mainFrameSize] at h48
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      exact inRange_off _ 8 i hi hx
  · show readLe (Y b).mem _ 8 = _
    rw [← hargcU b]
    refine readLe_congr fun j hj => ?_
    have hmf : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      simp only [mainFrameSize] at h48 ⊢; omega
    exact hkeepY b _ (mainFrame_not_scratch hmf) (argc_not_buf h48 j hj)
  · obtain ⟨t1, ht1⟩ := hosY b
    refine tokPostM_loc hH hE (hpmU b) (fun a ha => ?_)
      ⟨t1, by show (Y b).os = _; rw [ht1]; show { (X b).os with trace := t1 } = _; rw [hX.os b]⟩
      (hY.tp b) ((hF.good b).2.2.trans (hditU b).symm) (hF.good b).2.1
      ((hF.sp b).trans (hDU b).2.1.symm) (fun a => hY.pv b a)
    exact hY.fr b a (fun h => ha (h.elim (fun h' => Or.inl (hsc1 a h'))
      (fun h' => Or.inr (bufR_mainLocals h48 (hbuf a h')))))
  · obtain ⟨st', v, h1', h2'⟩ := hrepU b st hst
    refine ⟨st', v, h1', ?_⟩
    have h3 := drvRep_frame (s := Y b) hH hC (hpmU b).2.2.2.2.2.2.2.2.2.2.2.2 (fun a => hY.pv b a)
      (fun a ha => hkeepY b a (fun h => ha (Or.inr (by
          unfold DrvScratch at h ⊢; show stackBelow p1.stackLo p1.sp a; rw [hsp1, hlo1]; exact h)))
        (fun h => ha (Or.inl (by
          have := bufR_mainFrame h48 h
          unfold MainFrame at this ⊢; show InRange p1.sp _ a; rw [hsp1]; exact this)))) h2'
    refine drvRep_mem (s := Y b) hC ?_ h3
    rfl

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `aead:` branch (`0x100227c`)

```
100227c ldr  x0, [x19]              ; the slot's context
1002280 bl   EVP_AEAD_CTX_aead
1002284 cbz  x0, 0x10023e8          ; none: mov x19, x25 ; mov w8, wzr ; b 0x1002650
1002288 mov  x24, x0
100228c bl   EVP_aead_chacha20_poly1305
1002290 mov  x19, x25
1002294 cmp  x24, x0
1002298 b.eq 0x100264c              ; mov w8, #1 (then 0x1002650)
100229c bl   EVP_aead_xchacha20_poly1305
10022a0 cmp  x24, x0
10022a4 mov  w8, #2
10022a8 cinc w8, w8, ne             ; 2 or 3
10022ac b    0x1002650
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem condEQ_cmp (x y : BitVec 64) : ConditionHolds .EQ (cmp64 x y) = decide (x = y) := by
  rw [cond_eq_z, cmp64_z]

/-- From `cbz x0` (`0x1002284`, after `EVP_AEAD_CTX_aead`) to the status byte. -/
theorem aead_disp {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {p1 : DrvArgs} {U : Bool → State} (hCU : CallInv p1 U U (fun _ => False))
    (hDU : ∀ b, DrvMem H E env p1 (U b)) (hsp1 : p1.sp = p.sp) (hlo1 : p1.stackLo = p.stackLo)
    (hditU : ∀ b, (U b).dit = true)
    (hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x1284))
    (hx0U : (U false).regs.read 0#5 = (U true).regs.read 0#5)
    (hcsU : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (U b).regs.read i = (s b).regs.read i)
    (hslotU : ∀ b, (U b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargcU : ∀ b, readLe (U b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpmU : ∀ b, TokPostM H E env p { p1 with i := p.i + 1 } (s b) (U b))
    (hrepU : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env { p1 with i := p.i + 1 } (U b) st') :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p1.sp
  obtain ⟨-, -, -, hal⟩ := stack_facts (hDU false)
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hCU.low.1 i (by simpa [drvSec] using hi)
  have hx0b : ∀ b, (U b).regs.read 0#5 = (U false).regs.read 0#5 := fun b => by
    cases b
    · rfl
    · exact hx0U.symm
  -- the common tail
  have fin : ∀ X : Bool → State, CallInv p1 U X (fun _ => False) →
      (∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x1650)) → ∀ c : BitVec 64,
      (∀ b, (X b).regs.read 8#5 = c) → (∀ b, (X b).regs.read 19#5 = (U b).regs.read 25#5) →
      (∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
        (X b).regs.read i = (U b).regs.read i) →
      TReach k (fun b => TokStop (s b)) X (Q810D.TokGoalX H E C env p s) := by
    intro X hX hpcX c h8 h19 hcsX
    refine aead_fin hio hH hE hC he hX hDU hsp1 hlo1 hditU hpcX c h8
      (fun b => (h19 b).trans (hcsU b 25#5 (by decide) (by decide) (by decide)))
      (fun b i a1 a2 a24 a25 a27 => (hcsX b i a1 a2 a24 a25).trans (hcsU b i a1 a2 a27))
      hslotU hargcU hpmU hrepU
  by_cases hz0 : (U false).regs.read 0#5 = 0#64
  · -- cbz x0 (taken)
    refine cstep htl 0x1284 (.cbz .W64 false (.gpr 0#5) 0x164#64) (fun b => (U b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x13e8)) (fun b => (U b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hCU hpcU
      (fun b => by rw [exec_cbz64 _ _ _ rfl, (hx0b b).trans hz0, if_pos rfl, hpcU b]; rfl) pU ?_
    intro h1
    -- mov x19, x25
    let R1 : Bool → RegFile := fun b => (U b).regs.write 19#5 ((U b).regs.read 25#5)
    have pR1 := pub_mov (R := fun b => (U b).regs) pU 19#5 25#5 (by decide)
    refine cstep htl 0x13e8 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 25#5) .LSL 0) R1
      (BitVec.ofNat 64 (0x1001000 + 0x13ec)) (fun b => (U b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
      (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR1 ?_
    intro h2
    -- mov w8, wzr
    let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 0#64
    have pR2 := pub_write (R := R1) pR1 8#5 0#64 (by decide)
    refine cstep htl 0x13ec (.logicalShift .W32 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) R2
      (BitVec.ofNat 64 (0x1001000 + 0x13f0)) (fun b => (U b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by rw [Q796.exec_movwzr _ _ rfl]; rfl) pR2 ?_
    intro h3
    -- b 0x1002650
    refine cstep htl 0x13f0 (.b 0x260#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x1650)) (fun b => (U b).pstate)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by rw [Q786.exec_b]; rfl) pR2 ?_
    intro h4
    refine fin _ h4 (fun _ => rfl) 0#64 (fun b => rws _ _ _)
      (fun b => by show (R2 b).read 19#5 = _; rw [rwn _ _ (by decide), rws])
      (fun b i a1 a2 a24 a25 => ?_)
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at a1
    show (R2 b).read i = _
    rw [rwn _ _ n8, rwn _ _ n19]
  -- cbz x0 (not taken)
  have hz0' : ∀ b, (U b).regs.read 0#5 ≠ 0#64 := fun b => by rw [hx0b b]; exact hz0
  refine cstep htl 0x1284 (.cbz .W64 false (.gpr 0#5) 0x164#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x1288)) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hCU hpcU
    (fun b => by rw [exec_cbz64 _ _ _ rfl, if_neg (hz0' b), pc_add4 _ 0x1284 (hpcU b)]) pU ?_
  intro h1
  -- mov x24, x0
  let R1 : Bool → RegFile := fun b => (U b).regs.write 24#5 ((U b).regs.read 0#5)
  have pR1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · exact hx0U
    · exact pU i hi
  refine cstep htl 0x1288 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + 0x128c)) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR1 ?_
  intro h2
  -- bl EVP_aead_chacha20_poly1305
  refine bl_step htl 0x128c 0x17f0#64 (aeadFnAddr .chacha) rfl (by decide) (by decide) (by decide)
    (by decide) h2.good (fun _ => rfl) ?_
  have hT := callInv_bl h2 (BitVec.ofNat 64 (0x1001000 + 0x128c + 4)) (aeadFnAddr .chacha)
  refine treach_leaf (hC.aeadFn .chacha) (fun _ _ _ hp => hp.1) hst hT (fun _ => rfl) 0x1002290#64
    (fun b => by simp [rd_write]; rfl) (by decide) (by decide) hal (leafArgs (secX0 p1) p1.stackLo) rfl
    (fun b => by simp [leafArgs, secX0, drvSec]) (by simp only [rd_write]; exact hx0U) ?_
  intro V hV hpcV hcsV _ hpostV _
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  have hVU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 →
      (V b).regs.read i = (U b).regs.read i := fun b i a1 a2 a24 => by
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
    rw [hcsV b i a1 a2]
    show ((R1 b).write 30#5 _).read i = _
    rw [rwn _ _ n30, rwn _ _ a24]
  have hV24 : ∀ b, (V b).regs.read 24#5 = (U b).regs.read 0#5 := fun b => by
    rw [hcsV b 24#5 (by decide) (by decide)]
    show ((R1 b).write 30#5 _).read 24#5 = _
    rw [rwn _ _ (by decide), rws]
  have hV0 : ∀ b, (V b).regs.read 0#5 = aeadAddr .chacha := fun b => (hpostV b).2
  -- mov x19, x25
  let R2 : Bool → RegFile := fun b => (V b).regs.write 19#5 ((V b).regs.read 25#5)
  have pR2 := pub_mov (R := fun b => (V b).regs) pV 19#5 25#5 (by decide)
  refine cstep htl 0x1290 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 25#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1294)) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV (fun b => by rw [hpcV b])
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hpcV b]; rfl) pR2 ?_
  intro h3
  -- cmp x24, x0
  let ps1 : Bool → PState := fun b => cmp64 ((U b).regs.read 0#5) (aeadAddr .chacha)
  refine cstep htl 0x1294 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 0#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0x1298)) ps1 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      have e1 : (R2 b).read 24#5 = (U b).regs.read 0#5 := by rw [rwn _ _ (by decide), hV24 b]
      have e2 : (R2 b).read 0#5 = aeadAddr .chacha := by rw [rwn _ _ (by decide), hV0 b]
      rw [exec_cmpx _ _ _ rfl rfl]
      dsimp only
      rw [e1, e2, pc_add4 _ 0x1294 rfl]) pR2 ?_
  intro h4
  have hR2 : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 →
      (R2 b).read i = (U b).regs.read i := fun b i a1 a2 a24 => by
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at a1
    rw [rwn _ _ n19, hVU b i (by omega) a2 a24]
  have hR19 : ∀ b, (R2 b).read 19#5 = (U b).regs.read 25#5 := fun b => by
    rw [rws, hVU b 25#5 (by decide) (by decide) (by decide)]
  by_cases hch : (U false).regs.read 0#5 = aeadAddr .chacha
  · -- b.eq (taken)
    have ht : ∀ b, ConditionHolds .EQ (ps1 b) = true := fun b => by
      rw [condEQ_cmp, hx0b b, hch]; simp
    refine cstep htl 0x1298 (.bCond .EQ 0x3b4#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x164c)) ps1 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by rw [exec_bcond]; dsimp only; rw [ht b]; rfl) pR2 ?_
    intro h5
    -- mov w8, #1
    let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 1#64
    have pR3 := pub_write (R := R2) pR2 8#5 1#64 (by decide)
    refine cstep htl 0x164c (.moveWide .W32 .MOVZ (.gpr 8#5) 1#16 0) R3
      (BitVec.ofNat 64 (0x1001000 + 0x1650)) ps1 rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR3 ?_
    intro h6
    refine fin _ h6 (fun _ => rfl) 1#64 (fun b => rws _ _ _)
      (fun b => by show (R3 b).read 19#5 = _; rw [rwn _ _ (by decide), hR19 b])
      (fun b i a1 a2 a24 a25 => ?_)
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
    show (R3 b).read i = _
    rw [rwn _ _ n8, hR2 b i a1 a2 a24]
  -- b.eq (not taken)
  have hf : ∀ b, ConditionHolds .EQ (ps1 b) = false := fun b => by
    rw [condEQ_cmp, hx0b b]; simp [hch]
  refine cstep htl 0x1298 (.bCond .EQ 0x3b4#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x129c)) ps1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by rw [exec_bcond]; dsimp only; rw [hf b]; rfl) pR2 ?_
  intro h5
  -- bl EVP_aead_xchacha20_poly1305
  refine bl_step htl 0x129c 0x17ec#64 (aeadFnAddr .xchacha) rfl (by decide) (by decide) (by decide)
    (by decide) h5.good (fun _ => rfl) ?_
  have hT2 := callInv_bl h5 (BitVec.ofNat 64 (0x1001000 + 0x129c + 4)) (aeadFnAddr .xchacha)
  refine treach_leaf (hC.aeadFn .xchacha) (fun _ _ _ hp => hp.1) hst hT2 (fun _ => rfl) 0x10022a0#64
    (fun b => by simp [rd_write]; rfl) (by decide) (by decide) hal (leafArgs (secX0 p1) p1.stackLo) rfl
    (fun b => by simp [leafArgs, secX0, drvSec])
    (by show ((R2 false).write 30#5 _).read 0#5 = ((R2 true).write 30#5 _).read 0#5; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), hV0, hV0]) ?_
  intro V2 hV2 hpcV2 hcsV2 _ hpostV2 _
  have pV2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V2 false).regs.read i = (V2 true).regs.read i :=
    fun i hi => hV2.low.1 i (by simpa [drvSec] using hi)
  have hV2R : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V2 b).regs.read i = (R2 b).read i :=
    fun b i a1 a2 => by
      have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
      rw [hcsV2 b i a1 a2]
      show ((R2 b).write 30#5 _).read i = _
      rw [rwn _ _ n30]
  have hV20 : ∀ b, (V2 b).regs.read 0#5 = aeadAddr .xchacha := fun b => (hpostV2 b).2
  -- cmp x24, x0
  let ps2 : Bool → PState := fun b => cmp64 ((U b).regs.read 0#5) (aeadAddr .xchacha)
  refine cstep htl 0x12a0 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 0#5) .LSL 0) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0x12a4)) ps2 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV2 (fun b => by rw [hpcV2 b])
    (fun b => by
      have e1 : (V2 b).regs.read 24#5 = (U b).regs.read 0#5 := by
        rw [hV2R b 24#5 (by decide) (by decide), rwn _ _ (by decide), hV24 b]
      rw [exec_cmpx _ _ _ rfl rfl, e1, hV20 b, hpcV2 b, pc_add4 _ 0x12a0 rfl]) pV2 ?_
  intro h6
  -- mov w8, #2
  let R3 : Bool → RegFile := fun b => (V2 b).regs.write 8#5 2#64
  have pR3 := pub_write (R := fun b => (V2 b).regs) pV2 8#5 2#64 (by decide)
  refine cstep htl 0x12a4 (.moveWide .W32 .MOVZ (.gpr 8#5) 2#16 0) R3
    (BitVec.ofNat 64 (0x1001000 + 0x12a8)) ps2 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR3 ?_
  intro h7
  -- cinc w8, w8, ne
  obtain ⟨c, hc⟩ : ∃ c : BitVec 64, c = if (U false).regs.read 0#5 = aeadAddr .xchacha then 2#64 else 3#64 :=
    ⟨_, rfl⟩
  have pR4 := pub_write (R := R3) pR3 8#5 c (by decide)
  refine cstep htl 0x12a8 (.condSelect .W32 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .EQ) (fun b => (R3 b).write 8#5 c)
    (BitVec.ofNat 64 (0x1001000 + 0x12ac)) ps2 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_csinc2 _ (rws _ _ _)]
      dsimp only
      rw [condEQ_cmp, hx0b b, hc, pc_add4 _ 0x12a8 rfl]
      simp only [decide_eq_true_eq]) pR4 ?_
  intro h8
  -- b 0x1002650
  refine cstep htl 0x12ac (.b 0x3a4#64) (fun b => (R3 b).write 8#5 c) (BitVec.ofNat 64 (0x1001000 + 0x1650)) ps2
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by rw [Q786.exec_b]; rfl) pR4 ?_
  intro h9
  refine fin _ h9 (fun _ => rfl) c (fun b => rws _ _ _)
    (fun b => by
      show ((R3 b).write 8#5 c).read 19#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), hV2R b 19#5 (by decide) (by decide), hR19 b])
    (fun b i a1 a2 a24 a25 => ?_)
  have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
  show ((R3 b).write 8#5 c).read i = _
  rw [rwn _ _ n8, rwn _ _ n8, hV2R b i (by omega) a2, hR2 b i a1 a2 a24]

/-- **`aead:`** from `0x100227c` (slot `v` live, its entry's address in `x19`). -/
theorem aead_br {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {W : Bool → State} (hW : CallInv p s W (tagR p))
    (hpc : ∀ b, (W b).pc = 0x100227c#64)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (h19 : ∀ b, (W b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.aead v)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have t70 := sp_toNat h48 0x70 (by decide)
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R :=
    let h := he.2.2.2.2.1 false; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hdW := drvMem_tagR hH hE he hW
  have hpc' : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + 0x127c) := fun b => (hpc b).trans (by decide)
  -- ldr x0, [x19]
  refine cldr htl 0x127c .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64)
    (p.tab + BitVec.ofNat 64 (16 * v)) y.q rfl (by decide) (by decide) rfl (by decide) (by decide) hW
    hpc' (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h19 b, BitVec.add_zero])
    (fun b => (slot_q hH (hdW b) hy).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (slot_q hH (hdW b) hy).1) ?_
  intro h1
  -- bl EVP_AEAD_CTX_aead
  refine bl_step htl 0x1280 0x3d08#64 ctxAeadAddr rfl (by decide) (by decide) (by decide)
    (by decide) h1.good (fun _ => rfl) ?_
  have hT := callInv_bl h1 (BitVec.ofNat 64 (0x1001000 + 0x1280 + 4)) ctxAeadAddr
  let T : Bool → State := fun b => blS (BitVec.ofNat 64 (0x1001000 + 0x1280 + 4)) ctxAeadAddr
    { W b with regs := (W b).regs.write 0#5 y.q, pc := BitVec.ofNat 64 (0x1001000 + 0x1280), pstate := (W b).pstate }
  have hT' : CallInv p s T (tagR p) := hT
  have h30 : ∀ b, (T b).regs.read 30#5 = 0x1002284#64 := fun b => by simp [T, blS, rd_write]
  have h0 : ∀ b, (T b).regs.read 0#5 = y.q := fun b => by simp [T, blS, rd_write]
  have hcsT : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (W b).regs.read i :=
    fun b i a1 a2 => by
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
      have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
      show (((W b).regs.write 0#5 y.q).write 30#5 _).read i = _
      rw [rwn _ _ n30, rwn _ _ n0]
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  have hbyT : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hT'.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2
  have hdT : ∀ b, DrvMem H E env p (T b) := fun b =>
    drvMem_of_frame hH hE (hd b) (hT'.good b).2.1 ((hT'.sp b).trans (hd b).2.1.symm) (hT'.pv b)
      (hbyT b) (hT'.os b) (hT'.tp b)
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  let pp : ApiArgs := apiOf p 1 y
  have hppF : ApiFrom p 1 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine treach_call (hC.aead env) pp (fun _ => rfl) (fun b => (hT'.good b).2.1) hT'.il
    (fun b hc => ?_) (fun b => ⟨hT'.envok b, (hT'.good b).2.2, ?_, ?_, ?_⟩) ?_
    (fun b => by have := hst b; rwa [← hT'.sp b] at this) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · have e : (T b).regs.read 30 = 0x1002284#64 := h30 b
      rw [show (T b).pc = ctxAeadAddr from rfl, e] at hc; exact absurd hc (by decide)
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (hc.symm.trans (hT'.good b).2.1) (fun h => by cases h)
      · exact absurd (hc.symm.trans (hT'.good b).2.1) (fun h => by cases h)
  · show (T b).sp.toNat % 16 = 0
    rw [hT'.sp b]; exact hal
  · have e : (T b).regs.read 30 = 0x1002284#64 := h30 b
    rw [e]; decide
  · -- the precondition
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT'.pv b) (hbyT b) hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := ctxOnlyShape pp) (hdT b) hcr hppF rfl rfl rfl
      (by simp [ctxOnlyShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [ctxOnlyShape])⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hq0, ctxBlock y, hbL, hbO, fun a h => (hobj a h).1⟩, c, hc1, hc2, hc3, hc4⟩
    · simp only [ctxOnlyShape, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      exact h0 b
    all_goals (try simp [ctxOnlyShape, Shape.all])
  · show LowEq (secA p 1) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 1) (fun i hi => ?_) hT'.low
    have e : i = 0#5 := by
      apply BitVec.eq_of_toNat_eq; show i.toNat = 0; omega
    rw [e, h0, h0]
  intro w U hcsU hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1.1
  have hF := fun b => apiPost_facts hH hE hC (hdT b) hcr (hT'.fr b)
    (fun a ha => tagR_locals h48 ha) (hT'.os b) (hT'.tp b) hppF hy' rfl (sh := ctxOnlyShape pp) rfl
    (fun x hx => by simp [ctxOnlyShape] at hx) (hpost b).2.2.2 (hpost b).1 (hpost b).2.2.1
  let p1 : DrvArgs := errNext p w.1 w.2
  have hDU : ∀ b, DrvMem H E env p1 (U b) := fun b => (hF b).2.2.2.2.1
  have hgU : Good U := fun b => ⟨code_of_loaded (hilU b), (hab b).1,
    by rw [(hpost b).2.1]; exact (hT'.good b).2.2⟩
  have lowU : LowEq (drvSec p1 false) (U false) (U true) :=
    lowEq_mono (apiSecOut_sub (hT'.sp false) hppF hy' rfl
      (fun x hx => by simp [ctxOnlyShape] at hx) rfl rfl rfl) hlowU
  have hCU : CallInv p1 U U (fun _ => False) :=
    ⟨hgU, hilU, fun b => (hDU b).2.1, fun b => (hDU b).2.2.2.2.2.2.2.1, fun b => memFrame_refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, lowU⟩
  have hmain : ∀ b a, InRange (p.sp + 0x70#64) 16 a → (U b).mem.read8 a = (T b).mem.read8 a :=
    fun b a ha => apiFp_main hH (hdT b) (pp := pp) rfl rfl rfl
      (fun a h => ((hobj a h).2)) (hpost b).2.2.1.1.2.1
      (by unfold MainFrame InRange at *; simp only [mainFrameSize] at h48 ⊢
          rw [t70] at ha; omega)
      (by simp [ctxOnlyShape])
  have hr70 : ∀ j, j < 16 → InRange (p.sp + 0x70#64) 16 (p.sp + 0x70#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold InRange
    rw [t70, BitVec.add_assoc, ← BitVec.ofNat_add, sp_toNat h48 (0x70 + j) (by omega)]; omega
  have hslotT : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i := hslot
  refine aead_disp hio hH hE hC he (p1 := p1) hCU hDU rfl rfl
    (fun b => by rw [(hpost b).2.1]; exact (hT'.good b).2.2)
    (fun b => by
      have e : (T b).regs.read 30 = 0x1002284#64 := h30 b
      rw [(hab b).2.1, e])
    (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, pp, apiOf, secA]))
    (fun b i a1 a2 a27 => by
      rw [(hab b).2.2.2.1 i (by omega) a2, hcsT b i (by omega) a2]; exact hcs b i a1 a2 a27)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b st hst => ?_)
  · rw [← hslotT b]
    refine read64_congr (P := fun a => InRange (p.sp + 0x70#64) 16 a) (hmain b) _ (fun i hi => ?_)
    exact hr70 i (by omega)
  · rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have e : p.sp + 0x78#64 + BitVec.ofNat 64 j = p.sp + 0x70#64 + BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show (0x70 + (8 + j) : Nat) = 0x78 + j by omega]
    have ht : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_toNat h48 _ (by omega)]; omega
    have hr := hr70 (8 + j) (by omega)
    rw [← e] at hr
    rw [hmain b _ hr]
    have hmf : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
      rw [ht]; omega
    refine (hT'.fr b _ ?_).2.2
    rintro (h | h | h)
    · exact mainFrame_not_scratch hmf h
    · unfold slot InRange at h; rw [ht, sp_toNat h48 0x70 (by decide)] at h; omega
    · unfold InRange at h; rw [ht, sp_toNat h48 0x80 (by decide)] at h; omega
  · exact ⟨(hF b).1, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [(hpost b).2.1]; exact (hT'.good b).2.2.trans (hda b).2.1.symm,
      Or.inl rfl, (hF b).2.1, (hF b).2.2.1, (hF b).2.2.2.1, (hF b).2.2.2.2.1⟩
  · have hr0 := drvRep_frame hH hC (hd b) (hT'.pv b) (hbyT b) hst
    obtain ⟨c, hcv, -⟩ := drvRep_slot' hr0 hy
    refine ⟨st, none, ?_, (hF b).2.2.2.2.2.1 st hr0⟩
    unfold tokStep
    rw [hparse]
    simp [stepTok, slot?, hcv]

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`, `free:`: the driver's state after a slot's context is released

`freeArgs p idx v`: the parameter after `free:v` released the block at index `idx` of `L` (the
slot's context's), with the block's credits refunded and slot `v` free. `drvMem_free` goes from
`DrvMem p` before the release to `DrvMem (freeArgs p idx v)` after the release and the two
stores into table entry `v`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The parameter after `free:v` released the block at index `idx` of `L`. -/
def freeArgs (p : DrvArgs) (idx v : Nat) : DrvArgs :=
  { p with
    L := p.L.eraseIdx idx
    b := p.b + freePhysRefund (ctxSize + 8)
    n := p.n + mapCountCost (ctxSize + 8)
    t := p.t + mapByteCost (ctxSize + 8)
    slots := p.slots.set v none
    i := p.i + 1 }

theorem mem_eraseIdx_of_ne {L : Live} {idx : Nat} {e f : BitVec 64 × Nat} (hidx : L[idx]? = some e)
    (hf : f ∈ L) (hne : f ≠ e) : f ∈ L.eraseIdx idx := by
  rw [List.mem_eraseIdx_iff_getElem?]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  refine ⟨j, fun h => ?_, List.getElem?_eq_getElem hj⟩
  subst h
  rw [List.getElem?_eq_getElem hj] at hidx
  exact hne (Option.some.inj hidx)

theorem ne_of_mem_eraseIdx {L : Live} (hN : L.Nodup) {idx : Nat} {e f : BitVec 64 × Nat}
    (hidx : L[idx]? = some e) (hf : f ∈ L.eraseIdx idx) : f ≠ e := by
  rw [List.mem_eraseIdx_iff_getElem?] at hf
  obtain ⟨j, hj, hjf⟩ := hf
  rintro rfl
  have h1 : j < L.length := by
    rcases Nat.lt_or_ge j L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hjf; cases hjf
  have h2 : idx < L.length := by
    rcases Nat.lt_or_ge idx L.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hidx; cases hidx
  rw [List.getElem?_eq_getElem h1] at hjf
  rw [List.getElem?_eq_getElem h2] at hidx
  exact hj ((List.getElem_inj hN).1 ((Option.some.inj hjf).trans (Option.some.inj hidx).symm))

theorem ctxBlock_inj {x y : SlotPub} (h : ctxBlock x = ctxBlock y) : x.q = y.q := by
  have e : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst h
  simpa using e

theorem freeArgs_ctxs {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) (idx : Nat) :
    ∃ A B, p.ctxs = A ++ y :: B ∧ (freeArgs p idx v).ctxs = A ++ B :=
  fm_set_none p.slots v y hy

/-- The blocks after the release. -/
theorem drvBlocks_free (hB : DrvBlocks p) {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y))
    {idx : Nat} (hidx : p.L[idx]? = some (ctxBlock y)) : DrvBlocks (freeArgs p idx v) := by
  obtain ⟨A, B, h1, h2⟩ := freeArgs_ctxs hy idx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have hyc : y ∈ p.ctxs := by rw [h1]; simp
  have hyO := (b5 y hyc).2
  have hN2 : ((A ++ y :: B).map SlotPub.q).Nodup := h1 ▸ b2
  have hyq : ∀ x ∈ A ++ B, x.q ≠ y.q := by
    intro x hx e
    simp only [List.map_append, List.map_cons] at hN2
    rw [List.nodup_append] at hN2
    obtain ⟨n1, n2, n3⟩ := hN2
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact n3 x.q (List.mem_map.2 ⟨x, hx, rfl⟩) y.q (by simp) e
    · rw [List.nodup_cons] at n2
      exact n2.1 (e ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  have hsub : ∀ x ∈ A ++ B, x ∈ p.ctxs := fun x hx => by
    rw [h1]; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  refine ⟨b1.sublist (List.eraseIdx_sublist _ _), ?_, fun e he => ?_, fun e he => ?_,
    fun x hx => ?_, fun e he => ?_⟩
  · show ((freeArgs p idx v).ctxs.map SlotPub.q).Nodup
    rw [h2]
    exact hN2.sublist (((List.sublist_cons_self y B).append_left A).map _)
  · exact mem_eraseIdx_of_ne hidx (b3 e he) (fun h => hyO (h ▸ he))
  · have h := b4 e he
    refine ⟨mem_eraseIdx_of_ne hidx h.1 (fun h' => ?_), h.2⟩
    have he' : e ∈ p.tableBlock := he
    unfold DrvArgs.tableBlock at he'
    by_cases hc : p.cap = 0
    · rw [if_pos hc] at he'; cases he'
    · rw [if_neg hc, Option.mem_some_iff] at he'
      subst he'
      have := congrArg Prod.snd h'
      simp only [ctxBlock, ctxSize] at this
      omega
  · have hx' : x ∈ A ++ B := by rw [← h2]; exact hx
    have h := b5 x (hsub x hx')
    exact ⟨mem_eraseIdx_of_ne hidx h.1 (fun h' => hyq x hx' (ctxBlock_inj h')), h.2⟩
  · have hL := List.mem_of_mem_eraseIdx he
    have hne := ne_of_mem_eraseIdx b1 hidx he
    rcases b6 e hL with h | h | ⟨x, hx, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨x, ?_, rfl⟩)
      show x ∈ (freeArgs p idx v).ctxs
      rw [h2]
      rw [h1] at hx
      have hxy : x ≠ y := fun e => hne (by rw [e])
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact absurd hx hxy
      · exact Or.inr hx

/-- The context count drops by one. -/
theorem freeArgs_len {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) (idx : Nat) :
    (freeArgs p idx v).ctxs.length + 1 = p.ctxs.length := by
  obtain ⟨A, B, h1, h2⟩ := freeArgs_ctxs hy idx
  rw [h1, h2]; simp; omega

/-- The credits are conserved exactly. -/
theorem freeArgs_credits {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) (idx : Nat) :
    p.b + drvUsedPhys p = (freeArgs p idx v).b + drvUsedPhys (freeArgs p idx v) ∧
    p.n + drvUsedCount p = (freeArgs p idx v).n + drvUsedCount (freeArgs p idx v) ∧
    p.t + drvUsedBytes p = (freeArgs p idx v).t + drvUsedBytes (freeArgs p idx v) := by
  have hl := freeArgs_len hy idx
  have eO : (freeArgs p idx v).O = p.O := rfl
  have eT : (freeArgs p idx v).tableBlock = p.tableBlock := rfl
  have eb : (freeArgs p idx v).b = p.b + mallocPhysCost (ctxSize + 8) := rfl
  have en : (freeArgs p idx v).n = p.n + mapCountCost (ctxSize + 8) := rfl
  have et : (freeArgs p idx v).t = p.t + mapByteCost (ctxSize + 8) := rfl
  unfold drvUsedPhys drvUsedCount drvUsedBytes
  rw [eO, eT, eb, en, et, ← hl, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
  omega

/-- The token's secrets without the released block are the next parameter's. -/
theorem secFree_sub {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) (idx : Nat)
    (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48) :
    ((drvSec p false).minusMem (InRange (y.q - 8#64) (ctxSize + 8))).Sub
      (drvSec (freeArgs p idx v) false) := by
  obtain ⟨A, B, h1, h2⟩ := freeArgs_ctxs hy idx
  refine ⟨fun i hi => hi, fun i hi => hi, fun _ _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  obtain ⟨ha, hn⟩ := ha
  rcases ha with ⟨x, hx, hc⟩ | h
  · left
    refine ⟨x, ?_, hc⟩
    show x ∈ (freeArgs p idx v).ctxs
    rw [h2]
    rw [h1] at hx
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | rfl | hx
    · exact Or.inl hx
    · exact absurd (ctxObj_block hb hc).1 hn
    · exact Or.inr hx
  · exact Or.inr h

/-- `DrvMem` after the release of slot `v`'s block and the stores freeing entry `v`. -/
theorem drvMem_free {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y))
    {idx : Nat} (hidx : p.L[idx]? = some (ctxBlock y))
    (hH' : H env (p.L.eraseIdx idx) p.R (p.b + freePhysRefund (ctxSize + 8))
      (p.n + mapCountCost (ctxSize + 8)) (p.t + mapByteCost (ctxSize + 8)) s)
    (hE' : E env p.O p.Q s)
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KeptImg a → s.mem.read8 a = s₀.mem.read8 a)
    (hbl : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ InRange (ctxBlock y).1 (ctxBlock y).2 a →
      ¬ EntK p v a → s.mem.read8 a = s₀.mem.read8 a)
    (h9 : s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * v + 9)) = 0#8)
    (hfs : s.os.fs = s₀.os.fs) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env (freeArgs p idx v) s := by
  have hd' := hd
  have hvl : v < p.slots.length := slot_lt hy
  obtain ⟨A, B, h1, h2⟩ := freeArgs_ctxs hy idx
  have hB' := drvBlocks_free hd.2.2.2.2.1 hy hidx
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have hyc : y ∈ p.ctxs := by rw [h1]; simp
  have hyL := (dB.2.2.2.2.1 y hyc).1
  obtain ⟨tL, tO, tb48, tvc, tlive⟩ := tab_facts hH hd' hvl
  have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
    have := congrArg Prod.snd h
    simp only [ctxBlock, ctxSize] at this
    omega
  have kT : ∀ a, EntK p v a → InRange p.tab (16 * p.cap) a := fun a ha => entK_tab hH hd' hvl ha
  have nLive : ∀ e ∈ p.L, e ∉ p.O → e ≠ ctxBlock y → e ≠ (p.tab, 16 * p.cap) → ∀ a,
      InRange e.1 e.2 a → s.mem.read8 a = s₀.mem.read8 a :=
    fun e he hno hne hnt a ha => hbl a ⟨e, he, ha⟩ (notInO dB hl.1 he hno ha)
      (live_disj hl.1 he hyL hne a ha) (fun h => live_disj hl.1 he tL hnt a ha (kT a h))
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr hi)).1 (hpk a (Or.inr hi)).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr hi)).1 (hpk a (Or.inr hi)).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  have hlen : (p.slots.set v none).length = p.slots.length := List.length_set
  refine ⟨hst, hsp.trans d2, hH', hE', hB', ?_, ?_, ?_, ?_, ?_, ?_,
    by show (p.slots.set v none).length ≤ p.cap; rw [hlen]; exact dLe, dC0, ?_, ?_, dAb, dPb,
    hfs ▸ dIn, hfs ▸ dOut, fun a ha => ⟨(dReg a ha).1, rwO a (dReg a ha).1 (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the contexts' size prefixes
    intro x hx
    have hx' : x ∈ A ++ B := by rw [← h2]; exact hx
    have hxc : x ∈ p.ctxs := by
      rw [h1]; simp only [List.mem_append, List.mem_cons] at hx' ⊢
      rcases hx' with hx' | hx'
      · exact Or.inl hx'
      · exact Or.inr (Or.inr hx')
    rw [← dPre x hxc]
    obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hxc
    have hb := (hlive _ hL).1
    have hxy : ctxBlock x ≠ ctxBlock y := fun h => by
      have hN2 : ((A ++ y :: B).map SlotPub.q).Nodup := h1 ▸ dB.2.1
      have e := ctxBlock_inj h
      simp only [List.map_append, List.map_cons] at hN2
      rw [List.nodup_append] at hN2
      obtain ⟨n1, n2, n3⟩ := hN2
      rw [List.mem_append] at hx'
      rcases hx' with hx' | hx'
      · exact n3 x.q (List.mem_map.2 ⟨x, hx', rfl⟩) y.q (by simp) e
      · rw [List.nodup_cons] at n2
        exact n2.1 (e ▸ List.mem_map.2 ⟨x, hx', rfl⟩)
    have hxt : ctxBlock x ≠ (p.tab, 16 * p.cap) := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    exact readLe_congr fun j hj => nLive _ hL hnO hxy hxt _ (inRange_off _ _ _
      (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kept_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kept_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · show readLe s.mem slotsAddr 8 = p.tab.toNat
    rw [← dSl]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · show readLe s.mem nslotsAddr 8 = (p.slots.set v none).length
    rw [hlen, ← dNs]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · show readLe s.mem capAddr 8 = p.cap
    rw [← dCap]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · -- the table's entries
    intro j hj
    have hj' : j < p.slots.length := by simp only [freeArgs] at hj; rw [hlen] at hj; exact hj
    show SlotEntryAt s.mem p.tab j ((p.slots.set v none)[j]'(by rw [hlen]; exact hj'))
    by_cases hjv : j = v
    · subst hjv
      rw [List.getElem_set_self]
      exact h9
    rw [List.getElem_set_ne (fun e => hjv e.symm)]
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho => by
      have hin : InRange p.tab (16 * p.cap) (p.tab + BitVec.ofNat 64 (16 * j + o)) :=
        inRange_off _ _ _ (by have := (tab_facts hH hd' hj').2.2.2.1; omega) (by omega)
      exact hbl _ ⟨_, tL, hin⟩ (notInO dB hl.1 tL tO hin) (live_disj hl.1 tL hyL hTy _ hin)
        (fun h => hjv (entK_off hH hd' hvl hj' ho h))
    have h0 := dEnt j hj'
    revert h0
    cases p.slots[j]'hj' with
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
    · simp only [freeArgs] at hj ⊢
      rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · simp only [freeArgs] at hj ⊢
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

end Q804.Slotop

end
end

section
section
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The lockstep invariant for a secret set `S`. -/
structure XI (S : Secrets) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  envok : ∀ b, EnvOk (U b)
  low : LowEq S (U false) (U true)

/-- `S` holds every place a call may leave secret (`Secrets.afterCall`). -/
structure AfterClosed (S : Secrets) : Prop where
  regs : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i
  vlo : ∀ i : BitVec 5, ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15) → S.vlo i
  vhi : ∀ i, S.vhi i
  flags : S.flags

theorem afterClosed_drvSec (p : DrvArgs) : AfterClosed (drvSec p false) :=
  ⟨fun i h => by simp [drvSec]; omega, fun i h => h, fun _ => trivial, trivial⟩

theorem xi_of_callInv {p : DrvArgs} {s₀ U : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ U R) : XI (drvSec p false) U :=
  ⟨h.good, h.il, h.envok, h.low⟩

theorem xi_mono {S S' : Secrets} {U : Bool → State} (h : XI S U) (hs : S.Sub S') : XI S' U :=
  ⟨h.good, h.il, h.envok, lowEq_mono hs h.low⟩

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-- `xstepR` when the instruction keeps `sp` and the flags. -/
theorem xstepR' {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc' })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (h : XI S (fun b => { T b with regs := Rf b, pc := pc' }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc' }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = (T false).sp := fun b => by
    cases b
    · rfl
    · exact hX.low.2.2.2.2.2.2.2.1.symm
  have e : ∀ b, ({ T b with regs := Rf b, pc := pc' } : State) =
      { T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } := fun b => by
    rw [← hsp b]
  refine xstepR htl o i Rf (T false).sp pc' (fun b => (T b).pstate) hdec ho h4 hi hcov hbase hnl hX
    hpc (fun b => by rw [hx b, e b]) hpub (fun hf => hX.low.2.2.2.1 hf) ?_
  intro hX'
  have ee : (fun b => ({ T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } : State))
      = (fun b => ({ T b with regs := Rf b, pc := pc' } : State)) := funext fun b => (e b).symm
  rw [ee] at hX' ⊢
  exact h hX'

/-! ## Memory -/

/-- Image bytes no store of the driver touches: those not read-write, the GOT, `vmlock`. -/
def Prot (m : Memory) (a : BitVec 64) : Prop :=
  ¬ IsRw m a ∨ InGot a ∨ InVmlock a

theorem xi_mem {S : Secrets} {T : Bool → State} (h : XI S T) (m' : Bool → Memory) (pc' : BitVec 64)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hprot : ∀ b x, Prot (T b).mem x → (m' b).read8 x = (T b).mem.read8 x)
    (hlow : ∀ a, ¬ S.mem a → (m' false).read8 a = (m' true).read8 a) :
    XI S (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  have notRw : ∀ b x (pm : Perm), (T b).mem.perm x = some pm → pm ≠ Perm.rw → ¬ IsRw (T b).mem x :=
    fun b x pm hp hne hrw => hne (Option.some.inj (hp.symm.trans hrw.1))
  refine ⟨fun b => ⟨fun i hi => ?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, fun b => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := (g b).1 i hi
    refine ⟨(hpv b _).1.trans c1, ?_⟩
    rw [hprot b _ (Or.inl (notRw b _ _ c1 (by decide)))]
    exact c2
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.perm ≠ Perm.rw := fun e => by rw [e] at hf; revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inl (notRw b _ _ a1 hne))]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InGot (gotAddr + BitVec.ofNat 64 i) := by
        unfold InGot gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi ⊢
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inr (Or.inl hin))]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    exact ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha),
      fun a ha => (hprot b a (Or.inr (Or.inr ha))).trans (e3 a ha)⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a, hlow, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩

/-- The bytes `[ea, ea + n)` are read-write and off the GOT and `vmlock`. -/
def StoreOk (m : Memory) (ea : BitVec 64) (n : Nat) : Prop :=
  RwN m ea n ∧ ∀ i, i < n → ¬ InGot (ea + BitVec.ofNat 64 i) ∧ ¬ InVmlock (ea + BitVec.ofNat 64 i)

theorem storeOk_of_off {m : Memory} {ea : BitVec 64} {n : Nat} (hw : RwN m ea n)
    (hni : ∀ i, i < n → ¬ InImage (ea + BitVec.ofNat 64 i)) : StoreOk m ea n := by
  refine ⟨hw, fun i hi => ⟨fun h => hni i hi ?_, fun h => hni i hi ?_⟩⟩
  · unfold InGot gotAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat, gotLen] at h ⊢; omega
  · unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- A protected byte is not one of the stored bytes. -/
theorem prot_ne {m : Memory} {ea : BitVec 64} {n : Nat} (h : StoreOk m ea n) {x : BitVec 64}
    (hx : Prot m x) : ∀ i, i < n → x ≠ ea + BitVec.ofNat 64 i := by
  intro i hi e
  subst e
  rcases hx with h1 | h1 | h1
  · exact h1 (h.1 i hi)
  · exact (h.2 i hi).1 h1
  · exact (h.2 i hi).2 h1

theorem xi_store64 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 64)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 8)
    (hv : v false = v true ∨ ∀ i, i < 8 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write64 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write64_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write64_off _ _ _ _ (off_of_ne (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write64_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 8 := off_of_ne fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

theorem xi_store8 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 8)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 1)
    (hv : v false = v true ∨ S.mem ea) :
    XI S (fun b => { T b with mem := (T b).mem.write8 ea (v b), pc := pc' }) := by
  have hw1 : ∀ b, IsRw (T b).mem ea := fun b => by
    have := (hw b).1 0 (by omega); simpa using this
  refine xi_mem h _ pc' (fun b x => write8_pv (v b) (hw1 b) x) (fun b x hx => ?_) (fun a ha => ?_)
  · have hne : x ≠ ea := by
      have := prot_ne (hw b) hx 0 (by omega); simpa using this
    rw [read8_write8, if_neg hne]
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write8_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hne : a ≠ ea := fun e => ha (e ▸ hs)
      rw [read8_write8, if_neg hne, read8_write8, if_neg hne]
      exact h.low.2.2.2.2.2.2.1 a ha

end Q804.New

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A doubleword store under `XI`. -/
theorem xstepStr {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz ea (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q :=
  tstepStr _ o sz rt addr ea v hdec rfl ho h4 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hw hv h

end Q804.New

end
end

section
section
/-!
# q804 `new:`: instruction lemmas (`stp`/`ldp` with write-back, `csel`, `csinc`, `cmp` immediate)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call under `XI` (any `CtCall` contract). -/
theorem xcall {entry : BitVec 64} {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (hc : CtCall (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ U : Bool → State, (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) (fun _ U h1 h2 h3 h4 => h U h1 h2 h3 h4)
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- `S` with `x0` and `x30` public (an allocator call's input secrets). -/
def pub030 (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 30#5) }

theorem lowEq_pub030 {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (pub030 S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl <;> assumption) h

/-- The allocator's output secrets lie in `S` when `S` is `AfterClosed` and holds the stack. -/
theorem heapSecOut_sub {S : Secrets} (hcl : AfterClosed S) (p : HeapArgs) (s₀ : State)
    (hp : p.sec = pub030 S) (hstk : ∀ a, stackBelow p.stackLo s₀.sp a → S.mem a) :
    (heapSecOut p s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

end Q804.New

end
end

section
section
/-!
# q804 `slotop`, `free:`: the common tail from `0x10023dc`

```
10023dc str  xzr, [x19]         ; slot's context pointer := NULL
10023e0 strb wzr, [x19, #9]     ; live := FREE
10023e4 b    0x1001c24
```

`free_tail`: entered after the call that released the slot's block (`EVP_AEAD_CTX_free` or
`OPENSSL_free`), from a state `V` before that call where the driver's state is
`DrvMem (withHeap p L1 b1 n1 t1 O1 Q1)` (after `EVP_AEAD_CTX_cleanup` on the non-heap path).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The token's parameter with new allocator and queue indices. -/
def withHeap (p : DrvArgs) (L : Live) (b n t : Nat) (O : Live) (Q : List (BitVec 32)) : DrvArgs :=
  { p with L := L, b := b, n := n, t := t, O := O, Q := Q }

/-- The footprint of the call releasing the slot's block. -/
theorem freeFp_facts {prog : Program} (hH : HeapOk_v2 prog H) {T : State} (hdT : DrvMem H E env p T)
    {y : SlotPub} (hy : y ∈ p.ctxs) {a : BitVec 64} :
    let FP := HeapCallFp env p.L p.stackLo T (InRange (y.q - 8#64) (ctxSize + 8))
    (env.others a → ¬ DrvScratch p a → ¬ FP a) ∧ (KeptImg a → ¬ FP a) ∧
    (InLive p.L a → ¬ InRange (y.q - 8#64) (ctxSize + 8) a → ¬ FP a) ∧ (FP a → DrvFp env p a) := by
  intro FP
  have hd := hdT
  obtain ⟨-, hsp, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t T dH
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hB : ∀ a, InRange (y.q - 8#64) (ctxSize + 8) a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    let h := (hl.2 _ hyL).2 a ha
    ⟨h.2.1, h.2.2⟩
  have hL : ∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    let h := (hl.2 e he).2 a ha
    ⟨h.2.1, h.2.2⟩
  have hreg := hdT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscr : stackBelow p.stackLo T.sp a ↔ DrvScratch p a := by rw [hsp]; rfl
  refine ⟨fun ho hns hf => ?_, fun hk hf => ?_, fun hin hno hf => ?_, fun hf => ?_⟩
  · rcases hf with h | h | h | h | h
    · exact h.2.1 ho
    · exact env.others_offImage a ho (heapStatic_image h)
    · exact hns (hscr.1 h)
    · exact env.others_offImage a ho (errno_image h)
    · exact (hB a h).1 ho
  · obtain ⟨hi, nh, -, nr⟩ := hk
    rcases hf with h | h | h | h | h
    · exact h.2.2 hi
    · exact nh h
    · exact env.others_offImage a (hreg a (Or.inr (hscr.1 h))).1 hi
    · exact nr h
    · exact (hB a h).2 hi
  · rcases hf with h | h | h | h | h
    · exact h.1 hin
    · exact (hL a hin).2 (heapStatic_image h)
    · exact (hL a hin).1 (hreg a (Or.inr (hscr.1 h))).1
    · exact (hL a hin).2 (errno_image h)
    · exact hno h
  · rcases hf with h | h | h | h | h
    · exact Or.inl ⟨h.2.1, h.2.2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hscr.1 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inl (hB a h)

/-- The two stores leave every byte outside the entry. -/
theorem ent_write (m : Memory) (A : BitVec 64) (hA : A.toNat + 16 ≤ 2 ^ 64) (a : BitVec 64)
    (ha : ¬ InRange A 16 a) :
    ((m.write64 A 0#64).write8 (A + BitVec.ofNat 64 9) 0#8).read8 a = m.read8 a := by
  have hne : ∀ i, i < 16 → a ≠ A + BitVec.ofNat 64 i := fun i hi e => ha (by
    subst e; unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  rw [read8_write8, if_neg (hne 9 (by omega)),
    read8_write64_off _ _ _ _ (off_of_ne fun i hi => hne i (by omega))]

theorem ent_pv (m : Memory) (A : BitVec 64) (hw : RwN m A 16) (a : BitVec 64) :
    ((m.write64 A 0#64).write8 (A + BitVec.ofNat 64 9) 0#8).perm a = m.perm a ∧
    ((m.write64 A 0#64).write8 (A + BitVec.ofNat 64 9) 0#8).vmMeta a = m.vmMeta a := by
  have h8 : RwN m A 8 := fun i hi => hw i (by omega)
  have h9 : IsRw (m.write64 A 0#64) (A + BitVec.ofNat 64 9) := rwN_write64 A 0#64 hw 9 (by omega)
  obtain ⟨a1, a2⟩ := write8_pv 0#8 h9 a
  obtain ⟨b1, b2⟩ := write64_pv (m := m) 0#64 h8 a
  exact ⟨a1.trans b1, a2.trans b2⟩

/-- **The tail of `free:`** from `0x10023dc`, after the release (`U`), from the state `V` before
the releasing call. -/
theorem free_tail {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (hparse : parseTok p.tok = some (.free v))
    (L1 : Live) (b1 n1 t1 : Nat) (O1 : Live) (Q1 : List (BitVec 32)) (idx : Nat)
    (hidx : L1[idx]? = some (ctxBlock y))
    {V : Bool → State} (hdV : ∀ b, DrvMem H E env (withHeap p L1 b1 n1 t1 O1 Q1) (V b))
    (hfV : ∀ b, DrvFrame env p (s b) (V b)) (hditV : ∀ b, (V b).dit = (s b).dit)
    (hcrV : p.b + drvUsedPhys p ≤ b1 + drvUsedPhys (withHeap p L1 b1 n1 t1 O1 Q1) ∧
      p.n + drvUsedCount p ≤ n1 + drvUsedCount (withHeap p L1 b1 n1 t1 O1 Q1) ∧
      p.t + drvUsedBytes p ≤ t1 + drvUsedBytes (withHeap p L1 b1 n1 t1 O1 Q1))
    (hkV : ∀ b, ∀ z ∈ p.ctxs, z.q ≠ y.q → ∀ c, C env z.q c (s b) → C env z.q c (V b))
    (hslotV : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargcV : ∀ b, readLe (V b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (h19 : ∀ b, (V b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (V b).regs.read i = (s b).regs.read i)
    {U : Bool → State}
    (hpost : ∀ b, HeapCallPost env L1 p.stackLo (InRange (y.q - 8#64) (ctxSize + 8))
        (InRange (y.q - 8#64) (ctxSize + 8)) (V b) (U b) ∧
      H env (L1.eraseIdx idx) p.R (b1 + freePhysRefund (ctxSize + 8))
        (n1 + mapCountCost (ctxSize + 8)) (t1 + mapByteCost (ctxSize + 8)) (U b) ∧
      E env O1 Q1 (U b))
    (hkU : ∀ b, EnvKept (V b) (U b) ∧ (U b).dit = (V b).dit)
    (hX : New.XI (drvSec (freeArgs (withHeap p L1 b1 n1 t1 O1 Q1) idx v) false)
      (fun b => { U b with pc := 0x10023dc#64 })) :
    TReach k (fun b => TokStop (s b)) (fun b => { U b with pc := 0x10023dc#64 })
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hvl : v < p.slots.length := slot_lt hy
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  let p1 := withHeap p L1 b1 n1 t1 O1 Q1
  let p' := freeArgs p1 idx v
  have hy1 : p1.slots[v]? = some (some y) := hy
  have hy1' : y ∈ p1.ctxs := hy'
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  obtain ⟨tL, tO, tb48', tvc', tliveV⟩ := tab_facts hH (hdV false) (p := p1) hvl
  have tb48 : p.tab.toNat + 16 * p.cap ≤ 2 ^ 48 := tb48'
  have tvc : v < p.cap := tvc'
  have hlV := fun b => hH.live env p1.L p1.R p1.b p1.n p1.t (V b) (hdV b).2.2.1
  have hyL : ctxBlock y ∈ L1 := ((hdV false).2.2.2.2.1.2.2.2.2.1 y hy1').1
  have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
    have := congrArg Prod.snd h
    simp only [ctxBlock, ctxSize] at this
    omega
  let A : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * v)
  let ea : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * v + 9)
  have hA16 : A.toNat + 16 ≤ 2 ^ 64 := by
    show (p.tab + BitVec.ofNat 64 (16 * v)).toNat + 16 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hAea : A + BitVec.ofNat 64 9 = ea := ea9 p.tab v
  have hEntT : ∀ a, InRange A 16 a → InRange p.tab (16 * p.cap) a := fun a ha => by
    unfold InRange at ha ⊢
    have e : A.toNat = p.tab.toNat + 16 * v := toNat_add_ofNat _ _ (by omega)
    rw [e] at ha; omega
  -- the table bytes are not the released block
  have hTnB : ∀ b a, InRange p.tab (16 * p.cap) a → ¬ InRange (y.q - 8#64) (ctxSize + 8) a :=
    fun b a ha hb => live_disj (hlV b).1 tL hyL hTy a ha hb
  -- frame facts of the releasing call
  have fp := fun b a => freeFp_facts (a := a) hH (hdV b) hy1'
  have hUV : ∀ b a, ¬ HeapCallFp env L1 p.stackLo (V b) (InRange (y.q - 8#64) (ctxSize + 8)) a →
      (U b).mem.perm a = (V b).mem.perm a ∧ (U b).mem.vmMeta a = (V b).mem.vmMeta a ∧
      (U b).mem.read8 a = (V b).mem.read8 a := fun b a h => (hpost b).1.2.1 a h
  have hab := fun b => (hpost b).1.1
  -- the entry is writable at `U`
  have hwU : ∀ b, RwN (U b).mem A 16 := fun b i hi => by
    have hin : InRange p.tab (16 * p.cap) (A + BitVec.ofNat 64 i) := hEntT _ (inRange_off _ _ _ hi hA16)
    have hrw := ((tab_facts hH (hdV b) (p := p1) hvl).2.2.2.2 _ hin).1
    have hpk := (hpost b).1.2.2.1 _ (Or.inr ⟨⟨_, tL, hin⟩, hTnB b _ hin⟩)
    exact isRw_of_pv hpk.1 hpk.2 hrw
  have hniA : ∀ i, i < 16 → ¬ InImage (A + BitVec.ofNat 64 i) := fun i hi =>
    (tliveV _ (hEntT _ (inRange_off _ _ _ hi hA16))).2.2
  have hreg19 : ∀ b, (U b).regs.read 19#5 = A := fun b =>
    ((hab b).2.2.2.1 19#5 (by decide) (by decide)).trans (h19 b)
  let Z : Bool → State := fun b => { U b with pc := 0x10023dc#64 }
  -- str xzr, [x19]
  refine New.xstepStr htl 0x13dc .X64 .xzr (.Offset (.gpr 19#5) 0#64) A (fun _ => 0#64) rfl
    (by decide) (by decide) ⟨by decide, by decide⟩ hX (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.read 19#5 + 0#64, none) = _
      rw [hreg19 b, BitVec.add_zero])
    (fun b i hi => hwU b i (by simp [MemWidth.bytes] at hi; omega))
    (fun b => rfl) ?_
  have hX1 := New.xi_store64 hX A (fun _ => 0#64) (BitVec.ofNat 64 (0x1001000 + 0x13dc) + 4#64)
    (fun b => New.storeOk_of_off (fun i hi => hwU b i (by omega)) (fun i hi => hniA i (by omega)))
    (Or.inl rfl)
  let X1 : Bool → State := fun b =>
    { Z b with mem := (Z b).mem.write64 A 0#64, pc := BitVec.ofNat 64 (0x1001000 + 0x13dc) + 4#64 }
  refine TReach.congr (S' := X1) (fun b => rfl) ?_
  -- strb wzr, [x19, #9]
  have hw9 : ∀ b, IsRw (X1 b).mem ea := fun b => by
    rw [← hAea]; exact rwN_write64 A 0#64 (hwU b) 9 (by omega)
  refine New.xstepStr htl 0x13e0 .B8 .xzr (.Offset (.gpr 19#5) 9#64) ea (fun _ => 0#64) rfl
    (by decide) (by decide) ⟨by decide, by decide⟩ hX1
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x13dc) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x13e0) by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.read 19#5 + 9#64, none) = _
      rw [hreg19 b]; exact congrArg (fun x => (x, (none : Option _))) hAea)
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this; simpa using hw9 b)
    (fun b => rfl) ?_
  have hX2 := New.xi_store8 hX1 ea (fun _ => 0#8) (BitVec.ofNat 64 (0x1001000 + 0x13e0) + 4#64)
    (fun b => New.storeOk_of_off (fun i hi => by
        have : i = 0 := by omega
        subst this; simpa using hw9 b)
      (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [← hAea]; simpa using hniA 9 (by omega)))
    (Or.inl rfl)
  let X2 : Bool → State := fun b =>
    { X1 b with mem := (X1 b).mem.write8 ea 0#8, pc := BitVec.ofNat 64 (0x1001000 + 0x13e0) + 4#64 }
  refine TReach.congr (S' := X2) (fun b => rfl) ?_
  -- b 0x1001c24
  refine New.xstepR' htl 0x13e4 (.b 0xfffffffffffff840#64) (fun b => (X2 b).regs) 0x1001c24#64
    (by decide) (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) ⟨by decide, by decide⟩ hX2
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x13e0) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x13e4) by decide)
    (fun b => by
      rw [Q786.exec_b]
      show { X2 b with pc := BitVec.ofNat 64 (0x1001000 + 0x13e0) + 4#64 + 0xfffffffffffff840#64 } = _
      rw [show BitVec.ofNat 64 (0x1001000 + 0x13e0) + 4#64 + 0xfffffffffffff840#64 = 0x1001c24#64 by
        decide]) (fun i hi => hX2.low.1 i hi) ?_
  intro hXF
  let F : Bool → State := fun b => { X2 b with regs := (X2 b).regs, pc := 0x1001c24#64 }
  -- memory of `F`
  have hFm : ∀ b, (F b).mem = ((U b).mem.write64 A 0#64).write8 (A + BitVec.ofNat 64 9) 0#8 :=
    fun b => by rw [hAea]
  have hFU : ∀ b a, ¬ InRange A 16 a → (F b).mem.read8 a = (U b).mem.read8 a := fun b a ha => by
    rw [hFm b]; exact ent_write _ A hA16 a ha
  have hFpv : ∀ b a, (F b).mem.perm a = (U b).mem.perm a ∧ (F b).mem.vmMeta a = (U b).mem.vmMeta a :=
    fun b a => by rw [hFm b]; exact ent_pv _ A (hwU b) a
  have hF9 : ∀ b, (F b).mem.read8 ea = 0#8 := fun b => by
    show ((X1 b).mem.write8 ea 0#8).read8 ea = _
    rw [read8_write8, if_pos rfl]
  have hregV := fun b => (hdV b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hspV : ∀ b, (V b).sp = p.sp := fun b => (hdV b).2.1
  -- `others` bytes off the scratch stack are kept from `V`
  have hFVo : ∀ b a, env.others a → ¬ DrvScratch p a → (F b).mem.read8 a = (V b).mem.read8 a :=
    fun b a ho hs => by
      rw [hFU b a (fun h => (tliveV a (hEntT a h)).2.1 ho)]
      exact (hUV b a ((fp b a).1 ho hs)).2.2
  have hFVm : ∀ b a, MainFrame p a → (F b).mem.read8 a = (V b).mem.read8 a := fun b a hm =>
    hFVo b a (hregV b a (Or.inl hm)).1 (mainFrame_not_scratch hm)
  -- other contexts are kept from `V`
  have hNq : (p.ctxs.map SlotPub.q).Nodup := (hd false).2.2.2.2.1.2.1
  have hkF : ∀ b, ∀ z ∈ p.ctxs, z.q ≠ y.q → ∀ c, C env z.q c (V b) → C env z.q c (F b) := by
    intro b z hz hzq c hc
    refine hC.frame env z.q c (V b) (F b) hc fun a ha => ?_
    have hz1 : z ∈ p1.ctxs := hz
    obtain ⟨hin, -⟩ := ctxObj_live hH (hdV b) hz1 ha
    have hzL := ((hdV b).2.2.2.2.1.2.2.2.2.1 z hz1).1
    have hnB : ¬ InRange (y.q - 8#64) (ctxSize + 8) a := fun hb =>
      live_disj (hlV b).1 hzL hyL (fun h => hzq (ctxBlock_inj h)) a
        (ctxObj_block ((hlV b).2 _ hzL).1 ha).1 hb
    have hnT : ¬ InRange A 16 a := fun h =>
      ctxObj_not_tab hH (hdV b) (p := p1) hvl hz1 ha (hEntT a h)
    obtain ⟨u1, u2, u3⟩ := hUV b a ((fp b a).2.2.1 hin hnB)
    exact ⟨(hFpv b a).1.trans u1, (hFpv b a).2.trans u2, (hFU b a hnT).trans u3⟩
  refine next_tail' hH hE hC he p' rfl hXF.good hXF.il (fun _ => rfl) hXF.low
    (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b st hst => ?_)
  · -- callee-saved registers
    show (U b).regs.read i = _
    rw [(hab b).2.2.2.1 i a1 a2]
    have : 20 ≤ i.toNat := by
      rcases Nat.lt_or_ge i.toNat 20 with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) a19
      · exact h
    exact hcs b i this a2 a27
  · -- the slot
    rw [← hslotV b]
    refine read64_congr (P := fun a => MainFrame p a) (hFVm b) _ (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · -- `argc`
    rw [← hargcV b]
    refine readLe_congr fun j hj => hFVm b _ ?_
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · -- the token's postcondition
    have hcr := freeArgs_credits (p := p1) hy1 idx
    obtain ⟨mf, tp, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hfV b
    obtain ⟨⟨-, -, -, -, -⟩, -, hpk, g1, g2, -, g3, g4, g5, g6⟩ := (hpost b).1
    have hos : (F b).os = (U b).os := rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl,
      Nat.le_trans hcrV.1 (Nat.le_of_eq hcr.1), Nat.le_trans hcrV.2.1 (Nat.le_of_eq hcr.2.1),
      Nat.le_trans hcrV.2.2 (Nat.le_of_eq hcr.2.2), ?_⟩
    · -- memory frame
      refine memFrame_mono (memFrame_trans mf (B := fun a =>
        HeapCallFp env L1 p.stackLo (V b) (InRange (y.q - 8#64) (ctxSize + 8)) a ∨ InRange A 16 a)
        (fun a ha => ?_)) (fun a ha => ?_)
      · obtain ⟨u1, u2, u3⟩ := hUV b a (fun h => ha (Or.inl h))
        exact ⟨(hFpv b a).1.trans u1, (hFpv b a).2.trans u2,
          (hFU b a (fun h => ha (Or.inr h))).trans u3⟩
      · rcases ha with ha | ha | ha
        · exact ha
        · exact (fp b a).2.2.2 ha
        · exact Or.inl ⟨(tliveV a (hEntT a ha)).2.1, (tliveV a (hEntT a ha)).2.2⟩
    · exact (hkU b).1.1.trans tp
    · rw [hos, g1]; exact f1
    · rw [hos, g2]; exact f2
    · rw [hos, g2]; exact f3
    · intro fd h0 h1; rw [hos, g2]; exact f4 fd h0 h1
    · rw [hos, g3]; exact f5
    · rw [hos, g4]; exact f6
    · rw [hos, g5]; exact f7
    · rw [hos, g6]; exact f8
    · show (U b).dit = _
      rw [(hkU b).2, hditV b]
    · -- the driver's state
      refine drvMem_free hH (hdV b) hy1 hidx ?_ ?_ (hXF.good b).2.1 ((hab b).2.2.1)
        (fun a ha => ?_) (fun a ho hn => ?_) (fun a hk => ?_) (fun a hin hno hnb hne => ?_) (hF9 b)
        g2 (hkU b).1.1
      · refine hH.frame env _ _ _ _ _ (U b) (F b) (hpost b).2.1 ⟨fun a => hFpv b a,
          fun a hnl _ _ => hFU b a (fun h => hnl ⟨_, mem_eraseIdx_of_ne hidx tL hTy, hEntT a h⟩),
          rfl, rfl, rfl, rfl⟩
      · refine hE.frame env O1 Q1 (U b) (F b) (hpost b).2.2 ⟨fun a ha => ⟨(hFpv b a).1, (hFpv b a).2,
          hFU b a (fun h => ?_)⟩, rfl⟩
        rcases ha with ha | ⟨e, heO, hea⟩
        · exact (tliveV a (hEntT a h)).2.2 (errStatic_image ha)
        · have heL : e ∈ L1 := (hdV b).2.2.2.2.1.2.2.1 e heO
          exact live_disj (hlV b).1 heL tL (fun h' => tO (h' ▸ heO)) a hea (hEntT a h)
      · have hp := (hFpv b a)
        rcases ha with ho | hi
        · have := hpk a (Or.inl ho)
          exact ⟨hp.1.trans this.1, hp.2.trans this.2⟩
        · have := (hkU b).1.2.1 a hi
          exact ⟨hp.1.trans this.1, hp.2.trans this.2⟩
      · exact hFVo b a ho (fun h => hn (Or.inr h))
      · rw [hFU b a (fun h => (tliveV a (hEntT a h)).2.2 hk.1)]
        exact (hUV b a ((fp b a).2.1 hk)).2.2
      · rw [hFU b a hne]
        exact (hUV b a ((fp b a).2.2.1 hin hnb)).2.2
  · -- the interpreter
    obtain ⟨c, hcv, -, -, -, -⟩ := drvRep_slot' hst hy
    refine ⟨{ st with slots := st.slots.set v none }, none, ?_, ?_⟩
    · unfold tokStep
      rw [hparse]
      simp [stepTok, slot?, hcv]
    · exact drvRep_set hNq hst hy (fun z hz hzq c hc => hkF b z hz hzq c (hkV b z hz hzq c hc))
        none none trivial p' rfl rfl

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`, `free:`: the heap path (`EVP_AEAD_CTX_free`)

```
1002274 bl   EVP_AEAD_CTX_free
1002278 b    0x10023dc
```

Also the facts both paths share about the state `T` entering a call from the token's entry
(`CallInv p s T (tagR p)`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem sub_trans' {S T U : Secrets} (h1 : S.Sub T) (h2 : T.Sub U) : S.Sub U :=
  ⟨fun i h => h2.1 i (h1.1 i h), fun i h => h2.2.1 i (h1.2.1 i h), fun i h => h2.2.2.1 i (h1.2.2.1 i h),
    fun h => h2.2.2.2.1 (h1.2.2.2.1 h), fun a h => h2.2.2.2.2 a (h1.2.2.2.2 a h)⟩

theorem sub_minus' {S T : Secrets} (h : S.Sub T) (M : BitVec 64 → Prop) :
    (S.minusMem M).Sub (T.minusMem M) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => ⟨h.2.2.2.2 a ha.1, ha.2⟩⟩

/-- The size prefix of a context's block is not secret. -/
theorem prefix_not_sec {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) {a : BitVec 64} (ha : InRange (y.q - 8#64) 8 a) :
    ¬ (drvSec p false).mem a := by
  have hd' := hd
  obtain ⟨-, -, dH, -, dB, -⟩ := hd'
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hb := (hl.2 _ hyL).1
  have hin : InRange (ctxBlock y).1 (ctxBlock y).2 a := by
    unfold InRange at ha ⊢; simp only [ctxBlock] at hb ⊢; omega
  rintro (⟨x, hx, hc⟩ | hs)
  · have hxL := (dB.2.2.2.2.1 x hx).1
    by_cases hxy : ctxBlock x = ctxBlock y
    · exact ctxBlock_pre hb ha (ctxBlock_inj hxy ▸ hc)
    · exact live_disj hl.1 hxL hyL hxy a (ctxObj_block (hl.2 _ hxL).1 hc).1 hin
  · exact ((hl.2 _ hyL).2 a hin).2.1
      (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inr hs)).1

/-- `argc` in `main`'s frame at a state entering a call. -/
theorem argc_T {s T : Bool → State} (he : TokEntry H E C env p s) (hT : CallInv p s T (tagR p)) (b : Bool) :
    readLe (T b).mem (p.sp + 0x78#64) 8 = p.args.length + 1 := by
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
  refine readLe_congr fun j hj => ?_
  have hmf : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  refine (hT.fr b _ ?_).2.2
  rintro (h | h | h)
  · exact mainFrame_not_scratch hmf h
  · unfold slot InRange at h; simp only [mainFrameSize] at h48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
  · unfold InRange at h; simp only [mainFrameSize] at h48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- The token's frame from its entry to a state entering a call. -/
theorem drvFrame_T {s T : Bool → State} (he : TokEntry H E C env p s) (hT : CallInv p s T (tagR p))
    (b : Bool) : DrvFrame env p (s b) (T b) := by
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have ho := hT.os b
  refine ⟨memFrame_mono (hT.fr b) (fun a ha => ?_), hT.tp b, by rw [ho], by rw [ho], by rw [ho],
    fun fd _ _ => by rw [ho], by rw [ho], by rw [ho], by rw [ho], by rw [ho]⟩
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (tagR_locals h48 h))))

/-- The DrvMem at a state entering a call. -/
theorem drvMem_T {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s T : Bool → State}
    (he : TokEntry H E C env p s) (hT : CallInv p s T (tagR p)) (b : Bool) : DrvMem H E env p (T b) := by
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  exact drvMem_of_frame hH hE (hd b) (hT.good b).2.1 ((hT.sp b).trans (hd b).2.1.symm) (hT.pv b)
    (fun a ha => (hT.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2)
    (hT.os b) (hT.tp b)

/-- The contexts from the token's entry to a state entering a call. -/
theorem kept_T {prog : Program} (hH : HeapOk_v2 prog H) (hC : CtxOk prog H E C) {s T : Bool → State}
    (he : TokEntry H E C env p s) (hT : CallInv p s T (tagR p)) (b : Bool) :
    ∀ z ∈ p.ctxs, ∀ c, C env z.q c (s b) → C env z.q c (T b) := by
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hRm : ∀ a, tagR p a → MainFrame p a := fun a h => locals_frame h48 (tagR_locals h48 h)
  intro z hz c hc
  refine hC.frame env z.q c (s b) (T b) hc fun a ha => ⟨(hT.pv b a).1, (hT.pv b a).2, ?_⟩
  have hn := ctxObj_not_main hH (hd b) hz ha
  exact (hT.fr b a (fun h => hn (h.elim Or.inr (fun h' => Or.inl (hRm a h'))))).2.2

/-- The released block's index. -/
theorem ctx_idx {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) : ∃ idx : Nat, p.L[idx]? = some (ctxBlock y) := by
  obtain ⟨-, hbL, -⟩ := slot_obj hH hd hy
  obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hbL
  exact ⟨idx, by rw [List.getElem?_eq_getElem hlt, heq]⟩

/-- **`free:`, heap path**, from `bl EVP_AEAD_CTX_free` (entered at `T`). -/
theorem free_heap {k : State → State}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {T : Bool → State} (hT : CallInv p s T (tagR p)) (hpcT : ∀ b, (T b).pc = ctxFreeAddr)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (h0 : ∀ b, (T b).regs.read 0#5 = y.q)
    (h30 : ∀ b, (T b).regs.read 30#5 = 0x1002278#64)
    (h19 : ∀ b, (T b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (T b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.free v)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R :=
    let h := he.2.2.2.2.1 false; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hdT : ∀ b, DrvMem H E env p (T b) := drvMem_T hH hE he hT
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hbyT : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hT.fr b a (fun h => ha (h.elim Or.inr
      (fun h' => Or.inl (locals_frame h48 (tagR_locals h48 h')))))).2.2
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  obtain ⟨idx, hidx⟩ := ctx_idx hH (hd false) hy'
  let pp : ApiArgs := { apiOf p 1 y with idx := idx }
  have hppF : ApiFrom p 1 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let p' := freeArgs p idx v
  refine New.xcall (hC.free env) pp htl (New.xi_of_callInv hT) hpcT
    (fun b => by rw [hT.sp b]; exact hal) 0x1002278#64 h30 (by decide) (by decide) (fun b => ?_) ?_ ?_
  · -- the precondition
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT.pv b) (hbyT b) hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := ctxOnlyShape pp) (hdT b) hcr hppF rfl rfl rfl
      (by simp [ctxOnlyShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [ctxOnlyShape])⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hidx, (hdT b).2.2.2.2.2.1 y hy'⟩, hbO, fun a ha => prefix_not_sec hH (hdT b) hy' ha,
      c, hc1, hc2, hc3, hc4⟩
    · simp only [ctxOnlyShape, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      exact h0 b
    all_goals (try simp [ctxOnlyShape, Shape.all])
  · show LowEq (secA p 1) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 1) (fun i hi => ?_) hT.low
    have e : i = 0#5 := by
      apply BitVec.eq_of_toNat_eq; show i.toNat = 0; omega
    rw [e, h0, h0]
  intro U _ hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1
  have hsub : ((apiSecOut pp (ctxOnlyShape pp) (fun _ => False) (T false)).minusMem
      (InRange (pp.q - 8#64) (ctxSize + 8))).Sub (drvSec p' false) := by
    have h1 := apiSecOut_sub (hT.sp false) hppF hy' rfl (sh := ctxOnlyShape pp)
      (fun x hx => by simp [ctxOnlyShape] at hx) (p' := p) rfl rfl rfl
    exact sub_trans' (sub_minus' h1 _) (secFree_sub hy idx hb48)
  have hXU : New.XI (drvSec p' false) U :=
    ⟨fun b => ⟨code_of_loaded (hilU b), (hab b).1,
      by rw [(hpost b).2.1]; exact (hT.good b).2.2⟩, hilU,
      fun b => envOk_of_kept (hT.envok b) (hpost b).1, lowEq_mono hsub hlowU⟩
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x1278) := fun b => by
    rw [(hab b).2.1]; exact h30 b
  -- b 0x10023dc
  refine New.xstepR' htl 0x1278 (.b 0x164#64) (fun b => (U b).regs) 0x10023dc#64
    (by decide) (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) ⟨by decide, by decide⟩ hXU
    hpcU
    (fun b => by
      rw [Q786.exec_b, hpcU b,
        show BitVec.ofNat 64 (0x1001000 + 0x1278) + 0x164#64 = 0x10023dc#64 by decide])
    (fun i hi => hXU.low.1 i hi) ?_
  intro hXZ
  exact free_tail hH hE hC he v y hy hparse p.L p.b p.n p.t p.O p.Q idx hidx (V := T) hdT
    (drvFrame_T he hT) (fun b => (hT.good b).2.2.trans (hda b).2.1.symm)
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    (fun b z hz _ c hc => kept_T hH hC he hT b z hz c hc) hslot (argc_T he hT) h19 hcs
    (U := U) (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hXZ

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`, `free:`: the non-heap path (`EVP_AEAD_CTX_cleanup`, `OPENSSL_free`)

```
10023d0 bl   EVP_AEAD_CTX_cleanup
10023d4 ldr  x0, [x19]
10023d8 bl   OPENSSL_free
```
`xcall_free'` is `Q804.New.xcall_free` (`NewFree.lean`), copied.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

section
variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `OPENSSL_free` arguments. -/
def fArgs' (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := New.pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

/-- `OPENSSL_free(u)` under `XI`, of the block at index `idx` (`(u - 8, req + 8)`, prefix public). -/
theorem xcall_free' {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo u : BitVec 64)
    (hX : New.XI S T) (hcl : New.AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslFreeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslFreeAddr)
    (hne : r ≠ osslFreeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = u)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hblk : blockAt L idx = some (u - 8#64, req + 8))
    (hpre : ∀ b, readLe (T b).mem (u - 8#64) 8 = req)
    (hprs : ∀ a, OsslPrefix u a → ¬ S.mem a)
    (h : ∀ U : Bool → State, New.XI (S.minusMem (InRange (u - 8#64) (req + 8))) U →
      (∀ b, HeapCallPost env L lo (InRange (u - 8#64) (req + 8)) (InRange (u - 8#64) (req + 8))
          (T b) (U b) ∧
        HInv env (L.eraseIdx idx) R (bb + freePhysRefund (req + 8)) (nn + mapCountCost (req + 8))
          (tt + mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := fArgs' S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    New.lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine New.xcall (hO.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, fun a ha hs => hhs a ha hs, hstk b⟩, ⟨?_, ?_⟩, fun a ha hs => hprs a (by rw [← h0 b]; exact ha) hs⟩
    · obtain ⟨s1, s2, s3⟩ := hstk b
      exact ⟨by simp only [pp, fArgs', osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
    · show blockAt L idx = some ((T b).regs.read 0#5 - 8#64, req + 8); rw [h0 b]; exact hblk
    · show readLe (T b).mem ((T b).regs.read 0#5 - 8#64) 8 = req; rw [h0 b]; exact hpre b
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := New.heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e, -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hsub' : ((heapSecOut pp (T false)).minusMem
      (fun a => ∃ e, blockAt pp.L pp.idx = some e ∧ InRange e.1 e.2 a)).Sub
      (S.minusMem (InRange (u - 8#64) (req + 8))) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := hsub
    refine ⟨s1, s2, s3, s4, fun a ha => ⟨s5 a ha.1, fun hk => ha.2 ⟨_, hblk, hk⟩⟩⟩
  have hX' : New.XI (S.minusMem (InRange (u - 8#64) (req + 8))) U :=
    ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hpost b).2.1]; exact (hX.good b).2.2⟩, hil,
      fun b => envOk_of_kept (hX.envok b) (hpost b).1, lowEq_mono hsub' hlowU⟩
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e, he, hp, hi⟩ := (hpost b).2.2
  have : e = (u - 8#64, req + 8) := by
    have := hblk.symm.trans he
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩


end

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem drvFrame_congr {s₀ s s' : State} (h : DrvFrame env p s₀ s) (hm : s'.mem = s.mem)
    (htp : s'.tpidrEl0 = s.tpidrEl0) (hos : s'.os = s.os) : DrvFrame env p s₀ s' := by
  unfold DrvFrame MemFrame at *; rw [hm, htp, hos]; exact h

theorem errStatic_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, mallocCtxAddr, mallocLockAddr,
    mallocReplacedAddr, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

/-- **`free:`, non-heap path**, from `bl EVP_AEAD_CTX_cleanup` (entered at `T`). -/
theorem free_cln {k : State → State}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {T : Bool → State} (hT : CallInv p s T (tagR p)) (hpcT : ∀ b, (T b).pc = ctxCleanupAddr)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y))
    (h0 : ∀ b, (T b).regs.read 0#5 = y.q)
    (h30 : ∀ b, (T b).regs.read 30#5 = 0x10023d4#64)
    (h19 : ∀ b, (T b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (T b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.free v)) :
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
  have hdT : ∀ b, DrvMem H E env p (T b) := drvMem_T hH hE he hT
  have hbyT : ∀ b a, ¬ (MainFrame p a ∨ DrvScratch p a) → (T b).mem.read8 a = (s b).mem.read8 a :=
    fun b a ha => (hT.fr b a (fun h => ha (h.elim Or.inr
      (fun h' => Or.inl (locals_frame h48 (tagR_locals h48 h')))))).2.2
  have hy' : y ∈ p.ctxs := mem_ctxs (List.mem_of_getElem? hy)
  obtain ⟨hq0, hbL, hbO, hb48, hobj⟩ := slot_obj hH (hd false) hy'
  obtain ⟨idx, hidx⟩ := ctx_idx hH (hd false) hy'
  let pp : ApiArgs := apiOf p 1 y
  have hppF : ApiFrom p 1 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine treach_call (hC.cleanup env) pp hpcT (fun b => (hT.good b).2.1) hT.il
    (fun b hc => ?_) (fun b => ⟨hT.envok b, (hT.good b).2.2, ?_, ?_, ?_⟩) ?_
    (fun b => by have := hst b; rwa [← hT.sp b] at this) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · have e : (T b).regs.read 30 = 0x10023d4#64 := h30 b
      rw [hpcT b, e] at hc; exact absurd hc (by decide)
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
  · show (T b).sp.toNat % 16 = 0
    rw [hT.sp b]; exact hal
  · have e : (T b).regs.read 30 = 0x10023d4#64 := h30 b
    rw [e]; decide
  · -- the precondition
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT.pv b) (hbyT b) hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := ctxOnlyShape pp) (hdT b) hcr hppF rfl rfl rfl
      (by simp [ctxOnlyShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [ctxOnlyShape])⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hq0, ctxBlock y, hbL, hbO, fun a h => (hobj a h).1⟩, c, hc1, hc2, hc3, hc4⟩
    · simp only [ctxOnlyShape, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      exact h0 b
    all_goals (try simp [ctxOnlyShape, Shape.all])
  · show LowEq (secA p 1) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 1) (fun i hi => ?_) hT.low
    have e : i = 0#5 := by
      apply BitVec.eq_of_toNat_eq; show i.toNat = 0; omega
    rw [e, h0, h0]
  intro w U _ hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1
  have hF := fun b => apiPost_gen hH hE hC (hdT b) hcr (hT.fr b)
    (fun a ha => tagR_locals h48 ha) (hT.os b) (hT.tp b) hppF hy' rfl (sh := ctxOnlyShape pp) rfl
    (fun x hx => by simp [ctxOnlyShape] at hx) (hpost b).1 (hpost b).2.2
  let p1 : DrvArgs := errNext p w.1 w.2
  have hDU : ∀ b, DrvMem H E env p1 (U b) := fun b => (hF b).2.2.2.2.1
  have hgU : Good U := fun b => ⟨code_of_loaded (hilU b), (hab b).1,
    by rw [(hpost b).2.1]; exact (hT.good b).2.2⟩
  have hsub : (apiSecOut pp (ctxOnlyShape pp) (fun _ => False) (T false)).Sub (drvSec p1 false) :=
    apiSecOut_sub (hT.sp false) hppF hy' rfl (sh := ctxOnlyShape pp)
      (fun x hx => by simp [ctxOnlyShape] at hx) (p' := p1) rfl rfl rfl
  have lowU : LowEq (drvSec p1 false) (U false) (U true) := lowEq_mono hsub hlowU
  have hCU : CallInv p1 U U (fun _ => False) :=
    ⟨hgU, hilU, fun b => (hDU b).2.1, fun b => (hDU b).2.2.2.2.2.2.2.1, fun b => memFrame_refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, lowU⟩
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x13d4) := fun b => by
    rw [(hab b).2.1]; exact h30 b
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i :=
    fun b i h1 h2 => (hab b).2.2.2.1 i h1 h2
  have hy1 : p1.slots[v]? = some (some y) := hy
  have hy1' : y ∈ p1.ctxs := hy'
  -- ldr x0, [x19]
  refine cldr htl 0x13d4 .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64)
    (p.tab + BitVec.ofNat 64 (16 * v)) y.q rfl (by decide) (by decide) rfl (by decide) (by decide) hCU
    hpcU (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [csU b 19#5 (by decide) (by decide), h19 b, BitVec.add_zero])
    (fun b => (slot_q hH (hDU b) hy1).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (slot_q hH (hDU b) hy1).1) ?_
  intro h1
  -- bl OPENSSL_free
  refine bl_step htl 0x13d8 0x3dc0#64 osslFreeAddr rfl (by decide) (by decide) (by decide)
    (by decide) h1.good (fun _ => rfl) ?_
  have hV := callInv_bl h1 (BitVec.ofNat 64 (0x1001000 + 0x13d8 + 4)) osslFreeAddr
  let V : Bool → State := fun b => blS (BitVec.ofNat 64 (0x1001000 + 0x13d8 + 4)) osslFreeAddr
    { U b with regs := (U b).regs.write 0#5 y.q, pc := BitVec.ofNat 64 (0x1001000 + (0x13d4 + 4)) }
  show TReach k _ V _
  have hDV : ∀ b, DrvMem H E env p1 (V b) := fun b =>
    drvMem_of_frame hH hE (hDU b) (hgU b).2.1 rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl
  have hrV : ∀ b (i : BitVec 5), i ≠ 0#5 → i ≠ 30#5 → (V b).regs.read i = (U b).regs.read i :=
    fun b i n0 n30 => by
      show (((U b).regs.write 0#5 y.q).write 30#5 _).read i = _
      rw [rwn _ _ n30, rwn _ _ n0]
  have hspV : ∀ b, (V b).sp = p.sp := fun b => (hDV b).2.1
  have hidx1 : p1.L[idx]? = some (ctxBlock y) := by
    show (p.L ++ w.1)[idx]? = _
    have hlt : idx < p.L.length := by
      rcases Nat.lt_or_ge idx p.L.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hidx; cases hidx
    rw [List.getElem?_append_left hlt]; exact hidx
  have hregV := fun b => (hDV b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlV := fun b => hH.live env p1.L p1.R p1.b p1.n p1.t (V b) (hDV b).2.2.1
  refine xcall_free' hO htl env p1.L p.R p1.b p1.n p1.t ctxSize idx p.stackLo y.q
    (New.xi_of_callInv hV) (New.afterClosed_drvSec p1) (fun _ => rfl)
    (fun b => by rw [hspV b]; exact hal) (BitVec.ofNat 64 (0x1001000 + 0x13d8 + 4))
    (fun b => by show (((U b).regs.write 0#5 y.q).write 30#5 _).read 30#5 = _; rw [rws])
    (by decide) (by decide)
    (fun b => by
      show (((U b).regs.write 0#5 y.q).write 30#5 _).read 0#5 = _; rw [rwn _ _ (by decide), rws])
    (fun b => (hDV b).2.2.1) (fun a ha => ?_) (fun b => ?_) (fun b a ha => ?_) (fun a ha => ?_)
    (fun b => (hDV b).2.2.2.2.2.2.1) (fun a ha hs => ?_) hidx1
    (fun b => (hDV b).2.2.2.2.2.1 y hy1') (fun a ha => prefix_not_sec hH (hDV false) hy1' ha) ?_
  · -- secrets in live blocks or `others`
    rcases ha with ⟨x, hx, hc⟩ | hs
    · exact Or.inl (ctxObj_live hH (hDV false) hx hc).1
    · exact Or.inr (hregV false a (Or.inr hs)).1
  · obtain ⟨s1, s2, s3, -⟩ := stack_facts (hDV b)
    have s2' : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat := s2
    have s3' : p.sp.toNat ≤ 2 ^ 48 := s3
    refine ⟨?_, ?_, fun a ha => s1 a ?_⟩
    · rw [hspV b]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at s2' ⊢; omega
    · rw [hspV b]; exact s3'
    · show stackBelow p.stackLo p.sp a; rw [← hspV b]; exact ha
  · exact (hregV b a (Or.inr (by show stackBelow p.stackLo p.sp a; rw [← hspV b]; exact ha))).1
  · exact Or.inr (by show stackBelow p.stackLo p.sp a; rw [← hspV false]; exact ha)
  · rcases hs with ⟨x, hx, hc⟩ | hs
    · exact ((hlV false).2 _ ((hDV false).2.2.2.2.1.2.2.2.2.1 x hx).1).2 a
        (ctxObj_block ((hlV false).2 _ ((hDV false).2.2.2.2.1.2.2.2.2.1 x hx).1).1 hc).1 |>.2.2
        (hooks_image ha)
    · exact env.others_offImage a (hregV false a (Or.inr hs)).1 (hooks_image ha)
  -- after `OPENSSL_free`
  intro U2 hX2 hpost2 hk2
  have fp := fun b a => freeFp_facts (a := a) hH (hDV b) hy1'
  have hE2 : ∀ b, E env p1.O p1.Q (U2 b) := fun b => by
    refine hE.frame env p1.O p1.Q (V b) (U2 b) (hDV b).2.2.2.1 ⟨fun a ha => (hpost2 b).1.2.1 a ?_,
      (hk2 b).1.1⟩
    rcases ha with ha | ⟨e, heO, hea⟩
    · have himg := errStatic_image ha
      obtain ⟨nh, ne⟩ := errStatic_facts ha
      rintro (h | h | h | h | h)
      · exact h.2.2 himg
      · exact nh h
      · exact env.others_offImage a (hregV b a (Or.inr (by
          show stackBelow p.stackLo p.sp a; rw [← hspV b]; exact h))).1 himg
      · exact ne h
      · exact ((hlV b).2 _ ((hDV b).2.2.2.2.1.2.2.2.2.1 y hy1').1).2 a h |>.2.2 himg
    · have heL : e ∈ p1.L := (hDV b).2.2.2.2.1.2.2.1 e heO
      refine (fp b a).2.2.1 ⟨e, heL, hea⟩ (fun hb => ?_)
      have hyL := ((hDV b).2.2.2.2.1.2.2.2.2.1 y hy1')
      exact live_disj (hlV b).1 heL hyL.1 (fun h' => hyL.2 (h' ▸ heO)) a hea hb
  have hpc2 : ∀ b, (U2 b).pc = 0x10023dc#64 := fun b => by
    rw [(hpost2 b).1.1.2.1]; show ((_ : RegFile).write 30#5 _).read 30#5 = _; rw [rws]
  have hZ : (fun b => { U2 b with pc := 0x10023dc#64 }) = U2 := funext fun b => by
    rw [← hpc2 b]
  have hX2' : New.XI (drvSec (freeArgs p1 idx v) false) (fun b => { U2 b with pc := 0x10023dc#64 }) := by
    rw [hZ]; exact New.xi_mono hX2 (secFree_sub (p := p1) hy1 idx hb48)
  have h19V : ∀ b, (V b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v) := by
    intro b
    rw [hrV b 19#5 (by decide) (by decide), csU b 19#5 (by decide) (by decide)]
    exact h19 b
  have hcsV : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (V b).regs.read i = (s b).regs.read i := by
    intro b i a1 a2 a27
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
    rw [hrV b i n0 n30, csU b i (by omega) a2]
    exact hcs b i a1 a2 a27
  have ht := free_tail hH hE hC he v y hy hparse p1.L p1.b p1.n p1.t p1.O p1.Q idx hidx1 (V := V) hDV
    (fun b => drvFrame_congr (hF b).1 rfl rfl rfl) (fun b => (hpost b).2.1.trans ((hT.good b).2.2.trans (hda b).2.1.symm))
    ⟨(hF false).2.1, (hF false).2.2.1, (hF false).2.2.2.1⟩
    (fun b z hz hzq c hc => hC.frame env z.q c (U b) (V b)
      ((hF b).2.2.2.2.2.1 z hz hzq c (kept_T hH hC he hT b z hz c hc)) (fun _ _ => ⟨rfl, rfl, rfl⟩))
    (fun b => ?_) (fun b => ?_) h19V hcsV
    (U := U2) (fun b => ⟨(hpost2 b).1, (hpost2 b).2, hE2 b⟩) hk2 hX2'
  · rw [hZ] at ht; exact ht
  · -- the slot word
    have hUT : ∀ a, MainFrame p a → (U b).mem.read8 a = (T b).mem.read8 a := fun a hm =>
      apiFp_main hH (hdT b) (pp := pp) rfl rfl rfl (fun a h => (hobj a h).2)
        (hpost b).2.2.1.2.1 hm (by simp [ctxOnlyShape])
    show (U b).mem.read64 _ = _
    rw [← hslot b]
    refine read64_congr (P := fun a => MainFrame p a) hUT _ (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · have hUT : ∀ a, MainFrame p a → (U b).mem.read8 a = (T b).mem.read8 a := fun a hm =>
      apiFp_main hH (hdT b) (pp := pp) rfl rfl rfl (fun a h => (hobj a h).2)
        (hpost b).2.2.1.2.1 hm (by simp [ctxOnlyShape])
    show readLe (U b).mem _ 8 = _
    rw [← argc_T he hT b]
    refine readLe_congr fun j hj => hUT _ ?_
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `free:` branch (`0x1002268`)

```
1002268 ldrb w8, [x19, #8]          ; heap
100226c ldr  x0, [x19]              ; the slot's context
1002270 cbz  w8, 0x10023d0
1002274 bl   EVP_AEAD_CTX_free      ; heap: `free_heap` (SlotopFreeH)
10023d0 bl   EVP_AEAD_CTX_cleanup   ; not heap: `free_cln` (SlotopFreeC)
```
Both end in `free_tail` (SlotopFreeT).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- **`free:`** from `0x1002268` (slot `v` live, its entry's address in `x19`). -/
theorem free_br {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {W : Bool → State} (hW : CallInv p s W (tagR p))
    (hpc : ∀ b, (W b).pc = 0x1002268#64)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) 
    (h19 : ∀ b, (W b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.free v)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hW' : CallInv p s W (tagR p) := hW
  have hdW : ∀ b, DrvMem H E env p (W b) := drvMem_T hH hE he hW
  have hvl : v < p.slots.length := slot_lt hy
  let A : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * v)
  let hb : BitVec 8 := if y.heap then 1#8 else 0#8
  have hent : ∀ b, SlotEntryAt (W b).mem p.tab v (some y) := fun b => by
    have e := (hdW b).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hvl
    have e1 : p.slots[v]'hvl = some y := by
      rw [List.getElem?_eq_getElem hvl] at hy; exact Option.some.inj hy
    rw [e1] at e; exact e
  have ea8 : A + 8#64 = p.tab + BitVec.ofNat 64 (16 * v + 8) := by
    show p.tab + BitVec.ofNat 64 (16 * v) + 8#64 = _
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hrd8 : ∀ b, (W b).mem.canRead (A + 8#64) 1 = true := fun b => by
    obtain ⟨-, -, tb48, tvc, tlive⟩ := tab_facts hH (hdW b) hvl
    refine canRead_rw fun i hi => ?_
    have : i = 0 := by omega
    subst this
    rw [BitVec.add_zero, ea8]
    exact (tlive _ (inRange_off _ _ _ (by omega) (by omega))).1
  -- ldrb w8, [x19, #8]
  refine cldr htl 0x1268 .W32 .B8 8#5 (.Offset (.gpr 19#5) 8#64) (A + 8#64) (zb8 hb) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hW (fun b => by rw [hpc b]; try decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h19 b])
    hrd8 (fun b => by simp only [ldVal, Mem.readSized]; rw [ea8, (hent b).2.1]; try exact zx_ldb hb) ?_
  intro h1
  -- ldr x0, [x19]
  refine cldr htl 0x126c .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64) A y.q rfl
    (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (((W b).regs.write 8#5 (zb8 hb)).read 19#5 + 0#64, none) = _
      rw [rwn _ _ (by decide), h19 b, BitVec.add_zero])
    (fun b => (slot_q hH (hdW b) hy).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (slot_q hH (hdW b) hy).1) ?_
  intro h2
  let R2 : Bool → RegFile := fun b => ((W b).regs.write 8#5 (zb8 hb)).write 0#5 y.q
  have pR2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i :=
    fun i hi => h2.low.1 i (by simpa [drvSec] using hi)
  have e8 : ∀ b, (R2 b).read 8#5 = zb8 hb := fun b => by
    simp only [R2]; rw [rwn _ _ (by decide), rws]
  have e0 : ∀ b, (R2 b).read 0#5 = y.q := fun b => by simp only [R2]; rw [rws]
  have e19 : ∀ b, (R2 b).read 19#5 = A := fun b => by
    simp only [R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h19 b
  have ecs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (R2 b).read i = (s b).regs.read i := fun b i a1 a2 a27 => by
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
    simp only [R2]; rw [rwn _ _ n0, rwn _ _ n8]; exact hcs b i a1 a2 a27
  -- cbz w8, 0x10023d0
  cases hh : y.heap
  · -- not heap: to `EVP_AEAD_CTX_cleanup`
    have hb0 : hb = 0#8 := by simp only [hb, hh]; rfl
    refine cstep htl 0x1270 (.cbz .W32 false (.gpr 8#5) 0x160#64) R2 0x10023d0#64
      (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide)
      h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ _ (e8 b) rfl, b_z32, decide_eq_true hb0]
        simp only [if_true]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x126c + 4)) + 0x160#64 = 0x10023d0#64 by decide]) pR2 ?_
    intro h3
    refine bl_step htl 0x13d0 0x2f70#64 ctxCleanupAddr rfl (by decide) (by decide) (by decide)
      (by decide) h3.good (fun _ => rfl) ?_
    have hT := callInv_bl h3 (BitVec.ofNat 64 (0x1001000 + 0x13d0 + 4)) ctxCleanupAddr
    refine free_cln hH hE hO hC he hT (fun _ => rfl) v y hy
      (fun b => by simp only [blS]; rw [rwn _ _ (by decide)]; exact e0 b)
      (fun b => by simp only [blS]; rw [rws])
      (fun b => by simp only [blS]; rw [rwn _ _ (by decide)]; exact e19 b)
      (fun b i a1 a2 a27 => by
        have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
        simp only [blS]; rw [rwn _ _ n30]; exact ecs b i a1 a2 a27)
      hslot hparse
  · -- heap: to `EVP_AEAD_CTX_free`
    have hb1 : hb = 1#8 := by simp only [hb, hh]; rfl
    refine cstep htl 0x1270 (.cbz .W32 false (.gpr 8#5) 0x160#64) R2
      (BitVec.ofNat 64 (0x1001000 + 0x1274))
      (fun b => (W b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide)
      h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, w32_zero _ _ _ (e8 b) rfl, b_z32,
          decide_eq_false (show hb ≠ 0#8 by rw [hb1]; decide)]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x126c + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x1274)
          by decide]) pR2 ?_
    intro h3
    refine bl_step htl 0x1274 0x3090#64 ctxFreeAddr rfl (by decide) (by decide) (by decide)
      (by decide) h3.good (fun _ => rfl) ?_
    have hT := callInv_bl h3 (BitVec.ofNat 64 (0x1001000 + 0x1274 + 4)) ctxFreeAddr
    refine free_heap hH hE hC he hT (fun _ => rfl) v y hy
      (fun b => by simp only [blS]; rw [rwn _ _ (by decide)]; exact e0 b)
      (fun b => by simp only [blS]; rw [rws])
      (fun b => by simp only [blS]; rw [rwn _ _ (by decide)]; exact e19 b)
      (fun b i a1 a2 a27 => by
        have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
        simp only [blS]; rw [rwn _ _ n30]; exact ecs b i a1 a2 a27)
      hslot hparse

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `getiv:` branch (`0x10022b0`)

```
10022b0 stp  xzr, xzr, [x29, #-16]  ; the two cells sp + 0x90, sp + 0x98
10022b4 sub  x1, x29, #8
10022b8 sub  x2, x29, #0x10
10022bc ldr  x0, [x19]              ; the slot's context
10022c0 mov  x23, x25
10022c4 bl   EVP_AEAD_CTX_get_iv
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_stpz (s : State) (off ea : BitVec 64) (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) off)) s
      = { s with mem := (s.mem.write64 ea 0#64).write64 (ea + 8#64) 0#64, pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

theorem eff_stpz (s s' : State) (off ea : BitVec 64) (hdit : s.dit = true)
    (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

theorem sp_a0_sub10 (x : BitVec 64) : x + 0xa0#64 - (0x10#12).zeroExtend 64 = x + 0x90#64 := by
  rw [show (0x10#12).zeroExtend 64 = (0x10#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `bl EVP_AEAD_CTX_get_iv(ctx, sp + 0x98, sp + 0x90)` (entered at `T`) and the rest. -/
theorem getiv_call {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {T : Bool → State} (hT : CallInv p s T (tagR p)) (hpcT : ∀ b, (T b).pc = ctxGetIvAddr)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) (hz : y.zeroed = false)
    (h0 : ∀ b, (T b).regs.read 0#5 = y.q) (h1 : ∀ b, (T b).regs.read 1#5 = p.sp + 0x98#64)
    (h2 : ∀ b, (T b).regs.read 2#5 = p.sp + 0x90#64)
    (h30 : ∀ b, (T b).regs.read 30#5 = 0x10022c8#64)
    (h23 : ∀ b, (T b).regs.read 23#5 = (s b).regs.read 25#5)
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 27#5 →
      (T b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.getiv v)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hst := mainStop_of_tokLike htl p.sp
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (hd false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have t90 := sp_toNat h48 0x90 (by decide)
  have t98 := sp_toNat h48 0x98 (by decide)
  have t70 := sp_toNat h48 0x70 (by decide)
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
  -- the two cells lie in `sp + 0x90 … sp + 0xa0`
  have hcells : ∀ x ∈ (getIvShape { apiOf p 3 y with cell := p.sp + 0x98#64, cell2 := p.sp + 0x90#64 }).outs ++
      (getIvShape { apiOf p 3 y with cell := p.sp + 0x98#64, cell2 := p.sp + 0x90#64 }).cells.map cellBuf,
      ∀ a, InBuf x a → InRange (p.sp + 0x90#64) 0x10 a := by
    intro x hx a ha
    simp [getIvShape] at hx
    unfold InRange; rw [t90]
    rcases hx with rfl | rfl
    · unfold InBuf cellBuf InRange at ha; simp only at ha; rw [t98] at ha; omega
    · unfold InBuf cellBuf InRange at ha; simp only at ha; rw [t90] at ha; omega
  have hcR : ∀ a, InRange (p.sp + 0x90#64) 0x10 a → tagR p a := fun a ha => Or.inr (by
    unfold InRange at ha ⊢; rw [t90] at ha; rw [sp_toNat h48 0x80 (by decide)]; omega)
  let pp : ApiArgs := { apiOf p 3 y with cell := p.sp + 0x98#64, cell2 := p.sp + 0x90#64 }
  have hppF : ApiFrom p 3 pp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine treach_call (hC.getIv env) pp hpcT (fun b => (hT.good b).2.1) hT.il
    (fun b hc => ?_) (fun b => ⟨hT.envok b, (hT.good b).2.2, ?_, ?_, ?_⟩) ?_
    (fun b => by have := hst b; rwa [← hT.sp b] at this) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · have e : (T b).regs.read 30 = 0x10022c8#64 := h30 b
      rw [hpcT b, e] at hc; exact absurd hc (by decide)
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
      · exact absurd (hc.symm.trans (hT.good b).2.1) (fun h => by cases h)
  · show (T b).sp.toNat % 16 = 0
    rw [hT.sp b]; exact hal
  · have e : (T b).regs.read 30 = 0x10022c8#64 := h30 b
    rw [e]; decide
  · -- the precondition
    have hdT : DrvMem H E env p (T b) := hdW b
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hdW b
    have hcell : ∀ a, InRange (p.sp + 0x90#64) 0x10 a → MainFrame p a ∧ ¬ DrvScratch p a := by
      intro a ha
      have hm : MainFrame p a := hRm a (hcR a ha)
      exact ⟨hm, mainFrame_not_scratch hm⟩
    have hnobj : ∀ a, MainFrame p a → ∀ x ∈ p.ctxs, ¬ CtxObj x.q a := fun a hm x hx hc =>
      ((slot_obj hH (hd false) hx).2.2.2.2 a hc).2 (hreg a (Or.inl hm)).1
    have hc' : ∀ x ∈ (getIvShape pp).all, ∀ a, InBuf x a → InRange (p.sp + 0x90#64) 0x10 a := by
      intro x hx a ha
      exact hcells x (by simpa [Shape.all, getIvShape] using hx) a ha
    obtain ⟨st, hst0, -⟩ := (he.2.2.2.2.1 b).2.2.2.2.2.2
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
      drvRep_slot (drvRep_frame hH hC (hd b) (hT.pv b) (hbyW b) hst0) hy
    refine ⟨apiPre_of hH (s := T b) (sh := getIvShape pp) hdT hcr hppF rfl rfl rfl
      (by simp [getIvShape]) (by decide) ⟨fun i hi _ _ => ?_,
      fun j hj => absurd hj (by simp [getIvShape]; omega)⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      ⟨hq0, ctxBlock y, hbL, hbO, fun a h => (hobj a h).1⟩, hz,
      c, hc1, hc2, hc3, hc4⟩
    · simp only [getIvShape, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
    · intro x hx; simp [getIvShape, Shape.all, cellBuf, pp] at hx
      rcases hx with rfl | rfl
      · show (p.sp + 0x98#64).toNat + 8 ≤ 2 ^ 48
        simp only [mainFrameSize] at h48; rw [t98]; omega
      · show (p.sp + 0x90#64).toNat + 8 ≤ 2 ^ 48
        simp only [mainFrameSize] at h48; rw [t90]; omega
    · intro x hx; simp [getIvShape] at hx
    · intro x hx a ha
      exact (hreg a (Or.inl (hcell a (hcells x hx a ha)).1)).2
    · intro x hx a ha
      have h := hcell a (hc' x hx a ha)
      refine ⟨Or.inr (hreg a (Or.inl h.1)).1, fun h' => h.2 ?_, hnobj a h.1 y hy'⟩
      unfold DrvScratch; rw [← hT.sp b]; exact h'
    · simp [getIvShape]
    · intro j hj; simp [getIvShape] at hj
    · intro o ho; simp [getIvShape] at ho
    · simp only [getIvShape, List.map_cons, List.map_nil]
      refine List.Pairwise.cons (fun x hx => ?_) (List.pairwise_singleton _ _)
      simp only [List.mem_singleton] at hx; subst hx
      intro a h1' h2'
      unfold InBuf cellBuf InRange at h1' h2'; simp only at h1' h2'
      rw [t98] at h1'; rw [t90] at h2'; omega
    · intro c hc x hx; simp [getIvShape] at hx
    · intro x hx a ha
      have h := hcell a (hcells x (by simp [getIvShape, pp] at hx ⊢; exact hx) a ha)
      rintro (⟨x, hx, hc⟩ | h')
      · exact hnobj a h.1 x hx hc
      · exact h.2 h'
  · show LowEq (secA p 3) _ _
    refine lowEq_pubRegs (fun i => i.toNat < 3) (fun i hi => ?_) hT.low
    have e : i = BitVec.ofNat 5 i.toNat := by simp
    generalize i.toNat = n at e hi
    subst e
    rcases n with _ | _ | _ | n
    · rw [show BitVec.ofNat 5 0 = 0#5 from rfl, h0, h0]
    · rw [show BitVec.ofNat 5 1 = 1#5 from rfl, h1, h1]
    · rw [show BitVec.ofNat 5 2 = 2#5 from rfl, h2, h2]
    · exact absurd hi (by omega)
  intro w U hcsU hilU hlowU hpost
  have hab := fun b => (hpost b).2.2.1.1.1
  have hF := fun b => apiPost_facts hH hE hC (hdW b) hcr (hT.fr b)
    (fun a ha => tagR_locals h48 ha) (hT.os b) (hT.tp b) hppF hy' rfl (sh := getIvShape pp) rfl
    (fun x hx a ha => hcR a (hcells x hx a ha))
    (hpost b).2.2.2.1 (hpost b).1 (hpost b).2.2.1
  let p1 : DrvArgs := errNext p w.1 w.2
  have hDU : ∀ b, DrvMem H E env p1 (U b) := fun b => (hF b).2.2.2.2.1
  have hgU : Good U := fun b => ⟨code_of_loaded (hilU b), (hab b).1,
    by rw [(hpost b).2.1]; exact (hT.good b).2.2⟩
  have lowU : LowEq (drvSec p1 false) (U false) (U true) :=
    lowEq_mono (apiSecOut_sub (hT.sp false) hppF hy' rfl
      (fun x hx => by simp [getIvShape] at hx) rfl rfl rfl) hlowU
  have hCU : CallInv p1 U U (fun _ => False) :=
    ⟨hgU, hilU, fun b => (hDU b).2.1, fun b => (hDU b).2.2.2.2.2.2.2.1, fun b => memFrame_refl _ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, lowU⟩
  have hnoC : ∀ a, InRange (p.sp + 0x70#64) 16 a →
      ¬ ∃ x ∈ (getIvShape pp).outs ++ (getIvShape pp).cells.map cellBuf, InBuf x a := by
    rintro a ha ⟨x, hx, hb⟩
    have := hcells x hx a hb
    unfold InRange at this ha; rw [t90] at this; rw [t70] at ha
    omega
  have hmain : ∀ b a, InRange (p.sp + 0x70#64) 16 a → (U b).mem.read8 a = (T b).mem.read8 a :=
    fun b a ha => apiFp_main hH (hdW b) (pp := pp) rfl rfl rfl
      (fun a h => ((hobj a h).2)) (hpost b).2.2.1.1.2.1
      (by unfold MainFrame InRange at *; simp only [mainFrameSize] at h48 ⊢
          rw [t70] at ha; omega)
      (hnoC a ha)
  have hr70 : ∀ j, j < 16 → InRange (p.sp + 0x70#64) 16 (p.sp + 0x70#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold InRange
    rw [t70, BitVec.add_assoc, ← BitVec.ofNat_add, sp_toNat h48 (0x70 + j) (by omega)]; omega
  refine getiv_after hio hH hE hC he (p1 := p1) hCU hDU rfl rfl
    (fun b => by
      have e : (T b).regs.read 30 = 0x10022c8#64 := h30 b
      rw [(hab b).2.1, e])
    (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, pp, apiOf, secA]))
    (fun b => (hpost b).2.2.2.2)
    (fun b => by rw [(hab b).2.2.2.1 23#5 (by decide) (by decide)]; exact h23 b)
    (fun b i a1 a2 a23 a24 a27 => by
      rw [(hab b).2.2.2.1 i (by omega) a2]; exact hcs b i a1 a2 a23 a27)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b st hst => ?_)
  · rw [← hslot b]
    refine read64_congr (P := fun a => InRange (p.sp + 0x70#64) 16 a) (hmain b) _ (fun i hi => ?_)
    exact hr70 i (by omega)
  · rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have e : p.sp + 0x78#64 + BitVec.ofNat 64 j = p.sp + 0x70#64 + BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show (0x70 + (8 + j) : Nat) = 0x78 + j by omega]
    have ht : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_toNat h48 _ (by omega)]; omega
    have hr := hr70 (8 + j) (by omega)
    rw [← e] at hr
    rw [hmain b _ hr]
    have hmf : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
      rw [ht]; omega
    refine (hT.fr b _ ?_).2.2
    rintro (h | h | h)
    · exact mainFrame_not_scratch hmf h
    · unfold slot InRange at h; rw [ht, sp_toNat h48 0x70 (by decide)] at h; omega
    · unfold InRange at h; rw [ht, sp_toNat h48 0x80 (by decide)] at h; omega
  · exact ⟨(hF b).1, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [(hpost b).2.1]; exact (hT.good b).2.2.trans (hda b).2.1.symm,
      Or.inl rfl, (hF b).2.1, (hF b).2.2.1, (hF b).2.2.2.1, (hF b).2.2.2.2.1⟩
  · have hr0 := drvRep_frame hH hC (hd b) (hT.pv b) (hbyW b) hst
    obtain ⟨c, hcv, -, -, -, hcz⟩ := drvRep_slot' hr0 hy
    refine ⟨st, none, ?_, (hF b).2.2.2.2.2.1 st hr0⟩
    unfold tokStep
    rw [hparse]
    simp [stepTok, slot?, hcv, hcz, hz]

/-- **`getiv:`** from `0x10022b0` (slot `v` live, its entry's address in `x19`). -/
theorem getiv_br {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s)
    {W : Bool → State} (hW : CallInv p s W (tagR p))
    (hpc : ∀ b, (W b).pc = 0x10022b0#64)
    (v : Nat) (y : SlotPub) (hy : p.slots[v]? = some (some y)) (hz : y.zeroed = false)
    (h19 : ∀ b, (W b).regs.read 19#5 = p.tab + BitVec.ofNat 64 (16 * v))
    (hcs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hparse : parseTok p.tok = some (.getiv v)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hdW := drvMem_tagR hH hE he hW
  have hpc' : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + 0x12b0) := fun b => (hpc b).trans (by decide)
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcs b 29#5 (by decide) (by decide) (by decide)]; exact (hda b).2.2.2.2.2.2.2.2.1
  -- stp xzr, xzr, [x29, #-16]
  let ea : BitVec 64 := p.sp + 0x90#64
  have e8 : ea + 8#64 = p.sp + 0x98#64 := by
    show p.sp + 0x90#64 + 8#64 = _; rw [BitVec.add_assoc]; rfl
  have hea : ∀ b, (W b).regs.read 29#5 + 0xfffffffffffffff0#64 = ea := fun b => by
    rw [h29 b]; show p.sp + 0xa0#64 + _ = p.sp + 0x90#64; rw [BitVec.add_assoc]; rfl
  have hrw1 : ∀ b, RwN (W b).mem ea 8 := fun b => main_rw (hdW b) 0x90 (by decide)
  have hrw98 : ∀ b, RwN (W b).mem (p.sp + 0x98#64) 8 := fun b => main_rw (hdW b) 0x98 (by decide)
  have hrw2 : ∀ b, RwN ((W b).mem.write64 ea 0#64) (p.sp + 0x98#64) 8 := fun b i hi =>
    isRw_of_pv (write64_pv 0#64 (hrw1 b) _).1 (write64_pv 0#64 (hrw1 b) _).2 (hrw98 b i hi)
  have hR1 : ∀ i, i < 8 → tagR p (ea + BitVec.ofNat 64 i) := tagR_dw h48 0x90 (by omega) (by omega)
  have hR2 : ∀ i, i < 8 → tagR p (p.sp + 0x98#64 + BitVec.ofNat 64 i) := tagR_dw h48 0x98 (by omega) (by omega)
  let pc1 : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0x12b4)
  have hA := callInv_store hW ea 0#64 pc1 hrw1 hR1 (fun i hi => tagR_noimg (hd false) (hR1 i hi))
  have hB := callInv_store hA (p.sp + 0x98#64) 0#64 pc1 hrw2 hR2
    (fun i hi => tagR_noimg (hd false) (hR2 i hi))
  let X1 : Bool → State := fun b =>
    { W b with mem := ((W b).mem.write64 ea 0#64).write64 (p.sp + 0x98#64) 0#64, pc := pc1 }
  have hX1 : CallInv p s X1 (tagR p) := hB
  refine tstep (BitVec.ofNat 64 (0x1001000 + 0x12b0)) 0x12b0
    (.stp .W64 .xzr .xzr (.Offset (.gpr 29#5) 0xfffffffffffffff0#64))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b _ => X1 b) rfl rfl (by decide) (by decide)
    (by simp) hW.good hpc'
    (fun b => not_stop htl (hW.good b).2.1 (by rw [hpc' b]; decide) (by rw [hpc' b]; decide))
    (fun b => by
      rw [exec_stpz _ _ ea (hea b) (hrw1 b) (by rw [e8]; exact hrw98 b), hpc' b, e8, pc_add4 _ 0x12b0 rfl])
    (fun b => eff_stpz _ _ _ _ (hW.good b).2.2 (hea b) (hrw1 b) (by rw [e8]; exact hrw98 b))
    (clean_write2 _ _ _ _) ?_
  have hdX := drvMem_tagR hH hE he hX1
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X1 false).regs.read i = (X1 true).regs.read i :=
    fun i hi => hX1.low.1 i (by simpa [drvSec] using hi)
  have h29X : ∀ b, (X1 b).regs.read 29#5 = p.sp + 0xa0#64 := h29
  -- sub x1, x29, #8
  let R1 : Bool → RegFile := fun b => (X1 b).regs.write 1#5 (p.sp + 0x98#64)
  have pR1 := pub_write (R := fun b => (X1 b).regs) pX 1#5 (p.sp + 0x98#64) (by decide)
  refine cstep htl 0x12b4 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 8#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + 0x12b8)) (fun b => (X1 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX1 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ 0x12b4 rfl]
      dsimp only
      rw [h29X b, sp_a0_sub8]) pR1 ?_
  intro h1
  -- sub x2, x29, #0x10
  let R2 : Bool → RegFile := fun b => (R1 b).write 2#5 (p.sp + 0x90#64)
  have pR2 := pub_write (R := R1) pR1 2#5 (p.sp + 0x90#64) (by decide)
  refine cstep htl 0x12b8 (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 0x10#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + 0x12bc)) (fun b => (X1 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ 0x12b8 rfl]
      dsimp only
      rw [rwn _ _ (by decide), h29X b, sp_a0_sub10]) pR2 ?_
  intro h2
  -- ldr x0, [x19]
  refine cldr htl 0x12bc .W64 .X64 0#5 (.Offset (.gpr 19#5) 0#64)
    (p.tab + BitVec.ofNat 64 (16 * v)) y.q rfl (by decide) (by decide) rfl (by decide) (by decide) h2
    (fun _ => rfl) (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 19#5 + 0#64, none) = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]
      show ((W b).regs.read 19#5 + 0#64, none) = _
      rw [h19 b, BitVec.add_zero])
    (fun b => (slot_q hH (hdX b) hy).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (slot_q hH (hdX b) hy).1) ?_
  intro h3
  -- mov x23, x25
  let R3 : Bool → RegFile := fun b => (R2 b).write 0#5 y.q
  have pR3 := pub_write (R := R2) pR2 0#5 y.q (by decide)
  let R4 : Bool → RegFile := fun b => (R3 b).write 23#5 ((R3 b).read 25#5)
  have pR4 := pub_mov (R := R3) pR3 23#5 25#5 (by decide)
  refine cstep htl 0x12c0 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 25#5) .LSL 0) R4
    (BitVec.ofNat 64 (0x1001000 + 0x12c4)) (fun b => (X1 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR4 ?_
  intro h4
  -- bl EVP_AEAD_CTX_get_iv
  refine bl_step htl 0x12c4 0x3ccc#64 ctxGetIvAddr rfl (by decide) (by decide) (by decide)
    (by decide) h4.good (fun _ => rfl) ?_
  have hT := callInv_bl h4 (BitVec.ofNat 64 (0x1001000 + 0x12c4 + 4)) ctxGetIvAddr
  have hW25 : ∀ b, (W b).regs.read 25#5 = (s b).regs.read 25#5 := fun b =>
    hcs b 25#5 (by decide) (by decide) (by decide)
  refine getiv_call hio hH hE hC he hT (fun _ => rfl) v y hy hz
    (fun b => by simp [blS, rd_write, R4, R3])
    (fun b => by simp [blS, rd_write, R4, R3, R2, R1])
    (fun b => by simp [blS, rd_write, R4, R3, R2])
    (fun b => by simp [blS, rd_write])
    (fun b => by
      simp only [blS, R4, R3, R2, R1, rd_write]
      simp
      exact hW25 b)
    (fun b i a1 a2 a23 a27 => ?_) (fun b => ?_) hparse
  · have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
    have n1 : i ≠ 1#5 := fun e => by subst e; simp at a1
    have n2 : i ≠ 2#5 := fun e => by subst e; simp at a1
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at a2
    show ((R4 b).write 30#5 _).read i = _
    rw [rwn _ _ n30, rwn _ _ a23, rwn _ _ n0, rwn _ _ n2, rwn _ _ n1]
    exact hcs b i a1 a2 a27
  · show Mem.read64 (((W b).mem.write64 ea 0#64).write64 (p.sp + 0x98#64) 0#64) _ = _
    rw [read64_write64_apart _ _ _ _ (apart_sp h48 0x70 0x98 (by omega) (by omega) (by omega)),
      read64_write64_apart _ _ _ _ (apart_sp h48 0x70 0x90 (by omega) (by omega) (by omega))]
    exact hslot b

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the command `zero:`/`free:`/`aead:`/`getiv:` from `0x1002150`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tb_lit {lit r : Bytes} (hr : tokStr p = lit ++ r) (j : Nat) (hj : j < lit.length) :
    tb p j = lit[j] := by
  unfold tb
  rw [hr, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj]
  rfl

theorem ent_live {v : Nat} {ch : BitVec 8}
    (h : entB p v = 1#8 ∨ (entB p v = 2#8 ∧ ch ≠ 0x67#8 ∧ ch ≠ 0x7a#8)) :
    ∃ y, p.slots[v]? = some (some y) ∧ (ch = 0x67#8 ∨ ch = 0x7a#8 → y.zeroed = false) := by
  have hn : entB p v ≠ 0#8 := by
    rcases h with h | h
    · rw [h]; decide
    · rw [h.1]; decide
  obtain ⟨y, hy, he⟩ := entB_some hn
  refine ⟨y, hy, fun hc => ?_⟩
  rcases h with h | h
  · rw [h] at he
    cases hz : y.zeroed
    · rfl
    · rw [hz] at he; exact absurd he (by decide)
  · rcases hc with hc | hc
    · exact absurd hc h.2.1
    · exact absurd hc h.2.2

theorem cmd_slotop {k : State → State} (hk : KernelOk k) (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hO : OsslOk (kernelProgram k) H)
    (hC : CtxOk (kernelProgram k) H E C) {s : Bool → State} (he : TokEntry H E C env p s) :
    Q810D.CmdX k H E C env p s 0x1002150#64
      (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) := by
  intro V hV hM
  have hio := ChachaPolyCt.ioOk k hk
  rcases hM with hM | hM | hM | hM
  · obtain ⟨r, hr⟩ := tokStr_pre (n := 5) (lit := litZero) rfl (by decide) hM
    refine slotop_parse hH hE he V hV 0x7a#8 (by decide) 4 (by decide) (tb_lit hr 0 (by decide))
      (tb_lit hr 4 (by decide)) (by rw [hr, List.length_append]; simp [litZero]) ?_
    intro v hd hdig hvl hent W hW hpc h19 hcs hslot
    obtain ⟨y, hy, hz⟩ := ent_live hent
    exact zero_br hH hE hC he hW (fun b => by rw [hpc b]; decide) v y hy (hz (Or.inr rfl)) h19 hcs hslot
      (parse_one rfl hr .zero (parse_zero hr) hd hdig)
  · obtain ⟨r, hr⟩ := tokStr_pre (n := 5) (lit := litFree) rfl (by decide) hM
    refine slotop_parse hH hE he V hV 0x66#8 (by decide) 4 (by decide) (tb_lit hr 0 (by decide))
      (tb_lit hr 4 (by decide)) (by rw [hr, List.length_append]; simp [litFree]) ?_
    intro v hd hdig hvl hent W hW hpc h19 hcs hslot
    obtain ⟨y, hy, -⟩ := ent_live hent
    exact free_br hio hH hE hO hC he hW (fun b => by rw [hpc b]; decide) v y hy h19 hcs hslot
      (parse_one rfl hr .free (parse_free hr) hd hdig)
  · obtain ⟨r, hr⟩ := tokStr_pre (n := 5) (lit := litAead) rfl (by decide) hM
    refine slotop_parse hH hE he V hV 0x61#8 (by decide) 4 (by decide) (tb_lit hr 0 (by decide))
      (tb_lit hr 4 (by decide)) (by rw [hr, List.length_append]; simp [litAead]) ?_
    intro v hd hdig hvl hent W hW hpc h19 hcs hslot
    obtain ⟨y, hy, -⟩ := ent_live hent
    exact aead_br hio hH hE hO hC he hW (fun b => by rw [hpc b]; decide) v y hy h19 hcs hslot
      (parse_one rfl hr .aead (parse_aead hr) hd hdig)
  · obtain ⟨r, hr⟩ := tokStr_pre (n := 6) (lit := litGetiv) rfl (by decide) hM
    refine slotop_parse hH hE he V hV 0x67#8 (by decide) 5 (by decide) (tb_lit hr 0 (by decide))
      (tb_lit hr 5 (by decide)) (by rw [hr, List.length_append]; simp [litGetiv]) ?_
    intro v hd hdig hvl hent W hW hpc h19 hcs hslot
    obtain ⟨y, hy, hz⟩ := ent_live hent
    exact getiv_br hio hH hE hO hC he hW (fun b => by rw [hpc b]; decide) v y hy (hz (Or.inl rfl)) h19
      hcs hslot (parse_one rfl hr .getiv (parse_getiv hr) hd hdig)

end Q804.Slotop

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

theorem ChachaPolyCt.DrvTok.cmd_slotop_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry HInv EInv CInv env p s →
          Q810D.CmdX k HInv EInv CInv env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he => Q804.Slotop.cmd_slotop hk hH hE hO hC he

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

/-- `cmd_slotop_v3` from the first-form proof with the goal `TokGoalX` (`Q810D.cmd_v2_of_X`). -/
theorem ChachaPolyCt.DrvTok.cmd_slotop_v2_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) :=
  fun k hk H E C hH hE hO hC env p s he =>
    Q810D.cmd_v2_of_X he (ChachaPolyCt.DrvTok.cmd_slotop_dev k hk H E C hH hE hO hC env p s (Q810D.toV1 he))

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
          Cmd_v2 k HInv EInv CInv env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv) := by
  apply ChachaPolyCt.DrvTok.cmd_slotop_v2_dev <;> assumption

end
