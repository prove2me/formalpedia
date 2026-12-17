-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_seal_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:00:54.970804+00:00
-- url     : https://prove2.me/submissions/971700e6-170c-4a9c-b7ee-8ff6d9cfa920
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
section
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

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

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

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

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

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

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

/-- Two 8-byte ranges at offsets `a`, `c` from one base are apart. -/
theorem apart_q (q : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (q + BitVec.ofNat 64 a) 8 (q + BitVec.ofNat 64 c) 8 := by
  intro i hi
  unfold Off
  have := q.isLt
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

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]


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

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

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

/-- `cmp wn, #imm`. -/
theorem exec_cmp32 (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry32 ((s.regs.read n).setWidth 32) (~~~(imm.setWidth 32)) true).2, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    CpuState.setPState, hn]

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

theorem write32_pv {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : RwN m a 4) (x : BitVec 64) :
    (m.write32 a v).perm x = m.perm x ∧ (m.write32 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 4 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 4 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write32
  exact step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))) x

theorem read8_write32_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 32) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write32 a v).read8 x = (m'.write32 a v).read8 x := by
  unfold Mem.write32
  simp only [read8_write8, h]

theorem read8_write8_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 8) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write8 a v).read8 x = (m'.write8 a v).read8 x := by
  simp only [read8_write8, h]

theorem off_of_ne4 {x a : BitVec 64} (h : ∀ i, i < 4 → x ≠ a + BitVec.ofNat 64 i) : Off x a 4 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 4 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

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

theorem ascii_colon : ascii ':' = 0x3a#8 := by decide
theorem ascii_comma : ascii ',' = 0x2c#8 := by decide

theorem field_colon {mx : Nat} {L : Bytes} {c : BitVec 8} (hc : c = 0x3a#8) : field mx (c :: L) = num mx L := by
  subst hc; simp only [field, ascii_colon, if_true]

theorem digits_zero_any {max : Nat} {b : BitVec 8} {bs : Bytes} (hd : isDig b) (hm : 9 ≤ max) (a a' : Bool) :
    digits max 0 a (b :: bs) = digits max 0 a' (b :: bs) := by
  have hb := digit?_of hd
  have hle : ¬ 0 * 10 + (b.toNat - 48) > max := by unfold isDig at hd; omega
  rw [digits_cons_dig hb hle, digits_cons_dig hb hle]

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

theorem entB_one {v : Nat} (h : entB p v = 1#8) : ∃ y, p.slots[v]? = some (some y) ∧ y.zeroed = false := by
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_⟩
    cases hz : y.zeroed
    · rfl
    · rw [hz] at h; exact absurd h (by decide)
  · exact absurd h (by decide)

end Q796

end
end

section
section
/-!
# q804 `new:`: the key length's digit loop (`0x10019b0`-`0x10019dc`)

```
10019b0 and   w12, w10, #0xf
10019b4 sub   x8, x21, x12          ; x21 = 2^40 (MAXLEN)
10019b8 umulh x8, x8, x22           ; x22 = 0x199999999999999a
10019bc cmp   x28, x8
10019c0 b.hi  1002948               ; overflow: malformed
10019c4 madd  x28, x28, x20, x12    ; x20 = 10
10019c8 ldrb  w10, [x9], #1
10019cc mov   x8, x11
10019d0 sub   w11, w10, #0x30
10019d4 cmp   w11, #0xa
10019d8 add   x11, x8, #1
10019dc b.lo  10019b0
```
A port of q796's `sf_loop` (as q804 `Slotop.sl_loop`): the value in `x28`, the byte in `x10`, the
cursor `x9` post-indexed, and `x11` = the cursor + 3 (`x8` at the exit).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the tag length's digit loop (`0x10019fc`-`0x1001a24`)

```
10019fc and   w10, w9, #0xf
1001a00 sub   x9, x21, x10
1001a04 umulh x9, x9, x22
1001a08 cmp   x26, x9
1001a0c b.hi  1002948
1001a10 madd  x26, x26, x20, x10
1001a14 ldurb w9, [x8, #-1]
1001a18 add   x8, x8, #1
1001a1c sub   w10, w9, #0x30
1001a20 cmp   w10, #0xa
1001a24 b.lo  10019fc
```
The value in `x26`, the byte in `x9`, `x8` = its address + 2.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the specification side of `new:`/`init:`/`initd:`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: instruction lemmas for the parse (`csinc`, `csel`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the kind and the keyword's end (`0x100190c`-`0x1001948`)

```
100190c ldrb w8, [x27]          ; t[0]
1001910 mov  x26, x24           ; the loop index
1001914 cmp  w8, #'n' ; b.ne 1001924
100191c mov  w19, wzr ; b 1001934                       ; new: kind 0
1001924 ldrb w8, [x27, #4] ; cmp w8, #'d' ; mov w8, #1
1001930 cinc w19, w8, eq                                 ; init: 1, initd: 2
1001934 cmp w19, #1 ; mov w8, #4 ; mov w9, #3 ; cinc x8, x8, eq
1001944 cmp w19, #0 ; csel x23, x9, x8, eq              ; x23 = kind + 3
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: a leaf call from `main` with the token's own secrets (`x0` may be secret)

`Q788.treach_leaf` with `pp.sec = drvSec p false` instead of `secX0 p`: no need for `x0` to agree
before the call (it is dead before `EVP_aead_*`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the AEAD letter and the key length's first digit (`0x100194c`-`0x10019ac`)

```
100194c add  x24, x27, x23 ; ldrb w8, [x24] ; cmp w8, #':' ; b.ne 1002948
100195c ldrb w8, [x24, #1] ; cmp w8, #'x' ; b.eq 1001978
1001968 cmp  w8, #'c' ; b.ne 1002948 ; bl EVP_aead_chacha20_poly1305 ; b 100197c
1001978 bl   EVP_aead_xchacha20_poly1305
100197c cbz  x0, 1002948
1001980 ldrb w8, [x24, #2] ; cmp w8, #':' ; b.ne 1002948
100198c ldrb w10, [x24, #3] ; sub w8, w10, #0x3a ; cmn w8, #10 ; b.lo 1002948
100199c add  x8, x27, x23 ; mov x28, xzr ; mov x13, x26 ; add x9, x8, #4 ; add x11, x8, #7
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: between the digit loops (`0x10019e0`) and after them (`0x1001a28`-`0x1001a98`)

```
10019e0 cmp  w10, #':' ; b.ne 1002948
10019e8 ldrb w9, [x9] ; sub w10, w9, #0x3a ; cmn w10, #10 ; b.lo 1002948 ; mov x26, xzr
1001a28 mov  x27, x0 ; cmp w9, #':' ; mov w0, #2 ; b.hi 100294c
1001a38 mov  w10, #1 ; mov x11, #1 ; lsl x10, x10, x9 ; movk x11, ... ; tst x10, x11 ; b.eq 100294c
1001a54 cmp  w19, #2 ; b.ne 1001a94
1001a5c cmp  w9, #':' ; b.ne 100294c ; ldurb w9, [x8, #-1] ; cmp w9, #'s' ; b.eq 1001a78
1001a70 cmp  w9, #'o' ; b.ne 100294c
1001a78 cmp  w9, #'s' ; ldrb w9, [x8] ; cset w10, eq ; b 1001a98
1001a94 mov  w10, wzr
1001a98 cbnz w9, 100294c
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the end of the token (`0x1001a28`-`0x1001a98`), see `NewParseC`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the whole parse (`0x100190c` to `0x1001a9c`)

`new_parse`: from the command's entry, either the malformed exit (any parse failure) or the state at
`0x1001a9c` (`PAt`) with the kind in `x19`, the AEAD in `x27`, the key length in `x28`, the tag
length in `x26`, the direction in `x10`, the loop index in `x13`, and `parseTok` of the token.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tb_pre {lit r : Bytes} (h : tokStr p = lit ++ r) (j : Nat) (hj : j < lit.length) :
    tb p j = lit.getD j 0#8 := by
  unfold tb
  rw [h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getD_eq_getElem?_getD]

end Q804.New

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

/-- `S` with the memory `M` secret too. -/
def addMem (S : Secrets) (M : BitVec 64 → Prop) : Secrets :=
  { S with mem := fun a => S.mem a ∨ M a }

theorem afterClosed_addMem {S : Secrets} (h : AfterClosed S) (M : BitVec 64 → Prop) :
    AfterClosed (addMem S M) := ⟨h.regs, h.vlo, h.vhi, h.flags⟩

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

/-- `csel xd, xn, xm, c`. -/
theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

/-- `csinc xd, xn, xzr, c`. -/
theorem exec_csincz (s : State) (d n : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) .xzr c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else 1#64),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hc]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmp64 (s.regs.read n) (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

/-- `GT` after `cmp x, #0` for `x < 2^63`: `x > 0`. -/
theorem cond_gt0 (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmp64 x 0#64) = decide (0 < x.toNat) := by
  have hz : (cmp64 x 0#64).z = decide (x = 0#64) := cmp64_z x 0#64
  have hn : (cmp64 x 0#64).n = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : (cmp64 x 0#64).v = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true, BitVec.toNat_signExtend]
    have h1 : (~~~0#64 : BitVec 64).msb = true := by decide
    have h2 : x.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
    rw [h1, h2]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [bne_eq_false_iff_eq]
    congr 1
    simp only [eq_iff_iff]
    omega
  show (!(cmp64 x 0#64).z && ((cmp64 x 0#64).n == (cmp64 x 0#64).v)) = _
  rw [hz, hn, hv]
  by_cases h : x = 0#64
  · subst h; decide
  · have : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h
      · exact h0
    simp [h, this]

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

/-- `XI` after a call that returned (`AbiReturn`), for output secrets inside `S`. -/
theorem xi_after {S S' : Secrets} {T U : Bool → State} (hX : XI S T)
    (hil : ∀ b, ImageLoaded (U b)) (hlow : LowEq S' (U false) (U true)) (hs : S'.Sub S)
    (hk : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI S U :=
  ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hk b).2]; exact (hX.good b).2.2⟩, hil,
    fun b => envOk_of_kept (hX.envok b) (hk b).1, lowEq_mono hs hlow⟩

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

/-- The allocator arguments for secrets `S`. -/
def mArgs (S : Secrets) (L : Live) (R b n t req : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := 0,
    stackLo := lo }

/-- `OPENSSL_malloc(req)` under `XI`. -/
theorem xcall_malloc {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslMallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslMallocAddr)
    (hne : r ≠ osslMallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0 - 8#64) (req + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = req ∧
        HInv env (L ++ [((U b).regs.read 0 - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
          (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := mArgs S L R bb nn tt req lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.malloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, hhs, hstk b⟩, h0 b, hreq⟩
    obtain ⟨s1, s2, s3⟩ := hstk b
    exact ⟨by simp only [pp, mArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Small helpers -/

theorem treach_congr {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : TReach k St U' Q) :
    TReach k St U Q := by
  have : U = U' := funext e
  subst this; exact h

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

/-- Writing a register keeps the public registers equal when the value is public or the register
secret. -/
theorem pubw {S : Secrets} {R : Bool → RegFile}
    (hR : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5)
    (v : Bool → BitVec 64) (hv : ¬ S.regs d → v false = v true) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d (v false)).read i = ((R true).write d (v true)).read i := by
  intro i hi
  rw [rd_write, rd_write]
  by_cases e : i = d
  · subst e; simp only [if_true]; exact hv hi
  · simp only [e, if_false]; exact hR i hi

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)`'s read loop: the invariant `SecL` at `0x1003860`

`SecL … T0 u m n off d W`: run state `W` at the loop head of the `secret` call entered at `T0`,
having read `d` of `n` bytes into the `OPENSSL_malloc` block `u` of `m` bytes.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, InThreadDesc, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans {s₁ s₂ s₃ : State} (h1 : EnvKept s₁ s₂) (h2 : EnvKept s₂ s₃) : EnvKept s₁ s₃ :=
  ⟨h2.1.trans h1.1, fun a ha => ⟨(h2.2.1 a ha).1.trans (h1.2.1 a ha).1,
    (h2.2.1 a ha).2.trans (h1.2.1 a ha).2⟩, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-! ## `secret`'s request -/

/-! ## The prologue's memory -/

end Q804.New

end
end

section
section
/-!
# q804: the exit path's view (`ExitView`) survives a memory frame that misses its bytes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

theorem exitBytes_facts {a : BitVec 64} (h : ExitBytes a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, HeapStatic, InErrno, finiBoundsAddr,
    oflHeadAddr, oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    libcAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr, BitVec.toNat_ofNat,
    BitVec.toNat_add] at *
  omega

theorem readLe_keep {fp : BitVec 64 → Prop} {s s' : State} (hf : MemFrame fp s s')
    (hfp : ∀ a, ExitBytes a → ¬ fp a) (A : BitVec 64) (l : Nat)
    (hsub : ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 j)) :
    readLe s'.mem A l = readLe s.mem A l :=
  readLe_congr fun j hj => (hf _ (hfp _ (hsub j hj))).2.2

theorem exitView_frame {fp : BitVec 64 → Prop} {s s' : State} (hv : ExitView s) (hk : EnvKept s s')
    (hf : MemFrame fp s s') (hfp : ∀ a, ExitBytes a → ¬ fp a) : ExitView s' := by
  have hpv : ∀ a, ExitBytes a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a :=
    fun a ha => hk.2.1 a (exitBytes_facts ha).1
  have rng : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro A l off len h1 h2 h3 j hj
    apply h3
    unfold InRange
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : off < 2 ^ 64 := by omega
    have : j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : ∀ A : BitVec 64, A = A + BitVec.ofNat 64 0 := fun A => by simp
  have keep : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      readLe s'.mem (A + BitVec.ofNat 64 off) l = readLe s.mem (A + BitVec.ofNat 64 off) l :=
    fun A l off len h1 h2 h3 => readLe_keep hf hfp _ l (rng A l off len h1 h2 h3)
  have fb : ∀ a, InRange finiBoundsAddr 16 a → ExitBytes a := fun a h => Or.inl (Or.inl h)
  have oh : ∀ a, InRange oflHeadAddr 8 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inl h))
  have ol : ∀ a, InRange oflLockAddr 4 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  have su : ∀ a, InRange stdinUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have so : ∀ a, InRange stdoutUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have se : ∀ a, InRange stderrUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have sf : ∀ a, InRange stderrFileAddr 0xe8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv
  refine ⟨fun a ha => isReadable_of_pv (hpv a ha).1 (hpv a ha).2 (v1 a ha),
    fun a ha => isRw_of_pv (hpv a (ol a ha)).1 (hpv a (ol a ha)).2 (v2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have a1 := keep finiBoundsAddr 8 0 16 (by decide) (by decide) fb
    have a2 := keep finiBoundsAddr 8 8 16 (by decide) (by decide) fb
    rw [← e0] at a1
    rw [a1, show finiBoundsAddr + 8#64 = finiBoundsAddr + BitVec.ofNat 64 8 from rfl, a2]; exact v3
  · have a1 := keep oflHeadAddr 8 0 8 (by decide) (by decide) oh
    rw [← e0] at a1; rw [a1]; exact v4
  · have a1 := keep oflLockAddr 4 0 4 (by decide) (by decide) ol
    rw [← e0] at a1; rw [a1]; exact v5
  · have hb : ExitBytes (libcAddr + 3#64) := Or.inr (by
      unfold InRange libcAddr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [(hf _ (hfp _ hb)).2.2]; exact v6
  · have a1 := keep stdinUsedAddr 8 0 8 (by decide) (by decide) su
    rw [← e0] at a1; rw [a1]; exact v7
  · have a1 := keep stdoutUsedAddr 8 0 8 (by decide) (by decide) so
    rw [← e0] at a1; rw [a1]; exact v8
  · have a1 := keep stderrUsedAddr 8 0 8 (by decide) (by decide) se
    rw [← e0] at a1; rw [a1]; exact v9
  · have a1 := keep stderrFileAddr 4 0x8c 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8c#64 = stderrFileAddr + BitVec.ofNat 64 0x8c from rfl, a1]; exact v10
  · have a1 := keep stderrFileAddr 8 8 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x10 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8#64 = stderrFileAddr + BitVec.ofNat 64 8 from rfl,
      show stderrFileAddr + 0x10#64 = stderrFileAddr + BitVec.ofNat 64 0x10 from rfl, a1, a2]; exact v11
  · have a1 := keep stderrFileAddr 8 0x28 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x38 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x28#64 = stderrFileAddr + BitVec.ofNat 64 0x28 from rfl,
      show stderrFileAddr + 0x38#64 = stderrFileAddr + BitVec.ofNat 64 0x38 from rfl, a1, a2]; exact v12

end Q804.New

end
end

section
section
/-!
# q804: one `read` of `secret`'s loop (`0x1003860`–`0x1003870`, then `read(0, u + d, n - d)`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `S` with the argument registers `x0`–`x2` and `x30` public (a `read`/`write` call's input). -/
def pubIo (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) }

theorem u_ge8 {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64) (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat := by
  rcases Nat.lt_or_ge u.toNat 8 with h | h
  · exfalso
    rw [BitVec.toNat_sub] at hu; simp only [BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · exact h

end Q804.New

end
end

section
section
/-!
# q804: the rest of an iteration of `secret`'s loop (`0x1003874`–`0x1003880`), or `exit(2)`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem readBytes_split (m : Memory) (a : BitVec 64) (d r : Nat) :
    readBytes m a (d + r) = readBytes m a d ++ readBytes m (a + BitVec.ofNat 64 d) r := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem take_drop_split (l : List (BitVec 8)) (off d r : Nat) :
    (l.drop off).take (d + r) = (l.drop off).take d ++ (l.drop (off + d)).take r := by
  rw [List.take_add, List.drop_drop]

theorem ofNat_sub_ofNat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)` as a call lemma (`treach_secret`)

The loop (`sec_loop`, by induction on the bytes left), the epilogue (`sec_epi`) and the whole call.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the state at `bl secret` (`0x1001b54`)

`SAt`: after the slot search (and the table's growth or the appended free slot), at the call of
`secret(K, 0)`. The driver's state holds at the intermediate parameter `p1` (table maybe moved and
grown, slots maybe `++ [none]`), the frame since the token's entry is the token's footprint, and
the credits for the two remaining requests (`oReq K`, `oReq 576`) are left.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `DrvMem` at a new parameter whose globals and table are given (`drvMem_mk`)

q786's `drvMem_gen` with the globals, the table's entries, the blocks, the contexts' prefixes and
the standard streams supplied directly (the token rewrites the globals and the table, adds a
context and reads standard input); the rest (hooks, `EnvOk`, `argv`, the exit path's view, the
regions) carries over from a state where `DrvMem` held.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the free-slot search loop (`0x1001ac0`-`0x1001ad8`)

```
1001ac0 ldrb w9, [x0, x8]        ; x8 = 16 j + 9: slot j's live byte
1001ac4 cbz  w9, 1001adc         ; free: found
1001ac8 add  x23, x23, #1
1001acc add  x8, x8, #16
1001ad0 cmp  x24, x23
1001ad4 b.ne 1001ac0
1001ad8 b    1001aec             ; none free
1001adc cmp  x23, x24
1001ae0 b.ne 1001b40             ; (found, j < nslots)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: from the parsed state to the end of the free-slot search

```
1001a9c adrp x8, 0x1011000
1001aa0 mov  x23, xzr
1001aa4 stur x13, [x29, #-0x30]      ; the loop index (slot local)
1001aa8 ldr  x24, [x8, #0x10]        ; nslots
1001aac stur w10, [x29, #-0x40]      ; the direction
1001ab0 cbz  x24, 1001adc
1001ab4 adrp x8, 0x1011000
1001ab8 ldr  x0, [x8, #8]            ; slots
1001abc mov  w8, #9
  (the loop, `NewScan`)
1001adc cmp  x23, x24
1001ae0 b.ne 1001b40
1001ae4 adrp x8, 0x1011000
1001ae8 ldr  x0, [x8, #8]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `slot_pre`, from `PAt` (`0x1001a9c`) through the free-slot search

Either a free slot `j` (at `0x1001b40`) or none (at `0x1001aec`, `x0` = the table, `x23 = x24` =
the number of slots); the slot local (`sp + 0x70`) holds the loop index and `sp + 0x60` the
direction.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b40`-`0x1001b50`, the arguments of `secret(K, 0)`

```
1001b40 cmp   w19, #0
1001b44 mov   x0, x28                ; K
1001b48 mov   x1, xzr                ; room 0
1001b4c stur  x25, [x29, #-0x38]     ; argv saved (sp + 0x68)
1001b50 csinc w25, wzr, wzr, ne      ; heap = (kind == 0)
```
`BAt` is `SAt` at `0x1001b40` (before these five instructions).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: helpers for the slot search, and the found case (`BAt` with `p1 = p`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `DrvMem` after the appended free slot (`app_dm`)

From `DrvMem p` at `u0` (before the table's growth, if any) to `DrvMem p1` at `u'`, where `p1` has
the slots `p.slots ++ [none]`, the table at `p1.tab` (its first entries copied from the old table),
and the new entry's live byte zero.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the appended free slot (`0x1001b28`-`0x1001b3c`)

```
1001b28 add  x9, x0, x24, lsl #4     ; the new entry
1001b2c add  x8, x24, #1
1001b30 adrp x10, 0x1011000
1001b34 mov  x23, x24                ; the slot: nslots
1001b38 str  x8, [x10, #0x10]        ; nslots + 1
1001b3c strb wzr, [x9, #9]           ; live = FREE
```
`GAt`: the state at `0x1001b28` (after the table's growth, if any), relative to a reference state
`U0` where `DrvMem p` held. `app_tail`: `GAt` to `BAt` with `p1` the grown parameter and the free
slot appended.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `app_tail`, from `GAt` (`0x1001b28`) to `BAt` (`0x1001b40`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## `realloc` under `XI` -/

/-! ## Facts for the post-call part -/

end Q804.New

end
end

section
section
/-!
# q804 `new:`: no free slot (`0x1001aec`): the capacity test, and the append without growth

```
1001aec adrp x8, 0x1011000
1001af0 ldr  x8, [x8, #0x18]     ; cap
1001af4 cmp  x24, x8
1001af8 b.ne 0x1001b28           ; room: append
1001afc ...                      ; grow (realloc)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `new_slot`, from `PAt` (`0x1001a9c`) to `SAt` (`bl secret`, `0x1001b54`)

The slot search (`slot_pre`); a free slot (`found_bat`), or none: the capacity test (`full_path`,
with the table's growth `grow_path`), the append (`app_tail`); then `0x1001b40`-`0x1001b50` (`b40`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `bl secret` (`0x1001b54`), from `SAt` to `KAt` (`0x1001b58`, the key block `u`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the state after the context's creation (`FAt`, `0x1001bf8`)

Relative to the state `W` at `bl secret` (where `DrvMem p1` held): the key block `u`, the
context `q` (if `ok`), the allocator's list `p1.L ++ [key block] ++ X` (`X`: the error queue's
first-use blocks `N` and the context's block), the error queue at `p1.O ++ N`, and memory
changed only in `AFp` (allocator memory, the stack below `sp`, the queue's statics and blocks,
`errno`, and the slot's 16-byte entry `ent`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `OPENSSL_free(u)` of an `OPENSSL_malloc` block under `XI` (`xcall_free`), and
`xcallOut` (a `CtCallOut` contract under `XI`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call with a public output under `XI` (any `CtCallOut` contract). -/
theorem xcallOut {entry : BitVec 64} {P Wt : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → Wt → State → State → Secrets} {Post : P → Wt → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ (w : Wt) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) h
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- The `OPENSSL_free` arguments. -/
def fArgs (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

/-- `OPENSSL_free(u)` under `XI`, of the block at index `idx` (`(u - 8, req + 8)`, prefix public). -/
theorem xcall_free {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo u : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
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
    (h : ∀ U : Bool → State, XI (S.minusMem (InRange (u - 8#64) (req + 8))) U →
      (∀ b, HeapCallPost env L lo (InRange (u - 8#64) (req + 8)) (InRange (u - 8#64) (req + 8))
          (T b) (U b) ∧
        HInv env (L.eraseIdx idx) R (bb + freePhysRefund (req + 8)) (nn + mapCountCost (req + 8))
          (tt + mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := fArgs S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, fun a ha hs => hhs a ha hs, hstk b⟩, ⟨?_, ?_⟩, fun a ha hs => hprs a (by rw [← h0 b]; exact ha) hs⟩
    · obtain ⟨s1, s2, s3⟩ := hstk b
      exact ⟨by simp only [pp, fArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
    · show blockAt L idx = some ((T b).regs.read 0#5 - 8#64, req + 8); rw [h0 b]; exact hblk
    · show readLe (T b).mem ((T b).regs.read 0#5 - 8#64) 8 = req; rw [h0 b]; exact hpre b
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e, -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hsub' : ((heapSecOut pp (T false)).minusMem
      (fun a => ∃ e, blockAt pp.L pp.idx = some e ∧ InRange e.1 e.2 a)).Sub
      (S.minusMem (InRange (u - 8#64) (req + 8))) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := hsub
    refine ⟨s1, s2, s3, s4, fun a ha => ⟨s5 a ha.1, fun hk => ha.2 ⟨_, hblk, hk⟩⟩⟩
  have hX' : XI (S.minusMem (InRange (u - 8#64) (req + 8))) U :=
    ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hpost b).2.1]; exact (hX.good b).2.2⟩, hil,
      fun b => envOk_of_kept (hX.envok b) (hpost b).1, lowEq_mono hsub' hlowU⟩
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e, he, hp, hi⟩ := (hpost b).2.2
  have : e = (u - 8#64, req + 8) := by
    have := hblk.symm.trans he
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

end Q804.New

end
end

section
section
/-!
# q804 `new:`: list facts for the new parameter (`pFin`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the new parameter's blocks (`DrvBlocks (pFin …)`) and credits
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {p p1 : DrvArgs} {K : Nat} {ok : Bool} {q : BitVec 64} {kind : Nat} {a : Aead} {T : Nat}
  {X N : Live} {Q2 : List (BitVec 32)} {b2 n2 t2 : Nat}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: what the footprint `AFp` leaves alone
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p p1 : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the token's postcondition at the tail (`fin_post`), from the facts `FinAt`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the interpreter's step on the token (`fin_rep`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `bl status` (`0x1001c10`) and `0x1001c14`-`0x1001c20`, to the next token

```
1001c10 bl   status
1001c14 ldur x25, [x29, #-0x38]      ; argv
1001c18 adrp x26, 0x1000000
1001c1c add  x26, x26, #0x30c         ; "new:"
1001c20 cbz  w0, ...                  ; status returned 1: not taken
1001c24 (next_tail')
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001bf8`-`0x1001c0c`, from `FAt` to `FinAt` (`OPENSSL_free` of the key, the
`live` byte)

```
1001bf8 mov  x0, x24
1001bfc bl   OPENSSL_free
1001c00 cmp  w25, #0
1001c04 mov  w0, w25
1001c08 cset w8, ne                ; csinc w8, wzr, wzr, eq
1001c0c strb w8, [x23, #9]
1001c10 bl   status                ; (stat_part)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b58`-`0x1001b6c`, from `KAt` to the branch on the kind (`CAt`)

```
1001b58 adrp x8, 0x1011000
1001b5c mov  x24, x0                ; the key block
1001b60 ldr  x8, [x8, #8]           ; slots
1001b64 add  x23, x8, x23, lsl #4   ; the entry
1001b68 strb w25, [x23, #8]         ; heap = (kind = 0)
1001b6c cbz  w19, 1001bb8           ; new: / init:, initd:
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `ApiPre` for a call with one input buffer (the key)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: facts at `CAt` (hooks, stack, secrets, the key block)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

section
variable {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs} {u : BitVec 64} {Y : Bool → State}

end

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `new:` branch (`0x1001bb8`-`0x1001bd8`), from `CAt` to `FAt`

```
1001bb8 mov  x0, x27; mov x1, x24; mov x2, x28; mov x3, x26
1001bc8 bl   EVP_AEAD_CTX_new
1001bcc cmp  x0, #0
1001bd0 str  x0, [x23]
1001bd4 cset w25, ne
1001bd8 b    1001bf8
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `new:` branch (`0x1001bb8`-`0x1001bd8`), from `CAt` to `FAt` (with the `FAt` record)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `init:`/`initd:` branch (`0x1001b70`-`0x1001bf4`), from `CAt` to `FAt`

```
1001b70 mov  w0, #0x240             1001b98 bl   EVP_AEAD_CTX_init
1001b74 bl   xalloc                 1001b9c b    1001be4
1001b78 cmp  w19, #0x1              1001bdc ldur w5, [x29, #-64]
1001b7c mov  x1, x27                1001be0 bl   EVP_AEAD_CTX_init_with_direction
1001b80 mov  x2, x24                1001be4 mov  w25, w0
1001b84 mov  x3, x28                1001be8 cbnz w0, 1001bf8
1001b88 mov  x4, x26                1001bec ldr  x0, [x23]
1001b8c str  x0, [x23]              1001bf0 bl   OPENSSL_free
1001b90 b.ne 1001bdc                1001bf4 str  xzr, [x23]
1001b94 mov  x5, xzr

10038a8 stp  x29, x30, [sp, #-16]!  10038b8 bl   OPENSSL_malloc
10038ac cmp  x0, #0x1               10038bc cbz  x0, 10038c8
10038b0 mov  x29, sp                10038c0 ldp  x29, x30, [sp], #16
10038b4 csinc x0, x0, xzr, hi       10038c4 ret
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

section
variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end

section
variable {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs} {u v : BitVec 64} {Z : Bool → State}

end

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b58`-`0x1001bf8`, from `KAt` to `FAt` (`ctx_part'`)

`ctx_pre` (to the branch on the kind), then `cx_new0_path` (`new:`) or `cx_newK_path`
(`init:`, `initd:`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: from `bl secret` (`0x1001b54`, `SAt`) to the token's goal

`sec_call` (`secret`), `ctx_part` (`0x1001b58`-`0x1001bf8`: the entry's `heap` byte, the context's
creation in the three branches, `OPENSSL_free` of a context `init` refused), `fin_part`
(`OPENSSL_free` of the key, the `live` byte, `status`, the tail).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:` / `init:` / `initd:`: the command lemma (assembly point)

`cmd_new_main` is the published statement's body: `new_parse`, `new_slot` and the gaps
`new_from_secret` and `grow_path`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q850 `seal:`/`open:` (`do_seal_open`, `0x100297c`): definitions and small helpers

`SIn p s T sealing`: the pair `T` at `do_seal_open`'s first instruction, called from `main`
(`0x1001bac`, return address `0x1001bb0`) with the token in `x0` and `sealing` in `w1`; `main`'s
frame as at the token's entry except the loop index's slot (written with `p.i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- `do_seal_open`'s frame base (`sub sp, sp, #0xa0` from `main`'s `sp`). -/
def fq (p : DrvArgs) : BitVec 64 := p.sp - 0xa0#64

/-- The literal of `seal:` / `open:`. -/
def litSO (sealing : Bool) : Bytes := if sealing then litSeal else litOpen

/-- The pair at `do_seal_open`'s entry. -/
structure SIn (p : DrvArgs) (s T : Bool → State) (sealing : Bool) : Prop where
  inv : CallInv p s T (slot p)
  pc : ∀ b, (T b).pc = 0x100297c#64
  x0 : ∀ b, (T b).regs.read 0#5 = tokAddr p
  x1 : ∀ b, (T b).regs.read 1#5 = if sealing then 1#64 else 0#64
  x30 : ∀ b, (T b).regs.read 30#5 = 0x1001bb0#64
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    (T b).regs.read i = (s b).regs.read i
  x27 : ∀ b, (T b).regs.read 27#5 = tokAddr p
  slotv : ∀ b, (T b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  pre : Pre p 5 (litSO sealing)

theorem rd_w (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-- Writing the same value in both runs keeps the upper registers equal. -/
theorem pubW {R : Bool → RegFile}
    (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : Bool → BitVec 64) (hv : d.toNat ≤ 18 ∨ v false = v true) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d (v false)).read i = ((R true).write d (v true)).read i := by
  intro i hi
  simp only [rd_w]
  by_cases e : i = d
  · subst e
    simp only [if_true]
    rcases hv with h | h
    · exact absurd h hi
    · exact h
  · simp only [e, if_false]; exact hR i hi


/-- `do_seal_open`'s saved registers in its frame (`fq + 0x40 … fq + 0xa0`), from the token's
entry state `s` (`x27` holds the token, `x29` `main`'s frame pointer, `x30` the return address). -/
def Saved (p : DrvArgs) (s : State) (m : Memory) : Prop :=
  m.read64 (fq p + 0x40#64) = s.regs.read 29#5 ∧ m.read64 (fq p + 0x48#64) = 0x1001bb0#64 ∧
  m.read64 (fq p + 0x50#64) = s.regs.read 28#5 ∧ m.read64 (fq p + 0x58#64) = tokAddr p ∧
  m.read64 (fq p + 0x60#64) = s.regs.read 26#5 ∧ m.read64 (fq p + 0x68#64) = s.regs.read 25#5 ∧
  m.read64 (fq p + 0x70#64) = s.regs.read 24#5 ∧ m.read64 (fq p + 0x78#64) = s.regs.read 23#5 ∧
  m.read64 (fq p + 0x80#64) = s.regs.read 22#5 ∧ m.read64 (fq p + 0x88#64) = s.regs.read 21#5 ∧
  m.read64 (fq p + 0x90#64) = s.regs.read 20#5 ∧ m.read64 (fq p + 0x98#64) = s.regs.read 19#5

/-- The saved-register area. -/
def SaveArea (p : DrvArgs) (a : BitVec 64) : Prop := InRange (fq p + 0x40#64) 0x60 a

theorem save_cell (F : BitVec 64) (hF : F.toNat + 0xa0 ≤ 2 ^ 64) (c i : Nat) (h1 : 0x40 ≤ c)
    (h2 : c + 8 ≤ 0xa0) (hi : i < 8) :
    InRange (F + 0x40#64) 0x60 (F + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + 0x40#64 + BitVec.ofNat 64 (c - 0x40 + i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  rw [e]
  exact Q786.inRange_off _ _ _ (by omega) (by rw [Q786.toNat_add_ofNat _ _ (by omega)]; omega)

/-- `Saved` depends only on the save area's bytes. -/
theorem saved_congr {p : DrvArgs} {s : State} {m m' : Memory} (hF : (fq p).toNat + 0xa0 ≤ 2 ^ 64)
    (h : ∀ a, SaveArea p a → m'.read8 a = m.read8 a) (hs : Saved p s m) : Saved p s m' := by
  have r : ∀ c : Nat, 0x40 ≤ c → c + 8 ≤ 0xa0 →
      m'.read64 (fq p + BitVec.ofNat 64 c) = m.read64 (fq p + BitVec.ofNat 64 c) := fun c h1 h2 =>
    read64_congr (P := SaveArea p) h _ (fun i hi => save_cell _ hF c i h1 h2 hi)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hs
  exact ⟨(r 0x40 (by omega) (by omega)).trans a1, (r 0x48 (by omega) (by omega)).trans a2,
    (r 0x50 (by omega) (by omega)).trans a3, (r 0x58 (by omega) (by omega)).trans a4,
    (r 0x60 (by omega) (by omega)).trans a5, (r 0x68 (by omega) (by omega)).trans a6,
    (r 0x70 (by omega) (by omega)).trans a7, (r 0x78 (by omega) (by omega)).trans a8,
    (r 0x80 (by omega) (by omega)).trans a9, (r 0x88 (by omega) (by omega)).trans a10,
    (r 0x90 (by omega) (by omega)).trans a11, (r 0x98 (by omega) (by omega)).trans a12⟩

/-- `RwN` of a doubleword of the save area. -/
theorem rwN_save {m : Memory} {F : BitVec 64} (hrw : RwN m (F + 0x40#64) 0x60) (c : Nat)
    (h1 : 0x40 ≤ c) (h2 : c + 8 ≤ 0xa0) : RwN m (F + BitVec.ofNat 64 c) 8 := fun i hi => by
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + 0x40#64 + BitVec.ofNat 64 (c - 0x40 + i) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  rw [e]; exact hrw _ (by omega)

/-- The registers after `do_seal_open`'s epilogue (`ldp` × 6 restoring `x19`–`x30`). -/
def epiRegs (p : DrvArgs) (s : State) (R : RegFile) : RegFile :=
  (((((((((((R.write 20#5 (s.regs.read 20#5)).write 19#5 (s.regs.read 19#5)).write 22#5
    (s.regs.read 22#5)).write 21#5 (s.regs.read 21#5)).write 24#5 (s.regs.read 24#5)).write 23#5
    (s.regs.read 23#5)).write 26#5 (s.regs.read 26#5)).write 25#5 (s.regs.read 25#5)).write 28#5
    (s.regs.read 28#5)).write 27#5 (tokAddr p)).write 29#5 (s.regs.read 29#5)).write 30#5 0x1001bb0#64

end Q850.Seal

end
end

section
section
/-!
# q850 `do_seal_open`'s epilogue (`0x10029bc`-`0x10029d8`) and its failure exit

```
10029b8 mov  w0, wzr                 ; failure (from the parse)
10029bc ldp  x20, x19, [sp, #0x90]
10029c0 ldp  x22, x21, [sp, #0x80]
10029c4 ldp  x24, x23, [sp, #0x70]
10029c8 ldp  x26, x25, [sp, #0x60]
10029cc ldp  x28, x27, [sp, #0x50]
10029d0 ldp  x29, x30, [sp, #0x40]
10029d4 add  sp, sp, #0xa0
10029d8 ret                          ; to 0x1001bb0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop} {p : DrvArgs}

theorem nl_29 (o : Nat) (h1 : 0x1950 ≤ o) (h2 : o < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp [loopHead, mainEpilogue] at this <;> omega

/-- One `ldp x_d1, x_d2, [sp, #c]` of the save area. -/
theorem epi_ldp (htl : TokLike St) (o c : Nat) (d1 d2 : BitVec 5) (v1 v2 : Bool → BitVec 64)
    {S : Bool → State}
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp (BitVec.ofNat 64 c))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : 0x1950 ≤ o ∧ o < 0x3000)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hsp : ∀ b, (S b).sp = fq p) (hal : (fq p).toNat % 16 = 0)
    (hrw : ∀ b, RwN (S b).mem (fq p + 0x40#64) 0x60) (hc1 : 0x40 ≤ c) (hc2 : c + 16 ≤ 0xa0)
    (hv1 : ∀ b, (S b).mem.read64 (fq p + BitVec.ofNat 64 c) = v1 b)
    (hv2 : ∀ b, (S b).mem.read64 (fq p + BitVec.ofNat 64 (c + 8)) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (S b)) Q) :
    TReach k St S Q := by
  have e8 : fq p + BitVec.ofNat 64 c + 8#64 = fq p + BitVec.ofNat 64 (c + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + o)) o d1 d2 (.Offset .sp (BitVec.ofNat 64 c))
    (fq p + BitVec.ofNat 64 c) v1 v2 hdec rfl ho h4 h1 h2 hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact (nl_29 o hnl.1 hnl.2).1)
      (by rw [hpc b]; exact (nl_29 o hnl.1 hnl.2).2))
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      show (((S b).sp &&& 0b1111#64) == 0#64) = true
      rw [hsp b]; exact spAligned_of hal)
    (fun b => by show ((S b).sp + _, none) = _; rw [hsp b])
    (fun b => rwN_save (hrw b) c hc1 (by omega))
    (fun b => by rw [e8]; exact rwN_save (hrw b) (c + 8) (by omega) (by omega))
    hv1 (fun b => by rw [e8]; exact hv2 b) h

/-- The epilogue from `0x10029bc`: the saved registers restored, `sp` back to `main`'s, at
`0x1001bb0`. -/
theorem dso_epi {s : Bool → State} (htl : TokLike St) {U : Bool → State} (hg : Good U)
    (hpc : ∀ b, (U b).pc = 0x10029bc#64) (hsp : ∀ b, (U b).sp = fq p)
    (hal : (fq p).toNat % 16 = 0) (hrw : ∀ b, RwN (U b).mem (fq p + 0x40#64) 0x60)
    (hsv : ∀ b, Saved p (s b) (U b).mem)
    (h : TReach k St (fun b => { U b with regs := epiRegs p (s b) (U b).regs, sp := p.sp, pc := 0x1001bb0#64 }) Q) :
    TReach k St U Q := by
  refine epi_ldp htl 0x19bc 0x90 20#5 19#5 (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl (by decide) (by decide) (by decide) rfl rfl hg (fun b => (hpc b).trans rfl) hsp hal hrw (by decide) (by decide)
    (fun b => (hsv b).2.2.2.2.2.2.2.2.2.2.1) (fun b => (hsv b).2.2.2.2.2.2.2.2.2.2.2) ?_
  refine epi_ldp htl 0x19c0 0x80 22#5 21#5 (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl (by decide) (by decide) (by decide) rfl rfl (fun b => hg b) (fun _ => rfl) hsp hal hrw
    (by decide) (by decide)
    (fun b => (hsv b).2.2.2.2.2.2.2.2.1) (fun b => (hsv b).2.2.2.2.2.2.2.2.2.1) ?_
  refine epi_ldp htl 0x19c4 0x70 24#5 23#5 (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl (by decide) (by decide) (by decide) rfl rfl (fun b => hg b) (fun _ => rfl) hsp hal hrw
    (by decide) (by decide)
    (fun b => (hsv b).2.2.2.2.2.2.1) (fun b => (hsv b).2.2.2.2.2.2.2.1) ?_
  refine epi_ldp htl 0x19c8 0x60 26#5 25#5 (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl (by decide) (by decide) (by decide) rfl rfl (fun b => hg b) (fun _ => rfl) hsp hal hrw
    (by decide) (by decide)
    (fun b => (hsv b).2.2.2.2.1) (fun b => (hsv b).2.2.2.2.2.1) ?_
  refine epi_ldp htl 0x19cc 0x50 28#5 27#5 (fun b => (s b).regs.read 28#5) (fun _ => tokAddr p)
    rfl (by decide) (by decide) (by decide) rfl rfl (fun b => hg b) (fun _ => rfl) hsp hal hrw
    (by decide) (by decide)
    (fun b => (hsv b).2.2.1) (fun b => (hsv b).2.2.2.1) ?_
  refine epi_ldp htl 0x19d0 0x40 29#5 30#5 (fun b => (s b).regs.read 29#5) (fun _ => 0x1001bb0#64)
    rfl (by decide) (by decide) (by decide) rfl rfl (fun b => hg b) (fun _ => rfl) hsp hal hrw
    (by decide) (by decide)
    (fun b => (hsv b).1) (fun b => (hsv b).2.1) ?_
  -- add sp, sp, #0xa0
  refine tstepA (BitVec.ofNat 64 (0x1001000 + 0x19d4)) 0x19d4 (.addSubImm .W64 .ADD .sp .sp 0x0a0#12 false)
    (fun b _ => { U b with regs := epiRegs p (s b) (U b).regs, sp := p.sp, pc := BitVec.ofNat 64 (0x1001000 + 0x19d8) }) rfl rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (fun b => not_stop htl (hg b).2.1 (nl_29 0x19d4 (by decide) (by decide)).1
      (nl_29 0x19d4 (by decide) (by decide)).2) (fun b => ?_) ?_
  · rw [exec_addsp]
    simp only [ldpS, hsp b]
    rw [show (0x0a0#12 : BitVec 12).setWidth 64 = 0xa0#64 by decide]
    unfold fq
    rw [BitVec.sub_add_cancel]
    try rfl
  -- ret
  refine tstepA (BitVec.ofNat 64 (0x1001000 + 0x19d8)) 0x19d8 (.ret (.gpr 30#5))
    (fun b _ => { U b with regs := epiRegs p (s b) (U b).regs, sp := p.sp, pc := 0x1001bb0#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (fun b => not_stop htl (hg b).2.1 (nl_29 0x19d8 (by decide) (by decide)).1
      (nl_29 0x19d8 (by decide) (by decide)).2) (fun b => ?_) h
  rw [exec_ret]
  rfl
end Q850.Seal

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}

/-- The frame facts from the token's entry: `fq` aligned, the save area read-write (scratch). -/
theorem fq_facts {s : Bool → State} (he : TokEntry H E C env p s) :
    (fq p).toNat = p.sp.toNat - 0xa0 ∧ (fq p).toNat % 16 = 0 ∧ (fq p).toNat + 0xa0 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 0x10000 ≤ (fq p).toNat + 0xa0 ∧
    (∀ a, InRange (fq p) 0xa0 a → DrvScratch p a) ∧
    ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a := by
  obtain ⟨hscr, hlo, h48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  simp only [drvStackNeed] at hlo
  have e : (fq p).toNat = p.sp.toNat - 0xa0 := by
    unfold fq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨e, by omega, by omega, by omega, fun a ha => ?_, fun b a ha => (stack_facts (tokEntry_drvMem he b)).1 a ha⟩
  unfold InRange at ha; unfold DrvScratch stackBelow; omega

/-- The save area is read-write under `WInv`. -/
theorem save_rw {s Y : Bool → State} {R : BitVec 64 → Prop} (he : TokEntry H E C env p s)
    (hw : WInv p s R Y) (b : Bool) : RwN (Y b).mem (fq p + 0x40#64) 0x60 := fun i hi => by
  obtain ⟨e, -, h48, -, hin, hrw⟩ := fq_facts he
  have hs : DrvScratch p (fq p + 0x40#64 + BitVec.ofNat 64 i) := hin _ (by
    unfold InRange
    rw [Q786.toNat_add_ofNat _ _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]; omega)
  have := (hrw b _ hs).1
  exact isRw_of_pv (hw.pv b _).1 (hw.pv b _).2 this

theorem epiRegs_pub (p : DrvArgs) {s0 s1 : State} {R0 R1 : RegFile}
    (hs : ∀ i : BitVec 5, 18 < i.toNat → s0.regs.read i = s1.regs.read i)
    (hR : ∀ i : BitVec 5, 18 < i.toNat → R0.read i = R1.read i) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (epiRegs p s0 R0).read i = (epiRegs p s1 R1).read i := by
  intro i hi
  simp only [epiRegs, rd_w]
  by_cases e : i = 30#5
  · rw [if_pos e, if_pos e]
  rw [if_neg e, if_neg e]
  by_cases e : i = 29#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 27#5
  · rw [if_pos e, if_pos e]
  rw [if_neg e, if_neg e]
  by_cases e : i = 28#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 25#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 26#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 23#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 24#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 21#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 22#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 19#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  by_cases e : i = 20#5
  · rw [if_pos e, if_pos e]; exact hs _ (by decide)
  rw [if_neg e, if_neg e]
  exact hR i (by omega)

/-- The parse's failure exit `0x10029b8` (`mov w0, wzr`, the epilogue, `cbnz`, the malformed
exit). -/
theorem dso_fail (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {Y : Bool → State} (hw : WInv p s (slot p) Y)
    (hpc : ∀ b, (Y b).pc = 0x10029b8#64) (hsp : ∀ b, (Y b).sp = fq p)
    (hsv : ∀ b, Saved p (s b) (Y b).mem) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨-, hal, -, -, -, -⟩ := fq_facts he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  -- mov w0, wzr
  refine wstepA htl 0x19b8 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ u => { u with regs := u.regs.write 0#5 0#64, pc := 0x10029bc#64 }) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x19b8 (by decide) (by decide)) hw
    (fun b => (hpc b).trans rfl) (fun b => by rw [Q796.exec_movwzr _ _ rfl, hpc b]; rfl) ?_
  have hw1 : WInv p s (slot p) (fun b => { Y b with regs := (Y b).regs.write 0#5 0#64, pc := 0x10029bc#64 }) :=
    wInv_set hw (fun b => (Y b).regs.write 0#5 0#64) (fun b => (Y b).sp) (fun _ => 0x10029bc#64)
      (fun b => (Y b).pstate) (pub_write (R := fun b => (Y b).regs) (fun i hi => wInv_low hw i (by omega))
        0#5 0#64 (by decide))
  refine dso_epi htl (wInv_good hw1) (fun _ => rfl) hsp hal (save_rw he hw1) hsv ?_
  have hci := callInv_set hw1 (fun b => epiRegs p (s b) ((Y b).regs.write 0#5 0#64)) 0x1001bb0#64
    (fun b => (Y b).pstate) (fun i hi => ?_)
  · refine tag_fail hH hE he (R := slot p) (fun a ha => slot_mainLocals h48 ha) hci (fun _ => rfl)
      (fun b => ?_)
    show (epiRegs p (s b) ((Y b).regs.write 0#5 0#64)).read 0#5 = 0#64
    rfl
  · exact epiRegs_pub p (fun j hj => he.2.2.2.2.2.1 j (by simp [drvSec]; omega))
      (fun j hj => wInv_low hw1 j hj) i hi

/-- The failure exit from `0x10029bc` (the epilogue) with `w0 = 0` already. -/
theorem dso_fail0 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {Y : Bool → State} (hw : WInv p s (slot p) Y)
    (hpc : ∀ b, (Y b).pc = 0x10029bc#64) (hsp : ∀ b, (Y b).sp = fq p)
    (hsv : ∀ b, Saved p (s b) (Y b).mem) (h0 : ∀ b, (Y b).regs.read 0#5 = 0#64) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨-, hal, -, -, -, -⟩ := fq_facts he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  refine dso_epi htl (wInv_good hw) hpc hsp hal (save_rw he hw) hsv ?_
  have hci := callInv_set hw (fun b => epiRegs p (s b) (Y b).regs) 0x1001bb0#64
    (fun b => (Y b).pstate) (fun i hi => ?_)
  · refine tag_fail hH hE he (R := slot p) (fun a ha => slot_mainLocals h48 ha) hci (fun _ => rfl)
      (fun b => ?_)
    show (epiRegs p (s b) (Y b).regs).read 0#5 = 0#64
    simp only [epiRegs, rd_w]
    exact h0 b
  · exact epiRegs_pub p (fun j hj => he.2.2.2.2.2.1 j (by simp [drvSec]; omega))
      (fun j hj => wInv_low hw j hj) i hi

/-- The scratch-or-slot region of `do_seal_open`'s parse. -/
def slotS (p : DrvArgs) (a : BitVec 64) : Prop := slot p a ∨ DrvScratch p a

theorem winv_slot {s Y : Bool → State} (hw : WInv p s (slotS p) Y) : WInv p s (slot p) Y :=
  callInv_frame hw (fun a h => by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: flat states in `do_seal_open`'s frame (`sp = fq p = p.sp - 0xa0`)

`sst p U R pc ps m`: the state `U` with registers `R`, `sp = fq p`, `pc`, flags `ps`, memory `m`.
`sstepR` (a register/flags instruction to the next `pc`), `sstepP` (to any `pc`), `sstp` (an `stp`
into the frame), `winv_store32` (a public 32-bit store into the region), `tok_memS` (the token's
bytes). Ports of the `do_vec` job's `vst`/`vstepR`/`vstp` (q850 Task B) to this frame.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A state of `do_seal_open` written flat over the entry state `U`. -/
def sst (p : DrvArgs) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory) : State :=
  { U with regs := R, sp := fq p, pc := pc, pstate := ps, mem := m }

/-- The `pc` of offset `o`. -/
abbrev pcO (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

theorem winv_eq {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y Y' : Bool → State}
    (e : ∀ b, Y b = Y' b) (h : WInv p s₀ R Y) : WInv p s₀ R Y' := by
  have : Y = Y' := funext e
  subst this; exact h

theorem spub {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

/-- A register/flags-only instruction on flat states, to any `pc`. -/
theorem sstepP {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : pcO o ≠ loopHead ∧ pcO o ≠ mainEpilogue)
    (hW : WInv p s₀ R (fun b => sst p (U b) (Ra b) (pcO o) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (sst p (U b) (Ra b) (pcO o) (psa b) (m b)) =
      sst p (U b) (Rb b) pc' (psb b) (m b))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rb false).read j = (Rb true).read j)
    (h : WInv p s₀ R (fun b => sst p (U b) (Rb b) pc' (psb b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rb b) pc' (psb b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (psa b) (m b)) Q :=
  wstepA htl o i (fun b _ => sst p (U b) (Rb b) pc' (psb b) (m b))
    hdec ho h4 hi hcov hbase hnl hW (fun _ => rfl) hx
    (h (winv_eq (fun b => rfl) (wInv_set hW Rb (fun _ => fq p) (fun _ => pc') psb hpub)))

/-- A register/flags-only instruction on flat states, to the next `pc`. -/
theorem sstepR {s₀ U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : pcO o ≠ loopHead ∧ pcO o ≠ mainEpilogue)
    (hW : WInv p s₀ R (fun b => sst p (U b) (Ra b) (pcO o) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (sst p (U b) (Ra b) (pcO o) (psa b) (m b)) =
      sst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b))
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rb false).read j = (Rb true).read j)
    (h : WInv p s₀ R (fun b => sst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (psa b) (m b)) Q :=
  sstepP htl o i Ra Rb psa psb m _ hdec ho h4 hi hcov hbase hnl hW hx hpub h

/-! ## The frame -/

theorem scr_fq (he : TokEntry H E C env p s) (o i : Nat) (hoi : o + i < 0xa0) :
    DrvScratch p (fq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨e, -, h48, -, hin, -⟩ := fq_facts he
  apply hin
  have e1 : (fq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (fq p).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Q786.toNat_add_ofNat _ _ (by omega)]
  unfold InRange; omega

theorem rwN_fq (he : TokEntry H E C env p s) {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (hs : s₀ = s) (hW : WInv p s₀ R Y) (b : Bool) (o n : Nat) (ho : o + n ≤ 0xa0) :
    RwN (Y b).mem (fq p + BitVec.ofNat 64 o) n := fun i hi => by
  subst hs
  obtain ⟨-, -, -, -, -, hstk⟩ := fq_facts he
  have hs := scr_fq he o i (by omega)
  exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hstk b _ hs).1

/-- `stp xa, xc, [sp, #oo]` in `do_seal_open`'s frame on flat states. -/
theorem sstp (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat) (a c : BitVec 5)
    (oo oo8 : Nat) (e8 : oo + 8 = oo8) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (va vc : Bool → BitVec 64) (hva : ∀ b, (Ra b).read a = va b) (hvc : ∀ b, (Ra b).read c = vc b)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : pcO o ≠ loopHead ∧ pcO o ≠ mainEpilogue)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hoo : oo + 16 ≤ 0xa0)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        (((m b).write64 (fq p + BitVec.ofNat 64 oo) (va b)).write64 (fq p + BitVec.ofNat 64 oo8) (vc b))) →
      TReach k St (fun b => sst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        (((m b).write64 (fq p + BitVec.ofNat 64 oo) (va b)).write64 (fq p + BitVec.ofNat 64 oo8) (vc b))) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  subst e8
  obtain ⟨-, hqal, -, -, -, hstk⟩ := fq_facts he
  let Y : Bool → State := fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((fq p) &&& 0b1111#64) == 0#64) = true
    exact spAligned_of hqal
  let ea := fq p + BitVec.ofNat 64 oo
  have hw1 : ∀ b, RwN (Y b).mem ea 8 := fun b => rwN_fq he rfl hW b oo 8 (by omega)
  have hw2 : ∀ b, RwN (Y b).mem (ea + 8#64) 8 := fun b => by
    rw [q_add8]; exact rwN_fq he rfl hW b (oo + 8) 8 (by omega)
  have hea : ∀ b, (Y b).sp + BitVec.ofNat 64 oo = ea := fun b => rfl
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b _ =>
      sst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        (((m b).write64 (fq p + BitVec.ofNat 64 oo) (va b)).write64 (fq p + BitVec.ofNat 64 (oo + 8)) (vc b)))
    hdec rfl ho h4 (by simp) (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2)
    (fun b => by
      rw [exec_stp _ _ _ _ _ ha hc (hqa b) (hea b) (hw1 b) (hw2 b), q_add8]
      show sst p (U b) (Ra b) (pcO o + 4#64) (ps b) (((m b).write64 _ ((Ra b).read a)).write64 _ ((Ra b).read c)) = _
      rw [hva b, hvc b, pc_add4 _ o rfl])
    (fun b => eff_stp _ _ _ _ _ _ (wInv_good hW b).2.2 (hqa b) (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have ni : ∀ (j i : Nat), j + i < 0xa0 → ¬ InImage (fq p + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    fun j i hji => (hstk false _ (scr_fq he j i hji)).2
  have hW1 := wInv_store hW ea va (fun _ => 0#64) hw1
    (fun i hi => Or.inr (scr_fq he oo i (by omega))) (fun i hi => scr_fq he oo i (by omega))
    (fun i hi => ni oo i (by omega))
  have hW2 := wInv_store hW1 (fq p + BitVec.ofNat 64 (oo + 8)) vc (fun _ => pcO (o + 4))
    (fun b => by
      have := hw2 b; rw [q_add8] at this
      exact fun i hi => isRw_of_pv (write64_pv _ (hw1 b) _).1 (write64_pv _ (hw1 b) _).2 (this i hi))
    (fun i hi => Or.inr (scr_fq he (oo + 8) i (by omega))) (fun i hi => scr_fq he (oo + 8) i (by omega))
    (fun i hi => ni (oo + 8) i (by omega))
  exact h (winv_eq (fun b => rfl) hW2)

/-- The region `slotS` is off the image and read-write. -/
theorem slotS_facts (he : TokEntry H E C env p s) {Y : Bool → State} {R : BitVec 64 → Prop}
    (hW : WInv p s R Y) :
    (∀ x, slotS p x → ¬ InImage x) ∧ ∀ b x, slotS p x → IsRw (Y b).mem x := by
  obtain ⟨-, -, -, -, -, hstk⟩ := fq_facts he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  refine ⟨fun x hx => ?_, fun b x hx => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he false
      exact env.others_offImage _ (hreg _ (Or.inl (slot_mainFrame h48 hx))).1
    · exact (hstk false x hx).2
  · have h0 : IsRw (s b).mem x := by
      rcases hx with hx | hx
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
        exact (hreg _ (Or.inl (slot_mainFrame h48 hx))).2
      · exact (hstk b x hx).1
    exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 h0

/-- A 32-bit store of a public value into the region `slotS` keeps `WInv`. -/
theorem winv_store32 (he : TokEntry H E C env p s) {Y : Bool → State}
    (hW : WInv p s (slotS p) Y) (ea : BitVec 64) (v : BitVec 32) (pcf : BitVec 64)
    (hw : ∀ b, RwN (Y b).mem ea 4) (hR : ∀ i, i < 4 → slotS p (ea + BitVec.ofNat 64 i)) :
    WInv p s (slotS p) (fun b => { Y b with mem := (Y b).mem.write32 ea v, pc := pcf }) := by
  obtain ⟨hni, hrw⟩ := slotS_facts he hW
  have := callInv_mem hW (fun b => (Y b).mem.write32 ea v) 0#64
    (fun b => code_write32 v (hW.good b).1 (hw b))
    (fun b x => write32_pv v (hw b) x)
    (fun b x hx => read8_write32_off _ _ _ _ (off_of_ne4 fun i hi e => hx (e ▸ hR i hi)))
    hni (fun b x hx => (hrw b x hx).1)
    (fun x hx => read8_write32_congr ea v x (hW.low.2.2.2.2.2.2.1 x hx))
  exact this

/-- The token's bytes under `WInv` for `slotS`. -/
theorem tok_memS (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (slotS p) Y)
    (b : Bool) (i : Nat) (hi : i ≤ (tokStr p).length) :
    (Y b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    (Y b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hR : ROk p (slotS p) := by
    intro a ha
    rcases ha with ha | ha
    · exact rOk_slot (tokEntry_drvMem he false) a ha
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -⟩ :=
        tokEntry_drvMem he false
      exact ⟨fun hm => hdisj a (Or.inr ha) hm, env.others_offImage a (hreg a (Or.inr ha)).1⟩
  have hc := tok_at he hR hW b
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the inlined digit loops of `do_seal_open`

All five loops (`0x10029f4`, `0x1002aa0`, `0x1002af8`, `0x1002b50`, `0x1002bac`) are
```
o      and   wdg, wc, #0xf
o+4    sub   xc, xK, xdg
o+8    umulh xc, xc, xM
o+12   cmp   xA, xc
o+16   b.hi  fail                  ; x * 10 + d > 2^40
o+20   madd  xA, xA, xT, xdg
o+24   ldurb wc, [x8, #off]
o+28   add   x8, x8, #1
o+32   sub   wdg, wc, #0x30
o+36   cmp   wdg, #10
o+40   b.cc  o
```
`sdcore`: the first six (a port of the `do_vec` job's `dcore`); `dg_loop`: the whole loop against
the specification's `digits`, generic in `o`, the registers and `off`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The six shared instructions of the digit loops. -/
theorem sdcore {U : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) (o : Nat)
    (c dg K M T A : BitVec 5) (off tgt : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr c) (.gpr K) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr c) (.gpr c) (.gpr M) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr c) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI off))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr T) (.gpr dg)))
    (hr1 : 0x1950 ≤ o) (hr2 : o + 24 ≤ 0x3000) (h4 : o % 4 = 0)
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (hK31 : (K == 31#5) = false)
    (hM31 : (M == 31#5) = false) (hT31 : (T == 31#5) = false) (hA31 : (A == 31#5) = false)
    (dc : dg ≠ c) (Kd : K ≠ dg) (Mc : M ≠ c) (Md : M ≠ dg) (Ac : A ≠ c) (Ad : A ≠ dg)
    (Tc : T ≠ c) (Td : T ≠ dg)
    (ch : BitVec 8) (hdig : isDig ch) (x : Nat) (hx : x ≤ maxLen)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (hKv : ∀ b, (Ra b).read K = 0x10000000000#64)
    (hMv : ∀ b, (Ra b).read M = 0x199999999999999a#64) (hTv : ∀ b, (Ra b).read T = 10#64)
    (hAv : ∀ b, (Ra b).read A = BitVec.ofNat 64 x)
    (hpub : ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Ra false).read j = (Ra true).read j)
    (htgt : pcO (o + 4 + 4 + 4 + 4) + off = tgt)
    (hW : WInv p s R (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (hF : maxLen < x * 10 + (ch.toNat - 48) → ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rf false).read j = (Rf true).read j) →
      WInv p s R (fun b => sst p (U b) (Rf b) tgt (psf b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rf b) tgt (psf b) (m b)) Q)
    (hN : x * 10 + (ch.toNat - 48) ≤ maxLen → ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read A = BitVec.ofNat 64 (x * 10 + (ch.toNat - 48))) →
      (∀ b i, i ≠ c → i ≠ dg → i ≠ A → (Rn b).read i = (Ra b).read i) →
      (∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (Rn false).read j = (Rn true).read j) →
      WInv p s R (fun b => sst p (U b) (Rn b) (pcO (o + 4 + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rn b) (pcO (o + 4 + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hd9 : ch.toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hxle : x ≤ 0x10000000000 := by rw [maxLen_eq] at hx; exact hx
  generalize hd : ch.toNat - 48 = d at hd9 hF hN
  -- and wdg, wc, #0xf
  let R1 : Bool → RegFile := fun b => (Ra b).write dg (BitVec.ofNat 64 d)
  have pR1 := spub (R := Ra) hpub dg (BitVec.ofNat 64 d)
  refine sstepR htl o _ Ra R1 ps ps m h0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (nl_29 o (by omega) (by omega)) hW
    (fun b => by
      rw [exec_andwI _ _ _ _ hdg31 hc31]; simp only [sst]; rw [pc_add4 _ o rfl, hcv b, b_and _ hdig, hd])
    pR1 fun hW1 => ?_
  -- sub xc, xK, xdg
  let R2 : Bool → RegFile := fun b => (R1 b).write c (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := spub (R := R1) pR1 c (0x10000000000#64 - BitVec.ofNat 64 d)
  refine sstepR htl (o + 4) _ R1 R2 ps ps m h1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by omega) (by omega)) hW1 (fun b => by
      rw [exec_subr _ _ _ _ hc31 hK31 hdg31]; simp only [sst]; rw [pc_add4 _ (o + 4) rfl]
      rw [show (R1 b).read K = 0x10000000000#64 by rw [rwn _ _ Kd]; exact hKv b,
        show (R1 b).read dg = BitVec.ofNat 64 d from rws _ _ _])
    pR2 fun hW2 => ?_
  -- umulh xc, xc, xM
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write c (BitVec.ofNat 64 q)
  have pR3 := spub (R := R2) pR2 c (BitVec.ofNat 64 q)
  refine sstepR htl (o + 4 + 4) _ R2 R3 ps ps m h2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by omega) (by omega)) hW2 (fun b => by
      rw [exec_umulh _ _ _ _ hc31 hc31 hM31]; simp only [sst]; rw [pc_add4 _ (o + 4 + 4) rfl]
      rw [show (R2 b).read c = 0x10000000000#64 - BitVec.ofNat 64 d from rws _ _ _,
        show (R2 b).read M = 0x199999999999999a#64 by
          rw [rwn _ _ Mc, rwn _ _ Md]; exact hMv b]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this])
    pR3 fun hW3 => ?_
  -- cmp xA, xc
  let ps4 : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)
  have eA3 : ∀ b, (R3 b).read A = BitVec.ofNat 64 x := fun b => by
    rw [rwn _ _ Ac, rwn _ _ Ac, rwn _ _ Ad]; exact hAv b
  refine sstepR htl (o + 4 + 4 + 4) _ R3 R3 ps ps4 m h3 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW3 (fun b => by
      rw [exec_cmpx _ _ _ hA31 hc31]; simp only [sst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl]
      rw [eA3 b, show (R3 b).read c = BitVec.ofNat 64 q from rws _ _ _])
    pR3 fun hW4 => ?_
  have hcond : ConditionHolds .HI (ps4 false) = decide (x * 10 + d > maxLen) := by
    show ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) = _
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · refine sstepP htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m tgt h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = true := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_true hov
        rw [exec_bcond]; simp only [sst, hT, if_true]; rw [htgt])
      pR3 (hF hov R3 ps4 pR3)
  · have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    refine sstepR htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m h4' (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = false := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_false hov
        rw [exec_bcond]; simp only [sst, hT, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl])
      pR3 fun hW5 => ?_
    -- madd xA, xA, xT, xdg
    let R6 : Bool → RegFile := fun b => (R3 b).write A (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := spub (R := R3) pR3 A (BitVec.ofNat 64 (x * 10 + d))
    refine sstepR htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R6 ps4 ps4 m h5 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW5 (fun b => by
        rw [exec_madd' _ _ _ _ _ hA31 hA31 hT31 hdg31]; simp only [sst]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, eA3 b,
          show (R3 b).read dg = BitVec.ofNat 64 d by rw [rwn _ _ dc, rwn _ _ dc]; exact rws _ _ _,
          show (R3 b).read T = 10#64 by rw [rwn _ _ Tc, rwn _ _ Tc, rwn _ _ Td]; exact hTv b,
          madd_val x d hxd'])
      pR6 fun hW6 => hN hxd R6 ps4 (fun b => rws _ _ _) (fun b i hic hid hiA => by
        rw [rwn _ _ hiA, rwn _ _ hic, rwn _ _ hic, rwn _ _ hid]) pR6 hW6

/-- `ldurb wc, [x8, #off]` of a token byte on flat states. -/
theorem sldb (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c : BitVec 5) (off : BitVec 64) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr c) (.UnscaledOffset (.gpr 8#5) off)))
    (hr1 : 0x1950 ≤ o) (hr2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0) (hc31 : (c == 31#5) = false)
    (hc18 : c.toNat ≤ 18) (j : Nat) (hj : j ≤ (tokStr p).length)
    (hP : ∀ b, (Ra b).read 8#5 + off = tokAddr p + BitVec.ofNat 64 j)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => sst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => sst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hb := fun b => tok_memS he hW b j hj
  refine tstepLdr (pcO o) o .W32 .B8 c (.UnscaledOffset (.gpr 8#5) off)
    (tokAddr p + BitVec.ofNat 64 j) (fun _ => zb8 (tb p j)) hdec rfl (by omega) h4 hc31
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (nl_29 o (by omega) (by omega)).1
      (nl_29 o (by omega) (by omega)).2)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [hP b])
    (fun b => (hb b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(hb b).1]; exact zx_ldb _) ?_
  have e : ∀ b, ({ sst p (U b) (Ra b) (pcO o) (ps b) (m b) with
      regs := (sst p (U b) (Ra b) (pcO o) (ps b) (m b)).regs.write c (zb8 (tb p j)),
      pc := pcO o + 4#64 } : State) = sst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  exact winv_eq (fun b => rfl) (wInv_set hW (fun b => (Ra b).write c (zb8 (tb p j))) (fun _ => fq p)
    (fun _ => pcO (o + 4)) ps (fun i hi => by
      have hic : i ≠ c := fun e => hi (e ▸ hc18)
      rw [rwn _ _ hic, rwn _ _ hic]; exact wInv_low hW i (by omega)))

theorem kval : ((0x0100#16 : BitVec 16).zeroExtend 64 <<< 32 : BitVec 64) = 0x10000000000#64 := by decide
theorem mval : (0x9999999999999999#64 ^^^ 0x8000000000000003#64 : BitVec 64) = 0x199999999999999a#64 := by decide
theorem tval : ((0x000a#16 : BitVec 16).zeroExtend 64 : BitVec 64) = 10#64 := by decide

theorem pc_back40 (o : Nat) (h : o < 2 ^ 40) :
    BitVec.ofNat 64 (0x1001000 + (o + 24 + 4 + 4 + 4 + 4)) + 0xffffffffffffffd8#64 =
      BitVec.ofNat 64 (0x1001000 + o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Registers outside `x0`-`x18` equal in the two runs. -/
abbrev Pub (R : Bool → RegFile) : Prop := ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R false).read j = (R true).read j

theorem cc_dig (ch : BitVec 8) :
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12) = decide (isDig ch) := b_cc ch

theorem digits_end {x : Nat} {j : Nat} (hj : j ≤ (tokStr p).length) (hn : ¬ isDig (tb p j)) :
    digits maxLen x true ((tokStr p).drop j) = some (x, true, (tokStr p).drop j) := by
  rcases Nat.lt_or_ge j (tokStr p).length with hl | hl
  · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hn)]
  · rw [List.drop_of_length_le hl, digits_nil']

/-- **The digit loop** at `o` (registers `c`, `dg`, `K`, `M`, `T`, `A`, cursor `x8` with
`ldurb wc, [x8, #off]`), from the token's digit `i` with the value so far `x`: to `tgt` (the
value overflows `maxLen`) or to `o + 44` at the first non-digit `j`, with the value `x'` of
`digits`. -/
theorem dg_loop (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c dg K M T A : BitVec 5) (off offh tgt : BitVec 64) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr c) (.gpr K) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr c) (.gpr c) (.gpr M) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr c) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI offh))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr T) (.gpr dg)))
    (h6 : decode (word (o + 24)) = some (.ldr .W32 .B8 false (.gpr c) (.UnscaledOffset (.gpr 8#5) off)))
    (h7 : decode (word (o + 28)) = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false))
    (h8 : decode (word (o + 32)) = some (.addSubImm .W32 .SUB (.gpr dg) (.gpr c) 0x030#12 false))
    (h9 : decode (word (o + 36)) = some (.addSubImm .W32 .SUBS .xzr (.gpr dg) 0x00a#12 false))
    (h10 : decode (word (o + 40)) = some (.bCond .CC 0xffffffffffffffd8#64))
    (hr1 : 0x1950 ≤ o) (hr2 : o + 44 ≤ 0x3000) (h4 : o % 4 = 0)
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (hK31 : (K == 31#5) = false)
    (hM31 : (M == 31#5) = false) (hT31 : (T == 31#5) = false) (hA31 : (A == 31#5) = false)
    (hc18 : c.toNat ≤ 18) (hdg18 : dg.toNat ≤ 18)
    (dc : dg ≠ c) (Kd : K ≠ dg) (Kc : K ≠ c) (Mc : M ≠ c) (Md : M ≠ dg) (Ac : A ≠ c) (Ad : A ≠ dg)
    (Tc : T ≠ c) (Td : T ≠ dg) (KA : K ≠ A) (MA : M ≠ A) (TA : T ≠ A)
    (c8 : c ≠ 8#5) (dg8 : dg ≠ 8#5) (A8 : A ≠ 8#5) (K8 : K ≠ 8#5) (M8 : M ≠ 8#5) (T8 : T ≠ 8#5)
    (htgt : pcO (o + 4 + 4 + 4 + 4) + offh = tgt)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (slotS p) (fun b => sst p (U b) (Rf b) tgt (psf b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rf b) tgt (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read c = zb8 (tb p i)) → (∀ b, (Ra b).read K = 0x10000000000#64) →
    (∀ b, (Ra b).read M = 0x199999999999999a#64) → (∀ b, (Ra b).read T = 10#64) →
    (∀ b, (Ra b).read A = BitVec.ofNat 64 x) →
    (∀ b, (Ra b).read 8#5 + off = tokAddr p + BitVec.ofNat 64 (i + 1)) → Pub Ra →
    WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read A = BitVec.ofNat 64 x') → (∀ b, (Rn b).read c = zb8 (tb p j)) →
      (∀ b, (Rn b).read 8#5 + off = tokAddr p + BitVec.ofNat 64 (j + 1)) →
      (∀ b r, r ≠ c → r ≠ dg → r ≠ A → r ≠ 8#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (slotS p) (fun b => sst p (U b) (Rn b) (pcO (o + 44)) (psn b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rn b) (pcO (o + 44)) (psn b) (m b)) Q) →
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn hi; omega
  | succ n ih =>
  intro i x Ra ps hn hi hdig hx hcv hKv hMv hTv hAv hP hpub hW hD
  have hd9 : (tb p i).toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  refine sdcore htl o c dg K M T A offh tgt Ra ps m h0 h1 h2 h3 h4' h5 hr1 (by omega) h4
    hc31 hdg31 hK31 hM31 hT31 hA31 dc Kd Mc Md Ac Ad Tc Td (tb p i) hdig x hx hcv hKv hMv hTv hAv
    hpub htgt hW (fun _ => hF) ?_
  intro hxd Rn psn hAn hon pRn hW6
  have e24 : o + 4 + 4 + 4 + 4 + 4 + 4 = o + 24 := by omega
  rw [e24] at hW6 ⊢
  generalize hd : (tb p i).toNat - 48 = d at hxd hAn hd9
  have hon8 : ∀ b, (Rn b).read 8#5 = (Ra b).read 8#5 := fun b => hon b _ (Ne.symm c8) (Ne.symm dg8) (Ne.symm A8)
  -- ldurb wc, [x8, #off]
  have hi1 : i + 1 ≤ (tokStr p).length := hi
  refine sldb he htl (o + 24) c off Rn psn m h6 (by omega) (by omega) (by omega) hc31 hc18 (i + 1) hi1
    (fun b => by rw [hon8 b]; exact hP b) hW6 fun hW7 => ?_
  let ch := tb p (i + 1)
  let R7 : Bool → RegFile := fun b => (Rn b).write c (zb8 ch)
  -- add x8, x8, #1
  let R8 : Bool → RegFile := fun b => (R7 b).write 8#5 ((Rn b).read 8#5 + 1#64)
  have pR7 : Pub R7 := spub pRn c (zb8 ch)
  have pR8 : Pub R8 := pubW pR7 8#5 (fun b => (Rn b).read 8#5 + 1#64) (Or.inl (by decide))
  refine sstepR htl (o + 24 + 4) _ R7 R8 psn psn m (by rw [show o + 24 + 4 = o + 28 by omega]; exact h7)
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW7
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ (o + 24 + 4) rfl,
        show (R7 b).read 8#5 = (Rn b).read 8#5 by rw [rwn _ _ (Ne.symm c8)]]
      rfl)
    pR8 fun hW8 => ?_
  -- sub wdg, wc, #0x30
  let R9 : Bool → RegFile := fun b => (R8 b).write dg (subwI (zb8 ch) 0x030#12)
  have pR9 : Pub R9 := spub pR8 dg _
  have e7c : ∀ b, (R8 b).read c = zb8 ch := fun b => by rw [rwn _ _ c8]; exact rws _ _ _
  refine sstepR htl (o + 24 + 4 + 4) _ R8 R9 psn psn m
    (by rw [show o + 24 + 4 + 4 = o + 32 by omega]; exact h8)
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW8
    (fun b => by
      rw [exec_subwI _ _ _ _ hdg31 hc31]; simp only [sst]
      rw [pc_add4 _ (o + 24 + 4 + 4) rfl, e7c b])
    pR9 fun hW9 => ?_
  -- cmp wdg, #10
  let ps10 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine sstepR htl (o + 24 + 4 + 4 + 4) _ R9 R9 psn ps10 m
    (by rw [show o + 24 + 4 + 4 + 4 = o + 36 by omega]; exact h9)
    (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW9
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ hdg31]; simp only [sst]
      rw [pc_add4 _ (o + 24 + 4 + 4 + 4) rfl, show (R9 b).read dg = subwI (zb8 ch) 0x030#12 from rws _ _ _])
    pR9 fun hW10 => ?_
  -- register facts after the iteration
  have e9c : ∀ b, (R9 b).read c = zb8 ch := fun b => by rw [rwn _ _ (Ne.symm dc)]; exact e7c b
  have e9o : ∀ b r, r ≠ c → r ≠ dg → r ≠ A → r ≠ 8#5 → (R9 b).read r = (Ra b).read r :=
    fun b r h1 h2 h3 h8 => by rw [rwn _ _ h2, rwn _ _ h8, rwn _ _ h1]; exact hon b r h1 h2 h3
  have e9A : ∀ b, (R9 b).read A = BitVec.ofNat 64 (x * 10 + d) := fun b => by
    rw [rwn _ _ Ad, rwn _ _ A8, rwn _ _ Ac]; exact hAn b
  have e98 : ∀ b, (R9 b).read 8#5 + off = tokAddr p + BitVec.ofNat 64 (i + 1 + 1) := fun b => by
    rw [rwn _ _ (Ne.symm dg8), rws, hon8 b, BitVec.add_assoc, BitVec.add_comm 1#64 off,
      ← BitVec.add_assoc, hP b, addr_succ]
  have hdg : digit? (tb p i) = some d := by rw [← hd]; exact digit?_of hdig
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [tok_drop_cons hi, digits_cons_dig hdg (by omega)]
  have hcc : ∀ b, ConditionHolds .CC (ps10 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · -- b.cc taken: the next digit
    have hT : ∀ b, ConditionHolds .CC (ps10 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    refine sstepP htl (o + 24 + 4 + 4 + 4 + 4) _ R9 R9 ps10 ps10 m (pcO o)
      (by rw [show o + 24 + 4 + 4 + 4 + 4 = o + 40 by omega]; exact h10)
      (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW10
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [pc_back40 o (by omega)])
      pR9 fun hW11 => ?_
    have hi2 : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    refine ih (i + 1) (x * 10 + d) R9 ps10 (by omega) hi2 hdc hxd e9c
      (fun b => by rw [e9o b K Kc Kd KA K8]; exact hKv b)
      (fun b => by rw [e9o b M Mc Md MA M8]; exact hMv b)
      (fun b => by rw [e9o b T Tc Td TA T8]; exact hTv b) e9A e98 pR9 hW11 ?_
    intro x' j Rn' psn' hdj hij hjl hnd hx' hA' hc' h8' ho' pRn' hW'
    refine hD x' j Rn' psn' (by rw [hstep]; exact hdj) (by omega) hjl hnd hx' hA' hc' h8'
      (fun b r h1 h2 h3 h8 => by rw [ho' b r h1 h2 h3 h8]; exact e9o b r h1 h2 h3 h8) pRn' hW'
  · -- falls through: the end of the digits
    have hT : ∀ b, ConditionHolds .CC (ps10 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    refine sstepR htl (o + 24 + 4 + 4 + 4 + 4) _ R9 R9 ps10 ps10 m
      (by rw [show o + 24 + 4 + 4 + 4 + 4 = o + 40 by omega]; exact h10)
      (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW10
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 24 + 4 + 4 + 4 + 4) rfl])
      pR9 fun hW11 => ?_
    rw [show o + 24 + 4 + 4 + 4 + 4 + 4 = o + 44 by omega] at hW11 ⊢
    exact hD (x * 10 + d) (i + 1) R9 ps10 (by rw [hstep]; exact digits_end hi1 hdc) (by omega) hi1 hdc hxd
      e9A e9c e98 e9o pR9 hW11

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the specification side of the parse

`soBody sealing r`: `parseTok`'s branch for `seal:`/`open:` followed by `r`; `parse_so`;
`fields_snoc` (one more field); `so_ok` (five fields and the in-place tail give the token).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

namespace Q850.Seal

/-- The body of `parseTok` for `seal:` (`sealing`) or `open:` followed by `r`. -/
def soBody (sealing : Bool) (r : Bytes) : Option Tok := do
  let (vs, r) ← fields 5 (ascii ':' :: r)
  let ip ← inplaceTail r
  match vs with
  | [s, n, ad, i, mo] => pure (if sealing then .sealCall s n ad i mo ip else .openCall s n ad i mo ip)
  | _ => none

theorem parse_so {t0 r : Bytes} (sealing : Bool) (h : t0.takeWhile (· ≠ 0#8) = litSO sealing ++ r) :
    parseTok t0 = soBody sealing r := by
  cases sealing
  · have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litOpen ++ r := h
    unfold parseTok
    rw [h']
    rfl
  · have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litSeal ++ r := h
    unfold parseTok
    rw [h']
    rfl

theorem fields_snoc : ∀ (k : Nat) (s : Bytes) (vs : List Nat) (r : Bytes) (x : Nat) (r' : Bytes),
    fields k s = some (vs, r) → field maxLen r = some (x, r') → fields (k + 1) s = some (vs ++ [x], r')
  | 0, s, vs, r, x, r', h1, h2 => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [fields, h2, List.nil_append]
    rfl
  | k + 1, s, vs, r, x, r', h1, h2 => by
    rw [fields] at h1 ⊢
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h1; cases h1
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
      rcases hk : fields k r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h1; cases h1
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have := fields_snoc k r1 vs1 _ x r' hk h2
        simp only [this, Option.bind_some, Option.pure_def, List.cons_append]

/-- The token after five fields and the in-place tail. -/
theorem so_ok {sealing : Bool} {r rest : Bytes} {s n ad i mo : Nat} {ip : Bool}
    (hf : fields 5 (ascii ':' :: r) = some ([s, n, ad, i, mo], rest)) (hip : inplaceTail rest = some ip) :
    soBody sealing r = some (if sealing then .sealCall s n ad i mo ip else .openCall s n ad i mo ip) := by
  simp only [soBody, hf, hip, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem ip_nil : inplaceTail [] = some false := rfl

theorem ip_p : inplaceTail [0x3a#8, 0x70#8] = some true := by decide

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `do_seal_open`'s prologue, `0x100297c`-`0x10029f0`

```
197c sub  sp, sp, #0xa0             19a4 b.ne 19b8               ; never: t[4] = ':'
1980 ldrb w8, [x0, #4]              19a8 ldrb w9, [x0, #5]
1984 stp  x29, x30, [sp, #0x40]     19ac sub  w8, w9, #0x3a
1988 add  x29, sp, #0x40            19b0 cmn  w8, #10
198c stp  x28, x27, [sp, #0x50]     19b4 b.cs 19dc               ; t[5] a digit, else 19b8
1990 cmp  w8, #0x3a                 19dc mov  x11, #0x9999999999999999
1994 stp  x26, x25, [sp, #0x60]     19e0 mov  x26, xzr
1998 stp  x24, x23, [sp, #0x70]     19e4 add  x8, x0, #11
199c stp  x22, x21, [sp, #0x80]     19e8 mov  x10, #0x10000000000
19a0 stp  x20, x19, [sp, #0x90]     19ec eor  x11, x11, #0x8000000000000003
                                    19f0 mov  w12, #10
```
`pro_l1`: from `SIn` to the first digit loop's head `0x10029f4` (`L1`) or the failure exit.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A load of a value known in both runs, on flat states (registers `x0`-`x18`). -/
theorem sldr {U : Bool → State} (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth)
    (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (hr1 : 0x1950 ≤ o) (hr2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0) (hd31 : (d == 31#5) = false)
    (hd18 : d.toNat ≤ 18)
    (hal : ∀ b, checkAddrSPAligned (sst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (sst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = (ea, none))
    (hrd : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((m b).readSized sz false ea) = v)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => sst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => sst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  refine tstepLdr (pcO o) o w sz d addr ea (fun _ => v) hdec rfl (by omega) h4 hd31
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (nl_29 o (by omega) (by omega)).1
      (nl_29 o (by omega) (by omega)).2) hal hea hrd hv ?_
  have e : ∀ b, ({ sst p (U b) (Ra b) (pcO o) (ps b) (m b) with
      regs := (sst p (U b) (Ra b) (pcO o) (ps b) (m b)).regs.write d v,
      pc := pcO o + 4#64 } : State) = sst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  exact winv_eq (fun b => rfl) (wInv_set hW (fun b => (Ra b).write d v) (fun _ => fq p)
    (fun _ => pcO (o + 4)) ps (fun i hi => by
      have hid : i ≠ d := fun e => hi (e ▸ hd18)
      rw [rwn _ _ hid, rwn _ _ hid]; exact wInv_low hW i (by omega)))

/-- `ldrb wd, [xn, #j]` of the token's byte `j` (`xn` the token's address). -/
theorem sldbT (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (d n : BitVec 5) (j : Nat) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr n) (BitVec.ofNat 64 j))))
    (hr1 : 0x1950 ≤ o) (hr2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0) (hd31 : (d == 31#5) = false)
    (hn31 : (n == 31#5) = false) (hd18 : d.toNat ≤ 18) (hj : j ≤ (tokStr p).length)
    (hn : ∀ b, (Ra b).read n = tokAddr p)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => sst p (U b) ((Ra b).write d (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => sst p (U b) ((Ra b).write d (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hb := fun b => tok_memS he hW b j hj
  refine sldr htl o .W32 .B8 d _ (tokAddr p + BitVec.ofNat 64 j) _ Ra ps m hdec hr1 hr2 h4 hd31 hd18
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hn31])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst, hn31, Bool.false_eq_true, if_false]
      rw [hn b])
    (fun b => (hb b).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j from (hb b).1]; exact zx_ldb _) hW h

/-- A read after a write at offsets `a`, `c` from one base, equal or apart. -/
theorem rdw (m : Memory) (q v : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a = c ∨ a + 8 ≤ c ∨ c + 8 ≤ a) :
    (m.write64 (q + BitVec.ofNat 64 c) v).read64 (q + BitVec.ofNat 64 a) =
      if a = c then v else m.read64 (q + BitVec.ofNat 64 a) := by
  by_cases e : a = c
  · subst e; rw [if_pos rfl, read64_write64_same]
  · rw [if_neg e]
    exact read64_write64_apart _ _ _ _ (apart_q _ _ _ ha hc (h.resolve_left e))

/-- The memory after the prologue's six `stp` (registers `r` at the entry). -/
def proM (p : DrvArgs) (m : Memory) (r : RegFile) : Memory :=
  (((((((((((m.write64 (fq p + BitVec.ofNat 64 0x40) (r.read 29#5)).write64 (fq p + BitVec.ofNat 64 0x48) (r.read 30#5)).write64
    (fq p + BitVec.ofNat 64 0x50) (r.read 28#5)).write64 (fq p + BitVec.ofNat 64 0x58) (r.read 27#5)).write64
    (fq p + BitVec.ofNat 64 0x60) (r.read 26#5)).write64 (fq p + BitVec.ofNat 64 0x68) (r.read 25#5)).write64
    (fq p + BitVec.ofNat 64 0x70) (r.read 24#5)).write64 (fq p + BitVec.ofNat 64 0x78) (r.read 23#5)).write64
    (fq p + BitVec.ofNat 64 0x80) (r.read 22#5)).write64 (fq p + BitVec.ofNat 64 0x88) (r.read 21#5)).write64
    (fq p + BitVec.ofNat 64 0x90) (r.read 20#5)).write64 (fq p + BitVec.ofNat 64 0x98) (r.read 19#5)

theorem proM_saved {sealing : Bool} {T : Bool → State} (hT : SIn p s T sealing) (b : Bool) :
    Saved p (s b) (proM p (T b).mem (T b).regs) := by
  have cs : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 → (T b).regs.read i = (s b).regs.read i :=
    hT.cs b
  unfold Saved proM
  simp (disch := decide) only [rdw, Nat.reduceEqDiff, reduceIte]
  refine ⟨cs _ (by decide) (by decide) (by decide), hT.x30 b, cs _ (by decide) (by decide) (by decide),
    hT.x27 b, cs _ (by decide) (by decide) (by decide), cs _ (by decide) (by decide) (by decide),
    cs _ (by decide) (by decide) (by decide), cs _ (by decide) (by decide) (by decide),
    cs _ (by decide) (by decide) (by decide), cs _ (by decide) (by decide) (by decide),
    cs _ (by decide) (by decide) (by decide), cs _ (by decide) (by decide) (by decide)⟩

/-- The slot is apart from `do_seal_open`'s frame. -/
theorem slot_apart_fq (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (hlo : 0xa0 ≤ p.sp.toNat) (o : Nat)
    (ho : o + 8 ≤ 0xa0) : Apart (p.sp + 0x70#64) 8 (fq p + BitVec.ofNat 64 o) 8 := by
  intro i hi
  unfold Off fq
  have := p.sp.isLt
  simp only [mainFrameSize] at h48
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem proM_slot (he : TokEntry H E C env p s) (m : Memory) (r : RegFile) :
    (proM p m r).read64 (p.sp + 0x70#64) = m.read64 (p.sp + 0x70#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  obtain ⟨e, -, -, hlo4, -, -⟩ := fq_facts he
  have hlo : 0xa0 ≤ p.sp.toNat := by omega
  unfold proM
  simp (disch := exact slot_apart_fq h48 hlo _ (by decide)) only [read64_write64_apart]

/-- The pair at the first digit loop's head `0x10029f4`. -/
structure L1 (p : DrvArgs) (s T : Bool → State) (sealing : Bool) (R : Bool → RegFile)
    (ps : Bool → PState) (m : Bool → Memory) : Prop where
  w : WInv p s (slotS p) (fun b => sst p (T b) (R b) (pcO 0x19f4) (ps b) (m b))
  pub : Pub R
  sv : ∀ b, Saved p (s b) (m b)
  slotv : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x1 : ∀ b, (R b).read 1#5 = if sealing then 1#64 else 0#64
  x29 : ∀ b, (R b).read 29#5 = fq p + 0x40#64
  x9 : ∀ b, (R b).read 9#5 = zb8 (tb p 5)
  x10 : ∀ b, (R b).read 10#5 = 0x10000000000#64
  x11 : ∀ b, (R b).read 11#5 = 0x199999999999999a#64
  x12 : ∀ b, (R b).read 12#5 = 10#64
  x26 : ∀ b, (R b).read 26#5 = 0#64
  x8 : ∀ b, (R b).read 8#5 + 0xfffffffffffffffb#64 = tokAddr p + BitVec.ofNat 64 (5 + 1)
  dig : isDig (tb p 5)
  len : 5 < (tokStr p).length
  colon : tb p 4 = 0x3a#8
  pre : Pre p 5 (litSO sealing)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `do_seal_open`'s prologue, the proof (`pro_l1`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem lit_facts {sealing : Bool} (hpre : Pre p 5 (litSO sealing)) :
    ∃ r, tokStr p = litSO sealing ++ r := by
  cases sealing
  · exact tokStr_pre (lit := litOpen) rfl (by decide) hpre
  · exact tokStr_pre (lit := litSeal) rfl (by decide) hpre

theorem tok4 {sealing : Bool} (hpre : Pre p 5 (litSO sealing)) :
    4 < (tokStr p).length ∧ tb p 4 = 0x3a#8 := by
  obtain ⟨r, hr⟩ := lit_facts hpre
  cases sealing
  · refine ⟨by rw [hr]; simp [litSO, litOpen], ?_⟩
    rw [Q804.New.tb_pre hr 4 (by decide)]; rfl
  · refine ⟨by rw [hr]; simp [litSO, litSeal], ?_⟩
    rw [Q804.New.tb_pre hr 4 (by decide)]; rfl

/-- **The prologue**: to `L1` at `0x10029f4`, or the failure exit (`t[5]` not a digit). -/
theorem pro_l1 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} (hT : SIn p s T sealing)
    (h : ∀ R ps m, L1 p s T sealing R ps m →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO 0x19f4) (ps b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hl4, hc4⟩ := tok4 hT.pre
  have hW0 : WInv p s (slotS p) T := wInv_of (callInv_frame hT.inv (fun a h => by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)))
  have pT : Pub (fun b => (T b).regs) := fun j hj => wInv_low hW0 j (by omega)
  let R0 : Bool → RegFile := fun b => (T b).regs
  let ps0 : Bool → PState := fun b => (T b).pstate
  let m0 : Bool → Memory := fun b => (T b).mem
  -- sub sp, sp, #0xa0
  refine wstepA htl 0x197c (.addSubImm .W64 .SUB .sp .sp 0x0a0#12 false)
    (fun b _ => sst p (T b) (R0 b) (pcO 0x1980) (ps0 b) (m0 b))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW0
    (fun b => by rw [hT.pc b]; try rfl)
    (fun b => by rw [exec_subsp, hT.pc b, hT.inv.sp b]; rfl) ?_
  have hW1 : WInv p s (slotS p) (fun b => sst p (T b) (R0 b) (pcO 0x1980) (ps0 b) (m0 b)) :=
    winv_eq (fun b => rfl) (wInv_set hW0 R0 (fun _ => fq p) (fun _ => pcO 0x1980) ps0 pT)
  -- ldrb w8, [x0, #4]
  refine sldbT he htl 0x1980 8#5 0#5 4 R0 ps0 m0 rfl (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by omega) hT.x0 hW1 fun hW2 => ?_
  let R1 : Bool → RegFile := fun b => (R0 b).write 8#5 (zb8 (tb p 4))
  have pR1 : Pub R1 := spub pT _ _
  -- stp x29, x30, [sp, #0x40]
  refine sstp he htl 0x1984 29#5 30#5 0x40 0x48 rfl R1 ps0 m0 (fun b => (T b).regs.read 29#5)
    (fun b => (T b).regs.read 30#5) (fun b => rwn _ _ (by decide)) (fun b => rwn _ _ (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW2 fun hW3 => ?_
  let m1 : Bool → Memory := fun b => ((m0 b).write64 (fq p + BitVec.ofNat 64 0x40) ((T b).regs.read 29#5)).write64
    (fq p + BitVec.ofNat 64 0x48) ((T b).regs.read 30#5)
  -- add x29, sp, #0x40
  let R2 : Bool → RegFile := fun b => (R1 b).write 29#5 (fq p + 0x40#64)
  have pR2 : Pub R2 := spub pR1 _ _
  refine sstepR htl 0x1988 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x040#12 false) R1 R2 ps0 ps0 m1 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW3
    (fun b => by rw [exec_addspr _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1988 rfl]; rfl)
    pR2 fun hW4 => ?_
  have r2 : ∀ b (i : BitVec 5), i ≠ 29#5 → i ≠ 8#5 → (R2 b).read i = (T b).regs.read i :=
    fun b i h1 h2 => by rw [rwn _ _ h1, rwn _ _ h2]
  -- stp x28, x27, [sp, #0x50]
  refine sstp he htl 0x198c 28#5 27#5 0x50 0x58 rfl R2 ps0 m1 (fun b => (T b).regs.read 28#5)
    (fun b => (T b).regs.read 27#5) (fun b => r2 b _ (by decide) (by decide))
    (fun b => r2 b _ (by decide) (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW4 fun hW5 => ?_
  let m2 : Bool → Memory := fun b => ((m1 b).write64 (fq p + BitVec.ofNat 64 0x50) ((T b).regs.read 28#5)).write64
    (fq p + BitVec.ofNat 64 0x58) ((T b).regs.read 27#5)
  -- cmp w8, #0x3a
  let ps1 : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p 4)) 0x03a#12
  refine sstepR htl 0x1990 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R2 R2 ps0 ps1 m2 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW5
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1990 rfl, show (R2 b).read 8#5 = zb8 (tb p 4) by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    pR2 fun hW6 => ?_
  -- stp x26, x25 / x24, x23 / x22, x21 / x20, x19
  refine sstp he htl 0x1994 26#5 25#5 0x60 0x68 rfl R2 ps1 m2 (fun b => (T b).regs.read 26#5)
    (fun b => (T b).regs.read 25#5) (fun b => r2 b _ (by decide) (by decide))
    (fun b => r2 b _ (by decide) (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW6 fun hW7 => ?_
  let m3 : Bool → Memory := fun b => ((m2 b).write64 (fq p + BitVec.ofNat 64 0x60) ((T b).regs.read 26#5)).write64
    (fq p + BitVec.ofNat 64 0x68) ((T b).regs.read 25#5)
  refine sstp he htl 0x1998 24#5 23#5 0x70 0x78 rfl R2 ps1 m3 (fun b => (T b).regs.read 24#5)
    (fun b => (T b).regs.read 23#5) (fun b => r2 b _ (by decide) (by decide))
    (fun b => r2 b _ (by decide) (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW7 fun hW8 => ?_
  let m4 : Bool → Memory := fun b => ((m3 b).write64 (fq p + BitVec.ofNat 64 0x70) ((T b).regs.read 24#5)).write64
    (fq p + BitVec.ofNat 64 0x78) ((T b).regs.read 23#5)
  refine sstp he htl 0x199c 22#5 21#5 0x80 0x88 rfl R2 ps1 m4 (fun b => (T b).regs.read 22#5)
    (fun b => (T b).regs.read 21#5) (fun b => r2 b _ (by decide) (by decide))
    (fun b => r2 b _ (by decide) (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW8 fun hW9 => ?_
  let m5 : Bool → Memory := fun b => ((m4 b).write64 (fq p + BitVec.ofNat 64 0x80) ((T b).regs.read 22#5)).write64
    (fq p + BitVec.ofNat 64 0x88) ((T b).regs.read 21#5)
  refine sstp he htl 0x19a0 20#5 19#5 0x90 0x98 rfl R2 ps1 m5 (fun b => (T b).regs.read 20#5)
    (fun b => (T b).regs.read 19#5) (fun b => r2 b _ (by decide) (by decide))
    (fun b => r2 b _ (by decide) (by decide)) rfl
    (by decide) (by decide) (nl_29 _ (by decide) (by decide)) rfl rfl (by decide) hW9 fun hW10 => ?_
  let m6 : Bool → Memory := fun b => ((m5 b).write64 (fq p + BitVec.ofNat 64 0x90) ((T b).regs.read 20#5)).write64
    (fq p + BitVec.ofNat 64 0x98) ((T b).regs.read 19#5)
  have em : ∀ b, m6 b = proM p (T b).mem (T b).regs := fun b => rfl
  -- b.ne 0x10029b8 (never)
  have hne : ∀ b, ConditionHolds .NE (ps1 b) = false := fun b => by
    show ConditionHolds .NE (flagsWI .SUBS (zb8 (tb p 4)) 0x03a#12) = false
    rw [b_ne3a, hc4]; decide
  refine sstepR htl 0x19a4 (.bCond .NE 0x14#64) R2 R2 ps1 ps1 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW10
    (fun b => by
      rw [exec_bcond]; simp only [sst, hne b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x19a4 rfl])
    pR2 fun hW11 => ?_
  -- ldrb w9, [x0, #5]
  refine sldbT he htl 0x19a8 9#5 0#5 5 R2 ps1 m6 rfl (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by omega) (fun b => (r2 b _ (by decide) (by decide)).trans (hT.x0 b)) hW11 fun hW12 => ?_
  let c5 := tb p 5
  let R3 : Bool → RegFile := fun b => (R2 b).write 9#5 (zb8 c5)
  have pR3 : Pub R3 := spub pR2 _ _
  -- sub w8, w9, #0x3a
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 (subwI (zb8 c5) 0x03a#12)
  have pR4 : Pub R4 := spub pR3 _ _
  refine sstepR htl 0x19ac (.addSubImm .W32 .SUB (.gpr 8#5) (.gpr 9#5) 0x03a#12 false) R3 R4 ps1 ps1 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW12
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x19ac rfl, show (R3 b).read 9#5 = zb8 c5 from rws _ _ _])
    pR4 fun hW13 => ?_
  -- cmn w8, #10
  let ps2 : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 c5) 0x03a#12) 0x00a#12
  refine sstepR htl 0x19b0 (.addSubImm .W32 .ADDS .xzr (.gpr 8#5) 0x00a#12 false) R4 R4 ps1 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW13
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x19b0 rfl, show (R4 b).read 8#5 = subwI (zb8 c5) 0x03a#12 from rws _ _ _])
    pR4 fun hW14 => ?_
  have hcs : ∀ b, ConditionHolds .CS (ps2 b) = decide (isDig c5) := fun b => b_cs c5
  by_cases hd' : ¬ isDig c5
  · -- falls through to the failure exit
    have hT' : ∀ b, ConditionHolds .CS (ps2 b) = false := fun b => by rw [hcs b]; exact decide_eq_false hd'
    refine sstepR htl 0x19b4 (.bCond .CS 0x28#64) R4 R4 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nl_29 _ (by decide) (by decide)) hW14
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT' b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x19b4 rfl])
      pR4 fun hW15 => ?_
    exact dso_fail hH hE he (winv_slot hW15) (fun _ => rfl) (fun _ => rfl)
      (fun b => by show Saved p (s b) (m6 b); rw [em]; exact proM_saved hT b)
  have hd : isDig c5 := Classical.byContradiction hd'
  have hT' : ∀ b, ConditionHolds .CS (ps2 b) = true := fun b => by rw [hcs b]; exact decide_eq_true hd
  refine sstepP htl 0x19b4 (.bCond .CS 0x28#64) R4 R4 ps2 ps2 m6 (pcO 0x19dc) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW14
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT' b, if_true]
      rw [show pcO 0x19b4 + 0x28#64 = pcO 0x19dc by decide])
    pR4 fun hW15 => ?_
  -- mov x11, #0x9999999999999999
  let R5 : Bool → RegFile := fun b => (R4 b).write 11#5 0x9999999999999999#64
  refine sstepR htl 0x19dc (.logicalImm .W64 .ORR (.gpr 11#5) .xzr 0x9999999999999999#64) R4 R5 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW15
    (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x19dc rfl])
    (spub pR4 _ _) fun hW16 => ?_
  -- mov x26, xzr
  let R6 : Bool → RegFile := fun b => (R5 b).write 26#5 0#64
  refine sstepR htl 0x19e0 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr .xzr .LSL 0) R5 R6 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW16
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x19e0 rfl])
    (spub (spub pR4 _ _) _ _) fun hW17 => ?_
  -- add x8, x0, #11
  have e0 : ∀ b, (R6 b).read 0#5 = tokAddr p := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact (r2 b _ (by decide) (by decide)).trans (hT.x0 b)
  let R7 : Bool → RegFile := fun b => (R6 b).write 8#5 (tokAddr p + 11#64)
  have pR7 : Pub R7 := spub (spub (spub pR4 _ _) _ _) _ _
  refine sstepR htl 0x19e4 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 0#5) 0x00b#12 false) R6 R7 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW17
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [sst]; rw [pc_add4 _ 0x19e4 rfl, e0 b]; rfl)
    pR7 fun hW18 => ?_
  -- mov x10, #0x10000000000
  let R8 : Bool → RegFile := fun b => (R7 b).write 10#5 0x10000000000#64
  refine sstepR htl 0x19e8 (.moveWide .W64 .MOVZ (.gpr 10#5) 0x0100#16 32) R7 R8 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW18
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x19e8 rfl, kval])
    (spub pR7 _ _) fun hW19 => ?_
  -- eor x11, x11, #0x8000000000000003
  let R9 : Bool → RegFile := fun b => (R8 b).write 11#5 0x199999999999999a#64
  refine sstepR htl 0x19ec (.logicalImm .W64 .EOR (.gpr 11#5) (.gpr 11#5) 0x8000000000000003#64) R8 R9 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW19
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x19ec rfl, show (R8 b).read 11#5 = 0x9999999999999999#64 by
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _, mval])
    (spub (spub pR7 _ _) _ _) fun hW20 => ?_
  -- mov w12, #10
  let R10 : Bool → RegFile := fun b => (R9 b).write 12#5 10#64
  have pR10 : Pub R10 := spub (spub (spub pR7 _ _) _ _) _ _
  refine sstepR htl 0x19f0 (.moveWide .W32 .MOVZ (.gpr 12#5) 0x000a#16 0) R9 R10 ps2 ps2 m6 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by decide) (by decide)) hW20
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x19f0 rfl, tval])
    pR10 fun hW21 => ?_
  refine h R10 ps2 m6 ⟨hW21, pR10, fun b => by rw [em]; exact proM_saved hT b,
    fun b => by rw [em, proM_slot he]; exact hT.slotv b, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => rws _ _ _, fun b => ?_, fun b => ?_, hd,
    tb_lt_of_nz (by omega) (isDig_nz hd), hc4, hT.pre⟩
  · -- x1
    show (R10 b).read 1#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact (r2 b _ (by decide) (by decide)).trans (hT.x1 b)
  · -- x29
    show (R10 b).read 29#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact rws _ _ _
  · -- x9
    show (R10 b).read 9#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact rws _ _ _
  · show (R10 b).read 10#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · show (R10 b).read 11#5 = _
    rw [rwn _ _ (by decide)]; exact rws _ _ _
  · show (R10 b).read 26#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact rws _ _ _
  · show (R10 b).read 8#5 + _ = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws, BitVec.add_assoc]
    rfl

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the first field (the slot), `0x10029f4`-`0x1002a78`

After the digit loop (`x26`, from `t[5]`, ldurb offset `-5`):
```
1a20 cmp  w9, #0x3a          1a48 adrp x10, 0x1011000       1a64 add  x10, x10, x26, lsl #4
1a24 mov  w0, wzr            1a4c ldr  x10, [x10, #0x10]    1a68 ldrb w10, [x10, #9]
1a28 b.hi 19bc               1a50 cmp  x26, x10             1a6c cmp  w10, #1
1a2c mov  w10, #1            1a54 b.cs 19b8                 1a70 b.ne 19bc
1a30 mov  x11, #1            1a58 adrp x21, 0x1011000       1a74 cmp  w9, #0x3a
1a34 lsl  x10, x10, x9       1a5c mov  w0, wzr              1a78 b.ne 19bc
1a38 movk x11, #0x1000, lsl #32   1a60 ldr x10, [x21, #8]
1a3c movk x11, #0x400, lsl #48
1a40 tst  x10, x11
1a44 b.eq 19bc
```
`PS`: the pair at a field's start `B` after the fields `vs`; `f1`: from `L1` to `PS` at `0x1002a7c`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- The register of field `k` (`slot`, `nonce length`, `ad length`, `in length`). -/
def fReg : Nat → BitVec 5
  | 0 => 26#5
  | 1 => 20#5
  | 2 => 27#5
  | _ => 19#5

/-- The pair at a field's first instruction `B`: the fields `vs` parsed, the cursor `x8` with
`[x8, #off]` the byte after the `:` at `jp`. -/
structure PS (p : DrvArgs) (s T : Bool → State) (sealing : Bool) (B : Nat) (off : BitVec 64) (jp : Nat)
    (vs : List Nat) (R : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) : Prop where
  w : WInv p s (slotS p) (fun b => sst p (T b) (R b) (pcO B) (ps b) (m b))
  pub : Pub R
  sv : ∀ b, Saved p (s b) (m b)
  slotv : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x1 : ∀ b, (R b).read 1#5 = if sealing then 1#64 else 0#64
  x21 : ∀ b, (R b).read 21#5 = 0x1011000#64
  x29 : ∀ b, (R b).read 29#5 = fq p + 0x40#64
  x8 : ∀ b, (R b).read 8#5 + off = tokAddr p + BitVec.ofNat 64 (jp + 1)
  vals : ∀ b q, q < vs.length → (R b).read (fReg q) = BitVec.ofNat 64 (vs.getD q 0)
  jlt : jp < (tokStr p).length
  colon : tb p jp = 0x3a#8
  spec : fields vs.length ((tokStr p).drop 4) = some (vs, (tokStr p).drop jp)
  bnd : ∀ q, q < vs.length → vs.getD q 0 ≤ maxLen
  sok : vs.getD 0 0 < p.slots.length ∧ entB p (vs.getD 0 0) = 1#8
  pre : Pre p 5 (litSO sealing)

/-- The driver's globals and the slot table under `WInv`. -/
theorem glob_facts (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (slotS p) Y) (b : Bool) :
    (Y b).mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    (Y b).mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    (Y b).mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    (Y b).mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length →
      (Y b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      (Y b).mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd := tokEntry_drvMem he b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → (Y b).mem.read8 a = (s b).mem.read8 a :=
    fun a ha => (hW.fr b a (fun h => ha (by
      rcases h with h | h | h
      · exact Or.inr h
      · exact Or.inl (slot_mainFrame h48 h)
      · exact Or.inr h))).2.2
  have hdY := drvMem_of_frame hH hE hd (hW.good b).2.1 ((hW.sp b).trans hd.2.1.symm) (hW.pv b) hby
    (hW.os b) (hW.tp b)
  have hP : ∀ i, i < 8 → MainFrame p (p.sp + 0x70#64 + BitVec.ofNat 64 i) := fun i hi => by
    apply slot_mainFrame h48
    have h48' := h48
    simp only [mainFrameSize] at h48'
    have hean : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold slot InRange
    rw [toNat_add_ofNat (p.sp + 0x70#64) i (by omega), hean]
    omega
  obtain ⟨a1, a2, -, a4, a5, -, a7, a8⟩ := sf_facts hH hdY (p.sp + 0x70#64) hP
  exact ⟨a1, a2, a4, a5, a7, fun v hv => (a8 v hv).2⟩

theorem b_ne1 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x001#12) = decide (c ≠ 1#8) :=
  byte_all (by decide +kernel)

theorem mask_val : ((((1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32) &&&
    ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48 : BitVec 64) = 0x0400100000000001#64 := by
  decide

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: one middle field of `do_seal_open` (fields 2-4)

At `B` (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`; accumulator `x20`, `x27`, `x19`), the cursor `x8`
with `[x8, #offA]` the byte after the previous field's `:`:
```
B      ldurb w9, [x8, #offA]
B+4    sub   w10, w9, #0x3a
B+8    cmn   w10, #10
B+12   b.cc  0x10029b8             ; not a digit
B+16   mov   x11, #0x9999999999999999
B+20   mov   xA, xzr
B+24   mov   x10, #0x10000000000
B+28   eor   x11, x11, #0x8000000000000003
B+32   mov   w12, #10
B+36   (dg_loop, ldurb offset offA + 1)
B+80   cmp   w9, #':'
B+84   b.ne  0x10029b8
```
`mid_field`: to `0x10029b8` or to `B + 88` with `field maxLen` of the token from the `:`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem b_ccA : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)


/-- The success of one `:`-field: the token at `jp` is `:`, digits from `jp + 1` to `j`. -/
theorem field_ok {jp j x' : Nat} (hjp : jp < (tokStr p).length) (hc : tb p jp = 0x3a#8)
    (hd : isDig (tb p (jp + 1))) (hj : j ≤ (tokStr p).length) (hcj : tb p j = 0x3a#8)
    (hs : digits maxLen 0 true ((tokStr p).drop (jp + 1)) = some (x', true, (tokStr p).drop j)) :
    field maxLen ((tokStr p).drop jp) = some (x', (tokStr p).drop j) := by
  rw [field_some_loop maxLen_ge9 hjp hc hd hs, List.length_drop,
    show (tokStr p).length - ((tokStr p).length - j) = j by omega, if_pos (Or.inr (Or.inr hcj))]

/-- **A middle field.** -/
theorem mid_field (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (B : Nat)
    (A : BitVec 5) (offA offc offh offn : BitVec 64) (m : Bool → Memory)
    (d0 : decode (word B) = some (.ldr .W32 .B8 false (.gpr 9#5) (.UnscaledOffset (.gpr 8#5) offA)))
    (d1 : decode (word (B + 4)) = some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 0x03a#12 false))
    (d2 : decode (word (B + 4 + 4)) = some (.addSubImm .W32 .ADDS .xzr (.gpr 10#5) 0x00a#12 false))
    (d3 : decode (word (B + 4 + 4 + 4)) = some (.bCond .CC offc))
    (d4 : decode (word (B + 16)) = some (.logicalImm .W64 .ORR (.gpr 11#5) .xzr 0x9999999999999999#64))
    (d5 : decode (word (B + 16 + 4)) = some (.logicalShift .W64 .ORR (.gpr A) .xzr .xzr .LSL 0))
    (d6 : decode (word (B + 16 + 4 + 4)) = some (.moveWide .W64 .MOVZ (.gpr 10#5) 0x0100#16 32))
    (d7 : decode (word (B + 16 + 4 + 4 + 4)) =
      some (.logicalImm .W64 .EOR (.gpr 11#5) (.gpr 11#5) 0x8000000000000003#64))
    (d8 : decode (word (B + 16 + 4 + 4 + 4 + 4)) = some (.moveWide .W32 .MOVZ (.gpr 12#5) 0x000a#16 0))
    (l0 : decode (word (B + 36)) = some (.logicalImm .W32 .AND (.gpr 13#5) (.gpr 9#5) 0x0000000f0000000f#64))
    (l1 : decode (word (B + 36 + 4)) = some (.addSubShift .W64 .SUB (.gpr 9#5) (.gpr 10#5) (.gpr 13#5) .LSL 0))
    (l2 : decode (word (B + 36 + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .xzr))
    (l3 : decode (word (B + 36 + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr 9#5) .LSL 0))
    (l4 : decode (word (B + 36 + 4 + 4 + 4 + 4)) = some (.bCond .HI offh))
    (l5 : decode (word (B + 36 + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr 12#5) (.gpr 13#5)))
    (l6 : decode (word (B + 36 + 24)) =
      some (.ldr .W32 .B8 false (.gpr 9#5) (.UnscaledOffset (.gpr 8#5) (offA + 1#64))))
    (l7 : decode (word (B + 36 + 28)) = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false))
    (l8 : decode (word (B + 36 + 32)) = some (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 9#5) 0x030#12 false))
    (l9 : decode (word (B + 36 + 36)) = some (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0x00a#12 false))
    (l10 : decode (word (B + 36 + 40)) = some (.bCond .CC 0xffffffffffffffd8#64))
    (e0 : decode (word (B + 36 + 44)) = some (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false))
    (e1 : decode (word (B + 36 + 44 + 4)) = some (.bCond .NE offn))
    (hB1 : 0x1950 ≤ B) (hB2 : B + 88 ≤ 0x3000) (hB4 : B % 4 = 0)
    (hA31 : (A == 31#5) = false) (hA : 13 < A.toNat)
    (htc : pcO (B + 4 + 4 + 4) + offc = pcO 0x19b8)
    (hth : pcO (B + 36 + 4 + 4 + 4 + 4) + offh = pcO 0x19b8)
    (htn : pcO (B + 36 + 44 + 4) + offn = pcO 0x19b8)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (slotS p) (fun b => sst p (U b) (Rf b) (pcO 0x19b8) (psf b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rf b) (pcO 0x19b8) (psf b) (m b)) Q)
    (jp : Nat) (Ra : Bool → RegFile) (ps : Bool → PState)
    (hjp : jp < (tokStr p).length) (hcp : tb p jp = 0x3a#8)
    (hP : ∀ b, (Ra b).read 8#5 + offA = tokAddr p + BitVec.ofNat 64 (jp + 1)) (hpub : Pub Ra)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO B) (ps b) (m b)))
    (hS : ∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      field maxLen ((tokStr p).drop jp) = some (x', (tokStr p).drop j) → jp < j →
      j < (tokStr p).length → tb p j = 0x3a#8 → x' ≤ maxLen →
      (∀ b, (Rn b).read A = BitVec.ofNat 64 x') →
      (∀ b, (Rn b).read 8#5 + (offA + 1#64) = tokAddr p + BitVec.ofNat 64 (j + 1)) →
      (∀ b r, (r.toNat < 8 ∨ 13 < r.toNat) → r ≠ A → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (slotS p) (fun b => sst p (U b) (Rn b) (pcO (B + 88)) (psn b) (m b)) →
      TReach k St (fun b => sst p (U b) (Rn b) (pcO (B + 88)) (psn b) (m b)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO B) (ps b) (m b)) Q := by
  have nA : ∀ r : BitVec 5, r.toNat ≤ 13 → A ≠ r := fun r hr e => by subst e; omega
  -- ldurb w9, [x8, #offA]
  refine sldb he htl B 9#5 offA Ra ps m d0 hB1 (by omega) hB4 rfl (by decide) (jp + 1) hjp hP hW
    fun hW1 => ?_
  let ch := tb p (jp + 1)
  let R1 : Bool → RegFile := fun b => (Ra b).write 9#5 (zb8 ch)
  have pR1 : Pub R1 := spub hpub _ _
  -- sub w10, w9, #0x3a
  let R2 : Bool → RegFile := fun b => (R1 b).write 10#5 (subwI (zb8 ch) 0x03a#12)
  have pR2 : Pub R2 := spub pR1 _ _
  refine sstepR htl (B + 4) _ R1 R2 ps ps m d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (nl_29 _ (by omega) (by omega)) hW1
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ (B + 4) rfl, show (R1 b).read 9#5 = zb8 ch from rws _ _ _])
    pR2 fun hW2 => ?_
  -- cmn w10, #10
  let ps3 : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 ch) 0x03a#12) 0x00a#12
  refine sstepR htl (B + 4 + 4) _ R2 R2 ps ps3 m d2 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ (B + 4 + 4) rfl, show (R2 b).read 10#5 = subwI (zb8 ch) 0x03a#12 from rws _ _ _])
    pR2 fun hW3 => ?_
  have hcc : ∀ b, ConditionHolds .CC (ps3 b) = decide (¬ isDig ch) := fun b => b_ccA ch
  by_cases hdg' : ¬ isDig ch
  · have hdg := hdg'
    have hT : ∀ b, ConditionHolds .CC (ps3 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdg
    exact sstepP htl (B + 4 + 4 + 4) _ R2 R2 ps3 ps3 m (pcO 0x19b8) d3 (by omega) (by omega) (by simp) rfl
      (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW3
      (fun b => by rw [exec_bcond]; simp only [sst, hT b, if_true]; rw [htc]) pR2 (hF R2 ps3 pR2)
  have hdg : isDig ch := Classical.byContradiction hdg'
  have hT : ∀ b, ConditionHolds .CC (ps3 b) = false := fun b => by
    rw [hcc b]; exact decide_eq_false (fun h => h hdg)
  refine sstepR htl (B + 4 + 4 + 4) _ R2 R2 ps3 ps3 m d3 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW3
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]
      rw [pc_add4 _ (B + 4 + 4 + 4) rfl])
    pR2 fun hW4 => ?_
  rw [show B + 4 + 4 + 4 + 4 = B + 16 by omega] at hW4 ⊢
  -- mov x11, #0x9999999999999999
  let R4 : Bool → RegFile := fun b => (R2 b).write 11#5 0x9999999999999999#64
  have pR4 : Pub R4 := spub pR2 _ _
  refine sstepR htl (B + 16) _ R2 R4 ps3 ps3 m d4 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW4
    (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ (B + 16) rfl])
    pR4 fun hW5 => ?_
  -- mov xA, xzr
  let R5 : Bool → RegFile := fun b => (R4 b).write A 0#64
  have pR5 : Pub R5 := spub pR4 _ _
  refine sstepR htl (B + 16 + 4) _ R4 R5 ps3 ps3 m d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW5
    (fun b => by rw [exec_movxzr _ _ hA31]; simp only [sst]; rw [pc_add4 _ (B + 16 + 4) rfl])
    pR5 fun hW6 => ?_
  -- mov x10, #0x10000000000
  let R6 : Bool → RegFile := fun b => (R5 b).write 10#5 0x10000000000#64
  have pR6 : Pub R6 := spub pR5 _ _
  refine sstepR htl (B + 16 + 4 + 4) _ R5 R6 ps3 ps3 m d6 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW6
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ (B + 16 + 4 + 4) rfl, kval])
    pR6 fun hW7 => ?_
  -- eor x11, x11, #0x8000000000000003
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 0x199999999999999a#64
  have pR7 : Pub R7 := spub pR6 _ _
  refine sstepR htl (B + 16 + 4 + 4 + 4) _ R6 R7 ps3 ps3 m d7 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW7
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ (B + 16 + 4 + 4 + 4) rfl,
        show (R6 b).read 11#5 = 0x9999999999999999#64 by
          rw [rwn _ _ (by decide), rwn _ _ (nA _ (by decide)).symm]; exact rws _ _ _, mval])
    pR7 fun hW8 => ?_
  -- mov w12, #10
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 10#64
  have pR8 : Pub R8 := spub pR7 _ _
  refine sstepR htl (B + 16 + 4 + 4 + 4 + 4) _ R7 R8 ps3 ps3 m d8 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW8
    (fun b => by
      rw [exec_movz32 _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ (B + 16 + 4 + 4 + 4 + 4) rfl, tval])
    pR8 fun hW9 => ?_
  rw [show B + 16 + 4 + 4 + 4 + 4 + 4 = B + 36 by omega] at hW9 ⊢
  -- the loop
  have e8 : ∀ b r, (r.toNat < 8 ∨ 13 < r.toNat) → r ≠ A → (R8 b).read r = (Ra b).read r :=
    fun b r hr hA' => by
      have n : ∀ d : BitVec 5, 8 ≤ d.toNat → d.toNat ≤ 13 → r ≠ d := fun d h1 h2 e => by subst e; omega
      rw [rwn _ _ (n 12#5 (by decide) (by decide)), rwn _ _ (n 11#5 (by decide) (by decide)),
        rwn _ _ (n 10#5 (by decide) (by decide)), rwn _ _ hA', rwn _ _ (n 11#5 (by decide) (by decide)),
        rwn _ _ (n 10#5 (by decide) (by decide)), rwn _ _ (n 9#5 (by decide) (by decide))]
  have hi1 : jp + 1 < (tokStr p).length := tb_lt_of_nz hjp (isDig_nz hdg)
  have e88 : ∀ b, (R8 b).read 8#5 = (Ra b).read 8#5 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (nA _ (by decide)).symm,
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
  refine dg_loop he htl (B + 36) 9#5 13#5 10#5 11#5 12#5 A (offA + 1#64) offh (pcO 0x19b8) m
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl hA31
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (nA _ (by decide)) (nA _ (by decide))
    (by decide) (by decide)
    (nA _ (by decide)).symm (nA _ (by decide)).symm (nA _ (by decide)).symm
    (by decide) (by decide) (nA _ (by decide)) (by decide) (by decide) (by decide)
    hth hF (tokStr p).length (jp + 1) 0 R8 ps3 (by omega) hi1 hdg (by rw [maxLen_eq]; omega)
    (fun b => by
      show (R8 b).read 9#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (nA _ (by decide)).symm,
        rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by
      show (R8 b).read 10#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => by show (R8 b).read 11#5 = _; rw [rwn _ _ (by decide)]; exact rws _ _ _)
    (fun b => rws _ _ _)
    (fun b => by
      show (R8 b).read A = _
      rw [rwn _ _ (nA _ (by decide)), rwn _ _ (nA _ (by decide)), rwn _ _ (nA _ (by decide)),
        rws])
    (fun b => by rw [e88 b, ← BitVec.add_assoc, hP b, addr_succ])
    pR8 hW9 ?_
  intro x' j Rn psn hdj hij hjl hnd hx' hAn hcn h8n hon pRn hWn
  -- cmp w9, #':'
  let ps11 : Bool → PState := fun _ => flagsWI .SUBS (zb8 (tb p j)) 0x03a#12
  refine sstepR htl (B + 36 + 44) _ Rn Rn psn ps11 m e0 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hWn
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ (B + 36 + 44) rfl, hcn b])
    pRn fun hW12 => ?_
  have hne : ∀ b, ConditionHolds .NE (ps11 b) = decide (tb p j ≠ 0x3a#8) := fun b => b_ne3a _
  by_cases hcj' : ¬ tb p j = 0x3a#8
  · have hcj := hcj'
    have hT : ∀ b, ConditionHolds .NE (ps11 b) = true := fun b => by rw [hne b]; exact decide_eq_true hcj
    exact sstepP htl (B + 36 + 44 + 4) _ Rn Rn ps11 ps11 m (pcO 0x19b8) e1 (by omega) (by omega) (by simp)
      rfl (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW12
      (fun b => by rw [exec_bcond]; simp only [sst, hT b, if_true]; rw [htn]) pRn (hF Rn ps11 pRn)
  have hcj : tb p j = 0x3a#8 := Classical.byContradiction hcj'
  have hT : ∀ b, ConditionHolds .NE (ps11 b) = false := fun b => by
    rw [hne b]; exact decide_eq_false (fun h => h hcj)
  refine sstepR htl (B + 36 + 44 + 4) _ Rn Rn ps11 ps11 m e1 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (nl_29 _ (by omega) (by omega)) hW12
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]
      rw [pc_add4 _ (B + 36 + 44 + 4) rfl])
    pRn fun hW13 => ?_
  rw [show B + 36 + 44 + 4 + 4 = B + 88 by omega] at hW13 ⊢
  have hjl' : j < (tokStr p).length := tb_lt_of_nz hjl (by rw [hcj]; decide)
  refine hS x' j Rn ps11 (field_ok hjp hcp hdg hjl hcj hdj) (by omega) hjl' hcj hx' hAn h8n
    (fun b r hr hrA => ?_) pRn hW13
  have n : ∀ d : BitVec 5, 8 ≤ d.toNat → d.toNat ≤ 13 → r ≠ d := fun d h1 h2 e => by subst e; omega
  rw [hon b r (n 9#5 (by decide) (by decide)) (n 13#5 (by decide) (by decide)) hrA
    (n 8#5 (by decide) (by decide))]
  exact e8 b r hr hrA

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the first field, the proof (`f1`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- **The first field**: from `L1` to `PS` at `0x1002a7c` (one field), or the failure exit. -/
theorem f1 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} {R : Bool → RegFile}
    {ps : Bool → PState} {m : Bool → Memory} (hL : L1 p s T sealing R ps m)
    (h : ∀ jp vs R' ps', PS p s T sealing 0x1a7c 0xfffffffffffffffb#64 jp vs R' ps' m → vs.length = 1 →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R' b) (pcO 0x1a7c) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO 0x19f4) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hl4, -⟩ := tok4 hL.pre
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (slotS p) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw =>
    dso_fail hH hE he (winv_slot hw) (fun _ => rfl) (fun _ => rfl) hL.sv
  have F0 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s (slotS p) (fun b => sst p (T b) (Rf b) (pcO 0x19bc) (psf b) (m b)) →
      (∀ b, (Rf b).read 0#5 = 0#64) →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (Rf b) (pcO 0x19bc) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf hw h0 =>
    dso_fail0 hH hE he (winv_slot hw) (fun _ => rfl) (fun _ => rfl) hL.sv h0
  refine dg_loop he htl 0x19f4 9#5 13#5 10#5 11#5 12#5 26#5 0xfffffffffffffffb#64 0xffffffffffffffb4#64
    (pcO 0x19b8) m rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) F8 (tokStr p).length 5 0 R ps (by omega) hL.len hL.dig (by rw [maxLen_eq]; omega)
    hL.x9 hL.x10 hL.x11 hL.x12 (fun b => by rw [hL.x26 b]) hL.x8 hL.pub hL.w ?_
  intro x' j Rn psn hdj hij hjl hnd hx' hAn hcn h8n hon pRn hWn
  let c := tb p j
  -- cmp w9, #0x3a
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine sstepR htl 0x1a20 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) Rn Rn psn psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hWn
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1a20 rfl, hcn b])
    pRn fun hW1 => ?_
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (Rn b).write 0#5 0#64
  have pR1 : Pub R1 := spub pRn _ _
  refine sstepR htl 0x1a24 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) Rn R1 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW1
    (fun b => by rw [Q796.exec_movwzr _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1a24 rfl])
    pR1 fun hW2 => ?_
  -- b.hi 0x10029bc
  have hhi : ∀ b, ConditionHolds .HI (psA b) = decide (58 < c.toNat) := fun b => b_hi3a c
  by_cases h58 : 58 < c.toNat
  · have hT : ∀ b, ConditionHolds .HI (psA b) = true := fun b => by rw [hhi b]; exact decide_eq_true h58
    exact sstepP htl 0x1a28 (.bCond .HI 0xffffffffffffff94#64) R1 R1 psA psA m (pcO 0x19bc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW2
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1a28 + 0xffffffffffffff94#64 = pcO 0x19bc by decide])
      pR1 (fun hw => F0 R1 psA hw (fun b => rws _ _ _))
  have hT : ∀ b, ConditionHolds .HI (psA b) = false := fun b => by rw [hhi b]; exact decide_eq_false h58
  refine sstepR htl 0x1a28 (.bCond .HI 0xffffffffffffff94#64) R1 R1 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1a28 rfl])
    pR1 fun hW3 => ?_
  -- mov w10, #1 ; mov x11, #1 ; lsl x10, x10, x9 ; movk ; movk
  let R2 : Bool → RegFile := fun b => (R1 b).write 10#5 1#64
  refine sstepR htl 0x1a2c (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0001#16 0) R1 R2 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW3
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1a2c rfl]; rfl)
    (spub pR1 _ _) fun hW4 => ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 11#5 1#64
  refine sstepR htl 0x1a30 (.moveWide .W64 .MOVZ (.gpr 11#5) 0x0001#16 0) R2 R3 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW4
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1a30 rfl]; rfl)
    (spub (spub pR1 _ _) _ _) fun hW5 => ?_
  have e9 : ∀ b, (R3 b).read 9#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hcn b
  let sh : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 sh
  refine sstepR htl 0x1a34 (.dataProc2 .W64 .LSLV (.gpr 10#5) (.gpr 10#5) (.gpr 9#5)) R3 R4 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW5
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a34 rfl, e9 b, show (R3 b).read 10#5 = 1#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (spub (spub (spub pR1 _ _) _ _) _ _) fun hW6 => ?_
  let v1 : BitVec 64 := (1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
  let R5 : Bool → RegFile := fun b => (R4 b).write 11#5 v1
  refine sstepR htl 0x1a38 (.moveWide .W64 .MOVK (.gpr 11#5) 0x1000#16 32) R4 R5 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW6
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a38 rfl, show (R4 b).read 11#5 = 1#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (spub (spub (spub (spub pR1 _ _) _ _) _ _) _ _) fun hW7 => ?_
  let R6 : Bool → RegFile := fun b => (R5 b).write 11#5 0x0400100000000001#64
  have pR6 : Pub R6 := spub (spub (spub (spub (spub pR1 _ _) _ _) _ _) _ _) _ _
  refine sstepR htl 0x1a3c (.moveWide .W64 .MOVK (.gpr 11#5) 0x0400#16 48) R5 R6 psA psA m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW7
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a3c rfl, show (R5 b).read 11#5 = v1 from rws _ _ _, mask_val])
    pR6 fun hW8 => ?_
  -- tst x10, x11
  let am : BitVec 64 := sh &&& 0x0400100000000001#64
  let psB : Bool → PState := fun _ => { n := am.msb, z := am == 0#64, c := false, v := false }
  refine sstepR htl 0x1a40 (.logicalShift .W64 .ANDS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0) R6 R6 psA psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW8
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a40 rfl, show (R6 b).read 10#5 = sh by rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _,
        show (R6 b).read 11#5 = 0x0400100000000001#64 from rws _ _ _])
    pR6 fun hW9 => ?_
  have e60 : ∀ b, (R6 b).read 0#5 = 0#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide)]; exact rws _ _ _
  -- b.eq 0x10029bc (not a delimiter)
  have hz : ∀ b, ConditionHolds .EQ (psB b) = decide (¬ Dl c) := fun b => by
    rw [cond_eq_z]; exact b_delim c (by omega)
  by_cases hdl' : ¬ Dl c
  · have hT : ∀ b, ConditionHolds .EQ (psB b) = true := fun b => by rw [hz b]; exact decide_eq_true hdl'
    exact sstepP htl 0x1a44 (.bCond .EQ 0xffffffffffffff78#64) R6 R6 psB psB m (pcO 0x19bc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW9
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1a44 + 0xffffffffffffff78#64 = pcO 0x19bc by decide])
      pR6 (fun hw => F0 R6 psB hw e60)
  have hT : ∀ b, ConditionHolds .EQ (psB b) = false := fun b => by rw [hz b]; exact decide_eq_false hdl'
  refine sstepR htl 0x1a44 (.bCond .EQ 0xffffffffffffff78#64) R6 R6 psB psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW9
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1a44 rfl])
    pR6 fun hW10 => ?_
  -- adrp x10, 0x1011000 ; ldr x10, [x10, #0x10]
  let R7 : Bool → RegFile := fun b => (R6 b).write 10#5 0x1011000#64
  refine sstepR htl 0x1a48 (.adr true (.gpr 10#5) 0x000000000000f000#64) R6 R7 psB psB m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW10
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [sst]; rfl)]; simp only [sst]; rw [pc_add4 _ 0x1a48 rfl])
    (spub pR6 _ _) fun hW11 => ?_
  have hg := fun b => glob_facts hH hE he hW11 b
  let R8 : Bool → RegFile := fun b => (R7 b).write 10#5 (BitVec.ofNat 64 p.slots.length)
  refine sldr htl 0x1a4c .W64 .X64 10#5 (.Offset (.gpr 10#5) 0x10#64) (0x1011000#64 + 0x10#64) (BitVec.ofNat 64 p.slots.length) R7 psB m
    rfl (by decide) (by decide) (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((10#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R7 b).read 10#5 = 0x1011000#64 from rws _ _ _])
    (fun b => (hg b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg b).1) hW11 fun hW12 => ?_
  have pR8 : Pub R8 := spub (spub pR6 _ _) _ _
  -- cmp x26, x10 ; b.cs 0x10029b8
  have e26 : ∀ b, (R8 b).read 26#5 = BitVec.ofNat 64 x' := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hAn b
  let psC : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x') (BitVec.ofNat 64 p.slots.length)
  refine sstepR htl 0x1a50 (.addSubShift .W64 .SUBS .xzr (.gpr 26#5) (.gpr 10#5) .LSL 0) R8 R8 psB psC m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW12
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a50 rfl, e26 b, show (R8 b).read 10#5 = BitVec.ofNat 64 p.slots.length from rws _ _ _])
    pR8 fun hW13 => ?_
  have hxm : x' < 2 ^ 64 := by rw [maxLen_eq] at hx'; omega
  have hcs : ∀ b, ConditionHolds .CS (psC b) = decide (p.slots.length ≤ x') := fun b => by
    show ConditionHolds .CS (cmp64 _ _) = _
    rw [cond_cs', ofNat_toNat_lt hxm, ofNat_toNat_lt (hg false).2.2.2.2.1]
  by_cases hns : p.slots.length ≤ x'
  · have hT : ∀ b, ConditionHolds .CS (psC b) = true := fun b => by rw [hcs b]; exact decide_eq_true hns
    exact sstepP htl 0x1a54 (.bCond .CS 0xffffffffffffff64#64) R8 R8 psC psC m (pcO 0x19b8) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW13
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1a54 + 0xffffffffffffff64#64 = pcO 0x19b8 by decide])
      pR8 (F8 R8 psC pR8)
  have hT : ∀ b, ConditionHolds .CS (psC b) = false := fun b => by rw [hcs b]; exact decide_eq_false hns
  refine sstepR htl 0x1a54 (.bCond .CS 0xffffffffffffff64#64) R8 R8 psC psC m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW13
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1a54 rfl])
    pR8 fun hW14 => ?_
  -- adrp x21, 0x1011000 ; mov w0, wzr ; ldr x10, [x21, #8] ; add x10, x10, x26, lsl #4 ; ldrb w10, [x10, #9]
  let R9 : Bool → RegFile := fun b => (R8 b).write 21#5 0x1011000#64
  refine sstepR htl 0x1a58 (.adr true (.gpr 21#5) 0x000000000000f000#64) R8 R9 psC psC m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW14
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [sst]; rfl)]; simp only [sst]; rw [pc_add4 _ 0x1a58 rfl])
    (spub pR8 _ _) fun hW15 => ?_
  let R10 : Bool → RegFile := fun b => (R9 b).write 0#5 0#64
  refine sstepR htl 0x1a5c (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R9 R10 psC psC m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW15
    (fun b => by rw [Q796.exec_movwzr _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1a5c rfl])
    (spub (spub pR8 _ _) _ _) fun hW16 => ?_
  have pR10 : Pub R10 := spub (spub pR8 _ _) _ _
  let R11 : Bool → RegFile := fun b => (R10 b).write 10#5 p.tab
  refine sldr htl 0x1a60 .W64 .X64 10#5 (.Offset (.gpr 21#5) 0x8#64) (0x1011000#64 + 8#64) p.tab R10 psC m
    rfl (by decide) (by decide) (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((21#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R10 b).read 21#5 = 0x1011000#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (fun b => (hg b).2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg b).2.2.1) hW16
    fun hW17 => ?_
  have hxm59 : x' < 2 ^ 59 := by rw [maxLen_eq] at hx'; omega
  let R12 : Bool → RegFile := fun b => (R11 b).write 10#5 (p.tab + BitVec.ofNat 64 (16 * x'))
  refine sstepR htl 0x1a64 (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 26#5) .LSL 4) R11 R12 psC psC m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW17
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a64 rfl, show (R11 b).read 10#5 = p.tab from rws _ _ _,
        show (R11 b).read 26#5 = BitVec.ofNat 64 x' by
          rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact e26 b,
        shl4 x' hxm59])
    (spub (spub pR10 _ _) _ _) fun hW18 => ?_
  have hv : x' < p.slots.length := by omega
  let e := entB p x'
  let R13 : Bool → RegFile := fun b => (R12 b).write 10#5 (zb8 e)
  have hg' := fun b => glob_facts hH hE he hW18 b
  refine sldr htl 0x1a68 .W32 .B8 10#5 (.Offset (.gpr 10#5) 0x9#64)
    (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) (zb8 e) R12 psC m
    rfl (by decide) (by decide) (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((10#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R12 b).read 10#5 = p.tab + BitVec.ofNat 64 (16 * x') from rws _ _ _])
    (fun b => ((hg' b).2.2.2.2.2 x' hv).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (m b).read8 (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) = e from ((hg' b).2.2.2.2.2 x' hv).1]
      exact zx_ldb _) hW18 fun hW19 => ?_
  have pR13 : Pub R13 := spub (spub (spub pR10 _ _) _ _) _ _
  have e130 : ∀ b, (R13 b).read 0#5 = 0#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  -- cmp w10, #1 ; b.ne 0x10029bc
  let psD : Bool → PState := fun _ => flagsWI .SUBS (zb8 e) 0x001#12
  refine sstepR htl 0x1a6c (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x001#12 false) R13 R13 psC psD m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW19
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a6c rfl, show (R13 b).read 10#5 = zb8 e from rws _ _ _])
    pR13 fun hW20 => ?_
  have hne1 : ∀ b, ConditionHolds .NE (psD b) = decide (e ≠ 1#8) := fun b => b_ne1 e
  by_cases he1 : e ≠ 1#8
  · have hT : ∀ b, ConditionHolds .NE (psD b) = true := fun b => by rw [hne1 b]; exact decide_eq_true he1
    exact sstepP htl 0x1a70 (.bCond .NE 0xffffffffffffff4c#64) R13 R13 psD psD m (pcO 0x19bc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW20
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1a70 + 0xffffffffffffff4c#64 = pcO 0x19bc by decide])
      pR13 (fun hw => F0 R13 psD hw e130)
  have hT : ∀ b, ConditionHolds .NE (psD b) = false := fun b => by rw [hne1 b]; exact decide_eq_false he1
  refine sstepR htl 0x1a70 (.bCond .NE 0xffffffffffffff4c#64) R13 R13 psD psD m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW20
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1a70 rfl])
    pR13 fun hW21 => ?_
  -- cmp w9, #0x3a ; b.ne 0x10029bc
  have rN : ∀ b (i : BitVec 5), i ≠ 10#5 → i ≠ 0#5 → i ≠ 21#5 → i ≠ 11#5 → (R13 b).read i = (Rn b).read i :=
    fun b i h10 h0 h21 h11 => by
      rw [rwn _ _ h10, rwn _ _ h10, rwn _ _ h10, rwn _ _ h0, rwn _ _ h21, rwn _ _ h10, rwn _ _ h10,
        rwn _ _ h11, rwn _ _ h11, rwn _ _ h10, rwn _ _ h11, rwn _ _ h10, rwn _ _ h0]
  let psE : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine sstepR htl 0x1a74 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) R13 R13 psD psE m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW21
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1a74 rfl, rN b 9#5 (by decide) (by decide) (by decide) (by decide), hcn b])
    pR13 fun hW22 => ?_
  have hne : ∀ b, ConditionHolds .NE (psE b) = decide (c ≠ 0x3a#8) := fun b => b_ne3a c
  by_cases hc' : c ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psE b) = true := fun b => by rw [hne b]; exact decide_eq_true hc'
    exact sstepP htl 0x1a78 (.bCond .NE 0xffffffffffffff44#64) R13 R13 psE psE m (pcO 0x19bc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW22
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1a78 + 0xffffffffffffff44#64 = pcO 0x19bc by decide])
      pR13 (fun hw => F0 R13 psE hw e130)
  have hT : ∀ b, ConditionHolds .NE (psE b) = false := fun b => by rw [hne b]; exact decide_eq_false hc'
  refine sstepR htl 0x1a78 (.bCond .NE 0xffffffffffffff44#64) R13 R13 psE psE m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW22
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1a78 rfl])
    pR13 fun hW23 => ?_
  have hcj : tb p j = 0x3a#8 := Classical.byContradiction hc'
  have he1' : entB p x' = 1#8 := Classical.byContradiction he1
  have hjl' : j < (tokStr p).length := tb_lt_of_nz hjl (by rw [hcj]; decide)
  have hf1 : field maxLen ((tokStr p).drop 4) = some (x', (tokStr p).drop j) :=
    field_ok hl4 hL.colon hL.dig hjl hcj hdj
  have rR : ∀ b (i : BitVec 5), i.toNat ≤ 29 → 13 < i.toNat → i ≠ 26#5 → i ≠ 21#5 →
      (R13 b).read i = (R b).read i := fun b i h1 h2 h3 h4 => by
    have n : ∀ d : BitVec 5, d.toNat ≤ 13 → i ≠ d := fun d hd e => by subst e; omega
    rw [rN b i (n _ (by decide)) (n _ (by decide)) h4 (n _ (by decide))]
    exact hon b i (n _ (by decide)) (n _ (by decide)) h3 (n _ (by decide))
  refine h j [x'] R13 psE ⟨hW23, pR13, hL.sv, hL.slotv, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b q hq => ?_, hjl', hcj, fields_snoc 0 _ [] _ x' _ rfl hf1, fun q hq => ?_, ⟨hv, he1'⟩, hL.pre⟩ rfl
  · rw [rN b 1#5 (by decide) (by decide) (by decide) (by decide)]
    rw [hon b 1#5 (by decide) (by decide) (by decide) (by decide)]; exact hL.x1 b
  · rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _
  · rw [rR b 29#5 (by decide) (by decide) (by decide) (by decide)]; exact hL.x29 b
  · rw [rN b 8#5 (by decide) (by decide) (by decide) (by decide)]; exact h8n b
  · have : q = 0 := by simp at hq; omega
    subst this
    show (R13 b).read 26#5 = _
    rw [rN b 26#5 (by decide) (by decide) (by decide) (by decide)]; exact hAn b
  · have : q = 0 := by simp at hq; omega
    subst this; exact hx'

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: fields 2-4 (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`), instances of `mid_field`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem getD_snoc_lt {vs : List Nat} {x q : Nat} (h : q < vs.length) : (vs ++ [x]).getD q 0 = vs.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq {vs : List Nat} {x : Nat} : (vs ++ [x]).getD vs.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

/-- **A middle field** from `PS` to `PS`. -/
theorem fmid (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} (B q : Nat)
    (offA offc offh offn offN : BitVec 64) {m : Bool → Memory}
    (d0 : decode (word B) = some (.ldr .W32 .B8 false (.gpr 9#5) (.UnscaledOffset (.gpr 8#5) offA)))
    (d1 : decode (word (B + 4)) = some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 0x03a#12 false))
    (d2 : decode (word (B + 4 + 4)) = some (.addSubImm .W32 .ADDS .xzr (.gpr 10#5) 0x00a#12 false))
    (d3 : decode (word (B + 4 + 4 + 4)) = some (.bCond .CC offc))
    (d4 : decode (word (B + 16)) = some (.logicalImm .W64 .ORR (.gpr 11#5) .xzr 0x9999999999999999#64))
    (d5 : decode (word (B + 16 + 4)) = some (.logicalShift .W64 .ORR (.gpr (fReg q)) .xzr .xzr .LSL 0))
    (d6 : decode (word (B + 16 + 4 + 4)) = some (.moveWide .W64 .MOVZ (.gpr 10#5) 0x0100#16 32))
    (d7 : decode (word (B + 16 + 4 + 4 + 4)) =
      some (.logicalImm .W64 .EOR (.gpr 11#5) (.gpr 11#5) 0x8000000000000003#64))
    (d8 : decode (word (B + 16 + 4 + 4 + 4 + 4)) = some (.moveWide .W32 .MOVZ (.gpr 12#5) 0x000a#16 0))
    (l0 : decode (word (B + 36)) = some (.logicalImm .W32 .AND (.gpr 13#5) (.gpr 9#5) 0x0000000f0000000f#64))
    (l1 : decode (word (B + 36 + 4)) = some (.addSubShift .W64 .SUB (.gpr 9#5) (.gpr 10#5) (.gpr 13#5) .LSL 0))
    (l2 : decode (word (B + 36 + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr 9#5) (.gpr 9#5) (.gpr 11#5) .xzr))
    (l3 : decode (word (B + 36 + 4 + 4 + 4)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr (fReg q)) (.gpr 9#5) .LSL 0))
    (l4 : decode (word (B + 36 + 4 + 4 + 4 + 4)) = some (.bCond .HI offh))
    (l5 : decode (word (B + 36 + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr (fReg q)) (.gpr (fReg q)) (.gpr 12#5) (.gpr 13#5)))
    (l6 : decode (word (B + 36 + 24)) =
      some (.ldr .W32 .B8 false (.gpr 9#5) (.UnscaledOffset (.gpr 8#5) (offA + 1#64))))
    (l7 : decode (word (B + 36 + 28)) = some (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false))
    (l8 : decode (word (B + 36 + 32)) = some (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 9#5) 0x030#12 false))
    (l9 : decode (word (B + 36 + 36)) = some (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0x00a#12 false))
    (l10 : decode (word (B + 36 + 40)) = some (.bCond .CC 0xffffffffffffffd8#64))
    (e0 : decode (word (B + 36 + 44)) = some (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false))
    (e1 : decode (word (B + 36 + 44 + 4)) = some (.bCond .NE offn))
    (hB1 : 0x1950 ≤ B) (hB2 : B + 88 ≤ 0x3000) (hB4 : B % 4 = 0)
    (hA31 : (fReg q == 31#5) = false) (hA : 13 < (fReg q).toNat) (h21 : (21#5 : BitVec 5) ≠ fReg q)
    (h29 : (29#5 : BitVec 5) ≠ fReg q)
    (hfr : ∀ q', q' < q → fReg q' ≠ fReg q ∧ 13 < (fReg q').toNat)
    (htc : pcO (B + 4 + 4 + 4) + offc = pcO 0x19b8)
    (hth : pcO (B + 36 + 4 + 4 + 4 + 4) + offh = pcO 0x19b8)
    (htn : pcO (B + 36 + 44 + 4) + offn = pcO 0x19b8) (hoff : offA + 1#64 = offN)
    {jp : Nat} {vs : List Nat} {R : Bool → RegFile} {ps : Bool → PState}
    (hPS : PS p s T sealing B offA jp vs R ps m) (hlen : vs.length = q) (hq : 1 ≤ q)
    (h : ∀ jp' vs' R' ps', PS p s T sealing (B + 88) offN jp' vs' R' ps' m → vs'.length = q + 1 →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R' b) (pcO (B + 88)) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO B) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have nA : ∀ r : BitVec 5, r.toNat ≤ 13 → r ≠ fReg q := fun r hr e => by rw [e] at hr; omega
  refine mid_field he (tokLike_tokStop s) B (fReg q) offA offc offh offn m d0 d1 d2 d3 d4 d5 d6 d7 d8
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 e0 e1 hB1 hB2 hB4 hA31 hA htc hth htn
    (fun Rf psf _ hw => dso_fail hH hE he (winv_slot hw) (fun _ => rfl) (fun _ => rfl) hPS.sv)
    jp R ps hPS.jlt hPS.colon hPS.x8 hPS.pub hPS.w ?_
  intro x' j Rn psn hf hjj hjl hcj hx' hAn h8n hon pRn hWn
  refine h j (vs ++ [x']) Rn psn ⟨hWn, pRn, hPS.sv, hPS.slotv, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => by rw [← hoff]; exact h8n b, fun b q' hq' => ?_, hjl, hcj, ?_, fun q' hq' => ?_, ?_, hPS.pre⟩
    (by simp [hlen])
  · rw [hon b 1#5 (Or.inl (by decide)) (nA _ (by decide))]; exact hPS.x1 b
  · rw [hon b 21#5 (Or.inr (by decide)) h21]; exact hPS.x21 b
  · rw [hon b 29#5 (Or.inr (by decide)) h29]; exact hPS.x29 b
  · simp only [List.length_append, List.length_singleton] at hq'
    by_cases hlt : q' < q
    · rw [getD_snoc_lt (hlen ▸ hlt), hon b _ (Or.inr (hfr q' hlt).2) (hfr q' hlt).1]
      exact hPS.vals b q' (hlen ▸ hlt)
    · have : q' = vs.length := by omega
      subst this
      rw [getD_snoc_eq, hlen]; exact hAn b
  · rw [List.length_append, List.length_singleton]
    exact fields_snoc _ _ vs _ x' _ hPS.spec hf
  · simp only [List.length_append, List.length_singleton] at hq'
    by_cases hlt : q' < vs.length
    · rw [getD_snoc_lt hlt]; exact hPS.bnd q' hlt
    · have : q' = vs.length := by omega
      subst this
      rw [getD_snoc_eq]; exact hx'
  · rw [getD_snoc_lt (by omega)]; exact hPS.sok

/-- **Fields 2-4**: from `PS` at `0x1002a7c` (one field) to `PS` at `0x1002b84` (four fields). -/
theorem f234 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} {m : Bool → Memory}
    {jp : Nat} {vs : List Nat} {R : Bool → RegFile} {ps : Bool → PState}
    (hPS : PS p s T sealing 0x1a7c 0xfffffffffffffffb#64 jp vs R ps m) (hlen : vs.length = 1)
    (h : ∀ jp' vs' R' ps', PS p s T sealing 0x1b84 0xfffffffffffffffe#64 jp' vs' R' ps' m →
      vs'.length = 4 →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R' b) (pcO 0x1b84) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO 0x1a7c) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  refine fmid hH hE he 0x1a7c 1 0xfffffffffffffffb#64 0xffffffffffffff30#64 0xffffffffffffff08#64
    0xfffffffffffffee8#64 0xfffffffffffffffc#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl hPS hlen (by decide) ?_
  intro jp2 vs2 R2 ps2 h2 l2
  refine fmid hH hE he 0x1ad4 2 0xfffffffffffffffc#64 0xfffffffffffffed8#64 0xfffffffffffffeb0#64
    0xfffffffffffffe90#64 0xfffffffffffffffd#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl h2 l2 (by decide) ?_
  intro jp3 vs3 R3 ps3 h3 l3
  refine fmid hH hE he 0x1b2c 3 0xfffffffffffffffd#64 0xfffffffffffffe80#64 0xfffffffffffffe58#64
    0xfffffffffffffe38#64 0xfffffffffffffffe#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl h3 l3 (by decide) ?_
  exact h

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the fifth field (`mo`), `0x1002b84`-`0x1002bd4`
```
1b84 ldurb w10, [x8, #-2]    1b98 mov w28, w1        1bac (dg_loop: c=w10, dg=w14, K=x11, M=x12,
1b88 sub   w9, w10, #0x3a    1b9c mov x9, xzr              T=x13, A=x9, ldurb offset -1)
1b8c cmn   w9, #10           1ba0 mov x11, #1<<40
1b90 b.cc  19b8              1ba4 eor x12, x12, #0x8000000000000003
1b94 mov   x12, #0x99..99    1ba8 mov w13, #10
```
`P5`: the pair at `0x1002bd8` after the loop.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- The pair at `0x1002bd8`, after the fifth field's digits up to the byte `j`. -/
structure P5 (p : DrvArgs) (s T : Bool → State) (sealing : Bool) (j : Nat) (vs : List Nat)
    (R : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) : Prop where
  w : WInv p s (slotS p) (fun b => sst p (T b) (R b) (pcO 0x1bd8) (ps b) (m b))
  pub : Pub R
  sv : ∀ b, Saved p (s b) (m b)
  slotv : ∀ b, (m b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x21 : ∀ b, (R b).read 21#5 = 0x1011000#64
  x28 : ∀ b, (R b).read 28#5 = if sealing then 1#64 else 0#64
  x29 : ∀ b, (R b).read 29#5 = fq p + 0x40#64
  x8 : ∀ b, (R b).read 8#5 + 0xffffffffffffffff#64 = tokAddr p + BitVec.ofNat 64 (j + 1)
  x9 : ∀ b, (R b).read 9#5 = BitVec.ofNat 64 (vs.getD 4 0)
  x10 : ∀ b, (R b).read 10#5 = zb8 (tb p j)
  vals : ∀ b q, q < 4 → (R b).read (fReg q) = BitVec.ofNat 64 (vs.getD q 0)
  len : vs.length = 5
  jle : j ≤ (tokStr p).length
  spec : Dl (tb p j) → fields 5 ((tokStr p).drop 4) = some (vs, (tokStr p).drop j)
  bnd : ∀ q, q < 5 → vs.getD q 0 ≤ maxLen
  sok : vs.getD 0 0 < p.slots.length ∧ entB p (vs.getD 0 0) = 1#8
  pre : Pre p 5 (litSO sealing)

/-- **The fifth field**: from `PS` at `0x1002b84` (four fields) to `P5`. -/
theorem f5 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} {m : Bool → Memory}
    {jp : Nat} {vs : List Nat} {R : Bool → RegFile} {ps : Bool → PState}
    (hPS : PS p s T sealing 0x1b84 0xfffffffffffffffe#64 jp vs R ps m) (hlen : vs.length = 4)
    (h : ∀ j vs' R' ps', P5 p s T sealing j vs' R' ps' m →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R' b) (pcO 0x1bd8) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO 0x1b84) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (slotS p) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw =>
    dso_fail hH hE he (winv_slot hw) (fun _ => rfl) (fun _ => rfl) hPS.sv
  -- ldurb w10, [x8, #-2]
  refine sldb he htl 0x1b84 10#5 0xfffffffffffffffe#64 R ps m rfl (by decide) (by decide) (by decide)
    rfl (by decide) (jp + 1) hPS.jlt hPS.x8 hPS.w fun hW1 => ?_
  let ch := tb p (jp + 1)
  let R1 : Bool → RegFile := fun b => (R b).write 10#5 (zb8 ch)
  have pR1 : Pub R1 := spub hPS.pub _ _
  -- sub w9, w10, #0x3a
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (subwI (zb8 ch) 0x03a#12)
  have pR2 : Pub R2 := spub pR1 _ _
  refine sstepR htl 0x1b88 (.addSubImm .W32 .SUB (.gpr 9#5) (.gpr 10#5) 0x03a#12 false) R1 R2 ps ps m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW1
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1b88 rfl, show (R1 b).read 10#5 = zb8 ch from rws _ _ _])
    pR2 fun hW2 => ?_
  -- cmn w9, #10
  let ps3 : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 ch) 0x03a#12) 0x00a#12
  refine sstepR htl 0x1b8c (.addSubImm .W32 .ADDS .xzr (.gpr 9#5) 0x00a#12 false) R2 R2 ps ps3 m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1b8c rfl, show (R2 b).read 9#5 = subwI (zb8 ch) 0x03a#12 from rws _ _ _])
    pR2 fun hW3 => ?_
  have hcc : ∀ b, ConditionHolds .CC (ps3 b) = decide (¬ isDig ch) := fun b => b_ccA ch
  by_cases hdg' : ¬ isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps3 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdg'
    exact sstepP htl 0x1b90 (.bCond .CC 0xfffffffffffffe28#64) R2 R2 ps3 ps3 m (pcO 0x19b8) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW3
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1b90 + 0xfffffffffffffe28#64 = pcO 0x19b8 by decide])
      pR2 (F8 R2 ps3 pR2)
  have hdg : isDig ch := Classical.byContradiction hdg'
  have hT : ∀ b, ConditionHolds .CC (ps3 b) = false := fun b => by
    rw [hcc b]; exact decide_eq_false (fun h => h hdg)
  refine sstepR htl 0x1b90 (.bCond .CC 0xfffffffffffffe28#64) R2 R2 ps3 ps3 m rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1b90 rfl])
    pR2 fun hW4 => ?_
  -- mov x12, #0x9999999999999999
  let R4 : Bool → RegFile := fun b => (R2 b).write 12#5 0x9999999999999999#64
  have pR4 : Pub R4 := spub pR2 _ _
  refine sstepR htl 0x1b94 (.logicalImm .W64 .ORR (.gpr 12#5) .xzr 0x9999999999999999#64) R2 R4 ps3 ps3 m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW4
    (fun b => by rw [exec_orrI _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1b94 rfl])
    pR4 fun hW5 => ?_
  -- mov w28, w1
  let v28 : BitVec 64 := if sealing then 1#64 else 0#64
  let R5 : Bool → RegFile := fun b => (R4 b).write 28#5 v28
  have pR5 : Pub R5 := spub pR4 _ _
  refine sstepR htl 0x1b98 (.logicalShift .W32 .ORR (.gpr 28#5) .xzr (.gpr 1#5) .LSL 0) R4 R5 ps3 ps3 m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW5
    (fun b => by
      rw [Q796.exec_movw _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1b98 rfl, show (R4 b).read 1#5 = v28 by
        simp (disch := decide) only [R4, R2, R1, rwn]; exact hPS.x1 b]
      cases sealing <;> rfl)
    pR5 fun hW6 => ?_
  -- mov x9, xzr
  let R6 : Bool → RegFile := fun b => (R5 b).write 9#5 0#64
  have pR6 : Pub R6 := spub pR5 _ _
  refine sstepR htl 0x1b9c (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) R5 R6 ps3 ps3 m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW6
    (fun b => by rw [exec_movxzr _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1b9c rfl])
    pR6 fun hW7 => ?_
  -- mov x11, #0x10000000000
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 0x10000000000#64
  have pR7 : Pub R7 := spub pR6 _ _
  refine sstepR htl 0x1ba0 (.moveWide .W64 .MOVZ (.gpr 11#5) 0x0100#16 32) R6 R7 ps3 ps3 m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW7
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1ba0 rfl, kval])
    pR7 fun hW8 => ?_
  -- eor x12, x12, #0x8000000000000003
  let R8 : Bool → RegFile := fun b => (R7 b).write 12#5 0x199999999999999a#64
  have pR8 : Pub R8 := spub pR7 _ _
  refine sstepR htl 0x1ba4 (.logicalImm .W64 .EOR (.gpr 12#5) (.gpr 12#5) 0x8000000000000003#64) R7 R8
    ps3 ps3 m rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide))
    hW8
    (fun b => by
      rw [exec_eorI _ _ _ _ rfl rfl]; simp only [sst]
      rw [pc_add4 _ 0x1ba4 rfl, show (R7 b).read 12#5 = 0x9999999999999999#64 by
        simp (disch := decide) only [R7, R6, R5, R4, rwn, rws], mval])
    pR8 fun hW9 => ?_
  -- mov w13, #10
  let R9 : Bool → RegFile := fun b => (R8 b).write 13#5 10#64
  have pR9 : Pub R9 := spub pR8 _ _
  refine sstepR htl 0x1ba8 (.moveWide .W32 .MOVZ (.gpr 13#5) 0x000a#16 0) R8 R9 ps3 ps3 m
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW9
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1ba8 rfl, tval])
    pR9 fun hW10 => ?_
  -- the loop
  have hi1 : jp + 1 < (tokStr p).length := tb_lt_of_nz hPS.jlt (isDig_nz hdg)
  refine dg_loop he htl 0x1bac 10#5 14#5 11#5 12#5 13#5 9#5 0xffffffffffffffff#64 0xfffffffffffffdfc#64
    (pcO 0x19b8) m rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) F8 (tokStr p).length (jp + 1) 0 R9 ps3 (by omega) hi1 hdg (by rw [maxLen_eq]; omega)
    (fun b => by simp (disch := decide) only [R9, R8, R7, R6, R5, R4, R2, R1, rwn, rws]; rfl)
    (fun b => by simp (disch := decide) only [R9, R8, R7, rwn, rws])
    (fun b => by simp (disch := decide) only [R9, R8, rwn, rws])
    (fun b => by simp (disch := decide) only [R9, rws])
    (fun b => by simp (disch := decide) only [R9, R8, R7, R6, rwn, rws])
    (fun b => by
      simp (disch := decide) only [R9, R8, R7, R6, R5, R4, R2, R1, rwn]
      rw [show (0xffffffffffffffff#64 : BitVec 64) = 0xfffffffffffffffe#64 + 1#64 by decide,
        ← BitVec.add_assoc, hPS.x8 b, addr_succ])
    pR9 hW10 ?_
  intro x' j Rn psn hdj hij hjl hnd hx' hAn hcn h8n hon pRn hWn
  have e9 : ∀ b (r : BitVec 5), r.toNat ≤ 29 → 14 < r.toNat → r ≠ 28#5 → (Rn b).read r = (R b).read r :=
    fun b r h1 h2 h3 => by
      have n : ∀ d : BitVec 5, d.toNat ≤ 14 → r ≠ d := fun d hd e => by subst e; omega
      rw [hon b r (n _ (by decide)) (n _ (by decide)) (n _ (by decide)) (n _ (by decide))]
      simp only [R9, R8, R7, R6, R5, R4, R2, R1]
      rw [rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)),
        rwn _ _ (n _ (by decide)), rwn _ _ h3, rwn _ _ (n _ (by decide)), rwn _ _ (n _ (by decide)),
        rwn _ _ (n _ (by decide))]
  refine h j (vs ++ [x']) Rn psn ⟨hWn, pRn, hPS.sv, hPS.slotv, fun b => ?_, fun b => ?_, fun b => ?_,
    h8n, fun b => ?_, hcn, fun b q hq => ?_, by simp [hlen], hjl, fun hD => ?_, fun q hq => ?_, ?_,
    hPS.pre⟩
  · rw [e9 b 21#5 (by decide) (by decide) (by decide)]; exact hPS.x21 b
  · rw [hon b 28#5 (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) only [R9, R8, R7, R6, R5, rwn, rws]; rfl
  · rw [e9 b 29#5 (by decide) (by decide) (by decide)]; exact hPS.x29 b
  · rw [hAn b, show 4 = vs.length from hlen.symm, getD_snoc_eq]
  · have h1 : 14 < (fReg q).toNat ∧ fReg q ≠ 28#5 ∧ (fReg q).toNat ≤ 29 := by
      rcases q with _ | _ | _ | _ | q
      · decide
      · decide
      · decide
      · decide
      · omega
    rw [e9 b _ h1.2.2 h1.1 h1.2.1, getD_snoc_lt (by omega)]
    exact hPS.vals b q (by omega)
  · have hf := field_some_loop maxLen_ge9 hPS.jlt hPS.colon hdg hdj
    rw [List.length_drop, show (tokStr p).length - ((tokStr p).length - j) = j by omega,
      if_pos hD] at hf
    have := fields_snoc _ _ vs _ x' _ hPS.spec hf
    rw [hlen] at this; exact this
  · by_cases hlt : q < vs.length
    · rw [getD_snoc_lt hlt]; exact hPS.bnd q hlt
    · have : q = vs.length := by omega
      subst this
      rw [getD_snoc_eq]; exact hx'
  · rw [getD_snoc_lt (by omega)]; exact hPS.sok

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: stores into `do_seal_open`'s frame on flat states
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A 64-bit or 32-bit store of a value known in both runs into the frame (`fq + oo`). -/
theorem sstr (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (sz : MemWidth) (rt : Reg) (addr : AddrMode) (oo : Nat) (v : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.str sz rt addr)) (hr1 : 0x1950 ≤ o) (hr2 : o + 4 ≤ 0x3000)
    (h4 : o % 4 = 0) (hsz : sz = .X64 ∨ sz = .W32) (hoo : oo + 8 ≤ 0xa0)
    (hal : ∀ b, checkAddrSPAligned (sst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (sst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = (fq p + BitVec.ofNat 64 oo, none))
    (hv : ∀ b, (sst p (U b) (Ra b) (pcO o) (ps b) (m b)).readReg64 rt = v)
    (hW : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (slotS p) (fun b => sst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        ((m b).writeSized sz (fq p + BitVec.ofNat 64 oo) v)) →
      TReach k St (fun b => sst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        ((m b).writeSized sz (fq p + BitVec.ofNat 64 oo) v)) Q) :
    TReach k St (fun b => sst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  obtain ⟨-, -, -, -, -, hstk⟩ := fq_facts he
  have hw8 := fun b => rwN_fq he rfl hW b oo 8 (by omega)
  have hw4 := fun b => rwN_fq he rfl hW b oo 4 (by omega)
  refine tstepStr (pcO o) o sz rt addr (fq p + BitVec.ofNat 64 oo) (fun _ => v) hdec rfl (by omega) h4
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (nl_29 o (by omega) (by omega)).1
      (nl_29 o (by omega) (by omega)).2) hal hea
    (fun b => by rcases hsz with rfl | rfl <;> first | exact hw8 b | exact hw4 b) hv ?_
  have e : ∀ b, ({ sst p (U b) (Ra b) (pcO o) (ps b) (m b) with
      mem := (sst p (U b) (Ra b) (pcO o) (ps b) (m b)).mem.writeSized sz (fq p + BitVec.ofNat 64 oo) v,
      pc := pcO o + 4#64 } : State) =
      sst p (U b) (Ra b) (pcO (o + 4)) (ps b) ((m b).writeSized sz (fq p + BitVec.ofNat 64 oo) v) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  rcases hsz with rfl | rfl
  · exact winv_eq (fun b => rfl) (wInv_store hW _ (fun _ => v) (fun _ => pcO (o + 4)) hw8
      (fun i hi => Or.inr (scr_fq he oo i (by omega))) (fun i hi => scr_fq he oo i (by omega))
      (fun i hi => (hstk false _ (scr_fq he oo i (by omega))).2))
  · exact winv_eq (fun b => rfl) (winv_store32 he hW _ (v.truncate 32) (pcO (o + 4)) hw4
      (fun i hi => Or.inr (scr_fq he oo i (by omega))))

theorem apart_qn (q : BitVec 64) (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (q + BitVec.ofNat 64 a) k (q + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `Saved` after stores below the save area. -/
theorem saved_low {s : State} {m m' : Memory} (hs : Saved p s m)
    (h : ∀ c, 0x40 ≤ c → c + 8 ≤ 0xa0 → m'.read64 (fq p + BitVec.ofNat 64 c) = m.read64 (fq p + BitVec.ofNat 64 c)) :
    Saved p s m' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hs
  exact ⟨(h 0x40 (by omega) (by omega)).trans a1, (h 0x48 (by omega) (by omega)).trans a2,
    (h 0x50 (by omega) (by omega)).trans a3, (h 0x58 (by omega) (by omega)).trans a4,
    (h 0x60 (by omega) (by omega)).trans a5, (h 0x68 (by omega) (by omega)).trans a6,
    (h 0x70 (by omega) (by omega)).trans a7, (h 0x78 (by omega) (by omega)).trans a8,
    (h 0x80 (by omega) (by omega)).trans a9, (h 0x88 (by omega) (by omega)).trans a10,
    (h 0x90 (by omega) (by omega)).trans a11, (h 0x98 (by omega) (by omega)).trans a12⟩

/-- A store at `fq + oo` (below `0x40`) keeps `Saved` and the slot index. -/
theorem store_low (he : TokEntry H E C env p s) {s0 : State} {m : Memory} (sz : MemWidth) (oo : Nat)
    (v : BitVec 64) (hsz : sz = .X64 ∨ sz = .W32) (hoo : oo + 8 ≤ 0x40) (hs : Saved p s0 m) :
    Saved p s0 (m.writeSized sz (fq p + BitVec.ofNat 64 oo) v) ∧
    (m.writeSized sz (fq p + BitVec.ofNat 64 oo) v).read64 (p.sp + 0x70#64) = m.read64 (p.sp + 0x70#64) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  obtain ⟨e, -, -, hlo4, -, -⟩ := fq_facts he
  have hlo : 0xa0 ≤ p.sp.toNat := by omega
  have hsl := slot_apart_fq h48 hlo oo (by omega)
  rcases hsz with rfl | rfl
  · refine ⟨saved_low hs fun c h1 h2 => ?_, read64_write64_apart _ _ _ _ hsl⟩
    exact read64_write64_apart _ _ _ _ (apart_qn _ c oo 8 8 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)))
  · refine ⟨saved_low hs fun c h1 h2 => ?_,
      read64_write32_apart _ _ _ _ fun i hi => Nat.le_trans (by decide) (hsl i hi)⟩
    exact read64_write32_apart _ _ _ _ (apart_qn _ c oo 8 4 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)))

theorem cbz_zb8 : ∀ c : BitVec 8,
    ((((zb8 c).truncate 32).zeroExtend 64 : BitVec 64) == 0#64) = decide (c = 0#8) :=
  byte_all (by decide +kernel)

theorem b_ne70 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x070#12) = decide (c ≠ 0x70#8) :=
  byte_all (by decide +kernel)

end Q850.Seal

end
end

section
section
/-!
# q850: a generic `read(0, buf, len)` call under `XI` (`rd_call`)

From any pair at `read`'s entry (`x0 = 0`, `x1 = buf`, `x2 = len`, return address `ra`, the same
`sp0` in both runs) to its return: the count `r = readCount`, the effect `RdEff` per run, and `XI`
with the bytes read secret. No frame of the caller is assumed: the stack below `sp0` and the buffer
are the call's only footprint. Reused by every inlined `secret` loop (`rd_loop`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `read(0, buf, ·)` returning `r` at offset `off` leaves, from the call `w` to the return `v`. -/
structure RdEff (lo sp0 buf : BitVec 64) (off r : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 r
  mf : MemFrame (fun a => InRange buf r a ∨ stackBelow lo sp0 a) w v
  pk : PermKept (fun _ => True) w v
  ek : EnvKept w v
  dit : v.dit = w.dit
  bytes : readBytes v.mem buf r = (w.os.fs.stdin.drop off).take r
  os : ∃ e, w.os.fs.fds 0#64 = some e ∧
    v.os = { w.os with fs := w.os.fs.setFd 0#64 (some { e with offset := off + r }) }

theorem rd_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len off : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites readAddr) (hne : ra ≠ readAddr)
    (hpc : ∀ b, (X b).pc = readAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 0#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hin : ∀ b, StdinAt (X b) off)
    (h : ∀ (r : Nat) (U : Bool → State), r = readCount (X false).os.fs.stdin off len → r ≤ len →
      XI (addMem S (InRange buf r)) U → (∀ b, RdEff lo sp0 buf off r (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := off } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  refine xcall hio.read pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [readShape]; omega)⟩, by simp [readShape],
      by simp [readShape], by simp [readShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx => by simp [readShape] at hx, fun x hx a ha => ?_, fun x hx a ha hs => ?_,
      fun x hx a ha hf => ?_, ⟨?_, ?_, fun a ha => ?_⟩⟩, hin b, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [readShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [readShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [readShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [readShape, pp] at hx; subst hx; exact (hbuf b a ha).1
    · simp [readShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2.2 hs
    · simp [readShape, pp] at hx; subst hx
      exact (hbuf b a ha).2.1 (frozen_image hf)
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  let r := readCount (X false).os.fs.stdin off len
  have hlen : (X false).os.fs.stdin.length = (X true).os.fs.stdin.length :=
    hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb : ∀ b, readCount (X b).os.fs.stdin off len = r := fun b => by
    cases b; rfl; simp only [r, readCount, hlen]
  have hr : r ≤ len := by simp only [r, readCount]; omega
  have hP : ∀ b, SysPost lo (InBuf (buf, readCount (X b).os.fs.stdin off len)) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (readCount (X b).os.fs.stdin off len) ∧
      readBytes (U b).mem buf (readCount (X b).os.fs.stdin off len) =
        ((X b).os.fs.stdin.drop off).take (readCount (X b).os.fs.stdin off len) ∧
      ∃ e, (X b).os.fs.fds 0#64 = some e ∧ (U b).os = { (X b).os with fs := (X b).os.fs.setFd 0#64 (some { e with offset := off + readCount (X b).os.fs.stdin off len }) } :=
    fun b => (hpost b).2.2
  simp only [hrb] at hP
  have hsp' : ∀ b, SysPost lo (InBuf (buf, r)) (X b) (U b) := fun b => (hP b).1
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (fun a => InBuf (pp.arg.buf, readCount (X false).os.fs.stdin pp.arg.off pp.arg.n) a ∨
        stackBelow pp.stackLo (X false).sp a)).Sub (addMem S (InRange buf r)) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h | h
      · exact Or.inl h
      · right; exact h
      · left; apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI (addMem S (InRange buf r)) U :=
    xi_after (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => Or.inl ha⟩) hil hlowU hsub
      (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hsp' b).1.1)
  refine h r U rfl hr hXU (fun b => ⟨?_, fun i h1 h2 => ?_, fun i h1 h2 => (hsp' b).1.2.2.2.2 i h1 h2,
    (hP b).2.1, ?_, fun a _ => (hsp' b).2.2.1 a trivial, ⟨(hsp' b).2.2.2.1,
      fun a _ => (hsp' b).2.2.1 a trivial, fun a ha => ?_⟩, (hsp' b).2.2.2.2.1, (hP b).2.2.1,
      (hP b).2.2.2⟩) (fun b => ?_)
  · rw [(hsp' b).1.2.2.1]; exact hsp b
  · exact (hsp' b).1.2.2.2.1 i h1 h2
  · have := (hsp' b).2.1
    refine memFrame_mono this fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · right; rw [hsp b] at ha; exact ha
  · have hni : InImage a := frozen_image ha
    refine ((hsp' b).2.1 a ?_).2.2
    rintro (h' | h')
    · exact (hbuf b a (by unfold InBuf InRange at h'; unfold InRange; simp only at h'; omega)).2.1 hni
    · rw [hsp b] at h'; exact (hstk b a h').2 hni
  · rw [(hsp' b).1.2.1]; exact hx30 b

end Q850.Seal

end
end

section
section
/-!
# q850: a generic inlined `read_all` loop (`rd_loop`), with explicit pc and registers

The loop `script.c`'s `secret` compiles to when inlined (`do_seal_open`, `do_scatter`,
`do_gather`, `do_vec`), at offset `o` (address `0x1001000 + o`), cursor `rC`, bytes left `rR`:

```
o+0x00 cbz  xR, o+0x28            ; all read
o+0x04 mov  w0, wzr
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   read
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
o+0x24 b    E                     ; short input: exit(2)
```

The caller's state is an abstract invariant `J d b w` (`d` bytes read), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `read`'s effect `RdEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes read into `u`. -/
structure RLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

/-- The loop's instructions at `o`. -/
structure RLCode (o : Nat) (rC rR : BitVec 5) (offbl offE : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) 0x28#64)
  d1 : decode (word (o + 4)) = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  d9 : decode (word (o + 0x24)) = some (.b offE)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = readAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites readAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ readAddr
  lo : 0x1950 ≤ o
  hi : o + 0x28 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29

theorem pcA (o j : Nat) : BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (0x1001000 + (o + j)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_back (o : Nat) (h : o < 2 ^ 40) :
    BitVec.ofNat 64 (0x1001000 + (o + 0x20)) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (0x1001000 + o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem nlA {o j : Nat} (h1 : 0x1950 ≤ o) (h2 : o + j < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ mainEpilogue :=
  nl_29 (o + j) (by omega) h2

theorem addMem_merge {S : Secrets} {u : BitVec 64} {d r n : Nat} (hun : u.toNat + n ≤ 2 ^ 48)
    (hdr : d + r ≤ n) :
    (addMem (addMem S (InRange u d)) (InRange (u + BitVec.ofNat 64 d) r)).Sub
      (addMem S (InRange u (d + r))) := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩
  rcases ha with (h | h) | h
  · exact Or.inl h
  · right; unfold InRange at h ⊢; omega
  · right; unfold InRange at h ⊢
    rw [Q786.toNat_add_ofNat _ _ (by omega)] at h; omega

/-- One iteration from the head with `d < n` read: back to the head with `d + r` (`r > 0`), or the
short exit `b E` with standard input exhausted. -/
theorem rd_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : RLCode o rC rR offbl offE)
    {u sp0 lo : BitVec 64} {n off d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    {W : Bool → State} (hX : XI (addMem S (InRange u d)) W) (hW : RLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ r (W' : Bool → State), 0 < r → d + r ≤ n → XI (addMem S (InRange u (d + r))) W' →
      RLHead o rC rR u sp0 n (d + r) J W' → TReach k St W' Q)
    (hshort : ∀ V : Bool → State, XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb⟩ := hc
  let Sd := addMem S (InRange u d)
  have pW : ∀ i : BitVec 5, ¬ Sd.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) 0x28#64) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 0#64
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => 0#64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 4) hlo' (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [Q786.exec_movwzr _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 0#64).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 8) hlo' (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 0#64).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0xc) hlo' (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl read
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 readAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x10) hlo' (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := readAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) readAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine rd_call hio htl (afterClosed_addMem hcl _) hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d)
    (off + d) ra hra hrne (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) (fun a ha => Or.inl (hstkS a ha))
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro r U hr hrle hXU hU hUpc
  have hr63 : r < 2 ^ 63 := by rw [hr]; simp only [readCount, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJrd d r b _ (U b) (hJX b) hd hrle (hU b)
  have hXU' : XI (addMem S (InRange u (d + r))) U := xi_mono hXU (addMem_merge hun (by omega))
  let Sr := addMem S (InRange u (d + r))
  have pU : ∀ i : BitVec 5, ¬ Sr.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU'.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x14) hlo' (by omega); simpa using this) hXU' hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x18) hlo' (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x1c) hlo' (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt
  have hc : ConditionHolds .GT P1 = decide (0 < r) := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
  by_cases hr0 : 0 < r
  · refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_true hr0, if_pos rfl, pc_back o (by omega)]) pR7 ?_
    intro hY4
    exact hnext r _ hr0 (by omega) hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩
  · have hr00 : r = 0 := by omega
    refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_false hr0]
        simp only [Bool.false_eq_true, if_false]
        rw [pcA, Nat.add_assoc]) pR7 ?_
    intro hY4
    refine xstepR' htl (o + 0x24) (.b offE) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE)
      d9 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x24) hlo' (by omega); simpa using this) hY4 (fun _ => rfl)
      (fun b => by rw [Q786.exec_b]) pR7 ?_
    intro hY5
    subst hr00
    refine hshort _ (xi_mono hY5 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by simpa using ha⟩) (fun _ => rfl) (fun _ => rfl)
      (fun b => by have := hJ7 b (BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE); simpa using this)
      (fun b => ?_)
    have hlenW : (W false).os.fs.stdin.length = (W true).os.fs.stdin.length :=
      hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hr' : 0 = readCount (W false).os.fs.stdin (off + d) (n - d) := hr
    have hl0 : (W false).os.fs.stdin.length ≤ off + d := by
      simp only [readCount, maxRwCount] at hr'; omega
    have hsd : ((U b).os.fs.stdin) = (W b).os.fs.stdin := by
      obtain ⟨e, -, hos⟩ := (hU b).os
      rw [hos]; rfl
    show (U b).os.fs.stdin.length ≤ off + d
    rw [hsd]
    cases b
    · exact hl0
    · rw [← hlenW]; exact hl0

/-- The whole loop from its head with `d ≤ n` read: to `o + 0x28` with all `n` bytes read, or the
short exit `b E` (`d' < n` read, standard input exhausted). -/
theorem rd_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : RLCode o rC rR offbl offE)
    {u sp0 lo : BitVec 64} {n off : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    (hdone : ∀ W : Bool → State, XI (addMem S (InRange u n)) W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x28))) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    ∀ d (W : Bool → State), d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) 0x28#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + (o + 0x28))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b, pcA]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · exact rd_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJrd hX hW hdn
        (fun r W' hr hdr hX' hW' => ih (d + r) W' (by omega) hdr hX' hW')
        (fun V hXV hpc hsp hJ hst => hshort d V hdn hXV hpc hsp hJ hst)
    · exact ih d W (by omega) hd hX hW

end Q850.Seal

end
end

section
section
/-!
# q850: `seal:` (`0x1001a88`) and `open:` (`0x1001ba0`) up to `do_seal_open`'s entry

```
1001a88 mov x0, x27          1001ba0 mov x0, x27
1001a8c mov w1, #1           1001ba4 mov w1, wzr
1001a90 b   1001ba8          1001ba8 stur x24, [x29, #-0x30]
                             1001bac bl  do_seal_open
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- From `0x1001ba8` (`x0` the token, `x1` the flag): `stur x24, [x29, #-0x30]; bl do_seal_open`. -/
theorem so_common {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (sealing : Bool) (W : Bool → State) (hW : CallInv p s W (slot p))
    (hpc : ∀ b, (W b).pc = 0x1001ba8#64)
    (h0 : ∀ b, (W b).regs.read 0#5 = tokAddr p)
    (h1 : ∀ b, (W b).regs.read 1#5 = if sealing then 1#64 else 0#64)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (W b).regs.read i = (s b).regs.read i)
    (h27 : ∀ b, (W b).regs.read 27#5 = tokAddr p)
    (hpre : Pre p 5 (litSO sealing))
    (h : ∀ T, SIn p s T sealing → TReach k St T Q) :
    TReach k St W Q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hda := tokEntry_drvAt he
  let ea := p.sp + 0x70#64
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
  have hw : ∀ b, RwN (W b).mem ea 8 := fun b i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
    have := (hreg _ (Or.inl (slot_mainFrame h48 (hea i hi)))).2
    exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 this
  have hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he false
    exact env.others_offImage _ (hreg _ (Or.inl (slot_mainFrame h48 (hea i hi)))).1
  have hW1 := callInv_store hW ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0xba8) + 4#64) hw hea hni
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hcs b 29#5 (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have h24 : ∀ b, (W b).regs.read 24#5 = BitVec.ofNat 64 p.i := fun b => by
    rw [hcs b 24#5 (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.1
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0xba8)) 0xba8 .X64 (.gpr 24#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) ea (fun _ => BitVec.ofNat 64 p.i)
    rfl rfl (by decide) (by decide) hW.good (fun b => by rw [hpc b]; try rfl)
    (fun b => not_stop htl (hW.good b).2.1 (by rw [hpc b]; decide) (by rw [hpc b]; decide))
    (fun _ => rfl) (fun b => ?_) hw (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    rw [h29 b, BitVec.add_assoc]; rfl
  · simp only [CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact h24 b
  -- bl do_seal_open
  have hW1' : CallInv p s (fun b => { W b with mem := (W b).mem.writeSized .X64 ea (BitVec.ofNat 64 p.i), pc := BitVec.ofNat 64 (0x1001000 + 0xba8) + 4#64 }) (slot p) := hW1
  refine bl_step htl 0xbac 0xdd0#64 0x100297c#64 rfl (by decide) (by decide) (by decide) (by decide)
    hW1'.good (fun _ => rfl) ?_
  have hT := callInv_bl hW1' (BitVec.ofNat 64 (0x1001000 + 0xbac + 4)) 0x100297c#64
  refine h _ ⟨hT, fun _ => rfl, fun b => ?_, fun b => ?_, fun b => ?_, fun b i a1 a2 a3 => ?_,
    fun b => ?_, fun b => ?_, hpre⟩
  · show ((W b).regs.write 30#5 _).read 0#5 = _
    rw [rd_w, if_neg (by decide)]; exact h0 b
  · show ((W b).regs.write 30#5 _).read 1#5 = _
    rw [rd_w, if_neg (by decide)]; exact h1 b
  · show ((W b).regs.write 30#5 _).read 30#5 = _
    rw [rd_w, if_pos rfl]; try rfl
  · show ((W b).regs.write 30#5 _).read i = _
    rw [rd_w, if_neg (fun e => by subst e; simp at a2)]; exact hcs b i a1 a2 a3
  · show ((W b).regs.write 30#5 _).read 27#5 = _
    rw [rd_w, if_neg (by decide)]; exact h27 b
  · show ((W b).mem.write64 ea (BitVec.ofNat 64 p.i)).read64 ea = _
    exact read64_write64_same _ _ _

/-- `seal:` from `0x1001a88`. -/
theorem seal_entry {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (V : Bool → State) (hV : DAt p s (slot p) 0x1001a88#64 V) (hpre : Pre p 5 litSeal)
    (h : ∀ T, SIn p s T true → TReach k St T Q) :
    TReach k St V Q := by
  -- mov x0, x27
  refine cstep htl 0xa88 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0)
    (fun b => (V b).regs.write 0#5 ((V b).regs.read 27#5)) 0x1001a8c#64 (fun b => (V b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hV.inv
    (fun b => by rw [hV.pc b]; try rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hV.pc b]; try rfl)
    (pubW (R := fun b => (V b).regs) (fun i hi => hV.inv.low.1 i (by simpa [drvSec] using hi)) 0#5 (fun b => (V b).regs.read 27#5)
      (Or.inl (by decide))) ?_
  intro h1
  -- mov w1, #1
  refine cstep htl 0xa8c (.moveWide .W32 .MOVZ (.gpr 1#5) 1#16 0)
    (fun b => ((V b).regs.write 0#5 ((V b).regs.read 27#5)).write 1#5 1#64) 0x1001a90#64
    (fun b => (V b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl)
    (pubW (R := fun b => (V b).regs.write 0#5 ((V b).regs.read 27#5))
      (fun i hi => h1.low.1 i (by simpa [drvSec] using hi)) 1#5 (fun _ => 1#64) (Or.inl (by decide))) ?_
  intro h2
  -- b 0x1001ba8
  refine cstep htl 0xa90 (.b 0x118#64)
    (fun b => ((V b).regs.write 0#5 ((V b).regs.read 27#5)).write 1#5 1#64) 0x1001ba8#64
    (fun b => (V b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by rw [Q786.exec_b]; rfl)
    (fun i hi => h2.low.1 i (by simpa [drvSec] using hi)) ?_
  intro h3
  refine so_common he htl true _ h3 (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b i a1 a2 a3 => ?_)
    (fun b => ?_) hpre h
  · show (((V b).regs.write 0#5 _).write 1#5 _).read 0#5 = _
    rw [rd_w, if_neg (by decide), rd_w, if_pos rfl, hV.x27 b]
  · show (((V b).regs.write 0#5 _).write 1#5 _).read 1#5 = _
    rw [rd_w, if_pos rfl]; rfl
  · show (((V b).regs.write 0#5 _).write 1#5 _).read i = _
    rw [rd_w, if_neg (fun e => by subst e; simp at a1), rd_w, if_neg (fun e => by subst e; simp at a1)]
    exact hV.cs b i a1 a2 a3
  · show (((V b).regs.write 0#5 _).write 1#5 _).read 27#5 = _
    rw [rd_w, if_neg (by decide), rd_w, if_neg (by decide), hV.x27 b]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:` / `open:`: the blueprint of `do_seal_open` (`0x100297c`)

`dso` (SealDso) = `dso_parse` (the prologue and the five fields; every failure is `dso_fail`) then
`dso_body` (SealBBlue: `dso_body_of`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- The parsed token at `0x1002c0c` (before `secret(nl, 0)`): `x20 = nl`, `x27 = ad`, `x19 = in`,
`x26` the slot, `x21` the globals' page, `x28 = sealing`, `mo` at `x29 - 0x18`, `!ip` at `sp + 0x1c`. -/
structure PAt (p : DrvArgs) (s : Bool → State) (sealing : Bool) (Y : Bool → State)
    (si nl ad il mo : Nat) (ip : Bool) : Prop where
  w : WInv p s (slot p) Y
  pc : ∀ b, (Y b).pc = 0x1002c0c#64
  sp : ∀ b, (Y b).sp = fq p
  sv : ∀ b, Saved p (s b) (Y b).mem
  slotv : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  x19 : ∀ b, (Y b).regs.read 19#5 = BitVec.ofNat 64 il
  x20 : ∀ b, (Y b).regs.read 20#5 = BitVec.ofNat 64 nl
  x21 : ∀ b, (Y b).regs.read 21#5 = 0x1011000#64
  x26 : ∀ b, (Y b).regs.read 26#5 = BitVec.ofNat 64 si
  x27 : ∀ b, (Y b).regs.read 27#5 = BitVec.ofNat 64 ad
  x28 : ∀ b, (Y b).regs.read 28#5 = if sealing then 1#64 else 0#64
  x29 : ∀ b, (Y b).regs.read 29#5 = fq p + 0x40#64
  smo : ∀ b, (Y b).mem.read64 (fq p + 0x28#64) = BitVec.ofNat 64 mo
  ipf : ∀ b, (Y b).mem.read32 (fq p + 0x1c#64) = if ip then 0#32 else 1#32
  tok : parseTok p.tok = some (if sealing then Tok.sealCall si nl ad il mo ip else Tok.openCall si nl ad il mo ip)
  live : ∃ y, p.slots[si]? = some (some y) ∧ y.zeroed = false
  bnd : nl ≤ maxLen ∧ ad ≤ maxLen ∧ il ≤ maxLen ∧ mo ≤ maxLen

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the in-place tail, `0x1002bd8`-`0x1002c08`, to `PAt`
```
1bd8 stur  x9, [x29, #-24]     1bf0 b.ne  19b8
1bdc cbz   w10, 1c04           1bf4 ldrb  w8, [x8]
1be0 cmp   w10, #':'           1bf8 cbnz  w8, 19b8
1be4 b.ne  19b8                1bfc str   wzr, [sp, #0x1c]
1be8 ldurb w9, [x8, #-1]       1c00 b     1c0c
1bec cmp   w9, #'p'            1c04 mov   w8, #1 ; 1c08 str w8, [sp, #0x1c]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- The memory at `PAt`: `mo` at `fq + 0x28`, `!ip` at `fq + 0x1c`. -/
def tailM (p : DrvArgs) (m : Memory) (mo : Nat) (ip : Bool) : Memory :=
  (m.writeSized .X64 (fq p + BitVec.ofNat 64 0x28) (BitVec.ofNat 64 mo)).writeSized .W32
    (fq p + BitVec.ofNat 64 0x1c) (if ip then 0#64 else 1#64)

theorem list5 {vs : List Nat} (h : vs.length = 5) :
    vs = [vs.getD 0 0, vs.getD 1 0, vs.getD 2 0, vs.getD 3 0, vs.getD 4 0] := by
  match vs, h with
  | [_, _, _, _, _], _ => rfl

theorem drop4_lit {sealing : Bool} {r : Bytes} (hr : tokStr p = litSO sealing ++ r) :
    (tokStr p).drop 4 = ascii ':' :: r := by
  rw [hr]; cases sealing <;> rfl

/-- `PAt` from `P5` at the end of the parse. -/
theorem tail_pat (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} {j : Nat}
    {vs : List Nat} {R R' : Bool → RegFile} {ps ps' : Bool → PState} {m : Bool → Memory}
    (hP : P5 p s T sealing j vs R ps m) (ip : Bool) {rest : Bytes}
    (hf : fields 5 ((tokStr p).drop 4) = some (vs, rest)) (hip : inplaceTail rest = some ip)
    (hR : ∀ b (r : BitVec 5), 14 < r.toNat → (R' b).read r = (R b).read r)
    (hW : WInv p s (slotS p) (fun b => sst p (T b) (R' b) (pcO 0x1c0c) (ps' b) (tailM p (m b) (vs.getD 4 0) ip))) :
    PAt p s sealing (fun b => sst p (T b) (R' b) (pcO 0x1c0c) (ps' b) (tailM p (m b) (vs.getD 4 0) ip))
      (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0) (vs.getD 4 0) ip := by
  have st1 := fun b => store_low he (m := m b) .X64 0x28 (BitVec.ofNat 64 (vs.getD 4 0)) (Or.inl rfl)
    (by omega) (hP.sv b)
  have st2 := fun b => store_low he .W32 0x1c (if ip then 0#64 else 1#64) (Or.inr rfl) (by omega) (st1 b).1
  obtain ⟨r, hr⟩ := lit_facts hP.pre
  have hv := list5 hP.len
  refine ⟨winv_slot hW, fun _ => rfl, fun _ => rfl, fun b => (st2 b).1, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, ?_, entB_one hP.sok.2, ⟨hP.bnd 1 (by omega), hP.bnd 2 (by omega), hP.bnd 3 (by omega),
    hP.bnd 4 (by omega)⟩⟩
  · show (tailM p (m b) _ ip).read64 _ = _
    unfold tailM; rw [(st2 b).2, (st1 b).2]; exact hP.slotv b
  · show (R' b).read 19#5 = _
    rw [hR b _ (by decide)]; exact hP.vals b 3 (by omega)
  · show (R' b).read 20#5 = _
    rw [hR b _ (by decide)]; exact hP.vals b 1 (by omega)
  · show (R' b).read 21#5 = _
    rw [hR b _ (by decide)]; exact hP.x21 b
  · show (R' b).read 26#5 = _
    rw [hR b _ (by decide)]; exact hP.vals b 0 (by omega)
  · show (R' b).read 27#5 = _
    rw [hR b _ (by decide)]; exact hP.vals b 2 (by omega)
  · show (R' b).read 28#5 = _
    rw [hR b _ (by decide)]; exact hP.x28 b
  · show (R' b).read 29#5 = _
    rw [hR b _ (by decide)]; exact hP.x29 b
  · show (tailM p (m b) _ ip).read64 (fq p + BitVec.ofNat 64 0x28) = _
    unfold tailM
    simp only [Mem.writeSized]
    rw [read64_write32_apart _ _ _ _ (apart_qn _ 0x28 0x1c 8 4 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega))), read64_write64_same]
  · show (tailM p (m b) _ ip).read32 (fq p + BitVec.ofNat 64 0x1c) = _
    unfold tailM
    simp only [Mem.writeSized]
    rw [read32_write32_same]; cases ip <;> rfl
  · rw [parse_so sealing hr]
    rw [drop4_lit hr, hv] at hf
    exact so_ok hf hip

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the in-place tail's steps (`ftail`), `0x1002bd8` to `PAt` at `0x1002c0c`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem x8_succ {x a : BitVec 64} {j : Nat} (h : x + 0xffffffffffffffff#64 = a + BitVec.ofNat 64 (j + 1)) :
    x = a + BitVec.ofNat 64 (j + 2) := by
  have e : x = x + 0xffffffffffffffff#64 + 1#64 := by
    rw [BitVec.add_assoc, show (0xffffffffffffffff#64 + 1#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  rw [e, h, addr_succ]

theorem drop_nil_of_tb {j : Nat} (hj : j ≤ (tokStr p).length) (hz : tb p j = 0#8) : (tokStr p).drop j = [] := by
  have : j = (tokStr p).length := by
    rcases Nat.lt_or_ge j (tokStr p).length with h | h
    · exact absurd hz (tb_nz h)
    · omega
  subst this; exact List.drop_length

theorem rdW32s (p : DrvArgs) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory)
    (d : BitVec 5) (hd : (d == 31#5) = false) :
    (sst p U R pc ps m).readReg .W32 (.gpr d) = ((R.read d).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, sst]

/-- **The tail**: from `P5` to `PAt` (or the failure exit). -/
theorem ftail (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State} {m : Bool → Memory}
    {j : Nat} {vs : List Nat} {R : Bool → RegFile} {ps : Bool → PState}
    (hP : P5 p s T sealing j vs R ps m)
    (h : ∀ Y si nl ad il mo ip, PAt p s sealing Y si nl ad il mo ip →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (R b) (pcO 0x1bd8) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨-, hqal, -, -, -, -⟩ := fq_facts he
  let mo := vs.getD 4 0
  let m1 : Bool → Memory := fun b => (m b).writeSized .X64 (fq p + BitVec.ofNat 64 0x28) (BitVec.ofNat 64 mo)
  have sv1 : ∀ b, Saved p (s b) (m1 b) := fun b =>
    (store_low he (m := m b) .X64 0x28 (BitVec.ofNat 64 mo) (Or.inl rfl) (by omega) (hP.sv b)).1
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (slotS p) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m1 b)) →
      TReach k (fun b => TokStop (s b)) (fun b => sst p (T b) (Rf b) (pcO 0x19b8) (psf b) (m1 b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw =>
    dso_fail hH hE he (winv_slot hw) (fun _ => rfl) (fun _ => rfl) sv1
  -- stur x9, [x29, #-24]
  refine sstr he htl 0x1bd8 .X64 (.gpr 9#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64) 0x28
    (BitVec.ofNat 64 mo) R ps m rfl (by decide) (by decide) (by decide) (Or.inl rfl) (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [hP.x29 b, BitVec.add_assoc]; rfl)
    (fun b => by
      simp only [CpuState.readReg64, sst]
      rw [show ((9#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      exact hP.x9 b)
    hP.w fun hW1 => ?_
  let c := tb p j
  have hx10 : ∀ b, ((((R b).read 10#5).truncate 32).zeroExtend 64 == 0#64) = decide (c = 0#8) := fun b => by
    rw [hP.x10 b]; exact cbz_zb8 c
  -- cbz w10, 1c04
  by_cases hz : c = 0#8
  · have hT : ∀ b, ((((R b).read 10#5).truncate 32).zeroExtend 64 == 0#64) = true := fun b => by
      rw [hx10 b]; exact decide_eq_true hz
    refine sstepP htl 0x1bdc (.cbz .W32 false (.gpr 10#5) 0x28#64) R R ps ps m1 (pcO 0x1c04) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW1
      (fun b => by
        rw [Q786.exec_cbz32]
        simp only [rdW32s _ _ _ _ _ _ 10#5 rfl, hT b, if_true, Bool.false_eq_true, if_false, if_true]; simp only [sst]
        rw [show pcO 0x1bdc + 0x28#64 = pcO 0x1c04 by decide])
      hP.pub fun hW2 => ?_
    -- mov w8, #1
    let R3 : Bool → RegFile := fun b => (R b).write 8#5 1#64
    refine sstepR htl 0x1c04 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) R R3 ps ps m1 rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW2
      (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1c04 rfl]; rfl)
      (spub hP.pub _ _) fun hW3 => ?_
    -- str w8, [sp, #0x1c]
    refine sstr he htl 0x1c08 .W32 (.gpr 8#5) (.Offset .sp 0x1c#64) 0x1c 1#64 R3 ps m1 rfl
      (by decide) (by decide) (by decide) (Or.inr rfl) (by decide)
      (fun b => by
        show (((fq p) &&& 0b1111#64) == 0#64) = true
        exact spAligned_of hqal)
      (fun b => rfl)
      (fun b => by
        simp only [CpuState.readReg64, sst]
        rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl]
        simp only [Bool.false_eq_true, if_false]
        exact rws _ _ _)
      hW3 fun hW4 => ?_
    have hjl : j = (tokStr p).length ∨ j < (tokStr p).length := by have := hP.jle; omega
    have hf := hP.spec (Or.inl hz)
    rw [drop_nil_of_tb hP.jle hz] at hf
    exact h _ _ _ _ _ _ _ (tail_pat he hP false hf ip_nil
      (fun b r hr => rwn _ _ (fun e => by subst e; simp at hr)) hW4)
  have hT : ∀ b, ((((R b).read 10#5).truncate 32).zeroExtend 64 == 0#64) = false := fun b => by
    rw [hx10 b]; exact decide_eq_false hz
  refine sstepR htl 0x1bdc (.cbz .W32 false (.gpr 10#5) 0x28#64) R R ps ps m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW1
    (fun b => by
      rw [Q786.exec_cbz32]
      simp only [rdW32s _ _ _ _ _ _ 10#5 rfl, hT b, Bool.false_eq_true, if_false, if_true]; simp only [sst]
      rw [pc_add4 _ 0x1bdc rfl])
    hP.pub fun hW2 => ?_
  have hjl : j < (tokStr p).length := tb_lt_of_nz hP.jle hz
  -- cmp w10, #':' ; b.ne
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine sstepR htl 0x1be0 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) R R ps psA m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]; rw [pc_add4 _ 0x1be0 rfl, hP.x10 b])
    hP.pub fun hW3 => ?_
  have hne : ∀ b, ConditionHolds .NE (psA b) = decide (c ≠ 0x3a#8) := fun b => b_ne3a c
  by_cases hc' : c ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psA b) = true := fun b => by rw [hne b]; exact decide_eq_true hc'
    exact sstepP htl 0x1be4 (.bCond .NE 0xfffffffffffffdd4#64) R R psA psA m1 (pcO 0x19b8) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW3
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1be4 + 0xfffffffffffffdd4#64 = pcO 0x19b8 by decide])
      hP.pub (F8 R psA hP.pub)
  have hT : ∀ b, ConditionHolds .NE (psA b) = false := fun b => by rw [hne b]; exact decide_eq_false hc'
  refine sstepR htl 0x1be4 (.bCond .NE 0xfffffffffffffdd4#64) R R psA psA m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW3
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1be4 rfl])
    hP.pub fun hW4 => ?_
  have hcj : c = 0x3a#8 := Classical.byContradiction hc'
  -- ldurb w9, [x8, #-1]
  refine sldb he htl 0x1be8 9#5 0xffffffffffffffff#64 R psA m1 rfl (by decide) (by decide) (by decide)
    rfl (by decide) (j + 1) (by omega) hP.x8 hW4 fun hW5 => ?_
  let c1 := tb p (j + 1)
  let R5 : Bool → RegFile := fun b => (R b).write 9#5 (zb8 c1)
  have pR5 : Pub R5 := spub hP.pub _ _
  -- cmp w9, #'p' ; b.ne
  let psB : Bool → PState := fun _ => flagsWI .SUBS (zb8 c1) 0x070#12
  refine sstepR htl 0x1bec (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x070#12 false) R5 R5 psA psB m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW5
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [sst]
      rw [pc_add4 _ 0x1bec rfl, show (R5 b).read 9#5 = zb8 c1 from rws _ _ _])
    pR5 fun hW6 => ?_
  have hne' : ∀ b, ConditionHolds .NE (psB b) = decide (c1 ≠ 0x70#8) := fun b => b_ne70 c1
  by_cases hp' : c1 ≠ 0x70#8
  · have hT : ∀ b, ConditionHolds .NE (psB b) = true := fun b => by rw [hne' b]; exact decide_eq_true hp'
    exact sstepP htl 0x1bf0 (.bCond .NE 0xfffffffffffffdc8#64) R5 R5 psB psB m1 (pcO 0x19b8) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW6
      (fun b => by
        rw [exec_bcond]; simp only [sst, hT b, if_true]
        rw [show pcO 0x1bf0 + 0xfffffffffffffdc8#64 = pcO 0x19b8 by decide])
      pR5 (F8 R5 psB pR5)
  have hT' : ∀ b, ConditionHolds .NE (psB b) = false := fun b => by rw [hne' b]; exact decide_eq_false hp'
  refine sstepR htl 0x1bf0 (.bCond .NE 0xfffffffffffffdc8#64) R5 R5 psB psB m1 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW6
    (fun b => by
      rw [exec_bcond]; simp only [sst, hT' b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x1bf0 rfl])
    pR5 fun hW7 => ?_
  have hpj : c1 = 0x70#8 := Classical.byContradiction hp'
  have hjl1 : j + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [show tb p (j + 1) = c1 from rfl, hpj]; decide)
  -- ldrb w8, [x8]
  have hb := fun b => tok_memS he hW7 b (j + 2) (by omega)
  let c2 := tb p (j + 2)
  refine sldr htl 0x1bf4 .W32 .B8 8#5 (.Offset (.gpr 8#5) 0#64) (tokAddr p + BitVec.ofNat 64 (j + 2))
    (zb8 c2) R5 psB m1 rfl (by decide) (by decide) (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, sst]
      rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R5 b).read 8#5 = (R b).read 8#5 from rwn _ _ (by decide), x8_succ (hP.x8 b),
        BitVec.add_zero])
    (fun b => (hb b).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (m1 b).read8 (tokAddr p + BitVec.ofNat 64 (j + 2)) = c2 from (hb b).1]
      exact zx_ldb _) hW7 fun hW8 => ?_
  let R8 : Bool → RegFile := fun b => (R5 b).write 8#5 (zb8 c2)
  have pR8 : Pub R8 := spub pR5 _ _
  -- cbnz w8, 19b8
  have hx8 : ∀ b, ((((R8 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = decide (c2 = 0#8) := fun b => by
    rw [show (R8 b).read 8#5 = zb8 c2 from rws _ _ _]; exact cbz_zb8 c2
  by_cases hz2 : ¬ c2 = 0#8
  · have hT : ∀ b, ((((R8 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = false := fun b => by
      rw [hx8 b]; exact decide_eq_false hz2
    exact sstepP htl 0x1bf8 (.cbz .W32 true (.gpr 8#5) 0xfffffffffffffdc0#64) R8 R8 psB psB m1 (pcO 0x19b8)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW8
      (fun b => by
        rw [Q786.exec_cbnz32]
        simp only [rdW32s _ _ _ _ _ _ 8#5 rfl, hT b, Bool.false_eq_true, if_false, if_true]; simp only [sst]
        rw [show pcO 0x1bf8 + 0xfffffffffffffdc0#64 = pcO 0x19b8 by decide])
      pR8 (F8 R8 psB pR8)
  have hz2' : c2 = 0#8 := Classical.byContradiction hz2
  have hT2 : ∀ b, ((((R8 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = true := fun b => by
    rw [hx8 b]; exact decide_eq_true hz2'
  refine sstepR htl 0x1bf8 (.cbz .W32 true (.gpr 8#5) 0xfffffffffffffdc0#64) R8 R8 psB psB m1
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW8
    (fun b => by
      rw [Q786.exec_cbnz32]
      simp only [rdW32s _ _ _ _ _ _ 8#5 rfl, hT2 b, if_true, Bool.false_eq_true, if_false, if_true]; simp only [sst]
      rw [pc_add4 _ 0x1bf8 rfl])
    pR8 fun hW9 => ?_
  -- str wzr, [sp, #0x1c]
  refine sstr he htl 0x1bfc .W32 .xzr (.Offset .sp 0x1c#64) 0x1c (if true then 0#64 else 1#64) R8 psB m1 rfl
    (by decide) (by decide) (by decide) (Or.inr rfl) (by decide)
    (fun b => by
      show (((fq p) &&& 0b1111#64) == 0#64) = true
      exact spAligned_of hqal)
    (fun b => rfl) (fun b => rfl) hW9 fun hW10 => ?_
  -- b 1c0c
  refine sstepP htl 0x1c00 (.b 0xc#64) R8 R8 psB psB _ (pcO 0x1c0c) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) hW10
    (fun b => by
      rw [Q786.exec_b]; simp only [sst]
      rw [show pcO (0x1bfc + 4) + 0xc#64 = pcO 0x1c0c by decide])
    pR8 fun hW11 => ?_
  have hf := hP.spec (Or.inr (Or.inr hcj))
  rw [tok_drop_cons hjl, tok_drop_cons hjl1, drop_nil_of_tb (by omega) hz2'] at hf
  rw [show tb p j = c from rfl, hcj, show tb p (j + 1) = c1 from rfl, hpj] at hf
  exact h _ _ _ _ _ _ _ (tail_pat he hP true hf ip_p
    (fun b r hr => by
      rw [rwn _ _ (fun e => by subst e; simp at hr), rwn _ _ (fun e => by subst e; simp at hr)]) hW11)

end Q850.Seal

end
end

section
section
/-!
# q850: a GENERIC inlined `secret` block: `OPENSSL_malloc` then the read loop (`mrd`)

Every inlined `secret(n, room)` of `script.c` (`do_seal_open`, `main`'s `scatter:`/`gather:`,
`do_vec`) compiles to: the request computed into `x0`, `bl OPENSSL_malloc` (offset `obl`), a few
caller-specific instructions (`cbz x0` to `exit(3)`, moves of the pointer into the loop's cursor
register and of `n` into its remaining register, maybe a store of the pointer), then the read loop
`rd_loop` (`RLCode o rC rR …`).

`mal_call`: the call `bl OPENSSL_malloc` at offset `obl` under `XI`, to its return with `MalPost`.
`mrd`: `mal_call`, then the caller's glue `hglue` (from the return to the loop head with the
caller's loop invariant `J u` at `d = 0`), then `rd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `OPENSSL_malloc(req)` called from `t` (the state at the `bl`, offset `obl`) leaves at its
return `v`, per run: the block `(u - 8, req + 8)`. -/
structure MalPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (L : Live) (R bb nn tt : Nat) (lo : BitVec 64) (req : Nat) (obl : Nat) (t : State)
    (u : BitVec 64) (v : State) : Prop where
  pc : v.pc = BitVec.ofNat 64 (0x1001000 + (obl + 4))
  sp : v.sp = t.sp
  x0 : v.regs.read 0#5 = u
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = t.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (t.vregs.read i).extractLsb' 0 64
  inv : HInv env (L ++ [(u - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
    (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) v
  fresh : FreshBlock env.others L v.mem (u - 8#64) (req + 8)
  pre : readLe v.mem (u - 8#64) 8 = req
  mf : MemFrame (HeapCallFp env L lo t (fun _ => False)) t v
  pk : PermKept (fun a => env.others a ∨ InLive L a) t v
  ek : EnvKept t v
  dit : v.dit = t.dit
  os : v.os.brkStart = t.os.brkStart ∧ v.os.fs = t.os.fs ∧ v.os.trace = t.os.trace ∧
    v.os.sigActions = t.os.sigActions ∧ v.os.sigAltStack = t.os.sigAltStack ∧
    v.os.sigMask = t.os.sigMask ∧ v.os.sigPending = t.os.sigPending

/-- The code of the call: `bl OPENSSL_malloc` at offset `obl`. -/
structure MalCode (obl : Nat) (offm : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offm)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offm = osslMallocAddr
  ra : BitVec.ofNat 64 (0x1001000 + (obl + 4)) ∈ returnSites osslMallocAddr
  lo : 0x1950 ≤ obl
  hi : obl + 4 < 0x3000
  al : obl % 4 = 0

/-- GENERIC: `bl OPENSSL_malloc` at offset `obl` with `x0 = req`, under `XI S`. -/
theorem mal_call {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {obl : Nat} {offm : BitVec 64} (hm : MalCode obl offm)
    {env : HeapEnv} {L : Live} {R bb nn tt req : Nat} {lo sp0 : BitVec 64}
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + obl))
    (hsp : ∀ b, (T b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + osslStackNeed ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ (u : BitVec 64) (U : Bool → State), XI S U → u ≠ 0#64 →
      (∀ b, MalPost HInv env L R bb nn tt lo req obl (T b) u (U b)) → TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4⟩ := hm
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = BitVec.ofNat 64 (0x1001000 + (obl + 4)) := by simp only [r, Nat.add_assoc]
  refine bl_step htl obl offm osslMallocAddr hdec (by omega) h4 (nl_29 obl hlo1 (by omega)) htgt
    hX.good hpc ?_
  have hX' : XI S (fun b => blS r osslMallocAddr (T b)) :=
    xi_regs' hX (fun b => (T b).regs.write 30#5 r) osslMallocAddr (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hX.low.1 i hi)
  have hrne : r ≠ osslMallocAddr := by
    rw [er]; intro e
    have := congrArg BitVec.toNat e
    simp only [osslMallocAddr, BitVec.toNat_ofNat] at this
    omega
  refine xcall_malloc hO htl env L R bb nn tt req lo hX' hcl (fun _ => rfl)
    (fun b => by show (T b).sp.toNat % 16 = 0; rw [hsp b]; exact hal) r
    (fun b => by show ((T b).regs.write 30#5 r).read 30#5 = r; rw [rws]) (by rw [er]; exact hra) hrne
    (fun b => by show ((T b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => hH.frame env _ _ _ _ _ (T b) _ (hinv b)
      ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    hsecL
    (fun b => ⟨by show _ ≤ (T b).sp.toNat; rw [hsp b]; exact hlo,
      by show (T b).sp.toNat ≤ _; rw [hsp b]; exact h48,
      fun a ha => by
        have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
        exact ⟨(hstk b a ha').1, (hstk b a ha').2.1⟩⟩)
    (fun b a ha => by
      have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
      exact (hstk b a ha').2.2)
    (fun a ha => hstkS a (by rw [← hsp false]; exact ha)) (fun b => hhooks b) hhs hreq ?_
  intro U hXU hpost hek hx0
  let u := (U false).regs.read 0#5
  have hu : ∀ b, (U b).regs.read 0#5 = u := fun b => by cases b; rfl; exact hx0.symm
  have hfr : ∀ b, FreshBlock env.others L (U b).mem (u - 8#64) (req + 8) := fun b => by
    have := (hpost b).2.1; rw [show (U b).regs.read 0 = u from hu b] at this; exact this
  have hu0 : u ≠ 0#64 := by
    intro e
    have := (hfr false).2.2.2.1
    rw [e, show ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 by decide] at this
    omega
  refine h u U hXU hu0 fun b => ?_
  obtain ⟨⟨⟨_, hpcU, hspU, hkeep, hvk⟩, hmf, hpk, hbs, hfs, htr, hsa, hsas, hsm, hsg⟩, -, hpre, hinvU⟩ :=
    hpost b
  rw [show (U b).regs.read 0 = u from hu b] at hpre hinvU
  refine ⟨?_, hspU, hu b, fun i h1 h2 => ?_, hvk, hinvU, hfr b, hpre, hmf, fun a ha => ?_, (hek b).1,
    (hek b).2, ⟨hbs, hfs, htr, hsa, hsas, hsm, hsg⟩⟩
  · rw [hpcU]; show ((T b).regs.write 30#5 r).read 30#5 = _; rw [rws, er]
  · rw [hkeep i h1 h2]
    show ((T b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · rcases ha with ha | ha
    · exact hpk a (Or.inl ha)
    · exact hpk a (Or.inr ⟨ha, id⟩)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the body's state (`BR`, `BAt`) from `PAt` (`0x1002c0c`) to the frees

`BR … y Lx O' Q' bb nn tt c w` (per run, relative to the run's `PAt` state `y` and token entry
`s0`): `do_seal_open`'s frame (`sp = fq p`, the saved registers, `mo` and `!ip` in the frame), the
allocator holding `p.L ++ Lx` with credits `bb nn tt`, the queue at `O' Q'`, the blocks `Lx` fresh,
memory changed since `y` only in `BFp` (allocator memory, its statics, the scratch stack, `errno`,
the queue's statics and blocks, the slot's context object `sq p si`), the contexts kept, standard
input `c` bytes on from `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- The slot `si`'s context object (`0` if none). -/
def sq (p : DrvArgs) (si : Nat) : BitVec 64 :=
  match p.slots[si]? with
  | some (some y) => y.q
  | _ => 0#64

/-- What the body may change in memory (since `PAt`). -/
def BFp (env : HeapEnv) (p : DrvArgs) (q : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ DrvScratch p a ∨ InErrno a ∨
    ErrStatic a ∨ InLive p.O a ∨ CtxObj q a

/-- The block of `OPENSSL_malloc(max n 1)` at user pointer `u`. -/
def blk (u : BitVec 64) (n : Nat) : BitVec 64 × Nat := (u - 8#64, max n 1 + 8)

/-- Credits of a list of blocks. -/
def costP (A : Live) : Nat := (A.map fun e => mallocPhysCost e.2).sum
def costC (A : Live) : Nat := (A.map fun e => mapCountCost e.2).sum
def costB (A : Live) : Nat := (A.map fun e => mapByteCost e.2).sum

/-- The `n` bytes of run `y`'s standard input from `p.pos + off`. -/
def seg (p : DrvArgs) (y : State) (off n : Nat) : Bytes := (y.os.fs.stdin.drop (p.pos + off)).take n

/-- The in-block's request: `max il mo` in place, `il` otherwise. -/
def rqIn (il mo : Nat) (ip : Bool) : Nat := if ip then max il mo else il

/-- A driver block at `u` (request `max m 1`) whose first bytes are `bs`. -/
structure BlkOk (w : State) (u : BitVec 64) (m : Nat) (bs : Bytes) : Prop where
  pre : readLe w.mem (u - 8#64) 8 = max m 1
  bytes : readBytes w.mem u bs.length = bs

/-- `do_seal_open`'s fixed registers: the globals' page, the slot, `sealing`, the frame pointer. -/
structure RgC (p : DrvArgs) (si : Nat) (sealing : Bool) (w : State) : Prop where
  x21 : w.regs.read 21#5 = 0x1011000#64
  x26 : w.regs.read 26#5 = BitVec.ofNat 64 si
  x28 : w.regs.read 28#5 = if sealing then 1#64 else 0#64
  x29 : w.regs.read 29#5 = fq p + 0x40#64

/-- The body's per-run state, relative to the token's entry `s0` and the run's `PAt` state `y`. -/
structure BR (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si mo : Nat)
    (ip : Bool) (s0 y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat)
    (w : State) : Prop where
  sp : w.sp = fq p
  inv : H env (p.L ++ Lx) p.R bb nn tt w
  einv : E env O' Q' w
  lx : ∀ e ∈ Lx, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  mf : MemFrame (BFp env p (sq p si)) y w
  pk : PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) y w
  ek : EnvKept y w
  ck : ∀ x ∈ p.ctxs, ∀ c, C env x.q c y → C env x.q c w
  stdin : w.os.fs.stdin = y.os.fs.stdin
  entries : w.os.fs.entries = y.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → w.os.fs.fds fd = y.os.fs.fds fd
  fd0 : ∃ e, y.os.fs.fds 0#64 = some e ∧ w.os.fs.fds 0#64 = some { e with offset := p.pos + c }
  cle : p.pos + c ≤ y.os.fs.stdin.length
  osk : w.os.brkStart = y.os.brkStart ∧ w.os.sigActions = y.os.sigActions ∧
    w.os.sigAltStack = y.os.sigAltStack ∧ w.os.sigMask = y.os.sigMask ∧
    w.os.sigPending = y.os.sigPending
  sv : Saved p s0 w.mem
  smo : w.mem.read64 (fq p + 0x28#64) = BitVec.ofNat 64 mo
  ipf : w.mem.read32 (fq p + 0x1c#64) = if ip then 0#32 else 1#32

/-- The body's pair state at `pc` with secrets `S`. -/
structure BAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si mo : Nat)
    (ip : Bool) (s Y : Bool → State) (S : Secrets) (pc : BitVec 64) (Lx O' : Live)
    (Q' : List (BitVec 32)) (bb nn tt c : Nat) (W : Bool → State) : Prop where
  xi : XI S W
  pc : ∀ b, (W b).pc = pc
  r : ∀ b, BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c (W b)

/-- The blocks after the three reads, and the out block (none in place). -/
def A1 (nb : BitVec 64) (nl : Nat) : Live := [blk nb nl]
def A2 (nb ab : BitVec 64) (nl ad : Nat) : Live := [blk nb nl, blk ab ad]
def A3 (nb ab ib : BitVec 64) (nl ad il mo : Nat) (ip : Bool) : Live :=
  [blk nb nl, blk ab ad, blk ib (rqIn il mo ip)]
def A4 (nb ab ib ob : BitVec 64) (nl ad il mo : Nat) (ip : Bool) : Live :=
  A3 nb ab ib nl ad il mo ip ++ (if ip then [] else [blk ob mo])

/-- The secrets once the blocks hold standard input. -/
def S1 (p : DrvArgs) (nb : BitVec 64) (nl : Nat) : Secrets := addMem (drvSec p false) (InRange nb nl)
def S2 (p : DrvArgs) (nb ab : BitVec 64) (nl ad : Nat) : Secrets := addMem (S1 p nb nl) (InRange ab ad)
def S3 (p : DrvArgs) (nb ab ib : BitVec 64) (nl ad il : Nat) : Secrets :=
  addMem (S2 p nb ab nl ad) (InRange ib il)
/-- After the AEAD call: the out buffer too. -/
def S5 (p : DrvArgs) (nb ab ib ob : BitVec 64) (nl ad il mo : Nat) : Secrets :=
  addMem (S3 p nb ab ib nl ad il) (InRange ob mo)

/-- The parameter after the token: the queue's first use `N`, contents `Q'`, the next index and
standard input's position. -/
def pNext (p : DrvArgs) (N : Live) (Q' : List (BitVec 32)) (c : Nat) : DrvArgs :=
  { errNext p N Q' with i := p.i + 1, pos := p.pos + c }

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the sub-blueprint of `dso_body` (`0x1002c0c` to `main`'s tail)

Phases (each a continuation lemma; exits inside go to `b_exit2`):
- `b_nonce` `0x1002c0c`-`0x1002c4c`: `mrd` (malloc `0xc14`, loop `0x1c28` x22/x24) to `0x1002c50`;
- `b_ad`    `0x1002c50`-`0x1002c90`: `mrd` (malloc `0xc58`, loop `0x1c6c` x24/x25) to `0x1002c94`;
- `b_in`    `0x1002c94`-`0x1002cec`: `mrd` (malloc `0xcb4`, loop `0x1cc8` x25/x23) to `0x1002cf0`;
- `b_outb`  `0x1002cf0`-`0x1002d10`: `xalloc(mo)` unless in place, to `0x1002d14`;
- `b_aead`  `0x1002d14`-`0x1002d78`: the AEAD call (`CtxOk.seal_`/`open_` via `xcallOut`) to `0x1002d7c`;
- `b_stat`  `0x1002d7c`-`0x1002db8`: the status byte and its `write_all`, to `0x1002dbc`;
- `b_outw`  `0x1002dbc`-`0x1002de8`: the output's `write_all`, to `0x1002df4`;
- `b_free`  `0x1002df4`-`0x1002e18`: the four `OPENSSL_free`s, to `0x1002e1c`;
- `b_fin`   `0x1002e1c`: `w0 = 1`, `dso_epi`, `main`'s `cbnz`, `next_tail19`;
- `b_exit2` `0x1002dec`: `exit(2)` (short standard input).

Proved phases live in their own modules (`b_exit2_pf` SealBP2, `b_nonce_pf` SealBP6, `b_ad_pf` SealBP7,
`b_in_pf` SealBP8, `b_outb_pf` SealBP9, `b_aead_pf` SealBA14, `b_stat_pf` SealBW5, `b_outw_pf` SealBW6);
only the open phases are stated here.
`dso_body_of` (the composition) is in SealBFinal.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- The hypotheses every phase shares. -/
structure Env0 (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (sealing : Bool) (Y : Bool → State) (si nl ad il mo : Nat) (ip : Bool) :
    Prop where
  hk : KernelOk k
  hH : HeapOk_v2 (kernelProgram k) H
  hE : ErrOk (kernelProgram k) H E
  hO : OsslOk (kernelProgram k) H
  hC : CtxOk (kernelProgram k) H E C
  he : TokEntry H E C env p s
  hsp : ∀ b, StdinPos p (s b)
  hY : PAt p s sealing Y si nl ad il mo ip

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The facts at `0x1002d14` (before the AEAD call): the out buffer `ob` (`ib` in place). -/
structure BP4 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (sealing : Bool) (Y : Bool → State) (si nl ad il mo : Nat) (ip : Bool)
    (nb ab ib ob : BitVec 64) (W : Bool → State) : Prop where
  ba : BAt H E C env p si mo ip s Y (S3 p nb ab ib nl ad il) 0x1002d14#64
    (A4 nb ab ib ob nl ad il mo ip) p.O p.Q
    (p.b - costP (A4 nb ab ib ob nl ad il mo ip)) (p.n - costC (A4 nb ab ib ob nl ad il mo ip))
    (p.t - costB (A4 nb ab ib ob nl ad il mo ip)) (nl + ad + il) W
  rc : ∀ b, RgC p si sealing (W b)
  x19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 il
  x20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 nl
  x27 : ∀ b, (W b).regs.read 27#5 = BitVec.ofNat 64 ad
  x22 : ∀ b, (W b).regs.read 22#5 = ab
  x24 : ∀ b, (W b).regs.read 24#5 = ib
  x25 : ∀ b, (W b).regs.read 25#5 = ob
  nbm : ∀ b, (W b).mem.read64 (fq p + 0x20#64) = nb
  kn : ∀ b, BlkOk (W b) nb nl (seg p (s b) 0 nl)
  ka : ∀ b, BlkOk (W b) ab ad (seg p (s b) nl ad)
  ki : ∀ b, BlkOk (W b) ib (rqIn il mo ip) (seg p (s b) (nl + ad) il)
  ko : ip = false → ∀ b, readLe (W b).mem (ob - 8#64) 8 = max mo 1
  oip : ip = true → ob = ib

/-- The facts at `0x1002d7c` (the AEAD call returned `r`, the queue's first use `N`, contents
`Q2`): `out_len` at `x29 - 0x10` public and within `mo` on success. -/
structure BP5 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (sealing : Bool) (Y : Bool → State) (si nl ad il mo : Nat) (ip : Bool)
    (nb ab ib ob : BitVec 64) (N : Live) (Q2 : List (BitVec 32)) (r : BitVec 64)
    (W : Bool → State) : Prop where
  ba : BAt H E C env p si mo ip s Y (S5 p nb ab ib ob nl ad il mo) 0x1002d7c#64
    (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
    (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
    (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
    (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) W
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2
  rc : ∀ b, RgC p si sealing (W b)
  x0 : ∀ b, (W b).regs.read 0#5 = r
  x22 : ∀ b, (W b).regs.read 22#5 = ab
  x24 : ∀ b, (W b).regs.read 24#5 = ib
  x25 : ∀ b, (W b).regs.read 25#5 = ob
  nbm : ∀ b, (W b).mem.read64 (fq p + 0x20#64) = nb
  pn : ∀ b, readLe (W b).mem (nb - 8#64) 8 = max nl 1
  pa : ∀ b, readLe (W b).mem (ab - 8#64) 8 = max ad 1
  pi : ∀ b, readLe (W b).mem (ib - 8#64) 8 = max (rqIn il mo ip) 1
  po : ip = false → ∀ b, readLe (W b).mem (ob - 8#64) 8 = max mo 1
  oip : ip = true → ob = ib
  cell : (W false).mem.read64 (fq p + 0x30#64) = (W true).mem.read64 (fq p + 0x30#64)
  olen : r.setWidth 32 ≠ 0#32 → ∀ b, ((W b).mem.read64 (fq p + 0x30#64)).toNat ≤ mo
  orw : ∀ b a, InRange ob mo a → IsRw (W b).mem a ∧ ¬ InImage a ∧ ¬ DrvScratch p a

/-- The facts at `0x1002dbc` and `0x1002df4` (`BP5` with the status written; `x19` its `w0` at
`0x1002dbc`). -/
structure BP6 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (sealing : Bool) (Y : Bool → State) (si nl ad il mo : Nat) (ip : Bool)
    (nb ab ib ob : BitVec 64) (N : Live) (Q2 : List (BitVec 32)) (pc : BitVec 64)
    (W : Bool → State) : Prop where
  ba : BAt H E C env p si mo ip s Y (S5 p nb ab ib ob nl ad il mo) pc
    (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
    (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
    (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
    (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) W
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2
  x29 : ∀ b, (W b).regs.read 29#5 = fq p + 0x40#64
  x22 : ∀ b, (W b).regs.read 22#5 = ab
  x24 : ∀ b, (W b).regs.read 24#5 = ib
  x25 : ∀ b, (W b).regs.read 25#5 = ob
  nbm : ∀ b, (W b).mem.read64 (fq p + 0x20#64) = nb
  pn : ∀ b, readLe (W b).mem (nb - 8#64) 8 = max nl 1
  pa : ∀ b, readLe (W b).mem (ab - 8#64) 8 = max ad 1
  pi : ∀ b, readLe (W b).mem (ib - 8#64) 8 = max (rqIn il mo ip) 1
  po : ip = false → ∀ b, readLe (W b).mem (ob - 8#64) 8 = max mo 1
  oip : ip = true → ob = ib
  orw : ∀ b a, InRange ob mo a → IsRw (W b).mem a ∧ ¬ InImage a ∧ ¬ DrvScratch p a

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: facts at any body state (`BR`)

`sq_facts` (the slot's context), `bfp_not` (what `BFp` leaves alone), `bfr` (the frame since the
token's entry), `b_scr` (the scratch stack), `b_glob` (the driver's globals), `b_ent` (the slot's
table entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The slot's public entry. -/
theorem sq_facts (hY : PAt p s sealing Y si nl ad il mo ip) :
    ∃ y, p.slots[si]? = some (some y) ∧ y.zeroed = false ∧ y ∈ p.ctxs ∧ sq p si = y.q ∧
      si < p.slots.length := by
  obtain ⟨y, hy, hz⟩ := hY.live
  refine ⟨y, hy, hz, ?_, by simp [sq, hy], ?_⟩
  · unfold DrvArgs.ctxs
    rw [List.mem_filterMap]
    exact ⟨some y, List.mem_of_getElem? hy, rfl⟩
  · rcases Nat.lt_or_ge si p.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy
      cases hy

/-- What `BFp` does not hold. -/
theorem bfp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p w)
    {q : BitVec 64} (hq : ∀ a, CtxObj q a → InLive p.L a ∧ ¬ InLive p.O a) :
    (∀ x, env.others x → ¬ DrvScratch p x → ¬ BFp env p q x) ∧
    (∀ x, KeptImg x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ InLive p.O x → ¬ CtxObj q x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t w dH
  have hLo : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p.O x → InLive p.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  refine ⟨fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hq x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hq x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

/-- The slot's context object lies in a live block outside the queue's. -/
theorem sq_live (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (b : Bool) :
    ∀ a, CtxObj (sq p si) a → InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨y, -, -, hy, hq, -⟩ := sq_facts hz.hY
  rw [hq]
  exact fun a ha => ctxObj_live hz.hH (tokEntry_drvMem hz.he b) hy ha

/-- The frame since the token's entry. -/
theorem bfr (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) :
    MemFrame (fun a => slot p a ∨ BFp env p (sq p si) a) (s b) w ∧
    PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) (s b) w ∧
    w.tpidrEl0 = (s b).tpidrEl0 ∧ w.os.fs.stdin = (s b).os.fs.stdin := by
  have hw := hz.hY.w
  have hos : (Y b).os = (s b).os := hw.os b
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, by rw [hr.stdin, hos]⟩
  · have h1 := hr.mf a (fun h => ha (Or.inr h))
    have h2 := hw.fr b a (fun h => by
      rcases h with h | h
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ha (Or.inl h))
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := hr.pk a ha
    have h2 := hw.pv b a
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hr.ek.1]; exact hw.tp b

/-- The scratch stack at a body state. -/
theorem b_scr (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, DrvScratch p a → IsRw w.mem a ∧ ¬ InImage a ∧ env.others a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hreg := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inr ha))
  have hpk := (bfr hz hr).2.1 a (Or.inl hreg.1)
  exact ⟨isRw_of_pv hpk.1 hpk.2 hreg.2, env.others_offImage a hreg.1, hreg.1⟩

/-- The driver's globals at a body state. -/
theorem b_glob (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, KeptImg a → w.mem.read8 a = (s b).mem.read8 a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  refine ((bfr hz hr).1 a ?_).2.2
  rintro (h | h)
  · have h48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hl := slot_mainLocals h48 h
    have := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl (locals_frame h48 hl))).1
    exact env.others_offImage a this ha.1
  · exact hn.2.1 a ha h

/-- A context object lies in its block. -/
theorem ctx_inBlock {x : SlotPub} (hb : (x.q - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48) {a : BitVec 64}
    (ha : CtxObj x.q a) : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock InRange
  simp only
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
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [he]; simp only [ctxSize] at a2 ⊢; omega

/-- The slot's table entry at a body state holds its context's address. -/
theorem b_ent (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) :
    readLe w.mem (p.tab + BitVec.ofNat 64 (16 * si)) 8 = (sq p si).toNat := by
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨y, hy, -, hyc, hq, hsi⟩ := sq_facts hz.hY
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, dEnt, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) dH
  have hcap : p.cap ≠ 0 := by omega
  have htb := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  have ht48 := (hl.2 _ htb.1).1
  have hcb := dB.2.2.2.2.1 y hyc
  have hcb48 := (hl.2 _ hcb.1).1
  have hey : p.slots[si]'hsi = some y := by
    rw [List.getElem?_eq_getElem hsi] at hy; exact Option.some.inj hy
  have he := dEnt si hsi
  rw [hey] at he
  rw [hq, ← he.1]
  refine readLe_congr fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin : InRange (p.tab, 16 * p.cap).1 (p.tab, 16 * p.cap).2 (p.tab + BitVec.ofNat 64 (16 * si + j)) :=
    inRange_off _ _ _ (by omega) (by simp only at ht48 ⊢; omega)
  have hL : InLive p.L (p.tab + BitVec.ofNat 64 (16 * si + j)) := ⟨_, htb.1, hin⟩
  refine ((bfr hz hr).1 _ ?_).2.2
  rintro (h | h)
  · have h48 := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have := ((tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
      (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1
    exact (hn.2.2.2 _ hL).1 this
  · refine hn.2.2.1 _ hL (notInO dB hl.1 htb.1 htb.2 hin) (fun hc => ?_) h
    rw [hq] at hc
    have hne : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun e => by
      have := congrArg Prod.snd e
      simp only [ctxBlock, ctxSize] at this
      omega
    exact live_disj hl.1 htb.1 hcb.1 hne _ hin (ctx_inBlock hcb48 hc)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's arguments (`0x1002d14` to the `bl`)

```
1d14 ldr  x8, [x21, #8]          ; the slot table
1d18 lsl  x9, x26, #4
1d1c stur xzr, [x29, #-16]       ; out_len = 0
1d20 ldr  x0, [x8, x9]           ; the slot's context
1d24 cbz  w28, 1d54              ; open
o    ldur x3, [x29, #-24]        ; mo        (o = 1d28 seal, 1d54 open)
o+4  ldr  x4, [sp, #32]          ; nonce
o+8  sub  x2, x29, #16           ; &out_len
o+c  mov x1, x25 ; mov x5, x20 ; mov x6, x24 ; mov x7, x19
o+1c str  x27, [sp, #8]          ; ad_len
o+20 str  x22, [sp]              ; ad
o+24 bl   EVP_AEAD_CTX_seal / _open
```

Generic steps under `XI S` (`S` holding `x0`-`x18`): `xL` (load), `xR` (register), `xS` (64-bit
store of a value known in both runs). `aead_pre`: from `0x1002d14` to the callee's entry, the state
`{T b with regs := aeadRegs …, pc := aeadTgt sealing, mem := aeadMem …}`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A load into `xd` (`d ≤ 18`) of a value known in both runs. -/
theorem xL {S : Secrets} (hS : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i) (htl : TokLike St)
    (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (h1 : 0x1950 ≤ o) (h2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hd18 : d.toNat ≤ 18) {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : XI S (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine tstepLdr (pcO o) o w sz d addr ea (fun _ => v) hdec rfl (by omega) h4 hd hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact (nl_29 o h1 (by omega)).1)
      (by rw [hpc b]; exact (nl_29 o h1 (by omega)).2)) hal hea hr hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_regs' hX _ _ fun i hi => by
    have hid : i ≠ d := fun e => hi (hS i (e ▸ hd18))
    rw [rwn _ _ hid, rwn _ _ hid]; exact hX.low.1 i hi)

/-- A register-only instruction writing `xd` (`d ≤ 18`) with a value known in both runs. -/
theorem xR {S : Secrets} (hS : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i) (htl : TokLike St)
    (o : Nat) (i : Instr) (d : BitVec 5) (v : BitVec 64)
    (hdec : decode (word o) = some i) (h1 : 0x1950 ≤ o) (h2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hd18 : d.toNat ≤ 18)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) })
    (h : XI S (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q :=
  xstepR' htl o i (fun b => (T b).regs.write d v) (pcO (o + 4)) hdec (by omega) h4 hi hcov hbase
    (nl_29 o h1 (by omega)) hX hpc hx (fun j hj => by
      have hid : j ≠ d := fun e => hj (hS j (e ▸ hd18))
      rw [rwn _ _ hid, rwn _ _ hid]; exact hX.low.1 j hj) h

/-- A 64-bit store of a value known in both runs. -/
theorem xS {S : Secrets} (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (h1 : 0x1950 ≤ o) (h2 : o + 4 ≤ 0x3000)
    (h4 : o % 4 = 0) {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, StoreOk (T b).mem ea 8) (hv : ∀ b, (T b).readReg64 rt = v)
    (h : XI S (fun b => { T b with mem := (T b).mem.write64 ea v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with mem := (T b).mem.write64 ea v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine xstepStr htl o .X64 rt addr ea (fun _ => v) hdec (by omega) h4 (nl_29 o h1 (by omega)) hX
    hpc hal hea (fun b => (hw b).1) hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_store64 hX ea (fun _ => v) _ hw (Or.inl rfl))

theorem rdW32 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    s.readReg .W32 (.gpr d) = ((s.regs.read d).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd]

theorem apartF (q : BitVec 64) (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (q + BitVec.ofNat 64 a) k (q + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xi_bl {S : Secrets} {T : Bool → State} (hX : XI S T) (r tgt : BitVec 64) :
    XI S (fun b => blS r tgt (T b)) :=
  xi_regs' hX (fun b => (T b).regs.write 30#5 r) tgt fun i hi => by
    rw [rd_write, rd_write]; split
    · rfl
    · exact hX.low.1 i hi

theorem storeOk_sub {m : Memory} {f : BitVec 64} {n : Nat} (h : StoreOk m f n) (c j : Nat)
    (hc : c + j ≤ n) : StoreOk m (f + BitVec.ofNat 64 c) j := by
  have e : ∀ i, f + BitVec.ofNat 64 c + BitVec.ofNat 64 i = f + BitVec.ofNat 64 (c + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]; exact h.1 (c + i) (by omega)
  · rw [e]; exact h.2 (c + i) (by omega)

theorem storeOk_w64 {m : Memory} {x : BitVec 64} {n : Nat} (h : StoreOk m x n) (a v : BitVec 64) :
    StoreOk (m.write64 a v) x n :=
  ⟨rwN_write64 a v h.1, h.2⟩

/-- The callee: `EVP_AEAD_CTX_seal` or `_open`. -/
def aeadTgt (sealing : Bool) : BitVec 64 := if sealing then ctxSealAddr else ctxOpenAddr

/-- The return address: `0x1002d50` (`b 0x1002d7c`) after `seal`, `0x1002d7c` after `open`. -/
def aeadRet (sealing : Bool) : BitVec 64 := if sealing then pcO 0x1d50 else pcO 0x1d7c

/-- The registers at the callee's entry. -/
def aeadRegs (sealing : Bool) (tab q mo nb f ob ib : BitVec 64) (si nl il : Nat) (R : RegFile) :
    RegFile :=
  ((((((((((R.write 8#5 tab).write 9#5 (BitVec.ofNat 64 (16 * si))).write 0#5 q).write 3#5 mo).write
    4#5 nb).write 2#5 (f + 0x30#64)).write 1#5 ob).write 5#5 (BitVec.ofNat 64 nl)).write 6#5 ib).write
    7#5 (BitVec.ofNat 64 il)).write 30#5 (aeadRet sealing)

/-- The memory at the callee's entry: `out_len = 0`, the stack arguments `ad`, `ad_len`. -/
def aeadMem (f ab : BitVec 64) (ad : Nat) (m : Memory) : Memory :=
  ((m.write64 (f + 0x30#64) 0#64).write64 (f + 8#64) (BitVec.ofNat 64 ad)).write64 f ab

/-- The code of one argument path (`o = 0x1d28` seal, `0x1d54` open). -/
structure APCode (o : Nat) (offbl tgt : BitVec 64) : Prop where
  d0 : decode (word o) = some (.ldr .W64 .X64 false (.gpr 3#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64))
  d1 : decode (word (o + 4)) = some (.ldr .W64 .X64 false (.gpr 4#5) (.Offset .sp 0x20#64))
  d2 : decode (word (o + 8)) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 29#5) 0x010#12 false)
  d3 : decode (word (o + 8 + 4)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0)
  d4 : decode (word (o + 8 + 4 + 4)) = some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 20#5) .LSL 0)
  d5 : decode (word (o + 8 + 4 + 4 + 4)) = some (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 24#5) .LSL 0)
  d6 : decode (word (o + 8 + 4 + 4 + 4 + 4)) = some (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 19#5) .LSL 0)
  d7 : decode (word (o + 8 + 4 + 4 + 4 + 4 + 4)) = some (.str .X64 (.gpr 27#5) (.Offset .sp 8#64))
  d8 : decode (word (o + 8 + 4 + 4 + 4 + 4 + 4 + 4)) = some (.str .X64 (.gpr 22#5) (.Offset .sp 0#64))
  d9 : decode (word (o + 8 + 4 + 4 + 4 + 4 + 4 + 4 + 4)) = some (.bl offbl)
  tgt : BitVec.ofNat 64 (0x1001000 + (o + 8 + 4 + 4 + 4 + 4 + 4 + 4 + 4)) + offbl = tgt
  lo : 0x1950 ≤ o
  hi : o + 0x28 < 0x3000
  al : o % 4 = 0

theorem apSeal : APCode 0x1d28 0x26bc#64 ctxSealAddr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
theorem apOpen : APCode 0x1d54 0x2a14#64 ctxOpenAddr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem e_sub10 (f : BitVec 64) : f + 0x40#64 - (0x010#12).zeroExtend 64 = f + 0x30#64 := by
  rw [show (0x010#12).zeroExtend 64 = (0x10#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := f.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- One argument path, from `o` to the callee's entry. -/
theorem aead_path {S : Secrets} (hS : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i) (htl : TokLike St)
    {o : Nat} {offbl tgt : BitVec 64} (hc : APCode o offbl tgt)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    {f mo nb ob ib ab : BitVec 64} {nl ad il : Nat}
    (hsp : ∀ b, (T b).sp = f) (hal : f.toNat % 16 = 0)
    (r29 : ∀ b, (T b).regs.read 29#5 = f + 0x40#64)
    (r19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 il)
    (r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 nl)
    (r27 : ∀ b, (T b).regs.read 27#5 = BitVec.ofNat 64 ad)
    (r22 : ∀ b, (T b).regs.read 22#5 = ab) (r24 : ∀ b, (T b).regs.read 24#5 = ib)
    (r25 : ∀ b, (T b).regs.read 25#5 = ob)
    (hmo : ∀ b, (T b).mem.read64 (f + 0x28#64) = mo) (hnb : ∀ b, (T b).mem.read64 (f + 0x20#64) = nb)
    (hfr : ∀ b, StoreOk (T b).mem f 0x40)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, U b = { T b with
        regs := ((((((((T b).regs.write 3#5 mo).write 4#5 nb).write 2#5 (f + 0x30#64)).write 1#5 ob).write
          5#5 (BitVec.ofNat 64 nl)).write 6#5 ib).write 7#5 (BitVec.ofNat 64 il)).write 30#5
          (pcO (o + 0x28)),
        pc := tgt,
        mem := ((T b).mem.write64 (f + 8#64) (BitVec.ofNat 64 ad)).write64 f ab }) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, htg, hlo, hhi, h4⟩ := hc
  have hsa : ∀ b, (T b).spAligned = true := fun b => by
    show (((T b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hal
  have hrw : ∀ b c, c + 8 ≤ 0x40 → RwN (T b).mem (f + BitVec.ofNat 64 c) 8 := fun b c hc =>
    (storeOk_sub (hfr b) c 8 hc).1
  -- ldur x3, [x29, #-24]
  refine xL hS htl o .W64 .X64 3#5 _ (f + 0x28#64) mo d0 hlo (by omega) h4 rfl (by decide) hX hpc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [r29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (hrw b 0x28 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hmo b) fun h1 => ?_
  -- ldr x4, [sp, #32]
  refine xL hS htl (o + 4) .W64 .X64 4#5 _ (f + 0x20#64) nb d1 (by omega) (by omega) (by omega) rfl
    (by decide) h1 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa b)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((T b).sp + _, _) = _
      rw [hsp b])
    (fun b => canRead_rw (hrw b 0x20 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hnb b) fun h2 => ?_
  -- sub x2, x29, #16
  refine xR hS htl (o + 8) _ 2#5 (f + 0x30#64) d2 (by omega) (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl, pc_add4 _ (o + 4 + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), r29 b, e_sub10]) fun h3 => ?_
  -- mov x1, x25 ; mov x5, x20 ; mov x6, x24 ; mov x7, x19
  refine xR hS htl (o + 8 + 4) _ 1#5 ob d3 (by omega) (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 8 + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r25 b]) fun h5 => ?_
  refine xR hS htl (o + 8 + 4 + 4) _ 5#5 (BitVec.ofNat 64 nl) d4 (by omega) (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 8 + 4 + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        r20 b]) fun h6 => ?_
  refine xR hS htl (o + 8 + 4 + 4 + 4) _ 6#5 ib d5 (by omega) (by omega) (by omega)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 8 + 4 + 4 + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), r24 b]) fun h7 => ?_
  refine xR hS htl (o + 8 + 4 + 4 + 4 + 4) _ 7#5 (BitVec.ofNat 64 il) d6 (by omega) (by omega)
    (by omega) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ (o + 8 + 4 + 4 + 4 + 4) rfl]
      dsimp only
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), r19 b]) fun h8 => ?_
  -- str x27, [sp, #8] ; str x22, [sp]
  refine xS htl (o + 8 + 4 + 4 + 4 + 4 + 4) _ _ (f + 8#64) (BitVec.ofNat 64 ad) d7 (by omega)
    (by omega) (by omega) h8 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa b)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((T b).sp + _, _) = _
      rw [hsp b])
    (fun b => storeOk_sub (hfr b) 8 8 (by omega))
    (fun b => by
      simp only [CpuState.readReg64, show ((27#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r27 b]) fun h9 => ?_
  refine xS htl (o + 8 + 4 + 4 + 4 + 4 + 4 + 4) _ _ f ab d8 (by omega)
    (by omega) (by omega) h9 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa b)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((T b).sp + _, _) = _
      rw [hsp b, BitVec.add_zero])
    (fun b => by
      have := storeOk_w64 (storeOk_sub (hfr b) 0 8 (by omega)) (f + 8#64) (BitVec.ofNat 64 ad)
      simpa using this)
    (fun b => by
      simp only [CpuState.readReg64, show ((22#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r22 b]) fun h10 => ?_
  -- bl
  refine bl_step htl (o + 8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) offbl tgt d9 (by omega) (by omega)
    (nl_29 _ (by omega) (by omega)) htg h10.good (fun _ => rfl) ?_
  have er : BitVec.ofNat 64 (0x1001000 + (o + 8 + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 4) = pcO (o + 0x28) := by
    congr 1
  rw [er]
  exact h _ (xi_bl h10 _ _) fun b => rfl

/-- From `0x1002d14` to the entry of `EVP_AEAD_CTX_seal` (`sealing`) or `_open`. -/
theorem aead_pre {S : Secrets} (hS : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i) (htl : TokLike St)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO 0x1d14) (sealing : Bool)
    {f tab q mo nb ob ib ab : BitVec 64} {si nl ad il : Nat}
    (hsp : ∀ b, (T b).sp = f) (hal : f.toNat % 16 = 0)
    (r21 : ∀ b, (T b).regs.read 21#5 = 0x1011000#64)
    (r26 : ∀ b, (T b).regs.read 26#5 = BitVec.ofNat 64 si) (hsi : si < 2 ^ 59)
    (r28 : ∀ b, (T b).regs.read 28#5 = if sealing then 1#64 else 0#64)
    (r29 : ∀ b, (T b).regs.read 29#5 = f + 0x40#64)
    (r19 : ∀ b, (T b).regs.read 19#5 = BitVec.ofNat 64 il)
    (r20 : ∀ b, (T b).regs.read 20#5 = BitVec.ofNat 64 nl)
    (r27 : ∀ b, (T b).regs.read 27#5 = BitVec.ofNat 64 ad)
    (r22 : ∀ b, (T b).regs.read 22#5 = ab) (r24 : ∀ b, (T b).regs.read 24#5 = ib)
    (r25 : ∀ b, (T b).regs.read 25#5 = ob)
    (htab : ∀ b, (T b).mem.read64 slotsAddr = tab) (htabr : ∀ b, (T b).mem.canRead slotsAddr 8 = true)
    (hent : ∀ b, (T b).mem.read64 (tab + BitVec.ofNat 64 (16 * si)) = q)
    (hentr : ∀ b, RwN (T b).mem (tab + BitVec.ofNat 64 (16 * si)) 8)
    (hentA : Apart (tab + BitVec.ofNat 64 (16 * si)) 8 (f + 0x30#64) 8)
    (hmo : ∀ b, (T b).mem.read64 (f + 0x28#64) = mo) (hnb : ∀ b, (T b).mem.read64 (f + 0x20#64) = nb)
    (hfr : ∀ b, StoreOk (T b).mem f 0x40)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, U b = { T b with
        regs := aeadRegs sealing tab q mo nb f ob ib si nl il (T b).regs,
        pc := aeadTgt sealing, mem := aeadMem f ab ad (T b).mem }) →
      TReach k St U Q) :
    TReach k St T Q := by
  -- ldr x8, [x21, #8]
  refine xL hS htl 0x1d14 .W64 .X64 8#5 (.Offset (.gpr 21#5) 8#64) slotsAddr tab rfl (by decide) (by decide) (by decide) rfl
    (by decide) hX hpc (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((21#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [r21 b]; rfl)
    htabr (fun b => by simp only [ldVal, Mem.readSized]; exact htab b) fun h1 => ?_
  -- lsl x9, x26, #4
  refine xR hS htl 0x1d18 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 26#5) 60 59) 9#5 (BitVec.ofNat 64 (16 * si)) rfl (by decide) (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_lsl4 _ _ _ rfl rfl, pc_add4 _ 0x1d18 rfl]
      dsimp only
      rw [rwn _ _ (by decide), r26 b, shl4' si hsi]) fun h2 => ?_
  -- stur xzr, [x29, #-16]
  refine xS htl 0x1d1c .xzr (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64) (f + 0x30#64) 0#64 rfl (by decide) (by decide) (by decide) h2 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), r29 b, BitVec.add_assoc]; rfl)
    (fun b => storeOk_sub (hfr b) 0x30 8 (by omega)) (fun b => rfl) fun h3 => ?_
  -- ldr x0, [x8, x9]
  refine xL hS htl 0x1d20 .W64 .X64 0#5 (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0) (tab + BitVec.ofNat 64 (16 * si)) q rfl (by decide)
    (by decide) (by decide) rfl (by decide) h3 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp [rd_write])
    (fun b => canRead_rw (rwN_write64 _ _ (hentr b)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      show ((T b).mem.write64 (f + 0x30#64) 0#64).read64 _ = q
      rw [read64_write64_apart _ _ _ _ hentA]; exact hent b) fun h4 => ?_
  -- cbz w28, 0x1d54
  have r28' : ∀ b, ((((T b).regs.write 8#5 tab).write 9#5 (BitVec.ofNat 64 (16 * si))).write 0#5 q).read 28#5 =
      if sealing then 1#64 else 0#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r28 b]
  have hfr4 : ∀ b, StoreOk ((T b).mem.write64 (f + 0x30#64) 0#64) f 0x40 := fun b => storeOk_w64 (hfr b) _ _
  have ap := fun (c : Nat) (hc : c + 8 ≤ 0x30) (v : BitVec 64) (hv : ∀ b, (T b).mem.read64 (f + BitVec.ofNat 64 c) = v) (b : Bool) =>
    show ((T b).mem.write64 (f + 0x30#64) 0#64).read64 (f + BitVec.ofNat 64 c) = v by
      rw [read64_write64_apart _ _ _ _ (apartF f c 0x30 8 8 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)))]; exact hv b
  cases sealing
  · refine xstepR' htl 0x1d24 (.cbz .W32 false (.gpr 28#5) 0x30#64) _ (pcO 0x1d54) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, rdW32 _ _ rfl]; dsimp only; rw [r28' b]; rfl)
      (fun i hi => h4.low.1 i hi) fun h5 => ?_
    refine aead_path hS htl apOpen h5 (fun _ => rfl) hsp hal
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r29 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r19 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r20 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r27 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r22 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r24 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r25 b])
      (ap 0x28 (by omega) mo hmo) (ap 0x20 (by omega) nb hnb) hfr4 fun U hU e => ?_
    exact h U hU fun b => by rw [e b]; rfl
  · refine xstepR' htl 0x1d24 (.cbz .W32 false (.gpr 28#5) 0x30#64) _ (pcO 0x1d28) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 _ (by decide) (by decide)) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, rdW32 _ _ rfl]; dsimp only; rw [r28' b]; rfl)
      (fun i hi => h4.low.1 i hi) fun h5 => ?_
    refine aead_path hS htl apSeal h5 (fun _ => rfl) hsp hal
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r29 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r19 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r20 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r27 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r22 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r24 b])
      (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), r25 b])
      (ap 0x28 (by omega) mo hmo) (ap 0x20 (by omega) nb hnb) hfr4 fun U hU e => ?_
    exact h U hU fun b => by rw [e b]; rfl

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's parameter, credits, verdict and input secrets

`aeadSec S f` (the caller's secrets `S` without the argument registers, `x30`, the stack arguments
`[f, f + 16)` and the result cell `[f + 0x30, f + 0x38)`), `aeadPP` (the `ApiArgs`), `cred` (the
credits of the four blocks from `TokPre`), `open_verdict` (the token's verdict is `openOk` of the
bytes read), `low_aead` (`LowEq (aeadSec S f)` at the callee's entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The call's input secrets. -/
def aeadSec (S : Secrets) (f : BitVec 64) : Secrets :=
  { S with
    regs := fun i => S.regs i ∧ ¬ (i.toNat < 8 ∨ i = 30#5)
    mem := fun a => S.mem a ∧ ¬ InRange f 16 a ∧ ¬ InRange (f + 0x30#64) 8 a }

/-- The `seal`/`open` parameter. -/
def aeadPP (p : DrvArgs) (S : Secrets) (y : SlotPub) (A : Live) (nb ab ib ob : BitVec 64)
    (nl ad il mo : Nat) (ok : Bool) : ApiArgs :=
  { sec := aeadSec S (fq p), L := p.L ++ A, R := p.R, b := p.b - costP A, n := p.n - costC A,
    t := p.t - costB A, O := p.O, Q := p.Q, q := y.q, ae := y.aead, tagLen := y.tagLen,
    zeroed := y.zeroed, key := (0#64, 0), nonce := (nb, nl), ad := (ab, ad), inp := (ib, il),
    out := (ob, mo), tag := (0#64, 0), extra := (0#64, 0), cell := fq p + 0x30#64, cell2 := 0#64,
    iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := 0, k2 := 0, ok := ok, idx := 0,
    stackLo := p.stackLo }

theorem parsedReqs_so (sealing : Bool) :
    parsedReqs (if sealing then Tok.sealCall si nl ad il mo ip else Tok.openCall si nl ad il mo ip) =
      [oReq nl, oReq ad, oReq (if ip then max il mo else il)] ++ (if ip then [] else [oReq mo]) := by
  cases sealing <;> rfl

theorem isMake_so {t : Bytes} (sealing : Bool)
    (h : parseTok t = some (if sealing then Tok.sealCall si nl ad il mo ip else Tok.openCall si nl ad il mo ip)) :
    isMake t = false := by
  unfold isMake; rw [h]; cases sealing <;> rfl

theorem drvReqs_so (sealing : Bool)
    (h : parseTok p.tok = some (if sealing then Tok.sealCall si nl ad il mo ip else Tok.openCall si nl ad il mo ip)) :
    drvReqs p = [oReq nl, oReq ad, oReq (rqIn il mo ip)] ++ (if ip then [] else [oReq mo]) := by
  unfold drvReqs tableGrowReqs tokReqs
  rw [isMake_so sealing h, h]
  simp only [Bool.false_eq_true, false_and, if_false, List.nil_append]
  rw [parsedReqs_so]; simp [rqIn]

/-- The blocks' credits as requests. -/
theorem A4_reqs (nb ab ib ob : BitVec 64) :
    (A4 nb ab ib ob nl ad il mo ip).map (fun e => e.2) =
      ([oReq nl, oReq ad, oReq (rqIn il mo ip)] ++ (if ip then [] else [oReq mo])).map (fun r => r.size) := by
  cases ip <;> rfl

/-- The token's credits cover the four blocks and the queue's first use. -/
theorem cred (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (nb ab ib ob : BitVec 64) :
    errIfFirst p errFirstPhys + costP (A4 nb ab ib ob nl ad il mo ip) ≤ p.b ∧
    errIfFirst p errFirstCount + costC (A4 nb ab ib ob nl ad il mo ip) ≤ p.n ∧
    errIfFirst p errFirstBytes + costB (A4 nb ab ib ob nl ad il mo ip) ≤ p.t ∧ 400 ≤ p.R ∧
    ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, e.2 ≤ p.R := by
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hz.he.2.2.2.2.1 false
  have hr := drvReqs_so (p := p) sealing hz.hY.tok
  have ep : costP (A4 nb ab ib ob nl ad il mo ip) = ((drvReqs p).map fun r => mallocPhysCost r.size).sum := by
    rw [hr]; cases ip <;> simp [costP, A4, A3, blk, oReq, rqIn]
  have ec : costC (A4 nb ab ib ob nl ad il mo ip) = reqsCount (drvReqs p) := by
    rw [hr]; cases ip <;> simp [costC, reqsCount, A4, A3, blk, oReq, rqIn]
  have eb : costB (A4 nb ab ib ob nl ad il mo ip) = reqsBytes (drvReqs p) := by
    rw [hr]; cases ip <;> simp [costB, reqsBytes, A4, A3, blk, oReq, rqIn]
  refine ⟨by rw [ep]; exact h1, by rw [ec]; exact h2, by rw [eb]; exact h3, h4, fun e he => ?_⟩
  have : e.2 ∈ (A4 nb ab ib ob nl ad il mo ip).map (fun e => e.2) := List.mem_map_of_mem he
  rw [A4_reqs, ← hr] at this
  obtain ⟨r, hr', e'⟩ := List.mem_map.1 this
  rw [← e']; exact h5 r hr'

/-- `open`'s verdict on the bytes read is the token's. -/
theorem open_verdict {s0 : State} {st : St} {c : Ctx} (hpos : st.pos = p.pos)
    (hv : tokVerdict s0.os.fs.stdin st p.tok = p.v)
    (htok : parseTok p.tok = some (Tok.openCall si nl ad il mo ip))
    (hc : st.slots[si]? = some (some c)) (hz : c.zeroed = false)
    (hle : p.pos + (nl + ad + il) ≤ s0.os.fs.stdin.length) :
    p.v = some (openOk c (seg p s0 0 nl) (seg p s0 nl ad) (seg p s0 (nl + ad) il) mo) := by
  rw [← hv]
  unfold tokVerdict tokStep seg
  rw [htok]
  simp only [Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true, takeAll,
    take?, hpos]
  have e1 : p.pos + nl ≤ s0.os.fs.stdin.length := by omega
  have e2 : p.pos + nl + ad ≤ s0.os.fs.stdin.length := by omega
  have e3 : p.pos + nl + ad + il ≤ s0.os.fs.stdin.length := by omega
  have e4 : p.pos + (nl + ad) ≤ s0.os.fs.stdin.length := by omega
  have e5 : p.pos + (nl + (ad + il)) ≤ s0.os.fs.stdin.length := by omega
  simp [e1, e2, e3, e4, e5, hle, Nat.add_assoc]

theorem rd8w64in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem off_fj (f : BitVec 64) (j c : Nat) (hj : j < 2 ^ 32) (hc : c < 2 ^ 32) (h : c + 8 ≤ j ∨ j + 8 ≤ c) :
    Off (f + BitVec.ofNat 64 j) (f + BitVec.ofNat 64 c) 8 := by
  have := apartF f j c 1 8 hj hc (by omega) (by omega) (by omega) 0 (by omega)
  simpa using this

theorem inRange_j {x a : BitVec 64} {n : Nat} (h : InRange x n a) (hx : x.toNat + n ≤ 2 ^ 64) :
    ∃ j, j < n ∧ a = x + BitVec.ofNat 64 j := by
  unfold InRange at h
  refine ⟨a.toNat - x.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- The written frame bytes agree in both runs. -/
theorem aeadMem_low {f ab : BitVec 64} {ad : Nat} (hf : f.toNat + 0x40 ≤ 2 ^ 64) (m1 m2 : Memory)
    {a : BitVec 64} (ha : InRange f 16 a ∨ InRange (f + 0x30#64) 8 a) :
    (aeadMem f ab ad m1).read8 a = (aeadMem f ab ad m2).read8 a := by
  unfold aeadMem
  rcases ha with ha | ha
  · obtain ⟨j, hj, rfl⟩ := inRange_j ha (by omega)
    rcases Nat.lt_or_ge j 8 with h8 | h8
    · rw [rd8w64in _ _ _ _ h8, rd8w64in _ _ _ _ h8]
    · have hoff := off_fj f j 0 (by omega) (by omega) (Or.inl (by omega))
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hoff
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      have e : f + BitVec.ofNat 64 j = f + 8#64 + BitVec.ofNat 64 (j - 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [e, rd8w64in _ _ _ _ (by omega), rd8w64in _ _ _ _ (by omega)]
  · have hx : (f + 0x30#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨j, hj, rfl⟩ := inRange_j ha hx
    have e : f + 0x30#64 + BitVec.ofNat 64 j = f + BitVec.ofNat 64 (0x30 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h0 := off_fj f (0x30 + j) 0 (by omega) (by omega) (Or.inl (by omega))
    have h8 := off_fj f (0x30 + j) 8 (by omega) (by omega) (Or.inl (by omega))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0 h8
    rw [e, read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h8,
      read8_write64_off _ _ _ _ h8, ← e, rd8w64in _ _ _ _ hj, rd8w64in _ _ _ _ hj]

/-- The call's input secrets are low at the callee's entry. -/
theorem low_aead {S : Secrets} {U : Bool → State} (hX : XI S U) {f ab : BitVec 64} {ad : Nat}
    (hf : f.toNat + 0x40 ≤ 2 ^ 64) {m : Bool → Memory} (hm : ∀ b, (U b).mem = aeadMem f ab ad (m b))
    (hR : ∀ i : BitVec 5, (i.toNat < 8 ∨ i = 30#5) → (U false).regs.read i = (U true).regs.read i) :
    LowEq (aeadSec S f) (U false) (U true) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hX.low
  refine ⟨fun i hi => ?_, l2, l3, l4, l5, l6, fun a ha => ?_, l8, l9, l10, l11, l12, l13, l14, l15⟩
  · rcases Classical.em (i.toNat < 8 ∨ i = 30#5) with h | h
    · exact hR i h
    · exact l1 i fun hs => hi ⟨hs, h⟩
  · rcases Classical.em (InRange f 16 a ∨ InRange (f + 0x30#64) 8 a) with h | h
    · rw [hm, hm]; exact aeadMem_low hf _ _ h
    · exact l7 a fun hs => ha ⟨hs, fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: facts at the AEAD call (`BP4` and the callee's entry)

`aeadMem_off`/`aeadMem_pv` (the frame stores touch only `[f, f + 0x40)`), `blk_in` (a buffer in
its block), `bp4f` (the per-run facts at `BP4`: the live blocks, the scratch stack, the frame,
the slot's context and its representation at `Y`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem off_out {f a : BitVec 64} (hf : f.toNat + 0x40 ≤ 2 ^ 64) (ha : ¬ InRange f 0x40 a) (c : Nat)
    (hc : c + 8 ≤ 0x40) : Off a (f + BitVec.ofNat 64 c) 8 := by
  unfold InRange at ha; unfold Off
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem aeadMem_off {f ab : BitVec 64} {ad : Nat} (m : Memory) (hf : f.toNat + 0x40 ≤ 2 ^ 64)
    {a : BitVec 64} (ha : ¬ InRange f 0x40 a) : (aeadMem f ab ad m).read8 a = m.read8 a := by
  unfold aeadMem
  have h0 := off_out hf ha 0 (by omega)
  have h8 := off_out hf ha 8 (by omega)
  have h30 := off_out hf ha 0x30 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
  rw [read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h8, read8_write64_off _ _ _ _ h30]

theorem aeadMem_pv {f ab : BitVec 64} {ad : Nat} {m : Memory} (hw : StoreOk m f 0x40) (x : BitVec 64) :
    (aeadMem f ab ad m).perm x = m.perm x ∧ (aeadMem f ab ad m).vmMeta x = m.vmMeta x := by
  unfold aeadMem
  have w30 := (storeOk_sub hw 0x30 8 (by omega)).1
  have w8 := (storeOk_sub hw 8 8 (by omega)).1
  have w0 := (storeOk_sub hw 0 8 (by omega)).1
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at w0
  have a1 := write64_pv 0#64 w30 x
  have a2 := write64_pv (BitVec.ofNat 64 ad) (rwN_write64 (f + 0x30#64) 0#64 w8) x
  have a3 := write64_pv ab (rwN_write64 (f + 8#64) (BitVec.ofNat 64 ad)
    (rwN_write64 (f + 0x30#64) 0#64 w0)) x
  exact ⟨a3.1.trans (a2.1.trans a1.1), a3.2.trans (a2.2.trans a1.2)⟩

theorem isRw_aeadMem {f ab : BitVec 64} {ad : Nat} {m : Memory} (hw : StoreOk m f 0x40) {x : BitVec 64}
    (h : IsRw m x) : IsRw (aeadMem f ab ad m) x :=
  isRw_of_pv (aeadMem_pv hw x).1 (aeadMem_pv hw x).2 h

/-- A buffer lies in its block. -/
theorem blk_in {u : BitVec 64} {n m : Nat} (h : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hnm : n ≤ m) :
    (u - 8#64).toNat + 8 = u.toNat ∧ u.toNat + n ≤ 2 ^ 48 ∧
    ∀ a, InRange u n a → InRange (u - 8#64) (max m 1 + 8) a := by
  have h8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with hl | hl
    · exfalso
      rw [BitVec.toNat_sub] at h; simp only [BitVec.toNat_ofNat] at h
      have := u.isLt; omega
    · exact hl
  have e : (u - 8#64).toNat + 8 = u.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := u.isLt; omega
  refine ⟨e, by have := Nat.le_max_left m 1; omega, fun a ha => ?_⟩
  unfold InRange at ha ⊢; have := Nat.le_max_left m 1; omega

/-- The slot's context at `Y` (from the token's entry: `Y` changed only `slot p` and the scratch
stack). -/
theorem c_at_Y (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (b : Bool) {c : Ctx}
    (hc : C env (sq p si) c (s b)) : C env (sq p si) c (Y b) := by
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  refine hz.hC.frame env _ c (s b) (Y b) hc fun a ha => hz.hY.w.fr b a fun h => ?_
  have hL := (sq_live hz b a ha).1
  have hno := (hn.2.2.2 a hL).1
  rcases h with h | h
  · exact hno (hreg a (Or.inr h)).1
  · exact hno (hreg a (Or.inl (slot_mainFrame h48 h))).1

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `ApiPre` of the AEAD call at the callee's entry

`b_hooks` (the allocator hooks at a body state), `aPP` (the call's parameter from the blocks),
`a4_facts` (the blocks of `BP4`: live, disjoint, read-write, fresh), `aead_apiPre`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The allocator hooks at a body state. -/
theorem b_hooks (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) : OsslHooksOff w := by
  intro x hx
  have hdk := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.1 x hx
  have hk : KeptImg x := kept_in _ _ (by decide) x hx
  have hp := (bfr hz hr).2.1 x (Or.inr (Or.inl hk.1))
  exact ⟨isReadable_of_pv hp.1 hp.2 hdk.1, (b_glob hz hr x hk).trans hdk.2⟩

/-- The call's parameter. -/
def aPP (p : DrvArgs) (si nl ad il mo : Nat) (ip : Bool) (y : SlotPub) (nb ab ib ob : BitVec 64) :
    ApiArgs :=
  aeadPP p (S3 p nb ab ib nl ad il) y (A4 nb ab ib ob nl ad il mo ip) nb ab ib ob nl ad il mo
    (p.v.getD false)

/-- The blocks at `BP4`, per run. -/
theorem a4_facts (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) (b : Bool) :
    (∀ a, InRange nb nl a ∨ InRange ab ad a ∨ InRange ib il a ∨ InRange ob mo a →
      IsRw (W b).mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
      InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a) ∧
    nb.toNat + nl ≤ 2 ^ 48 ∧ ab.toNat + ad ≤ 2 ^ 48 ∧ ib.toNat + il ≤ 2 ^ 48 ∧ ob.toNat + mo ≤ 2 ^ 48 ∧
    (∀ a, InRange ob mo a → ¬ InRange nb nl a ∧ ¬ InRange ab ad a) ∧
    (∀ a, InRange nb nl a → ¬ InRange ab ad a) ∧
    (ip = false → ∀ a, InRange ob mo a → ¬ InRange ib il a) := by
  have hr := (hW.ba.r b)
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => (tokEntry_drvMem hz.he b).2.2.2.2.1.2.2.1 e he
  have hl := hz.hH.live env _ _ _ _ _ _ hr.inv
  have hpA := (List.pairwise_append.1 hl.1).2.1
  have hA : ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
      ∀ a, InRange e.1 e.2 a → IsRw (W b).mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧
        ¬ InLive p.O a ∧ InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a := fun e he => by
    refine ⟨(hl.2 e (List.mem_append_right _ he)).1, fun a ha => ?_⟩
    have h1 := (hl.2 e (List.mem_append_right _ he)).2 a ha
    have h2 := hr.lx e he a ha
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, fun ⟨f, hf, hx⟩ => h2.1 ⟨f, hOL f hf, hx⟩,
      e, List.mem_append_right _ he, ha⟩
  have m1 : blk nb nl ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  have m2 : blk ab ad ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  have m3 : blk ib (rqIn il mo ip) ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  obtain ⟨-, b1, k1⟩ := blk_in (n := nl) (hA _ m1).1 (Nat.le_refl _)
  obtain ⟨-, b2, k2⟩ := blk_in (n := ad) (hA _ m2).1 (Nat.le_refl _)
  obtain ⟨-, b3, k3⟩ := blk_in (n := il) (hA _ m3).1 (by unfold rqIn; split <;> omega)
  have d12 : ∀ a, InRange nb nl a → ¬ InRange ab ad a := fun a h1 h2 => by
    have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
    exact this.1 (blk ab ad) (by simp) a (k1 a h1) (k2 a h2)
  -- the out buffer
  have hout : ∃ m, blk ob m ∈ A4 nb ab ib ob nl ad il mo ip ∧ mo ≤ m ∧
      (ip = true → ob = ib ∧ m = rqIn il mo ip) ∧ (ip = false → m = mo) := by
    cases ip
    · exact ⟨mo, by simp [A4], (Nat.le_refl _), by simp, fun _ => rfl⟩
    · have e := hW.oip rfl; subst e
      exact ⟨rqIn il mo true, m3, by unfold rqIn; simp only [if_true]; exact Nat.le_max_right il mo, fun _ => ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨m4, m4A, hm4, hm4i, hm4o⟩ := hout
  obtain ⟨-, b4, k4⟩ := blk_in (n := mo) (hA _ m4A).1 hm4
  refine ⟨fun a ha => ?_, b1, b2, b3, b4, fun a h4 => ⟨fun h1 => ?_, fun h2 => ?_⟩, d12, fun hip a h4 h3 => ?_⟩
  · rcases ha with h | h | h | h
    · exact (hA _ m1).2 a (k1 a h)
    · exact (hA _ m2).2 a (k2 a h)
    · exact (hA _ m3).2 a (k3 a h)
    · exact (hA _ m4A).2 a (k4 a h)
  · cases ip
    · rw [hm4o rfl] at k4
      have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
      exact this.1 (blk ob mo) (by simp) a (k1 a h1) (k4 a h4)
    · obtain ⟨e1, e2⟩ := hm4i rfl; subst e1; rw [e2] at k4
      have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
      exact this.1 (blk ob (rqIn il mo true)) (by simp) a (k1 a h1) (k4 a h4)
  · cases ip
    · rw [hm4o rfl] at k4
      have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
      exact this.2.1 (blk ob mo) (by simp) a (k2 a h2) (k4 a h4)
    · obtain ⟨e1, e2⟩ := hm4i rfl; subst e1; rw [e2] at k4
      have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
      exact this.2.1 (blk ob (rqIn il mo true)) (by simp) a (k2 a h2) (k4 a h4)
  · subst hip; rw [hm4o rfl] at k4
    have := hpA; simp only [A4, A3, List.cons_append, List.pairwise_cons] at this
    exact this.2.2.1 (blk ob mo) (by simp) a (k3 a h3) (k4 a h4)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `ApiPre` and `ObjOk` of the AEAD call (`aead_apiPre`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The frame's scratch facts. -/
theorem fq_scr (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) :
    (∀ a, InRange (fq p) 0xa0 a → DrvScratch p a) ∧ (∀ a, stackBelow p.stackLo (fq p) a → DrvScratch p a) ∧
    (fq p).toNat + 0xa0 ≤ 2 ^ 48 ∧ (fq p).toNat % 16 = 0 ∧ p.stackLo.toNat + ctxStackNeed ≤ (fq p).toNat ∧
    (fq p + 0x30#64).toNat = (fq p).toNat + 0x30 := by
  obtain ⟨efq, hqal, hq48, hlo, hin, -⟩ := fq_facts hz.he
  refine ⟨hin, fun a ha => ?_, hq48, hqal, by simp only [ctxStackNeed]; omega, ?_⟩
  · unfold stackBelow at ha; unfold DrvScratch stackBelow; omega
  · rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, toNat_add_ofNat _ _ (by omega)]

theorem aead_apiPre (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) (b : Bool) (R : RegFile) (pc' : BitVec 64)
    (h0 : R.read 0#5 = y.q) (h1 : R.read 1#5 = ob) (h2 : R.read 2#5 = fq p + 0x30#64)
    (h3 : R.read 3#5 = BitVec.ofNat 64 mo) (h4 : R.read 4#5 = nb) (h5 : R.read 5#5 = BitVec.ofNat 64 nl)
    (h6 : R.read 6#5 = ib) (h7 : R.read 7#5 = BitVec.ofNat 64 il) :
    ApiPre H E env (aPP p si nl ad il mo ip y nb ab ib ob) (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob))
      { W b with regs := R, pc := pc', mem := aeadMem (fq p) ab ad (W b).mem } ∧
    ObjOk (aPP p si nl ad il mo ip y nb ab ib ob) := by
  have hr := hW.ba.r b
  obtain ⟨hbuf, b1, b2, b3, b4, dO, d12, dI⟩ := a4_facts hz hW b
  obtain ⟨hin, hbel, hq48, hqal, hlo, e30⟩ := fq_scr hz
  have hscr := b_scr hz hr
  have hf64 : (fq p).toNat + 0x40 ≤ 2 ^ 64 := by omega
  have hsc : ∀ i, i < 0xa0 → DrvScratch p (fq p + BitVec.ofNat 64 i) := fun i hi =>
    hin _ (inRange_off _ _ _ hi (by omega))
  have hfr : StoreOk (W b).mem (fq p) 0x40 :=
    storeOk_of_off (fun i hi => (hscr _ (hsc i (by omega))).1) (fun i hi => (hscr _ (hsc i (by omega))).2.1)
  have hrwU : ∀ a, IsRw (W b).mem a → IsRw (aeadMem (fq p) ab ad (W b).mem) a := fun a h => isRw_aeadMem hfr h
  have hfrS : ∀ a, InRange (fq p) 0x40 a → DrvScratch p a := fun a h => hin a (by unfold InRange at h ⊢; omega)
  have hkeep : ∀ a, ¬ DrvScratch p a → (aeadMem (fq p) ab ad (W b).mem).read8 a = (W b).mem.read8 a :=
    fun a h => aeadMem_off _ hf64 fun h' => h (hfrS a h')
  have hcS : ∀ a, InRange (fq p + 0x30#64) 8 a → DrvScratch p a := fun a h =>
    hin a (by unfold InRange at h ⊢; omega)
  have hcF : ∀ a, InRange (fq p + 0x30#64) 8 a → ¬ InRange (fq p) 16 a := fun a h h' => by
    unfold InRange at h h'; omega
  have hcB : ∀ a, InRange (fq p + 0x30#64) 8 a → ¬ stackBelow p.stackLo (fq p) a := fun a h h' => by
    unfold InRange at h; unfold stackBelow at h'; omega
  have haS : ∀ a, InRange (fq p) 16 a → DrvScratch p a := fun a h => hin a (by unfold InRange at h ⊢; omega)
  -- the slot's context
  obtain ⟨y', hy', -, hyc, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he b
  have hobj := slot_obj hz.hH hd hyc
  have hn := bfp_not hz.hH hd (sq_live hz b)
  have hLo : ∀ a, InLive p.L a → ¬ env.others a := fun a h => (hn.2.2.2 a h).1
  have hcq : ∀ a, CtxObj y.q a → InLive p.L a := fun a h => (sq_live hz b a (by rw [hq]; exact h)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => hd.2.2.2.2.1.2.2.1 e he
  have hcr := cred hz nb ab ib ob
  -- buffers
  have hB : ∀ a, InRange nb nl a ∨ InRange ab ad a ∨ InRange ib il a ∨ InRange ob mo a →
      CallerMem env (p.L ++ A4 nb ab ib ob nl ad il mo ip) p.O a ∧
      ¬ stackBelow p.stackLo (fq p) a ∧ ¬ InRange (fq p) 16 a ∧ ¬ CtxObj y.q a ∧ ¬ env.others a ∧
      ¬ InRange (fq p + 0x30#64) 8 a := fun a ha => by
    obtain ⟨-, ho, -, hL, hO, hLA⟩ := hbuf a ha
    exact ⟨Or.inl ⟨hLA, hO⟩, fun h => ho (hscr a (hbel a h)).2.2, fun h => ho (hscr a (haS a h)).2.2,
      fun h => hL (hcq a h), ho, fun h => ho (hscr a (hcS a h)).2.2⟩
  have hC : ∀ a, InRange (fq p + 0x30#64) 8 a →
      CallerMem env (p.L ++ A4 nb ab ib ob nl ad il mo ip) p.O a ∧
      ¬ stackBelow p.stackLo (fq p) a ∧ ¬ InRange (fq p) 16 a ∧ ¬ CtxObj y.q a ∧ env.others a :=
    fun a ha => ⟨Or.inr (hscr a (hcS a ha)).2.2, hcB a ha, hcF a ha,
      fun h => hLo a (hcq a h) (hscr a (hcS a ha)).2.2, (hscr a (hcS a ha)).2.2⟩
  have hsp : (W b).sp = fq p := hr.sp
  refine ⟨?_, hobj.1, ctxBlock y, List.mem_append_left _ hobj.2.1, hobj.2.2.1,
    fun a h => (hobj.2.2.2.2 a h).1⟩
  simp only [ApiPre, Shape.all, sealOpenShape, aPP, aeadPP, StackArgBytes, List.length_cons,
    List.length_nil]
  refine ⟨?_, ?_, fun e he => List.mem_append_left _ (hOL e he), ?_, ?_, ?_, hcr.2.2.2.1,
    by simp, ?_, ?_, ?_, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_,
    List.pairwise_singleton _ _, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the allocator
    refine hz.hH.frame env _ _ _ _ _ (W b) _ hr.inv ⟨fun a => aeadMem_pv hfr a, fun a _ ho _ => ?_,
      rfl, rfl, rfl, rfl⟩
    exact hkeep a fun h => ho (hscr a h).2.2
  · -- the queue
    refine hz.hE.frame env _ _ (W b) _ hr.einv ⟨fun a ha => ⟨(aeadMem_pv hfr a).1, (aeadMem_pv hfr a).2,
      hkeep a fun h => ?_⟩, rfl⟩
    rcases ha with ha | ⟨e, he, hx⟩
    · exact (hscr a h).2.1 (errStatic_image ha)
    · exact hLo a ⟨e, hOL e he, hx⟩ (hscr a h).2.2
  · have := hcr.1; simp only [apiPhys, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · have := hcr.2.1; simp only [apiCount, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · have := hcr.2.2.1; simp only [apiBytes, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · -- the hooks
    intro a ha
    have hk := b_hooks hz hr a ha
    have hni : InImage a := (kept_in _ _ (by decide) a ha).1
    refine ⟨isReadable_of_pv (aeadMem_pv hfr a).1 (aeadMem_pv hfr a).2 hk.1, ?_⟩
    rw [hkeep a fun h => (hscr a h).2.1 hni]; exact hk.2
  · -- the arguments
    refine ⟨fun i hi _ _ => ?_, fun j hj => ?_⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    · have : j = 0 ∨ j = 1 := by simp at hj; omega
      show readLe (aeadMem (fq p) ab ad (W b).mem) ((W b).sp + BitVec.ofNat 64 (8 * j)) 8 = _
      rw [hsp]
      rcases this with rfl | rfl
      · rw [← readLe_read64, show fq p + BitVec.ofNat 64 (8 * 0) = fq p by simp]
        unfold aeadMem; rw [read64_write64_same]; rfl
      · rw [← readLe_read64, show fq p + BitVec.ofNat 64 (8 * 1) = fq p + 8#64 from rfl]
        unfold aeadMem
        have hap := apartF (fq p) 8 0 8 8 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hap
        rw [read64_write64_apart _ _ _ _ hap, read64_write64_same]; rfl
  · intro x hx
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact b1
    · exact b3
    · exact b2
    · exact b4
    · show (fq p + 0x30#64).toNat + 8 ≤ 2 ^ 48; omega
  · intro x hx a ha
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    refine isReadable_of_rw (hrwU a ?_)
    rcases hx with rfl | rfl | rfl
    · exact (hbuf a (Or.inl ha)).1
    · exact (hbuf a (Or.inr (Or.inr (Or.inl ha)))).1
    · exact (hbuf a (Or.inr (Or.inl ha))).1
  · intro x hx a ha
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact hrwU a (hbuf a (Or.inr (Or.inr (Or.inr ha)))).1
    · exact hrwU a (hscr a (hcS a ha)).1
  · intro x hx a ha
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    show CallerMem _ _ _ a ∧ ¬ stackBelow _ (W b).sp a ∧ ¬ InRange (W b).sp (8 * (10 - 8)) a ∧ _
    rw [hsp]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have := hB a (Or.inl ha); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inr (Or.inl ha))); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inl ha)); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inr (Or.inr ha))); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hC a ha; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · intro j hj k hk
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl fun a h1 h2 => (dO a h1).1 h2
    · cases ip
      · exact Or.inl fun a h1 h2 => dI rfl a h1 h2
      · exact Or.inr ⟨by simp, hW.oip rfl⟩
    · exact Or.inl fun a h1 h2 => (dO a h1).2 h2
  · intro o ho x hx a h1 h2
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at ho hx
    subst hx
    have hc := (hC a h2).2.2.2.2
    rcases ho with rfl | rfl | rfl | rfl
    · exact (hB a (Or.inr (Or.inr (Or.inr h1)))).2.2.2.2.1 hc
    · exact (hB a (Or.inl h1)).2.2.2.2.1 hc
    · exact (hB a (Or.inr (Or.inr (Or.inl h1)))).2.2.2.2.1 hc
    · exact (hB a (Or.inr (Or.inl h1))).2.2.2.2.1 hc
  · intro a ha
    rcases ha.1 with (((⟨x, hx, hqx⟩ | hs) | h) | h) | h
    · have := ctxObj_live hz.hH hd hx hqx
      exact Or.inl ⟨by obtain ⟨e, he, hxe⟩ := this.1; exact ⟨e, List.mem_append_left _ he, hxe⟩, this.2⟩
    · exact Or.inr (hscr a hs).2.2
    · exact (hB a (Or.inl h)).1
    · exact (hB a (Or.inr (Or.inl h))).1
    · exact (hB a (Or.inr (Or.inr (Or.inl h)))).1
  · intro x hx a ha hs
    simp only [List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    exact hs.2.2 ha
  · intro a ha
    rw [hsp] at ha
    exact ⟨fun hs => hs.2.1 ha, isReadable_of_rw (hrwU a (hscr a (haS a ha)).1)⟩
  · intro i hi _ h; exact h.2 (Or.inl (by omega))
  · intro h; exact h.2 (Or.inr rfl)
  · show p.stackLo.toNat + ctxStackNeed ≤ (W b).sp.toNat ∧ (W b).sp.toNat ≤ 2 ^ 48 ∧
      ∀ a, stackBelow p.stackLo (W b).sp a → IsRw (aeadMem (fq p) ab ad (W b).mem) a ∧ ¬ InImage a
    rw [hsp]
    exact ⟨hlo, by omega, fun a ha => ⟨hrwU a (hscr a (hbel a ha)).1, (hscr a (hbel a ha)).2.1⟩⟩
  · intro a ha
    rw [show ({ W b with regs := R, pc := pc', mem := aeadMem (fq p) ab ad (W b).mem } : State).sp = fq p
      from hsp] at ha
    exact (hscr a (hbel a ha)).2.2

end Q850.Seal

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

end Q804.Slotop

end
end

section
section
/-!
# q850 `seal:`/`open:`: the context at the AEAD call and `open`'s verdict (`aead_ctx`)

The slot's context `c` (from the token's `DrvRep`) still represents the object at the callee's
entry; for `open`, its verdict on the bytes in the three buffers is the token's verdict `p.v`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem seg_len {p : DrvArgs} {y : State} {off n : Nat} (h : p.pos + off + n ≤ y.os.fs.stdin.length) :
    (seg p y off n).length = n := by
  unfold seg; simp only [List.length_take, List.length_drop]; omega

theorem aead_ctx (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) (b : Bool) (R : RegFile) (pc' : BitVec 64) :
    ∃ c, CtxHolds C env (aPP p si nl ad il mo ip y nb ab ib ob) c
        { W b with regs := R, pc := pc', mem := aeadMem (fq p) ab ad (W b).mem } ∧
      (sealing = false →
        openOk c (bufBytes (aeadMem (fq p) ab ad (W b).mem) (nb, nl))
          (bufBytes (aeadMem (fq p) ab ad (W b).mem) (ab, ad))
          (bufBytes (aeadMem (fq p) ab ad (W b).mem) (ib, il)) mo = p.v.getD false) := by
  have hr := hW.ba.r b
  obtain ⟨hbuf, b1, b2, b3, -, -, -, -⟩ := a4_facts hz hW b
  obtain ⟨hin, -, hq48, -, -, -⟩ := fq_scr hz
  have hscr := b_scr hz hr
  have hf64 : (fq p).toNat + 0x40 ≤ 2 ^ 64 := by omega
  have hsc : ∀ i, i < 0xa0 → DrvScratch p (fq p + BitVec.ofNat 64 i) := fun i hi =>
    hin _ (inRange_off _ _ _ hi (by omega))
  have hfr : StoreOk (W b).mem (fq p) 0x40 :=
    storeOk_of_off (fun i hi => (hscr _ (hsc i (by omega))).1) (fun i hi => (hscr _ (hsc i (by omega))).2.1)
  have hkeep : ∀ a, env.others a → False ∨ True := fun _ _ => Or.inr trivial
  have hk : ∀ a, ¬ env.others a → (aeadMem (fq p) ab ad (W b).mem).read8 a = (W b).mem.read8 a :=
    fun a ho => aeadMem_off _ hf64 fun h => ho (hscr a (hin a (by unfold InRange at h ⊢; omega))).2.2
  obtain ⟨y', hy', hzy, hyc, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨st, hst, hv⟩ := (hz.he.2.2.2.2.1 b).2.2.2.2.2.2
  obtain ⟨c, hcs, hc, ha, ht, hzc⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hcY : C env y.q c (Y b) := by
    have := c_at_Y hz b (c := c) (by rw [hq]; exact hc); rwa [hq] at this
  have hcW : C env y.q c (W b) := hr.ck y hyc c hcY
  refine ⟨c, ⟨hz.hC.frame env y.q c (W b) _ hcW fun a hca => ?_, ha, ht, hzc⟩, fun hs => ?_⟩
  · have ho := (hn.2.2.2 a (sq_live hz b a (by rw [hq]; exact hca)).1).1
    exact ⟨(aeadMem_pv hfr a).1, (aeadMem_pv hfr a).2, hk a ho⟩
  · -- the verdict
    have htok := hz.hY.tok
    rw [hs] at htok
    simp only [Bool.false_eq_true, if_false] at htok
    have hos : (Y b).os = (s b).os := hz.hY.w.os b
    have hle : p.pos + (nl + ad + il) ≤ (s b).os.fs.stdin.length := by
      have := hr.cle; rw [hos] at this; exact this
    have hv' := open_verdict hst.1 hv htok hcs (by rw [hzc]; exact hzy) hle
    rw [hv']
    simp only [Option.getD_some]
    have hbytes : ∀ (u : BitVec 64) (n off : Nat), p.pos + off + n ≤ (s b).os.fs.stdin.length →
        (∀ a, InRange u n a → ¬ env.others a) → u.toNat + n ≤ 2 ^ 48 →
        readBytes (W b).mem u (seg p (s b) off n).length = seg p (s b) off n →
        bufBytes (aeadMem (fq p) ab ad (W b).mem) (u, n) = seg p (s b) off n := by
      intro u n off h1 h2 h3 h4
      unfold bufBytes
      rw [seg_len h1] at h4
      rw [← h4]
      exact readBytes_congr fun j hj => hk _ (h2 _ (inRange_off _ _ _ hj (by omega)))
    rw [hbytes nb nl 0 (by omega) (fun a h => (hbuf a (Or.inl h)).2.1) b1 (hW.kn b).bytes,
      hbytes ab ad nl (by omega) (fun a h => (hbuf a (Or.inr (Or.inl h))).2.1) b2 (hW.ka b).bytes,
      hbytes ib il (nl + ad) (by omega) (fun a h => (hbuf a (Or.inr (Or.inr (Or.inl h)))).2.1) b3
        (hW.ki b).bytes]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: helpers for the AEAD call's return

`aeadMem_off2` (the frame stores touch only `[f, f + 16)` and the cell), `a4_pre` (the block
prefixes lie in their blocks, away from the out buffer), `ck_call` (every context survives the
call).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem aeadMem_off2 {f ab : BitVec 64} {ad : Nat} (m : Memory) (hf : f.toNat + 0x40 ≤ 2 ^ 64)
    {a : BitVec 64} (h1 : ¬ InRange f 16 a) (h2 : ¬ InRange (f + 0x30#64) 8 a) :
    (aeadMem f ab ad m).read8 a = m.read8 a := by
  by_cases hin : InRange f 0x40 a
  · obtain ⟨j, hj, rfl⟩ := inRange_j hin (by omega)
    have e30 : (f + 0x30#64).toNat = f.toNat + 0x30 := by
      rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, toNat_add_ofNat _ _ (by omega)]
    have ej : (f + BitVec.ofNat 64 j).toNat = f.toNat + j := toNat_add_ofNat _ _ (by omega)
    unfold InRange at h1 h2
    rw [ej] at h1 h2; rw [e30] at h2
    have o0 := off_fj f j 0 (by omega) (by omega) (Or.inl (by omega))
    have o8 := off_fj f j 8 (by omega) (by omega) (Or.inl (by omega))
    have o30 : Off (f + BitVec.ofNat 64 j) (f + 0x30#64) 8 := by
      unfold Off
      have := f.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at o0
    unfold aeadMem
    rw [read8_write64_off _ _ _ _ o0, read8_write64_off _ _ _ _ o8, read8_write64_off _ _ _ _ o30]
  · exact aeadMem_off m hf hin

/-- The block prefixes at `BP4`: in their blocks (fresh, live), off the out buffer. -/
theorem a4_pre (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) (b : Bool) :
    ∀ a, (InRange (nb - 8#64) 8 a ∨ InRange (ab - 8#64) 8 a ∨ InRange (ib - 8#64) 8 a ∨
        (ip = false ∧ InRange (ob - 8#64) 8 a)) →
      ¬ InRange ob mo a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
        InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a := by
  have hr := (hW.ba.r b)
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => (tokEntry_drvMem hz.he b).2.2.2.2.1.2.2.1 e he
  have hl := hz.hH.live env _ _ _ _ _ _ hr.inv
  have hpA := (List.pairwise_append.1 hl.1).2.1
  have hA : ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, ∀ a, InRange e.1 e.2 a →
      ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
        InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a := fun e he a ha => by
    have h1 := (hl.2 e (List.mem_append_right _ he)).2 a ha
    have h2 := hr.lx e he a ha
    exact ⟨h1.2.1, h1.2.2, h2.1, fun ⟨f, hf, hx⟩ => h2.1 ⟨f, hOL f hf, hx⟩, e, List.mem_append_right _ he, ha⟩
  have hb : ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, e.1.toNat + e.2 ≤ 2 ^ 48 := fun e he =>
    (hl.2 e (List.mem_append_right _ he)).1
  -- a prefix byte lies in its block
  have pre_in : ∀ (u : BitVec 64) (m : Nat), (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48 →
      ∀ a, InRange (u - 8#64) 8 a → InRange (u - 8#64) (max m 1 + 8) a ∧ ¬ InRange u m a := by
    intro u m h a ha
    obtain ⟨e8, -, -⟩ := blk_in (n := 0) h (Nat.zero_le _)
    unfold InRange at ha ⊢; omega
  have m1 : blk nb nl ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  have m2 : blk ab ad ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  have m3 : blk ib (rqIn il mo ip) ∈ A4 nb ab ib ob nl ad il mo ip := by simp [A4, A3]
  -- the out buffer in its block
  have hout : ∃ m, blk ob m ∈ A4 nb ab ib ob nl ad il mo ip ∧ mo ≤ m ∧
      (ip = true → ob = ib ∧ m = rqIn il mo ip) ∧ (ip = false → m = mo) := by
    cases ip
    · exact ⟨mo, by simp [A4], Nat.le_refl _, by simp, fun _ => rfl⟩
    · have e := hW.oip rfl; subst e
      exact ⟨rqIn il mo true, m3, by unfold rqIn; simp only [if_true]; exact Nat.le_max_right il mo,
        fun _ => ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨m4, m4A, hm4, hm4i, hm4o⟩ := hout
  obtain ⟨-, -, k4⟩ := blk_in (n := mo) (hb _ m4A) hm4
  intro a ha
  have hne : ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, e ≠ blk ob m4 → InRange e.1 e.2 a →
      ¬ InRange ob mo a := fun e he hne hx ho =>
    live_disj hpA he m4A hne a hx (k4 a ho)
  rcases ha with h | h | h | ⟨hip, h⟩
  · have := pre_in nb nl (hb _ m1) a h
    refine ⟨fun ho => ?_, hA _ m1 a this.1⟩
    by_cases e : blk nb nl = blk ob m4
    · have e1 : nb - 8#64 = ob - 8#64 := congrArg Prod.fst e
      have : nb = ob := by simpa using e1
      subst this
      exact (pre_in nb m4 (hb _ m4A) a h).2 (by unfold InRange at ho ⊢; omega)
    · exact hne _ m1 e this.1 ho
  · have := pre_in ab ad (hb _ m2) a h
    refine ⟨fun ho => ?_, hA _ m2 a this.1⟩
    by_cases e : blk ab ad = blk ob m4
    · have e1 : ab - 8#64 = ob - 8#64 := congrArg Prod.fst e
      have : ab = ob := by simpa using e1
      subst this
      exact (pre_in ab m4 (hb _ m4A) a h).2 (by unfold InRange at ho ⊢; omega)
    · exact hne _ m2 e this.1 ho
  · have := pre_in ib (rqIn il mo ip) (hb _ m3) a h
    refine ⟨fun ho => ?_, hA _ m3 a this.1⟩
    by_cases e : blk ib (rqIn il mo ip) = blk ob m4
    · have e1 : ib - 8#64 = ob - 8#64 := congrArg Prod.fst e
      have : ib = ob := by simpa using e1
      subst this
      exact (pre_in ib m4 (hb _ m4A) a h).2 (by unfold InRange at ho ⊢; omega)
    · exact hne _ m3 e this.1 ho
  · subst hip
    rw [hm4o rfl] at m4A
    have := pre_in ob mo (hb _ m4A) a h
    exact ⟨this.2, hA _ m4A a this.1⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's return (`APost`, `ap_keep`, `ap_xi`)

`APost … W T0 U w`: the callee's entry `T0` (from `W` at `0x1002d14`: the frame stores of
`aeadMem`, registers `x19`-`x29` kept, `x30 = aeadRet sealing`) and the return `U` with the facts of
`CtxOk.seal_`/`open_` (`ApiPost`, `CtxKept`, the public output `w`, the low equality). `ap_keep`:
a byte off the call's footprint and the frame stores is kept from `W` to `U`. `ap_xi`: `XI S5 U`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The AEAD call, from the callee's entry `T0` to its return `U`. -/
structure APost (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (sealing : Bool)
    (si nl ad il mo : Nat) (ip : Bool) (y : SlotPub) (nb ab ib ob : BitVec 64)
    (W T0 U : Bool → State) (w : Live × List (BitVec 32)) : Prop where
  mem : ∀ b, (T0 b).mem = aeadMem (fq p) ab ad (W b).mem
  sp : ∀ b, (T0 b).sp = (W b).sp
  os : ∀ b, (T0 b).os = (W b).os
  tp : ∀ b, (T0 b).tpidrEl0 = (W b).tpidrEl0
  rg : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T0 b).regs.read i = (W b).regs.read i
  r30 : ∀ b, (T0 b).regs.read 30#5 = aeadRet sealing
  iL : ∀ b, ImageLoaded (U b)
  low : LowEq (apiSecOut (aPP p si nl ad il mo ip y nb ab ib ob)
    (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) (fun _ => False) (T0 false)) (U false) (U true)
  ek : ∀ b, EnvKept (T0 b) (U b) ∧ (U b).dit = (T0 b).dit
  ap : ∀ b, ApiPost H E env (aPP p si nl ad il mo ip y nb ab ib ob)
    (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) [] w (T0 b) (U b)
  ck : ∀ b, CtxKept C env (aPP p si nl ad il mo ip y nb ab ib ob) (T0 b) (U b)
  ol : retInt (U false) ≠ 0#32 → ∀ b, readLe (U b).mem (fq p + 0x30#64) 8 ≤ mo

/-- The frame stores are allowed (`StoreOk` of the frame's first `0x40` bytes at `BP4`). -/
theorem bp4_fr (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) (b : Bool) :
    StoreOk (W b).mem (fq p) 0x40 := by
  obtain ⟨hin, -, hq48, -, -, -⟩ := fq_scr hz
  have hscr := b_scr hz (hW.ba.r b)
  have hsc : ∀ i, i < 0xa0 → DrvScratch p (fq p + BitVec.ofNat 64 i) := fun i hi =>
    hin _ (inRange_off _ _ _ hi (by omega))
  exact storeOk_of_off (fun i hi => (hscr _ (hsc i (by omega))).1)
    (fun i hi => (hscr _ (hsc i (by omega))).2.1)

/-- A byte off the call's footprint and the frame stores is kept from `W` to `U`. -/
theorem ap_keep (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a ∨ env.others a ∨ InImage a)
    (h2 : ¬ HeapStatic a) (h3 : ¬ stackBelow p.stackLo (fq p) a) (h4 : ¬ InErrno a)
    (h5 : ¬ ErrStatic a) (h6 : ¬ InLive p.O a) (h7 : ¬ CtxObj y.q a) (h8 : ¬ InRange ob mo a)
    (h9 : ¬ InRange (fq p) 16 a) (h10 : ¬ InRange (fq p + 0x30#64) 8 a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have hfr := bp4_fr hz hW b
  have hmf := (hA.ap b).1.2.1
  have hsp : (T0 b).sp = fq p := (hA.sp b).trans (hW.ba.r b).sp
  have hu := hmf a (by
    rintro (⟨n1, n2, n3⟩ | h | h | h | h | h | h | ⟨x, hx, hxa⟩)
    · rcases h1 with h | h | h
      · exact n1 h
      · exact n2 h
      · exact n3 h
    · exact h2 h
    · rw [hsp] at h; exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · simp only [aPP, aeadPP, sealOpenShape, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact h8 hxa
      · exact h10 hxa)
  rw [hA.mem b] at hu
  exact ⟨hu.1.trans (aeadMem_pv hfr a).1, hu.2.1.trans (aeadMem_pv hfr a).2,
    hu.2.2.trans (aeadMem_off2 _ (by omega) h9 h10)⟩

/-- The secrets after the call are within `S5`. -/
theorem ap_sub {y : SlotPub} (hyc : y ∈ p.ctxs) {nb ab ib ob : BitVec 64} {T0 : State}
    (hsp : T0.sp = fq p) (hlo : ∀ a, stackBelow p.stackLo (fq p) a → DrvScratch p a) :
    (apiSecOut (aPP p si nl ad il mo ip y nb ab ib ob) (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob))
      (fun _ => False) T0).Sub (S5 p nb ab ib ob nl ad il mo) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · simp only [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec, S5, S3, S2, S1, addMem, drvSec] at hi ⊢
    rcases hi with h | h
    · exact h.1
    · exact ⟨h.1, by simp⟩
  · simp only [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec, S5, S3, S2, S1, addMem, drvSec] at hi ⊢
    rcases hi with h | h
    · exact h
    · exact h
  · simp only [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec, sealOpenShape, S5, S3, S2, S1,
      addMem, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left] at ha ⊢
    rcases ha with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h
    · rw [hsp] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hlo a h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hyc, h⟩))))

/-- `XI S5` at the call's return. -/
theorem ap_xi (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w)
    (hX0 : XI (S3 p nb ab ib nl ad il) T0) : XI (S5 p nb ab ib ob nl ad il mo) U := by
  obtain ⟨y', hy', -, hyc, -, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  obtain ⟨-, hbel, -, -, -, -⟩ := fq_scr hz
  exact xi_after (xi_mono hX0 ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h,
      fun x h => Or.inl h⟩) hA.iL hA.low
    (ap_sub hyc ((hA.sp false).trans (hW.ba.r false).sp) hbel) hA.ek
    (fun b => (hA.ap b).1.1.1)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: what the AEAD call keeps (`ap_kL`, `ap_kO`, `ap_kI`, `ap_fb`)

From `ap_keep`: a live byte (of `p.L ++ A4`) outside the queue's blocks, the context object and the
out buffer; a byte of `others` off the scratch stack below `fq p` and off the frame stores; an image
byte outside the allocator's, the queue's statics and `errno`; the frame bytes other than the
stores (`ap_fb`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- A live byte at `BP4` is off `others` and the image. -/
theorem bp4_live (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) (b : Bool)
    {a : BitVec 64} (h : InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a) :
    IsRw (W b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
  have hl := hz.hH.live env _ _ _ _ _ _ (hW.ba.r b).inv
  obtain ⟨e, he, hx⟩ := h
  exact (hl.2 e he).2 a hx

theorem ap_kL (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a) (h6 : ¬ InLive p.O a)
    (h7 : ¬ CtxObj y.q a) (h8 : ¬ InRange ob mo a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  obtain ⟨hin, hbel, -, -, -, -⟩ := fq_scr hz
  have hl := bp4_live hz hW b h1
  have hs := b_scr hz (hW.ba.r b)
  exact ap_keep hz hW hA b a (Or.inl h1) (fun h => hl.2.2 (heapStatic_image h))
    (fun h => hl.2.1 (hs a (hbel a h)).2.2) (fun h => hl.2.2 (errno_image h))
    (fun h => hl.2.2 (errStatic_image h)) h6 h7 h8
    (fun h => hl.2.1 (hs a (hin a (by unfold InRange at h ⊢; omega))).2.2)
    (fun h => hl.2.1 (hs a (hin a (by
      obtain ⟨-, -, hq48, -, -, e30⟩ := fq_scr hz
      unfold InRange at h ⊢; omega))).2.2)

theorem ap_kO (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : env.others a) (h3 : ¬ stackBelow p.stackLo (fq p) a)
    (h9 : ¬ InRange (fq p) 16 a) (h10 : ¬ InRange (fq p + 0x30#64) 8 a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  have hni := env.others_offImage a h1
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨y', hy', -, -, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => hd.2.2.2.2.1.2.2.1 e he
  have hbuf := (a4_facts hz hW b).1
  exact ap_keep hz hW hA b a (Or.inr (Or.inl h1)) (fun h => hni (heapStatic_image h)) h3
    (fun h => hni (errno_image h)) (fun h => hni (errStatic_image h))
    (fun ⟨e, he, hx⟩ => (hn.2.2.2 a ⟨e, hOL e he, hx⟩).1 h1)
    (fun h => (hn.2.2.2 a (sq_live hz b a (by rw [hq]; exact h)).1).1 h1)
    (fun h => (hbuf a (Or.inr (Or.inr (Or.inr h)))).2.1 h1) h9 h10

theorem ap_kI (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InImage a) (h2 : ¬ HeapStatic a) (h4 : ¬ InErrno a) (h5 : ¬ ErrStatic a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  obtain ⟨hin, hbel, hq48, -, -, e30⟩ := fq_scr hz
  have hs := b_scr hz (hW.ba.r b)
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨y', hy', -, -, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => hd.2.2.2.2.1.2.2.1 e he
  have hbuf := (a4_facts hz hW b).1
  exact ap_keep hz hW hA b a (Or.inr (Or.inr h1)) h2 (fun h => (hs a (hbel a h)).2.1 h1) h4 h5
    (fun ⟨e, he, hx⟩ => (hn.2.2.2 a ⟨e, hOL e he, hx⟩).2 h1)
    (fun h => (hn.2.2.2 a (sq_live hz b a (by rw [hq]; exact h)).1).2 h1)
    (fun h => (hbuf a (Or.inr (Or.inr (Or.inr h)))).2.2.1 h1)
    (fun h => (hs a (hin a (by unfold InRange at h ⊢; omega))).2.1 h1)
    (fun h => (hs a (hin a (by unfold InRange at h ⊢; omega))).2.1 h1)

/-- A frame byte other than the stores. -/
theorem fbyte {f : BitVec 64} (hf : f.toNat + 0xa0 ≤ 2 ^ 48) (c i : Nat) (h : c + i < 0xa0)
    (h1 : 16 ≤ c + i) (h2 : c + i < 0x30 ∨ 0x38 ≤ c + i) :
    InRange f 0xa0 (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange f 16 (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (f + 0x30#64) 8 (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  have e : (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = f.toNat + c + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have e30 : (f + 0x30#64).toNat = f.toNat + 0x30 := by
    rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 0x30 from rfl, toNat_add_ofNat _ _ (by omega)]
  unfold InRange; rw [e, e30]; omega

theorem ap_fb (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h : InRange (fq p) 0xa0 a) (h9 : ¬ InRange (fq p) 16 a) (h10 : ¬ InRange (fq p + 0x30#64) 8 a) :
    (U b).mem.read8 a = (W b).mem.read8 a := by
  obtain ⟨hin, -, -, -, -, -⟩ := fq_scr hz
  have hs := b_scr hz (hW.ba.r b)
  exact (ap_kO hz hW hy hA b a (hs a (hin a h)).2.2
    (fun h' => by unfold stackBelow at h'; unfold InRange at h; omega) h9 h10).2.2

/-- A 64-bit frame word other than the stores (offset `c ≥ 16`, off the result cell). -/
theorem ap_fw (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) (c : Nat)
    (h1 : 16 ≤ c) (h2 : c + 8 ≤ 0x30 ∨ 0x38 ≤ c) (h3 : c + 8 ≤ 0xa0) :
    (U b).mem.read64 (fq p + BitVec.ofNat 64 c) = (W b).mem.read64 (fq p + BitVec.ofNat 64 c) := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  exact read64_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p) 16 a ∧
      ¬ InRange (fq p + 0x30#64) 8 a) (fun a h => ap_fb hz hW hy hA b a h.1 h.2.1 h.2.2) _
    (fun i hi => fbyte hq48 c i (by omega) (by omega) (by omega))

theorem ap_fw32 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) :
    (U b).mem.read32 (fq p + 0x1c#64) = (W b).mem.read32 (fq p + 0x1c#64) := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  exact read32_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p) 16 a ∧
      ¬ InRange (fq p + 0x30#64) 8 a) (fun a h => ap_fb hz hW hy hA b a h.1 h.2.1 h.2.2) _
    (fun i hi => fbyte hq48 0x1c i (by omega) (by omega) (by omega))

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the body's state after the AEAD call (`ap_br`)

`ap_br`: `BR` at the return `U` (with `pc` set to `0x1002d7c`), the blocks `A4 ++ N`, the queue at
`p.O ++ N`, `Q2`, the credits less the queue's first use.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem ap_br (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w) (b : Bool) :
    BR H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ w.1) (p.O ++ w.1) w.2
      (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf w.1 * errFirstPhys)
      (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf w.1 * errFirstCount)
      (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf w.1 * errFirstBytes) (nl + ad + il)
      { U b with pc := 0x1002d7c#64 } := by
  have hr := hW.ba.r b
  obtain ⟨hin, hbel, hq48, -, -, e30⟩ := fq_scr hz
  have hs := b_scr hz hr
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨y', hy', -, hyc, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hbuf := (a4_facts hz hW b).1
  have hfr := bp4_fr hz hW b
  have hpL : ∀ a, InLive p.L a → InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip) a :=
    fun a ⟨e, he, hx⟩ => ⟨e, List.mem_append_left _ he, hx⟩
  have hHP := (hA.ap b).1
  have hab := hHP.1
  have hfs : (U b).os.fs = (W b).os.fs := hHP.2.2.2.2.1.trans (congrArg _ (hA.os b))
  have hcS : ∀ a, InRange (fq p + 0x30#64) 8 a → DrvScratch p a := fun a h =>
    hin a (by unfold InRange at h ⊢; omega)
  have hfS : ∀ a, InRange (fq p) 16 a → DrvScratch p a := fun a h =>
    hin a (by unfold InRange at h ⊢; omega)
  -- the memory frame since `Y`
  have hmf : ∀ a, ¬ BFp env p (sq p si) a → (U b).mem.perm a = (W b).mem.perm a ∧
      (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧ (U b).mem.read8 a = (W b).mem.read8 a := by
    intro a ha
    by_cases hL : InLive p.L a
    · exact ap_kL hz hW hA b a (hpL a hL) (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq]; exact h))))))))
        (fun h => (hbuf a (Or.inr (Or.inr (Or.inr h)))).2.2.2.1 hL)
    by_cases ho : env.others a
    · exact ap_kO hz hW hy hA b a ho (fun h => ha (Or.inr (Or.inr (Or.inl (hbel a h)))))
        (fun h => ha (Or.inr (Or.inr (Or.inl (hfS a h)))))
        (fun h => ha (Or.inr (Or.inr (Or.inl (hcS a h)))))
    by_cases hi : InImage a
    · exact ap_kI hz hW hy hA b a hi (fun h => ha (Or.inr (Or.inl h)))
        (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact (ha (Or.inl ⟨hL, ho, hi⟩)).elim
  -- the frame since `W` to the callee's entry
  have ekWT : EnvKept (W b) (T0 b) := by
    refine ⟨hA.tp b, fun a _ => by rw [hA.mem b]; exact aeadMem_pv hfr a, fun a ha => ?_⟩
    have hi := frozen_image ha
    rw [hA.mem b]
    exact aeadMem_off2 _ (by omega) (fun h => (hs a (hfS a h)).2.1 hi) (fun h => (hs a (hcS a h)).2.1 hi)
  have hinv := (hA.ap b).2.2.2.1
  have einv := (hA.ap b).2.2.2.2
  have eL : (aPP p si nl ad il mo ip y nb ab ib ob).L ++ w.1 ++ [] =
      p.L ++ (A4 nb ab ib ob nl ad il mo ip ++ w.1) := by
    simp [aPP, aeadPP]
  have ef : apiNFirst w.1 = firstOf w.1 := rfl
  simp only [eL, apiKeptPhys, apiKeptCount, apiKeptBytes, List.map_nil, List.sum_nil, Nat.add_zero,
    ef] at hinv
  refine ⟨hab.2.2.1.trans ((hA.sp b).trans hr.sp),
    hz.hH.frame env _ _ _ _ _ (U b) _ hinv ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (U b) _ einv ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_,
    (congrArg (fun f => f.stdin) hfs).trans hr.stdin,
    (congrArg (fun f => f.entries) hfs).trans hr.entries,
    fun fd hfd => (congrArg (fun f => f.fds fd) hfs).trans (hr.fds fd hfd), ?_, hr.cle, ?_, ?_, ?_, ?_⟩
  · -- lx
    intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · have := ((hA.ap b).2.2.1 e (List.mem_append_left _ he)).2.2.2.2 a ha
      exact ⟨fun h => this.2.1 (hpL a h), this.2.2.1, this.2.2.2⟩
  · -- mf
    intro a ha
    have h1 := hmf a ha
    have h2 := hr.mf a ha
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · -- pk
    intro a ha
    have h2 := hr.pk a ha
    have h1 : (U b).mem.perm a = (T0 b).mem.perm a ∧ (U b).mem.vmMeta a = (T0 b).mem.vmMeta a := by
      rcases ha with h | h | h
      · exact hHP.2.2.1 a (Or.inl h)
      · exact (hA.ek b).1.2.1 a h
      · exact hHP.2.2.1 a (Or.inr ⟨hpL a h, id⟩)
    have h3 := aeadMem_pv (ab := ab) (ad := ad) hfr a
    rw [← hA.mem b] at h3
    exact ⟨h1.1.trans (h3.1.trans h2.1), h1.2.trans (h3.2.trans h2.2)⟩
  · -- ek
    exact envKept_trans (envKept_trans hr.ek ekWT) (hA.ek b).1
  · -- ck
    intro x hx c hc
    have hcW := hr.ck x hx c hc
    have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) hd.2.2.1
    have hxo := slot_obj hz.hH hd hx
    by_cases hxy : x.q = y.q
    · have hcT : C env x.q c (T0 b) := hz.hC.frame env x.q c (W b) (T0 b) hcW fun a ha => by
        have ho := hxo.2.2.2.2 a ha
        rw [hA.mem b]
        exact ⟨(aeadMem_pv hfr a).1, (aeadMem_pv hfr a).2, aeadMem_off2 _ (by omega)
          (fun h => ho.2 (hs a (hfS a h)).2.2) (fun h => ho.2 (hs a (hcS a h)).2.2)⟩
      rw [hxy] at hcT ⊢
      exact hz.hC.frame env y.q c (U b) _ ((hA.ck b) c hcT) fun a _ => ⟨rfl, rfl, rfl⟩
    · have hyo := slot_obj hz.hH hd hyc
      refine hz.hC.frame env x.q c (W b) _ hcW fun a ha => ?_
      have hLa : InLive p.L a := ⟨_, hxo.2.1, (hxo.2.2.2.2 a ha).1⟩
      refine ap_kL hz hW hA b a (hpL a hLa) (ctxObj_live hz.hH hd hx ha).2 ?_
        (fun h => (hbuf a (Or.inr (Or.inr (Or.inr h)))).2.2.2.1 hLa)
      exact ctxObj_other hl.1 hyo.2.1 hyo.2.2.2.1 hxo.2.1
        (fun e => hxy (by
          have e1 : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst e
          simpa using e1)) (hxo.2.2.2.2 a ha).1
  · -- fd0
    obtain ⟨e, h1, h2⟩ := hr.fd0
    exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) hfs).trans h2⟩
  · -- osk
    obtain ⟨k1, k2, k3, k4, k5⟩ := hr.osk
    have ho := hA.os b
    exact ⟨hHP.2.2.2.1.trans ((congrArg _ ho).trans k1),
      hHP.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k2),
      hHP.2.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k3),
      hHP.2.2.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k4),
      hHP.2.2.2.2.2.2.2.2.2.trans ((congrArg _ ho).trans k5)⟩
  · -- sv
    refine saved_congr (by omega) (fun a ha => ?_) hr.sv
    unfold SaveArea InRange at ha
    have e40 : (fq p + 0x40#64).toNat = (fq p).toNat + 0x40 := by
      rw [show (0x40#64 : BitVec 64) = BitVec.ofNat 64 0x40 from rfl, toNat_add_ofNat _ _ (by omega)]
    rw [e40] at ha
    exact ap_fb hz hW hy hA b a (by unfold InRange; omega) (by unfold InRange; omega)
      (by unfold InRange; omega)
  · exact (ap_fw hz hW hy hA b 0x28 (by omega) (by omega) (by omega)).trans hr.smo
  · exact (ap_fw32 hz hW hy hA b).trans hr.ipf

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `BP5` after the AEAD call (`ap_bp5`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem ap_bp5 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w)
    (hXV : XI (S5 p nb ab ib ob nl ad il mo) (fun b => { U b with pc := 0x1002d7c#64 })) :
    BP5 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob w.1 w.2 ((U false).regs.read 0#5)
      (fun b => { U b with pc := 0x1002d7c#64 }) := by
  obtain ⟨hin, hbel, hq48, -, -, e30⟩ := fq_scr hz
  obtain ⟨y', hy', -, hyc, hq, -⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hrg : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 => ((hA.ap b).1.1.2.2.2.1 i h1 h2).trans (hA.rg b i h1 h2)
  have kpre : ∀ b a, (InRange (nb - 8#64) 8 a ∨ InRange (ab - 8#64) 8 a ∨ InRange (ib - 8#64) 8 a ∨
      (ip = false ∧ InRange (ob - 8#64) 8 a)) → (U b).mem.read8 a = (W b).mem.read8 a := fun b a h => by
    obtain ⟨h8, -, -, hL, hO, hLA⟩ := a4_pre hz hW b a h
    exact (ap_kL hz hW hA b a hLA hO (fun hc => hL (sq_live hz b a (by rw [hq]; exact hc)).1) h8).2.2
  have hbd : ∀ e ∈ A4 nb ab ib ob nl ad il mo ip, e.1.toNat + e.2 ≤ 2 ^ 48 := fun e he =>
    ((hz.hH.live env _ _ _ _ _ _ (hW.ba.r false).inv).2 e (List.mem_append_right _ he)).1
  have bn := hbd (blk nb nl) (by simp [A4, A3])
  have ba' := hbd (blk ab ad) (by simp [A4, A3])
  have bi := hbd (blk ib (rqIn il mo ip)) (by simp [A4, A3])
  simp only [blk] at bn ba' bi
  have cnot : ∀ a, InRange (fq p + 0x30#64) 8 a → ¬ (apiSecOut (aPP p si nl ad il mo ip y nb ab ib ob)
      (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) (fun _ => False) (T0 false)).mem a := by
    intro a ha hs
    have hoth := (b_scr hz (hW.ba.r false) a (hin a (by unfold InRange at ha ⊢; omega))).2.2
    simp only [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec, sealOpenShape,
      List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left] at hs
    rcases hs with h | h | h | h
    · exact h.2.2 ha
    · exact ((a4_facts hz hW false).1 a (Or.inr (Or.inr (Or.inr h)))).2.1 hoth
    · rw [(hA.sp false).trans (hW.ba.r false).sp] at h
      unfold stackBelow at h; unfold InRange at ha; omega
    · have hd := tokEntry_drvMem hz.he false
      exact ((bfp_not hz.hH hd (sq_live hz false)).2.2.2 a
        (sq_live hz false a (by rw [hq]; exact h)).1).1 hoth
  refine ⟨⟨hXV, fun _ => rfl, ap_br hz hW hy hA⟩, (hA.ap false).2.1,
    fun e he => ((hA.ap false).2.2.1 e (List.mem_append_left _ he)).2.1, fun b => ⟨?_, ?_, ?_, ?_⟩,
    fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hW.oip, ?_, ?_, ?_⟩
  · show (U b).regs.read 21#5 = _
    rw [hrg b 21#5 (by decide) (by decide)]; exact (hW.rc b).x21
  · show (U b).regs.read 26#5 = _
    rw [hrg b 26#5 (by decide) (by decide)]; exact (hW.rc b).x26
  · show (U b).regs.read 28#5 = _
    rw [hrg b 28#5 (by decide) (by decide)]; exact (hW.rc b).x28
  · show (U b).regs.read 29#5 = _
    rw [hrg b 29#5 (by decide) (by decide)]; exact (hW.rc b).x29
  · cases b
    · rfl
    · exact (hA.low.1 0#5 (by simp [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec])).symm
  · intro b; show (U b).regs.read 22#5 = _
    rw [hrg b 22#5 (by decide) (by decide)]; exact hW.x22 b
  · intro b; show (U b).regs.read 24#5 = _
    rw [hrg b 24#5 (by decide) (by decide)]; exact hW.x24 b
  · intro b; show (U b).regs.read 25#5 = _
    rw [hrg b 25#5 (by decide) (by decide)]; exact hW.x25 b
  · intro b
    exact (ap_fw hz hW hy hA b 0x20 (by omega) (by omega) (by omega)).trans (hW.nbm b)
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inl (inRange_off _ _ _ hj (by omega)))).trans
      (hW.kn b).pre
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inl (inRange_off _ _ _ hj (by omega))))).trans
      (hW.ka b).pre
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inr (Or.inl (inRange_off _ _ _ hj
      (by omega)))))).trans (hW.ki b).pre
  · intro hip b
    have bo := hbd (blk ob mo) (by subst hip; simp [A4])
    simp only [blk] at bo
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inr (Or.inr ⟨hip, inRange_off _ _ _ hj
      (by omega)⟩)))).trans (hW.ko hip b)
  · show (U false).mem.read64 (fq p + 0x30#64) = (U true).mem.read64 (fq p + 0x30#64)
    exact read64_congr (P := InRange (fq p + 0x30#64) 8) (fun a ha => hA.low.2.2.2.2.2.2.1 a (cnot a ha))
      _ (fun i hi => inRange_off _ _ _ hi (by omega))
  · intro h0 b
    show ((U b).mem.read64 (fq p + 0x30#64)).toNat ≤ mo
    rw [readLe_read64]; exact hA.ol h0 b
  · intro b a ha
    obtain ⟨hrw, ho, hi, -, -, hLA⟩ := (a4_facts hz hW b).1 a (Or.inr (Or.inr (Or.inr ha)))
    have h1 := (hA.ap b).1.2.2.1 a (Or.inr ⟨hLA, id⟩)
    have h3 := aeadMem_pv (ab := ab) (ad := ad) (bp4_fr hz hW b) a
    rw [← hA.mem b] at h3
    exact ⟨isRw_of_pv (h1.1.trans h3.1) (h1.2.trans h3.2) hrw, hi,
      fun h => ho (b_scr hz (hW.ba.r b) a h).2.2⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the slot table at `BP4` (`bp4_tab`) and the callee's registers

`bp4_tab`: the facts `aead_pre` needs about the slot table (`slotsAddr` holds `p.tab`, the slot's
entry holds `y.q`, read-write, apart from the result cell, `si < 2^59`). `aeadRegs_hi`: `x19`-`x29`
are the caller's; `aeadRegs_lo`: `x0`-`x7` and `x30` do not depend on the caller's registers.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem aeadRegs_hi (sealing : Bool) (tab q mo nb f ob ib : BitVec 64) (si nl il : Nat) (R : RegFile)
    (i : BitVec 5) (h1 : 19 ≤ i.toNat) (h2 : i.toNat ≤ 29) :
    (aeadRegs sealing tab q mo nb f ob ib si nl il R).read i = R.read i := by
  unfold aeadRegs
  simp only [rd_write]
  have n : ∀ k : Nat, k < 19 → i ≠ BitVec.ofNat 5 k := fun k hk e => by
    rw [e] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
  have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
  rw [if_neg n30, if_neg (n 7 (by omega)), if_neg (n 6 (by omega)), if_neg (n 5 (by omega)),
    if_neg (n 1 (by omega)), if_neg (n 2 (by omega)), if_neg (n 4 (by omega)), if_neg (n 3 (by omega)),
    if_neg (n 0 (by omega)), if_neg (n 9 (by omega)), if_neg (n 8 (by omega))]

theorem aeadRegs_lo (sealing : Bool) (tab q mo nb f ob ib : BitVec 64) (si nl il : Nat) (R R' : RegFile)
    (i : BitVec 5) (h : i.toNat < 8 ∨ i = 30#5) :
    (aeadRegs sealing tab q mo nb f ob ib si nl il R).read i =
      (aeadRegs sealing tab q mo nb f ob ib si nl il R').read i := by
  rcases h with h | rfl
  · have e : i = BitVec.ofNat 5 i.toNat := by simp
    generalize i.toNat = n at e h
    subst e
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-- The slot table at `BP4`. -/
theorem bp4_tab (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) :
    (∀ b, (W b).mem.read64 slotsAddr = p.tab) ∧ (∀ b, (W b).mem.canRead slotsAddr 8 = true) ∧
    (∀ b, (W b).mem.read64 (p.tab + BitVec.ofNat 64 (16 * si)) = y.q) ∧
    (∀ b, RwN (W b).mem (p.tab + BitVec.ofNat 64 (16 * si)) 8) ∧
    Apart (p.tab + BitVec.ofNat 64 (16 * si)) 8 (fq p + 0x30#64) 8 ∧ si < 2 ^ 59 := by
  obtain ⟨y', hy', -, -, hq, hsi⟩ := sq_facts hz.hY
  rw [hy] at hy'; cases hy'
  obtain ⟨hin, -, hq48, -, -, e30⟩ := fq_scr hz
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, -, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  have hcap : p.cap ≠ 0 := by omega
  have htb := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  have ht48 := (hl.2 _ htb.1).1
  simp only at ht48
  have eA : ∀ j, j < 16 → p.tab + BitVec.ofNat 64 (16 * si) + BitVec.ofNat 64 j =
      p.tab + BitVec.ofNat 64 (16 * si + j) := fun j _ => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEL : ∀ j, j < 16 → InLive (p.L ++ A4 nb ab ib ob nl ad il mo ip)
      (p.tab + BitVec.ofNat 64 (16 * si) + BitVec.ofNat 64 j) := fun j hj => by
    rw [eA j hj]
    exact ⟨_, List.mem_append_left _ htb.1, inRange_off _ _ _ (by omega) (by simp only; omega)⟩
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b i hi => (bp4_live hz hW b (hEL i (by omega))).1,
    fun i hi => ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ← (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.1]
    exact readLe_congr fun i hi => b_glob hz (hW.ba.r b) _ (kept_in _ _ (by decide) _
      (inRange_off _ _ _ hi (by decide)))
  · exact canRead_rw fun i hi => (hW.ba.xi.envok b).2.1 _ (wimg_slots i (by omega))
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, b_ent hz (hW.ba.r b), hq]
  · have hx := hEL i (by omega)
    have hno := (bp4_live hz hW false hx).2.1
    have hnc : ¬ InRange (fq p + 0x30#64) 8 (p.tab + BitVec.ofNat 64 (16 * si) + BitVec.ofNat 64 i) :=
      fun h => hno (b_scr hz (hW.ba.r false) _ (hin _ (by unfold InRange at h ⊢; omega))).2.2
    rw [eA i (by omega)] at hnc ⊢
    have et : (p.tab + BitVec.ofNat 64 (16 * si + i)).toNat = p.tab.toNat + (16 * si + i) :=
      toNat_add_ofNat _ _ (by omega)
    unfold InRange at hnc
    unfold Off
    rw [et, e30] at hnc
    rw [BitVec.toNat_sub, et, e30]
    omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call phase `b_aead` (`b_aead_pf`)

`0x1002d14` to `0x1002d7c`: `aead_pre` (arguments, `bl`), `xcallOut` on `CtxOk.seal_` / `open_`
(precondition `aead_apiPre` + `aead_ctx`, low inputs `low_aead`), the return (`APost`, `ap_xi`,
`ap_bp5`), and after `seal` the `b 0x1002d7c` at `0x1002d50`. `b_aead_pf` has exactly the type of
`SealBBlue.b_aead`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem b_aead_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {W : Bool → State} (hW : BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W)
    (h : ∀ (N : Live) (Q2 : List (BitVec 32)) (r : BitVec 64) (V : Bool → State),
      BP5 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 r V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨y, hy, hzy, -, -, -⟩ := sq_facts hz.hY
  obtain ⟨-, -, hq48, hqal, -, -⟩ := fq_scr hz
  obtain ⟨htab, htabr, hent, hentr, hentA, hsi⟩ := bp4_tab hz hW hy
  refine aead_pre (S := S3 p nb ab ib nl ad il)
    (fun i hi => by simp [S3, S2, S1, addMem, drvSec, hi]) htl hW.ba.xi
    (fun b => (hW.ba.pc b).trans (by decide)) sealing (fun b => (hW.ba.r b).sp) hqal
    (fun b => (hW.rc b).x21) (fun b => (hW.rc b).x26) hsi (fun b => (hW.rc b).x28)
    (fun b => (hW.rc b).x29) hW.x19 hW.x20 hW.x27 hW.x22 hW.x24 hW.x25 htab htabr hent hentr hentA
    (fun b => (hW.ba.r b).smo) hW.nbm (bp4_fr hz hW) ?_
  intro T0 hX0 hT0
  have hapi : ∀ b, ApiPre H E env (aPP p si nl ad il mo ip y nb ab ib ob)
      (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) (T0 b) ∧
      ObjOk (aPP p si nl ad il mo ip y nb ab ib ob) := fun b => by
    rw [hT0 b]; exact aead_apiPre hz hW hy b _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have hctx := fun b => aead_ctx hz hW hy b
    (aeadRegs sealing p.tab y.q (BitVec.ofNat 64 mo) nb (fq p) ob ib si nl il (W b).regs)
    (aeadTgt sealing)
  have hlow : LowEq (aPP p si nl ad il mo ip y nb ab ib ob).sec (T0 false) (T0 true) :=
    low_aead hX0 (by omega) (m := fun b => (W b).mem) (fun b => by rw [hT0 b])
      (fun i hi => by rw [hT0 false, hT0 true]; exact aeadRegs_lo _ _ _ _ _ _ _ _ _ _ _ _ _ i hi)
  have hal : ∀ b, (T0 b).sp.toNat % 16 = 0 := fun b => by
    rw [hT0 b]; show (W b).sp.toNat % 16 = 0; rw [(hW.ba.r b).sp]; exact hqal
  have h30 : ∀ b, (T0 b).regs.read 30#5 = aeadRet sealing := fun b => by
    rw [hT0 b]; exact rws _ _ _
  -- the return
  have mkA : ∀ (w : Live × List (BitVec 32)) (U : Bool → State), (∀ b, ImageLoaded (U b)) →
      LowEq (apiSecOut (aPP p si nl ad il mo ip y nb ab ib ob)
        (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) (fun _ => False) (T0 false)) (U false) (U true) →
      (∀ b, EnvKept (T0 b) (U b) ∧ (U b).dit = (T0 b).dit) →
      (∀ b, ApiPost H E env (aPP p si nl ad il mo ip y nb ab ib ob)
        (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) [] w (T0 b) (U b)) →
      (∀ b, CtxKept C env (aPP p si nl ad il mo ip y nb ab ib ob) (T0 b) (U b)) →
      (retInt (U false) ≠ 0#32 → ∀ b, readLe (U b).mem (fq p + 0x30#64) 8 ≤ mo) →
      APost H E C env p sealing si nl ad il mo ip y nb ab ib ob W T0 U w :=
    fun w U hil hlowU hek hap hck hol =>
      { mem := fun b => by rw [hT0 b]
        sp := fun b => by rw [hT0 b]
        os := fun b => by rw [hT0 b]
        tp := fun b => by rw [hT0 b]
        rg := fun b i h1 h2 => by rw [hT0 b]; exact aeadRegs_hi _ _ _ _ _ _ _ _ _ _ _ _ i h1 h2
        r30 := h30
        iL := hil
        low := hlowU
        ek := hek
        ap := hap
        ck := hck
        ol := hol }
  have hret : ∀ (U : Bool → State), LowEq (apiSecOut (aPP p si nl ad il mo ip y nb ab ib ob)
        (sealOpenShape (aPP p si nl ad il mo ip y nb ab ib ob)) (fun _ => False) (T0 false)) (U false) (U true) →
      ∀ b, retInt (U b) = retInt (U false) := fun U hlowU b => by
    cases b
    · rfl
    · show ((U true).regs.read 0#5).setWidth 32 = ((U false).regs.read 0#5).setWidth 32
      rw [hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, aPP, aeadPP, aeadSec])]
  cases sealing
  · -- open
    refine xcallOut (hz.hC.open_ env) (aPP p si nl ad il mo ip y nb ab ib ob) htl hX0
      (fun b => by rw [hT0 b]; rfl) hal (aeadRet false) h30 (by decide) (by decide)
      (fun b => ?_) hlow ?_
    · obtain ⟨c, hc, hv⟩ := hctx b
      rw [← hT0 b] at hc
      refine ⟨(hapi b).1, (hapi b).2, hzy, c, hc, ?_⟩
      rw [hT0 b]; exact hv rfl
    intro w U _ hil hlowU hpost
    have hA := mkA w U hil hlowU (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hpost b).2.2.1)
      (fun b => (hpost b).2.2.2.1) (fun h0 b => by
        have hr := (hpost b).2.2.2.2.2.1
        have hok : (aPP p si nl ad il mo ip y nb ab ib ob).ok = true := by
          cases e : (aPP p si nl ad il mo ip y nb ab ib ob).ok
          · exfalso; apply h0; rw [← hret U hlowU b, hr, e]; rfl
          · rfl
        exact ((hpost b).2.2.2.2.2.2 hok).1)
    have hXU := ap_xi hz hW hy hA hX0
    have hpcU : ∀ b, (U b).pc = 0x1002d7c#64 := fun b => by
      rw [(hpost b).2.2.1.1.1.2.1]; exact (h30 b).trans (by decide)
    have eU : ∀ b, U b = { U b with pc := 0x1002d7c#64 } := fun b => by rw [← hpcU b]
    exact treach_congr eU (h w.1 w.2 _ _ (ap_bp5 hz hW hy hA (xi_congr eU hXU)))
  · -- seal
    refine xcallOut (hz.hC.seal_ env) (aPP p si nl ad il mo ip y nb ab ib ob) htl hX0
      (fun b => by rw [hT0 b]; rfl) hal (aeadRet true) h30 (by decide) (by decide)
      (fun b => ?_) hlow ?_
    · obtain ⟨c, hc, -⟩ := hctx b
      rw [← hT0 b] at hc
      exact ⟨(hapi b).1, (hapi b).2, hzy, c, hc⟩
    intro w U _ hil hlowU hpost
    have hA := mkA w U hil hlowU (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hpost b).2.2.1)
      (fun b => (hpost b).2.2.2.1) (fun h0 b =>
        (hpost b).2.2.2.2.2 (by rw [hret U hlowU b]; exact h0))
    have hXU := ap_xi hz hW hy hA hX0
    have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x1d50) := fun b => by
      rw [(hpost b).2.2.1.1.1.2.1]; exact h30 b
    refine xstepR' htl 0x1d50 (.b 0x2c#64) (fun b => (U b).regs) 0x1002d7c#64 rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hXU hpcU
      (fun b => by
        rw [Q786.exec_b, hpcU b, show BitVec.ofNat 64 (0x1001000 + 0x1d50) + 0x2c#64 = 0x1002d7c#64 by decide])
      (fun i hi => hXU.low.1 i hi) ?_
    intro hXV
    exact h w.1 w.2 _ _ (ap_bp5 hz hW hy hA hXV)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): the body's state `BR` at `PAt` and under steps

`lf` (facts of the token's entry), `xi_Y` (`XI` at `PAt`), `br0` (`BR` at `PAt`: no blocks, no
input read), `br_step` (GENERIC: a step changing memory only in the scratch stack outside the
frame's cells other than `[fq+0x20, fq+0x28)`, or in the body's blocks off the queue's, keeping
permissions and the OS state except standard input's offset), `br_regs` (registers, `pc`, flags).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- Facts of the token's entry. -/
theorem lf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) :
    (∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, DrvScratch p a → env.others a ∧ ¬ InImage a) ∧
    (∀ x ∈ p.ctxs, ∀ a, CtxObj x.q a → InLive p.L a) ∧
    (∀ a, InLive p.O a → InLive p.L a) := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  exact ⟨fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩,
    fun a ha => ⟨(dReg a (Or.inr ha)).1, env.others_offImage a (dReg a (Or.inr ha)).1⟩,
    fun x hx a ha => (ctxObj_live hz.hH (tokEntry_drvMem hz.he false) hx ha).1,
    fun a ⟨e, he, ha⟩ => ⟨e, dB.2.2.1 e he, ha⟩⟩

/-- `XI` at the parsed token. -/
theorem xi_Y (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) : XI (drvSec p false) Y := by
  obtain ⟨g, il', _, en, _, _, _, _, low⟩ := hz.hY.w
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il', en, ⟨l1, l2, l3, l4, l5, l6, l7, by rw [hz.hY.sp, hz.hY.sp],
    by rw [hz.hY.pc, hz.hY.pc], l10, l11, l12, l13, l14, l15⟩⟩

/-- `BR` at the parsed token. -/
theorem br0 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (b : Bool) :
    BR H E C env p si mo ip (s b) (Y b) [] p.O p.Q p.b p.n p.t 0 (Y b) := by
  have hd := tokEntry_drvMem hz.he b
  have hw := hz.hY.w
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, dH, dE, dB, -, -, -, -, -, -, -, -, -, -, -, -, dIn, -, dReg, -⟩ := hd
  have hos : (Y b).os = (s b).os := hw.os b
  have hpv := hw.pv b
  have hfr := hw.fr b
  have htp : (Y b).tpidrEl0 = (s b).tpidrEl0 := hw.tp b
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) dH
  have hnot : ∀ a, ¬ env.others a → (Y b).mem.read8 a = (s b).mem.read8 a := fun a ha =>
    (hfr a (fun h => ha (by
      rcases h with h | h
      · exact (dReg a (Or.inr h)).1
      · exact (dReg a (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1))).2.2
  refine ⟨hz.hY.sp b, ?_, ?_, fun e he => by simp at he, memFrame_refl _ _, fun a _ => ⟨rfl, rfl⟩,
    ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun x _ c h => h, rfl, rfl, fun _ _ => rfl, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, hz.hY.sv b, hz.hY.smo b, hz.hY.ipf b⟩
  · rw [List.append_nil]
    exact hz.hH.frame env p.L p.R p.b p.n p.t (s b) (Y b) dH ⟨fun a => hpv a,
      fun a _ ho _ => hnot a ho, by rw [hos], by rw [hos],
      by show (Y b).os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
  · refine hz.hE.frame env p.O p.Q (s b) (Y b) dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hnot a ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact fun ho => env.others_offImage a ho (errStatic_image ha)
    · exact ((hl.2 e (dB.2.2.1 e he)).2 a ha).2.1
  · obtain ⟨e, h1, -, -, h4⟩ := dIn
    refine ⟨e, by rw [hos]; exact h1, ?_⟩
    rw [hos, h1, Nat.add_zero, ← h4]
  · rw [hos, Nat.add_zero]; exact hz.hsp b

/-- A byte of the frame other than the cell `[fq + 0x20, fq + 0x28)`. -/
theorem cell_in {f : BitVec 64} (hf : f.toNat + 0xa0 ≤ 2 ^ 48) (c i : Nat) (h1 : c + i < 0xa0)
    (h2 : c + i < 0x20 ∨ 0x28 ≤ c + i) :
    InRange f 0xa0 (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (f + 0x20#64) 8 (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  have e1 : (f + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = f.toNat + c + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have e2 : (f + 0x20#64).toNat = f.toNat + 0x20 := toNat_add_ofNat f 0x20 (by omega)
  unfold InRange; rw [e1, e2]; omega

/-- The frame's cells `Saved`, `mo` and `!ip` depend only on the frame's bytes other than
`[fq + 0x20, fq + 0x28)`. -/
theorem cells_congr {s0 : State} {m m' : Memory} (hf : (fq p).toNat + 0xa0 ≤ 2 ^ 48)
    (h : ∀ a, InRange (fq p) 0xa0 a → ¬ InRange (fq p + 0x20#64) 8 a → m'.read8 a = m.read8 a)
    (hsv : Saved p s0 m) :
    Saved p s0 m' ∧ m'.read64 (fq p + 0x28#64) = m.read64 (fq p + 0x28#64) ∧
      m'.read32 (fq p + 0x1c#64) = m.read32 (fq p + 0x1c#64) := by
  refine ⟨saved_congr (by omega) (fun a ha => ?_) hsv, ?_, ?_⟩
  · have e1 : (fq p + 0x40#64).toNat = (fq p).toNat + 0x40 := toNat_add_ofNat _ 0x40 (by omega)
    have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
    unfold SaveArea InRange at ha
    refine h a ?_ ?_ <;> unfold InRange <;> rw [e1] at ha <;> (try rw [e2]) <;> omega
  · rw [show fq p + 0x28#64 = fq p + BitVec.ofNat 64 0x28 from rfl]
    exact read64_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p + 0x20#64) 8 a)
      (fun a ha => h a ha.1 ha.2) _ (fun i hi => cell_in hf 0x28 i (by omega) (by omega))
  · rw [show fq p + 0x1c#64 = fq p + BitVec.ofNat 64 0x1c from rfl]
    exact read32_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p + 0x20#64) 8 a)
      (fun a ha => h a ha.1 ha.2) _ (fun i hi => cell_in hf 0x1c i (by omega) (by omega))

theorem inLive_r {L Lx : Live} {a : BitVec 64} (h : InLive Lx a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_right _ he, ha⟩

theorem inLive_l {L Lx : Live} {a : BitVec 64} (h : InLive L a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_left _ he, ha⟩

/-- GENERIC: `BR` survives a step changing memory only in `F` (the scratch stack outside the
frame's cells other than `[fq + 0x20, fq + 0x28)`, or the body's blocks off the queue's),
keeping permissions, `tpidr`, `sp` and the OS state except standard input's offset. -/
theorem br_step (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c c' : Nat} {w w' : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    {F : BitVec 64 → Prop}
    (hF : ∀ a, F a → (DrvScratch p a ∧ (¬ InRange (fq p) 0xa0 a ∨ InRange (fq p + 0x20#64) 8 a)) ∨
      (InLive Lx a ∧ ¬ InLive O' a))
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hsp : w'.sp = w.sp)
    (hos : w'.os.brk = w.os.brk ∧ w'.os.brkStart = w.os.brkStart ∧
      w'.os.physMemAvail = w.os.physMemAvail ∧ w'.os.sigActions = w.os.sigActions ∧
      w'.os.sigAltStack = w.os.sigAltStack ∧ w'.os.sigMask = w.os.sigMask ∧
      w'.os.sigPending = w.os.sigPending)
    (hfs : w'.os.fs.stdin = w.os.fs.stdin ∧ w'.os.fs.entries = w.os.fs.entries ∧
      ∀ fd, fd ≠ 0#64 → w'.os.fs.fds fd = w.os.fs.fds fd)
    (hfd0 : ∃ e, (Y b).os.fs.fds 0#64 = some e ∧
      w'.os.fs.fds 0#64 = some { e with offset := p.pos + c' })
    (hcle : p.pos + c' ≤ (Y b).os.fs.stdin.length) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c' w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lf hz
  obtain ⟨-, -, hq48, -, hfin, -⟩ := fq_facts hz.he
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hLo' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a := fun a ⟨e, he, ha⟩ =>
    ((hl.2 e he).2 a ha).2.1
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h.1).2
    · exact (hLx a h.1).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  have hcell : ∀ a, InRange (fq p) 0xa0 a → ¬ InRange (fq p + 0x20#64) 8 a →
      w'.mem.read8 a = w.mem.read8 a := by
    intro a h1 h2; refine hkeep a fun ha => ?_
    rcases hF a ha with h | h
    · rcases h.2 with h3 | h3
      · exact h3 h1
      · exact h2 h3
    · exact (hLx a h.1).1 (hSc a (hfin a h1)).1
  obtain ⟨c1, c2, c3⟩ := cells_congr hq48 hcell hr.sv
  refine ⟨hsp.trans hr.sp, ?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, hfs.1.trans hr.stdin, hfs.2.1.trans hr.entries,
    fun fd h => (hfs.2.2 fd h).trans (hr.fds fd h), hfd0, hcle,
    ⟨hos.2.1.trans hr.osk.1, hos.2.2.2.1.trans hr.osk.2.1, hos.2.2.2.2.1.trans hr.osk.2.2.1,
      hos.2.2.2.2.2.1.trans hr.osk.2.2.2.1, hos.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩, c1,
    c2.trans hr.smo, c3.trans hr.ipf⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      hos.1, hos.2.1, hos.2.2.1, htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h.1).1
    · exact hL (inLive_r h.1)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact hLo' a (hO' a ha) (hSc a h.1).1
      · exact h.2 ha
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inl ⟨(hLx a h.1).2.2, (hLx a h.1).1, (hLx a h.1).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h.1).1
    · exact (hLx a h.1).2.2 (hCx x hx a ha)

/-- `BR` survives a change of registers, `pc` and flags. -/
theorem br_regs (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) (ps : PState) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c { w with regs := R, pc := pc', pstate := ps } :=
  br_step hz hr hO' (F := fun _ => False) (fun _ h => h.elim) (memFrame_refl _ _)
    (fun _ => ⟨rfl, rfl⟩) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
    hr.fd0 hr.cle

/-- `BR` survives a change of registers and `pc`. -/
theorem br_regs' (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c { w with regs := R, pc := pc' } :=
  br_regs hz hr hO' R pc' w.pstate

/-- The queue's blocks at the parsed token lie in `p.L`. -/
theorem hO0 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (Lx : Live) :
    ∀ a, InLive p.O a → InLive (p.L ++ Lx) a := fun a h => inLive_l ((lf hz).2.2.2 a h)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_exit2_pf`, `exit(2)` from `0x1002dec`

```
1dec mov w0, #2
1df0 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem exit_errS {a : BitVec 64} (h : ExitBytes a) : ¬ ErrStatic a := by
  simp only [ExitBytes, ExitStatics, ErrStatic, InRange, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, bsslThreadLocalAddr,
    muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat, BitVec.toNat_add] at *
  omega

/-- `EnvKept` from the token's entry to a body state. -/
theorem ek_s (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) : EnvKept (s b) w := by
  have hw := hz.hY.w
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : EnvKept (s b) (Y b) := ⟨hw.tp b, fun a _ => hw.pv b a, fun a ha => by
    refine (hw.fr b a fun h => ?_).2.2
    have hi := frozen_image ha
    rcases h with h | h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi
    · exact env.others_offImage a (hreg a (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1 hi⟩
  exact envKept_trans e1 hr.ek

/-- **`b_exit2`**: `exit(2)` from `0x1002dec` (short standard input). -/
theorem b_exit2_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false) M) 0x1002dec#64 Lx O' Q' bb nn tt c W) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hex := (ChachaPolyCt.startOk_and_exitOk_v2 k hz.hk).2
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  obtain ⟨-, hSc, -, -⟩ := lf hz
  have hX := hW.xi
  have pW : ∀ i : BitVec 5, ¬ (addMem (drvSec p false) M).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- mov w0, #2
  let R5 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((2#16 : BitVec 16).zeroExtend 64)
  have pR5 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (2#16 : BitVec 16).zeroExtend 64)
    (fun _ => rfl)
  refine xstepR' htl 0x1dec (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R5 0x1002df0#64 rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1dec (by decide) (by decide)) hX
    (fun b => hW.pc b) (fun b => by rw [exec_movz32 _ _ _ rfl, hW.pc b]; rfl) pR5 ?_
  intro hX5
  -- bl exit
  let R6 : Bool → RegFile := fun b => (R5 b).write 30#5 0x1002df4#64
  have pR6 := pubw (R := R5) pR5 30#5 (fun _ => 0x1002df4#64) (fun _ => rfl)
  refine xstepR' htl 0x1df0 (.bl 0x83c8#64) R6 exitAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (nl_29 0x1df0 (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1002df0#64 : BitVec 64) + 4#64 = 0x1002df4#64 by decide,
        show (0x1002df0#64 : BitVec 64) + 0x83c8#64 = exitAddr by decide]) pR6 ?_
  intro hX6
  let Sr := addMem (drvSec p false) M
  let pp : PlainArgs Unit := { sec := { Sr with regs := fun i => Sr.regs i ∧ ¬ i = 0#5 }, stackLo := p.stackLo, arg := () }
  have hlowY := lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; rfl) hX6.low
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.r b).sp
  refine xcall hex pp htl hX6 (fun _ => rfl) (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hqal)
    0x1002df4#64 (fun _ => rfl) (by decide) (by decide) (fun b => ?_) hlowY ?_
  · have hr := hW.r b
    have hd := tokEntry_drvMem hz.he b
    have hdx := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfr := (bfr hz hr).1
    have hfp : ∀ a, ExitBytes a → ¬ (slot p a ∨ BFp env p (sq p si) a) := by
      intro a ha h
      obtain ⟨hi, hhs, her⟩ := exitBytes_facts ha
      have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLo := (lf hz).1
      rcases h with h | h | h | h | h | h | h | h
      · exact env.others_offImage a (hreg a (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1 hi
      · exact h.2.2 hi
      · exact hhs h
      · exact (hSc a h).2 hi
      · exact her h
      · exact exit_errS ha h
      · exact (hLo a ((lf hz).2.2.2 a h)).2 hi
      · exact (hLo a (sq_live hz b a h).1).2 hi
    have hek : EnvKept (s b) (W b) := ek_s hz hr
    have hev : ExitView (W b) := exitView_frame hdx hek hfr hfp
    refine ⟨hev, fun a ha hs => ?_, fun h => h.2 rfl, ?_⟩
    · obtain ⟨hi, -, -⟩ := exitBytes_facts ha
      rcases hs with (⟨x, hx, hq⟩ | h) | h
      · exact ((lf hz).1 a ((lf hz).2.2.1 x hx a hq)).2 hi
      · exact (hSc a h).2 hi
      · exact hM a h hi
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + exitStackNeed ≤ (W b).sp.toNat
        rw [hspW b]; simp only [exitStackNeed, ctxStackNeed] at hlo ⊢; omega
      · show (W b).sp.toNat ≤ 2 ^ 48; rw [hspW b]; omega
      · have ha' : stackBelow p.stackLo (fq p) a := by
          have : (R6 b) = (R6 b) := rfl
          simpa [hspW b] using ha
        exact ⟨(b_scr hz hr a (hbel a ha')).1, (b_scr hz hr a (hbel a ha')).2.1⟩
  · intro U _ hil hlowU hpost
    have hterm : ∀ b, Terminated (U b) := fun b => Or.inl ⟨_, (hpost b).2.2⟩
    have hnr : ∀ b, (U b).status ≠ .Running := fun b hr => by
      rcases hterm b with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
    refine TReach.done (fun b => Or.inr (hterm b)) ⟨hil false, hil true, p, ?_,
      fun hr => absurd hr (hnr false), fun hr => absurd hr (hnr true), fun b hr => absurd hr (hnr b)⟩
    unfold drvSecOut
    rw [if_neg (hnr false)]
    refine lowEq_mono ?_ hlowU
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact ⟨h, by simp⟩
    · rcases hi with h | h
      · exact h
      · exact h


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `BR` across `OPENSSL_malloc` (`br_mal`) and standard input

`br_mal` (GENERIC): `BR` at the `bl OPENSSL_malloc` and `MalPost` give `BR` at the return with the
block `blk u m` appended to `Lx` and its credits spent. `br_stdin`: standard input at `p.pos + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem errS_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

/-- What an allocator call from a body state (`sp = fq p`) leaves alone. -/
theorem hcfp_not (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {L : Live} {w : State}
    (hsp : w.sp = fq p) (hL : ∀ a, InLive L a → ¬ env.others a ∧ ¬ InImage a) :
    (∀ a, InLive L a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) ∧
    (∀ a, InRange (fq p) 0xa0 a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) ∧
    (∀ a, ErrStatic a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) := by
  obtain ⟨hin, hbel, -, -, -, -⟩ := fq_scr hz
  obtain ⟨-, hSc, -, -⟩ := lf hz
  refine ⟨fun a ha h => ?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · rcases h with h | h | h | h | h
    · exact h.1 ha
    · exact (hL a ha).2 (heapStatic_image h)
    · rw [hsp] at h; exact (hL a ha).1 (hSc a (hbel a h)).1
    · exact (hL a ha).2 (errno_image h)
    · exact h
  · have hs := hSc a (hin a ha)
    rcases h with h | h | h | h | h
    · exact h.2.1 hs.1
    · exact hs.2 (heapStatic_image h)
    · rw [hsp] at h; unfold stackBelow at h; unfold InRange at ha; omega
    · exact hs.2 (errno_image h)
    · exact h
  · have hi := errStatic_image ha
    rcases h with h | h | h | h | h
    · exact h.2.2 hi
    · exact (errS_facts ha).1 h
    · rw [hsp] at h; exact (hSc a (hbel a h)).2 hi
    · exact (errS_facts ha).2 h
    · exact h

/-- GENERIC: `BR` across `OPENSSL_malloc(max m 1)`. -/
theorem br_mal (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m obl : Nat} {w v : State} {u : BitVec 64}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hp : MalPost H env (p.L ++ Lx) p.R bb nn tt p.stackLo (max m 1) obl w u v) :
    BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) O' Q'
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lf hz
  obtain ⟨-, -, hq48, -, hfin, -⟩ := fq_facts hz.he
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, n2, n3⟩ := hcfp_not hz hr.sp hL'
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.mf a ha
  have hfs : v.os.fs = w.os.fs := hp.os.2.1
  obtain ⟨c1, c2, c3⟩ := cells_congr hq48 (fun a h1 _ => (hkp a (n2 a h1)).2.2) hr.sv
  refine ⟨hp.sp.trans hr.sp, ?_, ?_, ?_, ?_, ?_, envKept_trans hr.ek hp.ek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.os.1.trans hr.osk.1, hp.os.2.2.2.1.trans hr.osk.2.1,
      hp.os.2.2.2.2.1.trans hr.osk.2.2.1, hp.os.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.os.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩, c1, c2.trans hr.smo, c3.trans hr.ipf⟩
  · rw [← List.append_assoc]; exact hp.inv
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hp.ek.1⟩
    rcases ha with ha | ha
    · exact hkp a (n3 a ha)
    · exact hkp a (n1 a (hO' a ha))
  · intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · rw [List.mem_singleton] at he; subst he
      obtain ⟨-, h1, h2, h3⟩ := hp.fresh.2.2.2.2 a ha
      exact ⟨fun h => h1 (inLive_l h), h2, h3⟩
  · refine memFrame_mono (memFrame_trans hr.mf hp.mf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · rw [hr.sp] at h; exact Or.inr (Or.inr (Or.inl ((fq_scr hz).2.1 a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.pk a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.ek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.pk a (Or.inr (inLive_l ha))
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha => hkp a (n1 a (inLive_l (hCx x hx a ha)))

/-- Standard input at a body state, `c` bytes on. -/
theorem br_stdin (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) : StdinAt w (p.pos + c) := by
  obtain ⟨e, h1, h2⟩ := hr.fd0
  obtain ⟨e', h1', h2', h3', -⟩ := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hz.hY.w.os b, h1'] at h1
  cases h1
  exact ⟨_, h2, h2', h3', rfl⟩

theorem readBytes_len (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): GENERIC inlined `secret` block on `BAt` (`bsec`)

`bsec`: from `BAt` at `bl OPENSSL_malloc` (offset `obl`, `x0 = max m 1`) to the read loop's exit
`o + 0x28` with `n ≤ m` bytes of standard input read into the new block `blk u m`:
`mal_call`, `br_mal`, the caller's glue `hglue` (from the call's return `U` to the loop head `U'`,
keeping `BR`), then `rd_loop` with the invariant `BR` (input `c + d`), the bytes read, the
registers and memory of `U'` outside the buffer and the scratch stack. A short read goes to
`b_exit2_pf`. The caller's continuation (given inside `hglue`, so it may mention `U'`) gets
`BAt` at `o + 0x28` with the bytes secret and `RdDone` (registers, cursor, memory, bytes).
REUSABLE by any inlined `secret` of `do_seal_open` (nonce, ad, in).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- What the read loop leaves at its exit `V`, relative to its head `U'`. -/
def RdDone (p : DrvArgs) (s : Bool → State) (rC rR : BitVec 5) (u : BitVec 64) (n c : Nat)
    (U' V : Bool → State) : Prop :=
  ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR →
      (V b).regs.read i = (U' b).regs.read i) ∧
    (V b).regs.read rC = u + BitVec.ofNat 64 n ∧
    (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (fq p) a → (V b).mem.read8 a = (U' b).mem.read8 a) ∧
    readBytes (V b).mem u n = seg p (s b) c n

/-- What `OPENSSL_malloc(max m 1)` called from `W` leaves at its return `U`. -/
def MalDone (p : DrvArgs) (Lx : Live) (obl m : Nat) (u : BitVec 64) (W U : Bool → State) : Prop :=
  ∀ b, (U b).pc = pcO (obl + 4) ∧ (U b).regs.read 0#5 = u ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) ∧
    (∀ a, (InLive Lx a ∨ InRange (fq p) 0xa0 a) → (U b).mem.read8 a = (W b).mem.read8 a) ∧
    readLe (U b).mem (u - 8#64) 8 = max m 1 ∧ u - 8#64 ≠ 0#64

theorem u_bnd {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64)
    (hu : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) : 8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧
      (u - 8#64).toNat = u.toNat - 8 := by
  have h8 := u_ge8 hne hu
  have e : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h8, ?_, e⟩
  rw [e] at hu; omega

/-- **GENERIC inlined `secret`** on `BAt`. -/
theorem bsec (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx : Live} (hML : ∀ a, M a → InLive Lx a)
    {obl : Nat} {offm : BitVec 64} (hm : MalCode obl offm)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : RLCode o rC rR offbl offE)
    (hE : BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE = 0x1002dec#64)
    {bb nn tt c m n : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false) M) (pcO obl) Lx p.O p.Q bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1)) (hnm : n ≤ m)
    (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (hglue : ∀ (u : BitVec 64) (U : Bool → State), XI (addMem (drvSec p false) M) U → u ≠ 0#64 →
      (∀ b, BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U b)) →
      MalDone p Lx obl m u W U →
      (∀ U' : Bool → State, XI (addMem (drvSec p false) M) U' →
        (∀ b, BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U' b) ∧ (U' b).pc = pcO o ∧
          (U' b).regs.read rC = u ∧ (U' b).regs.read rR = BitVec.ofNat 64 n) →
        (∀ V : Bool → State,
          BAt H E C env p si mo ip s Y (addMem (drvSec p false) (fun a => M a ∨ InRange u n a))
            (pcO (o + 0x28)) (Lx ++ [blk u m]) p.O p.Q (bb - mallocPhysCost (max m 1 + 8))
            (nn - mapCountCost (max m 1 + 8)) (tt - mapByteCost (max m 1 + 8)) (c + n) V →
          RdDone p s rC rR u n c U' V →
          TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) →
        TReach k (fun b => TokStop (s b)) U' (Q810D.TokGoalX H E C env p s)) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  obtain ⟨hLo, hSc, hCx, hOL⟩ := lf hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hlo' : p.stackLo.toNat + osslStackNeed ≤ (fq p).toNat := by
    simp only [osslStackNeed, heapStackNeed, ctxStackNeed] at hlo ⊢; omega
  refine mal_call hz.hH hz.hO htl hcl hm hW.xi (fun b => hW.pc b) (fun b => (hW.r b).sp) hqal hlo'
    (by omega) h0 (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => b_scr hz (hW.r b) a (hbel a ha)) (fun a ha => Or.inl (Or.inr (hbel a ha)))
    (fun b => b_hooks hz (hW.r b)) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · exact hM a h hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  obtain ⟨hu8, hun, hue⟩ := u_bnd hfr.1 hfr.2.2.2.1
  have hU : ∀ b, BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    br_mal hz (hW.r b) (hO0 hz Lx) (hpost b)
  refine hglue u U hXU hu0 hU (fun b => ?_) ?_
  · have hr := hW.r b
    have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
    have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
      ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
    obtain ⟨n1, n2, -⟩ := hcfp_not hz hr.sp hL'
    refine ⟨(hpost b).pc, (hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => ?_,
      (hpost b).pre, hfr.1⟩
    rcases ha with ha | ha
    · exact ((hpost b).mf a (n1 a (inLive_r ha))).2.2
    · exact ((hpost b).mf a (n2 a ha)).2.2
  intro U' hXU' hU' hDone
  -- the block's facts
  have hblk : ∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a := fun a ha => by
    unfold blk InRange at *; simp only at *; rw [hue]; omega
  have hbm : blk u m ∈ Lx ++ [blk u m] := List.mem_append_right _ (List.mem_singleton_self _)
  -- the loop's invariant
  let S := addMem (drvSec p false) M
  let J : Nat → Bool → State → Prop := fun d b w =>
    BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) (c + d) w ∧
    readBytes w.mem u d = seg p (s b) c d ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → w.regs.read i = (U' b).regs.read i) ∧
    (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (fq p) a → w.mem.read8 a = (U' b).mem.read8 a)
  have hblkF : ∀ b (w : State) d, J d b w → ∀ a, InRange u m a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun b w d hJ a ha => by
    have hl := hz.hH.live env _ _ _ _ _ w hJ.1.inv
    have h1 := (hl.2 _ (List.mem_append_right _ hbm)).2 a (hblk a ha)
    have h2 := hJ.1.lx _ hbm a (hblk a ha)
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1⟩
  have hsub : ∀ d r a, d + r ≤ m → InRange (u + BitVec.ofNat 64 d) r a → InRange u m a := by
    intro d r a h ha
    unfold InRange at *
    rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  refine rd_loop hio htl hcl hc (u := u) (sp0 := fq p) (lo := p.stackLo) (n := n) (off := p.pos + c)
    (J := J) hqal (by simp only [ctxStackNeed] at hlo; omega) (by omega)
    (fun a ha => Or.inl (Or.inr (hbel a ha))) (by omega) ?_ ?_ ?_ ?_ ?_ 0 U' (Nat.zero_le _)
    (xi_mono hXU' ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩)
    ⟨fun b => (hU' b).2.1, fun b => (hU' b).1.sp, fun b => by rw [(hU' b).2.2.1, BitVec.add_zero],
      fun b => by rw [(hU' b).2.2.2, Nat.sub_zero], fun b => ⟨(hU' b).1, by simp [readBytes, seg],
        fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · -- registers
    intro d b w R' pc' ps hJ hR
    exact ⟨br_regs hz hJ.1 (hO0 hz _) R' pc' ps, hJ.2.1, fun i h1 h2 h3 h4 => (hR i h1 h2 h3 h4).trans
      (hJ.2.2.1 i h1 h2 h3 h4), hJ.2.2.2⟩
  · -- `read`'s preconditions
    intro d b w hJ hd
    refine ⟨by rw [Nat.add_assoc]; exact br_stdin hz hJ.1, fun a ha => ?_, fun a ha => ?_⟩
    · exact ⟨(b_scr hz hJ.1 a (hbel a ha)).1, (b_scr hz hJ.1 a (hbel a ha)).2.1⟩
    · have hm' := hsub d (n - d) a (by omega) ha
      obtain ⟨f1, f2, f3, -⟩ := hblkF b w d hJ a hm'
      exact ⟨f1, f3, fun hs => f2 (hSc a (hbel a hs)).1⟩
  · -- `read`'s effect
    intro d r b w v hJ hd hr hR
    obtain ⟨hr0, hbytes, hregs, hmem⟩ := hJ
    obtain ⟨e, he, hvos⟩ := hR.os
    have hlen : r ≤ w.os.fs.stdin.length - (p.pos + c + d) := by
      have := congrArg List.length hR.bytes
      rw [readBytes_len, List.length_take, List.length_drop] at this; omega
    have hwin : w.os.fs.stdin = (s b).os.fs.stdin := by rw [hr0.stdin, hz.hY.w.os b]
    have hYin : (Y b).os.fs.stdin = (s b).os.fs.stdin := by rw [hz.hY.w.os b]
    have hF : ∀ a, (InRange (u + BitVec.ofNat 64 d) r a ∨ stackBelow p.stackLo (fq p) a) →
        (DrvScratch p a ∧ (¬ InRange (fq p) 0xa0 a ∨ InRange (fq p + 0x20#64) 8 a)) ∨
        (InLive (Lx ++ [blk u m]) a ∧ ¬ InLive p.O a) := by
      intro a ha
      rcases ha with ha | ha
      · right
        have hm' := hsub d r a (by omega) ha
        exact ⟨⟨_, hbm, hblk a hm'⟩, fun h => (hblkF b w d ⟨hr0, hbytes, hregs, hmem⟩ a hm').2.2.2
          (hOL a h)⟩
      · left
        exact ⟨hbel a ha, Or.inl fun h => by unfold stackBelow at ha; unfold InRange at h; omega⟩
    have hkeep : ∀ a, ¬ InRange (u + BitVec.ofNat 64 d) r a → ¬ stackBelow p.stackLo (fq p) a →
        v.mem.read8 a = w.mem.read8 a := fun a h1 h2 =>
      (hR.mf a (by rintro (h | h); exact h1 h; exact h2 h)).2.2
    obtain ⟨e0, he0, hw0⟩ := hr0.fd0
    rw [hw0] at he; cases he
    refine ⟨br_step hz hr0 (hO0 hz _) hF hR.mf (fun a => hR.pk a trivial) hR.ek.1
      (by rw [hR.sp, hr0.sp]) (by rw [hvos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hvos]; exact ⟨rfl, rfl, fun fd hfd => by simp [FsState.setFd, hfd]⟩)
      ⟨e0, he0, by rw [hvos]; simp [FsState.setFd]; omega⟩
      (by rw [hYin]; rw [hwin] at hlen; have := hr0.cle; rw [hYin] at this; omega), ?_,
      fun i h1 h2 h3 h4 => ((hR.keep i h1 h2).trans (hregs i h1 h2 h3 h4)), fun a h1 h2 => ?_⟩
    · show readBytes v.mem u (d + r) = seg p (s b) c (d + r)
      rw [readBytes_split, seg, take_drop_split, ← seg, ← hbytes, hR.bytes, hwin, Nat.add_assoc]
      congr 1
      refine readBytes_congr fun j hj => hkeep _ (fun h => ?_) (fun h => ?_)
      · unfold InRange at h
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
      · have hm' : InRange u m (u + BitVec.ofNat 64 j) := by
          unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
        exact (hblkF b w d ⟨hr0, hbytes, hregs, hmem⟩ _ hm').2.1 (hSc _ (hbel _ h)).1
    · refine (hkeep a (fun h => h1 ?_) h2).trans (hmem a h1 h2)
      have := hsub d r a (by omega) h
      unfold InRange at h ⊢; rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  · -- done
    intro V hXV hpc hsp hxc hJ
    refine hDone V ⟨xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩, hpc, fun b => (hJ b).1⟩ fun b =>
      ⟨(hJ b).2.2.1, hxc b, (hJ b).2.2.2, (hJ b).2.1⟩
  · -- short standard input: `exit(2)`
    intro d V hd hXV hpc hsp hJ _
    refine b_exit2_pf hz (M := fun a => M a ∨ InRange u d a) (fun a ha => ?_)
      ⟨xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩, fun b => by rw [hpc b, hE], fun b => (hJ b).1⟩
    rcases ha with h | h
    · exact hM a h
    · exact (hblkF false (V false) d (hJ false) a (by unfold InRange at h ⊢; omega)).2.2.1

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): helpers for the three `secret` blocks and the out block

`br_eq` (`BR` of a state with the same memory, OS, `tpidr`, `sp`), `br_st64` (a store into the
frame's cell `[fq + 0x20, fq + 0x28)`), `xLp` (a load of a value known in both runs into any
register), the credits (`costP_snoc`, `cred_k`), `blk_nf` (the body's blocks are off `others`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem br_eq (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hm : w'.mem = w.mem) (hos : w'.os = w.os) (htp : w'.tpidrEl0 = w.tpidrEl0) (hsp : w'.sp = w.sp) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w' :=
  br_step hz hr hO' (F := fun _ => False) (fun _ h => h.elim) (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ => by rw [hm]; exact ⟨rfl, rfl⟩) htp hsp (by rw [hos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [hos]; exact ⟨rfl, rfl, fun _ _ => rfl⟩) (by rw [hos]; exact hr.fd0) hr.cle

/-- The frame's cell `[fq + 0x20, fq + 0x28)` is scratch, read-write, off the image. -/
theorem cell20 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) :
    StoreOk w.mem (fq p + 0x20#64) 8 ∧
      ∀ a, InRange (fq p + 0x20#64) 8 a → DrvScratch p a ∧ InRange (fq p) 0xa0 a := by
  obtain ⟨hin, -, hq48, -, -, -⟩ := fq_scr hz
  have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
  have hI : ∀ a, InRange (fq p + 0x20#64) 8 a → InRange (fq p) 0xa0 a := fun a h => by
    unfold InRange at h ⊢; rw [e2] at h; omega
  have hc : ∀ i, i < 8 → InRange (fq p + 0x20#64) 8 (fq p + 0x20#64 + BitVec.ofNat 64 i) := fun i hi =>
    inRange_off _ _ _ hi (by rw [e2]; omega)
  refine ⟨storeOk_of_off (fun i hi => (b_scr hz hr _ (hin _ (hI _ (hc i hi)))).1)
    (fun i hi => (b_scr hz hr _ (hin _ (hI _ (hc i hi)))).2.1), fun a ha => ⟨hin a (hI a ha), hI a ha⟩⟩

/-- `BR` across a store into the frame's cell `[fq + 0x20, fq + 0x28)`. -/
theorem br_st64 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (v pc' : BitVec 64) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c
      { w with mem := w.mem.write64 (fq p + 0x20#64) v, pc := pc' } := by
  obtain ⟨hst, hcl⟩ := cell20 hz hr
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
  refine br_step hz hr hO' (F := fun a => InRange (fq p + 0x20#64) 8 a)
    (fun a ha => Or.inl ⟨(hcl a ha).1, Or.inr ha⟩) (fun a ha => ?_)
    (fun a => write64_pv v hst.1 a) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
    hr.fd0 hr.cle
  refine ⟨(write64_pv v hst.1 a).1, (write64_pv v hst.1 a).2, read8_write64_off _ _ _ _ (off_of_ne ?_)⟩
  intro i hi e
  apply ha
  rw [e]; exact inRange_off _ _ _ hi (by rw [e2]; omega)

variable {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A load of a value known in both runs into any register. -/
theorem xLp {S : Secrets} (htl : TokLike St)
    (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (h1 : 0x1950 ≤ o) (h2 : o + 4 ≤ 0x3000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : XI S (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine tstepLdr (pcO o) o w sz d addr ea (fun _ => v) hdec rfl (by omega) h4 hd hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact (nl_29 o h1 (by omega)).1)
      (by rw [hpc b]; exact (nl_29 o h1 (by omega)).2)) hal hea hr hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_regs' hX _ _ (pubw (R := fun b => (T b).regs) (fun i hi => hX.low.1 i hi) d
    (fun _ => v) (fun _ => rfl)))

/-! ## Credits -/

theorem costP_snoc (L : Live) (e : BitVec 64 × Nat) : costP (L ++ [e]) = costP L + mallocPhysCost e.2 := by
  simp [costP]
theorem costC_snoc (L : Live) (e : BitVec 64 × Nat) : costC (L ++ [e]) = costC L + mapCountCost e.2 := by
  simp [costC]
theorem costB_snoc (L : Live) (e : BitVec 64 × Nat) : costB (L ++ [e]) = costB L + mapByteCost e.2 := by
  simp [costB]

/-- The credits of the four blocks, one by one. -/
theorem cred_k (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) :
    errIfFirst p errFirstPhys + mallocPhysCost (max nl 1 + 8) + mallocPhysCost (max ad 1 + 8) +
      mallocPhysCost (max (rqIn il mo ip) 1 + 8) + (if ip then 0 else mallocPhysCost (max mo 1 + 8)) ≤ p.b ∧
    errIfFirst p errFirstCount + mapCountCost (max nl 1 + 8) + mapCountCost (max ad 1 + 8) +
      mapCountCost (max (rqIn il mo ip) 1 + 8) + (if ip then 0 else mapCountCost (max mo 1 + 8)) ≤ p.n ∧
    errIfFirst p errFirstBytes + mapByteCost (max nl 1 + 8) + mapByteCost (max ad 1 + 8) +
      mapByteCost (max (rqIn il mo ip) 1 + 8) + (if ip then 0 else mapByteCost (max mo 1 + 8)) ≤ p.t ∧
    max nl 1 + 8 ≤ p.R ∧ max ad 1 + 8 ≤ p.R ∧ max (rqIn il mo ip) 1 + 8 ≤ p.R ∧
    (ip = false → max mo 1 + 8 ≤ p.R) := by
  obtain ⟨c1, c2, c3, -, c5⟩ := cred hz 0#64 0#64 0#64 0#64
  have m1 := c5 (blk 0#64 nl) (by simp [A4, A3])
  have m2 := c5 (blk 0#64 ad) (by simp [A4, A3])
  have m3 := c5 (blk 0#64 (rqIn il mo ip)) (by simp [A4, A3])
  simp only [blk] at m1 m2 m3
  cases ip
  · have m4 := c5 (blk 0#64 mo) (by simp [A4, A3])
    simp only [blk] at m4
    simp [costP, costC, costB, A4, A3, blk] at c1 c2 c3
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by omega, by omega, by omega, m1, m2, m3, fun _ => m4⟩
  · simp [costP, costC, costB, A4, A3, blk] at c1 c2 c3
    simp only [if_true]
    exact ⟨by omega, by omega, by omega, m1, m2, m3, fun h => by cases h⟩

/-- A block of the body: off `others`, off the image, off `p.L`, read-write. -/
theorem blk_nf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ Lx) : e.1.toNat + e.2 ≤ 2 ^ 48 ∧ ∀ a, InRange e.1 e.2 a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ DrvScratch p a := by
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have h1 := hl.2 e (List.mem_append_right _ he)
  refine ⟨h1.1, fun a ha => ⟨(h1.2 a ha).1, (h1.2 a ha).2.1, (h1.2 a ha).2.2, (hr.lx e he a ha).1,
    fun hs => (h1.2 a ha).2.1 ((lf hz).2.1 a hs).1⟩⟩

/-- The user bytes and the size prefix of `blk u m` lie in the block. -/
theorem blk_parts {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48)
    (hne : u - 8#64 ≠ 0#64) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := u_bnd hne hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_nonce_pf`, the nonce block `0x1002c0c` to `0x1002c50`

```
1c0c cmp   x20, #1
1c10 csinc x0, x20, xzr, hi        ; max(nl, 1)
1c14 bl    OPENSSL_malloc
1c18 str   x0, [sp, #32]
1c1c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c20 ldr   x22, [sp, #32]
1c24 mov   x24, x20
1c28 … read loop (x22 cursor, x24 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem mcN : MalCode 0x1c14 0x350c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcN : RLCode 0x1c28 22#5 24#5 0xc150#64 0x1a0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem costP_A1 (nb : BitVec 64) (nl : Nat) : costP (A1 nb nl) = mallocPhysCost (max nl 1 + 8) := by
  simp [costP, A1, blk]
theorem costC_A1 (nb : BitVec 64) (nl : Nat) : costC (A1 nb nl) = mapCountCost (max nl 1 + 8) := by
  simp [costC, A1, blk]
theorem costB_A1 (nb : BitVec 64) (nl : Nat) : costB (A1 nb nl) = mapByteCost (max nl 1 + 8) := by
  simp [costB, A1, blk]

/-- `max n 1` by `cmp xn, #1; csinc x0, xn, xzr, hi`. -/
theorem csinc_max (n : Nat) (hn : n < 2 ^ 64) :
    (if ConditionHolds .HI (cmp64 (BitVec.ofNat 64 n) ((1#12 : BitVec 12).zeroExtend 64)) = true then
      BitVec.ofNat 64 n else 1#64) = BitVec.ofNat 64 (max n 1) := by
  rw [cond_hi']
  have e1 : ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 := by decide
  have e2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [e1, e2]
  by_cases h : 1 < n
  · simp only [h, decide_true, if_true]; rw [show max n 1 = n by omega]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rw [show max n 1 = 1 by omega]

/-- The frame's cell `[fq + 0x20, fq + 0x28)` and a body block are apart. -/
theorem cell_blk (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ Lx) (a : BitVec 64) (ha : InRange e.1 e.2 a) :
    ¬ InRange (fq p) 0xa0 a ∧ ¬ stackBelow p.stackLo (fq p) a := by
  obtain ⟨hin, hbel, -, -, -, -⟩ := fq_scr hz
  have h := ((blk_nf hz hr he).2 a ha).2.1
  exact ⟨fun h' => h ((lf hz).2.1 a (hin a h')).1, fun h' => h ((lf hz).2.1 a (hbel a h')).1⟩

/-- **`b_nonce`**: the nonce block, `0x1002c0c` to `0x1002c50`. -/
theorem b_nonce_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    (h : ∀ (nb : BitVec 64) (W : Bool → State),
      BAt H E C env p si mo ip s Y (S1 p nb nl) 0x1002c50#64 (A1 nb nl) p.O p.Q
        (p.b - costP (A1 nb nl)) (p.n - costC (A1 nb nl)) (p.t - costB (A1 nb nl)) nl W →
      (∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl)) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := xi_Y hz
  have hY := hz.hY
  have hnl : nl < 2 ^ 40 + 1 := by have := hY.bnd.1; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, cR1, -, -, -⟩ := cred_k hz
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  have hsa : ∀ (w : State), w.sp = fq p → w.spAligned = true := fun w hw => by
    show ((w.sp &&& 0b1111#64) == 0#64) = true
    rw [hw]; exact spAligned_of hqal
  -- cmp x20, #1
  refine xstepR htl 0x1c0c (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 1#12 false) (fun b => (Y b).regs)
    (fq p) (pcO 0x1c10) (fun _ => cmp64 (BitVec.ofNat 64 nl) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1c0c (by decide) (by decide)) hX0 (fun b => hY.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, hY.x20 b, hY.pc b, ← hY.sp b]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- csinc x0, x20, xzr, hi
  refine xstepR' htl 0x1c10 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 20#5) .xzr .HI)
    (fun b => (Y b).regs.write 0#5 (BitVec.ofNat 64 (max nl 1))) (pcO 0x1c14) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c10 (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      simp only [hY.x20 b, csinc_max nl (by omega)]
      rfl)
    (pubw (R := fun b => (Y b).regs) (fun i hi => hX0.low.1 i hi) 0#5 (fun _ => BitVec.ofNat 64 (max nl 1)) (fun _ => rfl)) ?_
  intro hX2
  -- the malloc and the read loop
  refine bsec hz (M := fun _ => False) (fun _ h => h.elim) (Lx := []) (fun _ h => h.elim) mcN rcN
    (by decide) (c := 0) (m := nl) (n := nl)
    ⟨xi_mono hX2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩,
      fun _ => rfl, fun b => br_eq hz (br0 hz b) (hO0 hz []) rfl rfl rfl (hY.sp b).symm⟩
    (fun b => rws _ _ _) (Nat.le_refl _) (by omega)
    ⟨by have := cP; omega, by have := cC; omega, by have := cB; omega, cR1⟩ ?_
  intro u U hXU hu0 hUbr hMD hK
  have hU20 : ∀ b, (U b).regs.read 20#5 = BitVec.ofNat 64 nl := fun b => by
    rw [(hMD b).2.2.1 20#5 (by decide) (by decide)]
    show ((Y b).regs.write 0#5 _).read 20#5 = _
    rw [rwn _ _ (by decide), hY.x20 b]
  -- str x0, [sp, #32]
  refine xS htl 0x1c18 (.gpr 0#5) (.Offset .sp 0x20#64) (fq p + 0x20#64) u rfl (by decide) (by decide)
    (by decide) hXU (fun b => (hMD b).1)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hUbr b).sp)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [(hUbr b).sp])
    (fun b => (cell20 hz (hUbr b)).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      exact (hMD b).2.1) ?_
  intro hX3
  -- cbz x0, 1e24 (not taken)
  refine xstepR' htl 0x1c1c (.cbz .W64 false (.gpr 0#5) 0x208#64)
    (fun b => (U b).regs) (pcO 0x1c20) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1c1c (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      simp only [(hMD b).2.1, hu0, ↓reduceIte]
      rfl)
    (fun i hi => hX3.low.1 i hi) ?_
  intro hX4
  -- ldr x22, [sp, #32]
  refine xLp htl 0x1c20 .W64 .X64 22#5 (.Offset .sp 0x20#64) (fq p + 0x20#64) u rfl (by decide)
    (by decide) (by decide) rfl hX4 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hUbr b).sp)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [(hUbr b).sp])
    (fun b => canRead_rw (rwN_write64 _ _ (cell20 hz (hUbr b)).1.1))
    (fun b => by simp only [ldVal, Mem.readSized]; exact read64_write64_same _ _ _) ?_
  intro hX5
  -- mov x24, x20
  refine xstepR' htl 0x1c24 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b => ((U b).regs.write 22#5 u).write 24#5 (BitVec.ofNat 64 nl)) (pcO 0x1c28) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c24 (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (20#5 : BitVec 5) ≠ 22#5 by decide), hU20 b]
      rfl)
    (pubw (R := fun b => (U b).regs.write 22#5 u)
      (pubw (R := fun b => (U b).regs) (fun i hi => hXU.low.1 i hi) 22#5 (fun _ => u) (fun _ => rfl))
      24#5 (fun _ => BitVec.ofNat 64 nl) (fun _ => rfl)) ?_
  intro hX6
  have hBR6 : ∀ b, BR H E C env p si mo ip (s b) (Y b) ([] ++ [blk u nl]) p.O p.Q
      (p.b - mallocPhysCost (max nl 1 + 8)) (p.n - mapCountCost (max nl 1 + 8))
      (p.t - mapByteCost (max nl 1 + 8)) 0
      { (U b) with regs := ((U b).regs.write 22#5 u).write 24#5 (BitVec.ofNat 64 nl), mem := (U b).mem.write64 (fq p + 0x20#64) u, pc := pcO 0x1c28 } := fun b =>
    br_eq hz (br_st64 hz (hUbr b) (hO0 hz _) u (pcO (0x1c18 + 4))) (hO0 hz _) rfl rfl rfl rfl
  refine treach_congr (U' := fun b => { (U b) with regs := ((U b).regs.write 22#5 u).write 24#5 (BitVec.ofNat 64 nl), mem := (U b).mem.write64 (fq p + 0x20#64) u, pc := pcO 0x1c28 })
    (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX6) (fun b => ⟨hBR6 b, rfl, by
      show (((U b).regs.write 22#5 u).write 24#5 _).read 22#5 = u
      rw [rwn _ _ (by decide), rws], rws _ _ _⟩) ?_
  -- after the loop
  intro V hV hRD
  have e0 : (0 : Nat) + nl = nl := Nat.zero_add nl
  rw [e0] at hV
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · exact Or.inl h
      · rcases h with h | h
        · exact h.elim
        · exact Or.inr h⟩, fun b => hV.pc b, fun b => by
      rw [costP_A1, costC_A1, costB_A1]; exact hV.r b⟩ fun b => ?_
  have hrV := hV.r b
  have hbm : blk u nl ∈ ([] ++ [blk u nl] : Live) := List.mem_singleton_self _
  obtain ⟨hb48, -⟩ := blk_nf hz hrV hbm
  -- registers
  have hreg : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 22#5 → i ≠ 24#5 →
      (V b).regs.read i = (Y b).regs.read i := fun i h1 h2 h3 h4 => by
    rw [(hRD b).1 i h1 h2 h3 h4]
    show (((U b).regs.write 22#5 u).write 24#5 _).read i = _
    rw [rwn _ _ h4, rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
    show ((Y b).regs.write 0#5 _).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h1)]
  have hfr := blk_parts (u := u) (m := nl) (by simpa [blk] using hb48) (hMD b).2.2.2.2.2
  -- memory outside the block and the scratch stack below the frame
  have hmemV : ∀ a, (¬ InRange u nl a ∧ ¬ stackBelow p.stackLo (fq p) a) →
      (V b).mem.read8 a = ((U b).mem.write64 (fq p + 0x20#64) u).read8 a :=
    fun a ha => (hRD b).2.2.1 a ha.1 ha.2
  refine ⟨⟨(hreg 21#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x21 b),
      (hreg 26#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x26 b),
      (hreg 28#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x28 b),
      (hreg 29#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x29 b)⟩,
    (hreg 19#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x19 b),
    (hreg 20#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x20 b),
    (hreg 27#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x27 b), ?_, ⟨?_, ?_⟩⟩
  · have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
    have hc : ∀ a, InRange (fq p + 0x20#64) 8 a →
        (V b).mem.read8 a = ((U b).mem.write64 (fq p + 0x20#64) u).read8 a := fun a ha => by
      have hF := ((cell20 hz hrV).2 a ha).2
      refine hmemV a ⟨fun h' => (cell_blk hz hrV hbm a (hfr.1 a h')).1 hF, fun h' => ?_⟩
      unfold InRange at hF; unfold stackBelow at h'; omega
    rw [read64_congr (P := fun a => InRange (fq p + 0x20#64) 8 a) hc _
      (fun i hi => inRange_off _ _ _ hi (by rw [e2]; omega)), read64_write64_same]
  · rw [← (hMD b).2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    rw [hmemV _ ⟨(hfr.2 j hj).2, (cell_blk hz hrV hbm _ (hfr.2 j hj).1).2⟩]
    refine read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_)
    have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
    have hcI : InRange (fq p + 0x20#64) 8 (u - 8#64 + BitVec.ofNat 64 j) := by
      rw [e]; exact inRange_off _ _ _ hi (by rw [e2]; omega)
    exact (cell_blk hz hrV hbm _ (hfr.2 j hj).1).1 ((cell20 hz hrV).2 _ hcI).2
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) 0 nl).length = nl := by rw [← hb, readBytes_len]
    rw [hl]; exact hb


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_ad_pf`, the additional data's block `0x1002c50` to `0x1002c94`

```
1c50 cmp   x27, #1
1c54 csinc x0, x27, xzr, hi        ; max(ad, 1)
1c58 bl    OPENSSL_malloc
1c5c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c60 mov   x22, x0
1c64 mov   x24, x0
1c68 mov   x25, x27
1c6c … read loop (x24 cursor, x25 left), short read -> b 1dec
```
Also GENERIC helpers for the later blocks: `blk_bnd0`, `blk_parts0` (no `u - 8 ≠ 0` needed),
`rb_congr`, `blkOk_congr`, `blk_apart`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem blk_bnd0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8 := by
  have hu8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with h | h
    · exfalso
      rw [BitVec.toNat_sub] at hb; simp only [BitVec.toNat_ofNat] at hb
      rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
    · exact h
  have hue : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hu8, ?_, hue⟩
  rw [hue] at hb; omega

theorem blk_parts0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega

theorem rb_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem seg_le (p : DrvArgs) (y : State) (off n : Nat) : (seg p y off n).length ≤ n := by
  unfold seg; rw [List.length_take]; exact Nat.min_le_left _ _

/-- `BlkOk` survives when the block's bytes are kept. -/
theorem blkOk_congr {w w' : State} {u : BitVec 64} {m : Nat} {bs : Bytes}
    (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hl : bs.length ≤ m)
    (h : ∀ a, InRange (blk u m).1 (blk u m).2 a → w'.mem.read8 a = w.mem.read8 a)
    (hk : BlkOk w u m bs) : BlkOk w' u m bs := by
  obtain ⟨hp1, hp2⟩ := blk_parts0 hb
  obtain ⟨-, hun, -⟩ := blk_bnd0 hb
  refine ⟨?_, ?_⟩
  · rw [← hk.pre]; exact readLe_congr fun j hj => h _ (hp2 j hj).1
  · rw [rb_congr (m := w.mem) fun j hj => h _ (hp1 _ (inRange_off _ _ _ (by omega) (by omega)))]
    exact hk.bytes

/-- Live blocks are apart: an earlier block of `Lx` and its last one. -/
theorem blk_apart (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {L1 : Live} {f : BitVec 64 × Nat} {O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}
    {w : State} (hr : BR H E C env p si mo ip (s b) (Y b) (L1 ++ [f]) O' Q' bb nn tt c w)
    {e : BitVec 64 × Nat} (he : e ∈ L1) (a : BitVec 64) (ha : InRange e.1 e.2 a) :
    ¬ InRange f.1 f.2 a := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  rw [List.pairwise_append, List.pairwise_append] at hl
  exact hl.2.1.2.2 e he f (List.mem_singleton_self _) a ha

theorem mcA : MalCode 0x1c58 0x34c8#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcA : RLCode 0x1c6c 24#5 25#5 0xc10c#64 0x15c#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **`b_ad`**: the additional data's block, `0x1002c50` to `0x1002c94`. -/
theorem b_ad_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb : BitVec 64}
    {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (S1 p nb nl) 0x1002c50#64 (A1 nb nl) p.O p.Q
        (p.b - costP (A1 nb nl)) (p.n - costC (A1 nb nl)) (p.t - costB (A1 nb nl)) nl W)
    (hr : ∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl))
    (h : ∀ (ab : BitVec 64) (W : Bool → State),
      BAt H E C env p si mo ip s Y (S2 p nb ab nl ad) 0x1002c94#64 (A2 nb ab nl ad) p.O p.Q
        (p.b - costP (A2 nb ab nl ad)) (p.n - costC (A2 nb ab nl ad)) (p.t - costB (A2 nb ab nl ad))
        (nl + ad) W →
      (∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).regs.read 22#5 = ab ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        BlkOk (W b) ab ad (seg p (s b) nl ad)) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have had : ad < 2 ^ 40 + 1 := by have := hY.bnd.2.1; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, -, cR2, -, -⟩ := cred_k hz
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.r b).sp
  have hnbB : ∀ a, InRange nb nl a → InRange (blk nb nl).1 (blk nb nl).2 a :=
    (blk_parts0 (by simpa [blk] using (blk_nf hz (hW.r false) (List.mem_singleton_self _)).1)).1
  -- cmp x27, #1
  refine xstepR htl 0x1c50 (.addSubImm .W64 .SUBS .xzr (.gpr 27#5) 1#12 false) (fun b => (W b).regs)
    (fq p) (pcO 0x1c54) (fun _ => cmp64 (BitVec.ofNat 64 ad) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1c50 (by decide) (by decide)) hX0 (fun b => hW.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, (hr b).2.2.2.1, hW.pc b, ← hspW b]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- csinc x0, x27, xzr, hi
  refine xstepR' htl 0x1c54 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 27#5) .xzr .HI)
    (fun b => (W b).regs.write 0#5 (BitVec.ofNat 64 (max ad 1))) (pcO 0x1c58) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c54 (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      simp only [(hr b).2.2.2.1, csinc_max ad (by omega)]
      rfl)
    (pubw (R := fun b => (W b).regs) (fun i hi => hX0.low.1 i hi) 0#5
      (fun _ => BitVec.ofNat 64 (max ad 1)) (fun _ => rfl)) ?_
  intro hX2
  -- the malloc and the read loop
  refine bsec hz (M := InRange nb nl) (fun a ha => ((blk_nf hz (hW.r false)
      (List.mem_singleton_self _)).2 a (hnbB a ha)).2.2.1) (Lx := A1 nb nl)
    (fun a ha => ⟨_, List.mem_singleton_self _, hnbB a ha⟩) mcA rcA
    (by decide) (c := nl) (m := ad) (n := ad)
    ⟨xi_mono hX2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ ha => ha⟩,
      fun _ => rfl, fun b => br_eq hz (hW.r b) (hO0 hz _) rfl rfl rfl (hspW b).symm⟩
    (fun b => rws _ _ _) (Nat.le_refl _) (by omega)
    ⟨by rw [costP_A1]; omega, by rw [costC_A1]; omega, by rw [costB_A1]; omega, cR2⟩ ?_
  intro u U hXU hu0 hUbr hMD hK
  have hU27 : ∀ b, (U b).regs.read 27#5 = BitVec.ofNat 64 ad := fun b => by
    rw [(hMD b).2.2.1 27#5 (by decide) (by decide)]
    show ((W b).regs.write 0#5 _).read 27#5 = _
    rw [rwn _ _ (by decide), (hr b).2.2.2.1]
  -- cbz x0, 1e24 (not taken)
  refine xstepR' htl 0x1c5c (.cbz .W64 false (.gpr 0#5) 0x1c8#64)
    (fun b => (U b).regs) (pcO 0x1c60) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1c5c (by decide) (by decide)) hXU (fun b => (hMD b).1)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      simp only [(hMD b).2.1, hu0, ↓reduceIte, (hMD b).1]
      rfl)
    (fun i hi => hXU.low.1 i hi) ?_
  intro hX3
  -- mov x22, x0
  refine xstepR' htl 0x1c60 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 22#5 u) (pcO 0x1c64) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c60 (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [(hMD b).2.1]
      rfl)
    (pubw (R := fun b => (U b).regs) (fun i hi => hXU.low.1 i hi) 22#5 (fun _ => u) (fun _ => rfl)) ?_
  intro hX4
  -- mov x24, x0
  refine xstepR' htl 0x1c64 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => ((U b).regs.write 22#5 u).write 24#5 u) (pcO 0x1c68) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c64 (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (0#5 : BitVec 5) ≠ 22#5 by decide), (hMD b).2.1]
      rfl)
    (pubw (R := fun b => (U b).regs.write 22#5 u)
      (pubw (R := fun b => (U b).regs) (fun i hi => hXU.low.1 i hi) 22#5 (fun _ => u) (fun _ => rfl))
      24#5 (fun _ => u) (fun _ => rfl)) ?_
  intro hX5
  -- mov x25, x27
  refine xstepR' htl 0x1c68 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 27#5) .LSL 0)
    (fun b => (((U b).regs.write 22#5 u).write 24#5 u).write 25#5 (BitVec.ofNat 64 ad)) (pcO 0x1c6c)
    rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1c68 (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (27#5 : BitVec 5) ≠ 24#5 by decide),
        rwn _ _ (show (27#5 : BitVec 5) ≠ 22#5 by decide), hU27 b]
      rfl)
    (pubw (R := fun b => ((U b).regs.write 22#5 u).write 24#5 u)
      (pubw (R := fun b => (U b).regs.write 22#5 u)
        (pubw (R := fun b => (U b).regs) (fun i hi => hXU.low.1 i hi) 22#5 (fun _ => u) (fun _ => rfl))
        24#5 (fun _ => u) (fun _ => rfl))
      25#5 (fun _ => BitVec.ofNat 64 ad) (fun _ => rfl)) ?_
  intro hX6
  refine treach_congr (U' := fun b => { (U b) with regs := (((U b).regs.write 22#5 u).write 24#5 u).write 25#5 (BitVec.ofNat 64 ad), pc := pcO 0x1c6c })
    (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX6) (fun b => ⟨br_eq hz (hUbr b) (hO0 hz _) rfl rfl rfl rfl, rfl, by
      show ((((U b).regs.write 22#5 u).write 24#5 u).write 25#5 _).read 24#5 = u
      rw [rwn _ _ (by decide), rws], rws _ _ _⟩) ?_
  -- after the loop
  intro V hV hRD
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1⟩, fun b => hV.pc b, fun b => ?_⟩ fun b => ?_
  · have := hV.r b
    rw [show A2 nb u nl ad = A1 nb nl ++ [blk u ad] from rfl, costP_snoc, costC_snoc, costB_snoc,
      ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]
    exact this
  have hrV := hV.r b
  have hbn : blk nb nl ∈ (A1 nb nl ++ [blk u ad] : Live) := by simp [A1]
  have hbu : blk u ad ∈ (A1 nb nl ++ [blk u ad] : Live) := by simp
  have hbn48 : (nb - 8#64).toNat + (max nl 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz hrV hbn).1
  have hbu48 : (u - 8#64).toNat + (max ad 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz hrV hbu).1
  have pu := blk_parts0 hbu48
  -- memory: V against U (outside the new buffer and below the frame), U against W (on A1, the frame)
  have hVU : ∀ a, ¬ InRange u ad a → ¬ stackBelow p.stackLo (fq p) a →
      (V b).mem.read8 a = (U b).mem.read8 a := fun a h1 h2 => (hRD b).2.2.1 a h1 h2
  have hVWn : ∀ a, InRange (blk nb nl).1 (blk nb nl).2 a → (V b).mem.read8 a = (W b).mem.read8 a :=
    fun a ha => (hVU a (fun h' => blk_apart hz hrV (List.mem_singleton_self _) a ha (pu.1 a h'))
      (cell_blk hz hrV hbn a ha).2).trans
      ((hMD b).2.2.2.1 a (Or.inl ⟨_, List.mem_singleton_self _, ha⟩))
  -- registers
  have hreg : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 22#5 → i ≠ 24#5 → i ≠ 25#5 →
      (V b).regs.read i = (W b).regs.read i := fun i h1 h2 h3 h4 h5 => by
    rw [(hRD b).1 i h1 h2 h4 h5]
    show ((((U b).regs.write 22#5 u).write 24#5 u).write 25#5 _).read i = _
    rw [rwn _ _ h5, rwn _ _ h4, rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
    show ((W b).regs.write 0#5 _).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h1)]
  have hr1 := (hr b).1
  refine ⟨⟨(hreg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x21,
      (hreg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x26,
      (hreg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x28,
      (hreg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x29⟩,
    (hreg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.1,
    (hreg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.2.1,
    (hreg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.2.2.1,
    ?_, ?_, blkOk_congr hbn48 (seg_le _ _ _ _) hVWn (hr b).2.2.2.2.2, ⟨?_, ?_⟩⟩
  · rw [(hRD b).1 22#5 (by decide) (by decide) (by decide) (by decide)]
    show ((((U b).regs.write 22#5 u).write 24#5 u).write 25#5 _).read 22#5 = u
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  · have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
    have hc : ∀ a, InRange (fq p + 0x20#64) 8 a → (V b).mem.read8 a = (W b).mem.read8 a := fun a ha => by
      have hF := ((cell20 hz hrV).2 a ha).2
      refine (hVU a (fun h' => (cell_blk hz hrV hbu a (pu.1 a h')).1 hF) fun h' => ?_).trans
        ((hMD b).2.2.2.1 a (Or.inr hF))
      unfold InRange at hF; unfold stackBelow at h'; omega
    rw [read64_congr (P := fun a => InRange (fq p + 0x20#64) 8 a) hc _
      (fun i hi => inRange_off _ _ _ hi (by rw [e2]; omega))]
    exact (hr b).2.2.2.2.1
  · rw [← (hMD b).2.2.2.2.1]
    exact readLe_congr fun j hj => hVU _ (pu.2 j hj).2 (cell_blk hz hrV hbu _ (pu.2 j hj).1).2
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) nl ad).length = ad := by rw [← hb, readBytes_len]
    rw [hl]; exact hb


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_in_pf`, the input's block `0x1002c94` to `0x1002cf0`

```
1c94 ldur  x9, [x29, #-24]         ; mo
1c98 ldr   w10, [sp, #28]          ; ip ? 0 : 1
1c9c cmp   x19, x9
1ca0 csel  x9, x19, x9, hi         ; max(il, mo)
1ca4 cmp   w10, #0
1ca8 csel  x8, x19, x9, ne         ; rqIn il mo ip
1cac cmp   x8, #1
1cb0 csinc x0, x8, xzr, hi         ; max(rq, 1)
1cb4 bl    OPENSSL_malloc
1cb8 cbz   x0, 1e24                ; exit(3): excluded
1cbc mov   x24, x0
1cc0 mov   x25, x0
1cc4 mov   x23, x19
1cc8 … read loop (x25 cursor, x23 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem mcI : MalCode 0x1cb4 0x346c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcI : RLCode 0x1cc8 25#5 23#5 0xc0b0#64 0x100#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- The frame's bytes are read-write at a body state. -/
theorem fq_rw (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) (o n : Nat) (h : o + n ≤ 0xa0) :
    RwN w.mem (fq p + BitVec.ofNat 64 o) n := by
  obtain ⟨hin, -, hq48, -, -, -⟩ := fq_scr hz
  intro i hi
  have e1 : (fq p + BitVec.ofNat 64 o).toNat = (fq p).toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (fq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (fq p).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  refine (b_scr hz hr _ (hin _ ?_)).1
  unfold InRange; rw [e2]; omega

theorem ld32ip {m : Memory} {a : BitVec 64} (ip : Bool) (h : m.read32 a = if ip then 0#32 else 1#32) :
    ldVal .W32 (m.readSized .W32 false a) = if ip then 0#64 else 1#64 := by
  have e : ldVal .W32 (m.readSized .W32 false a) = (m.read32 a).zeroExtend 64 := by
    simp [ldVal, Mem.readSized]
  rw [e, h]; cases ip <;> rfl

theorem ne_ip (ip : Bool) (x y : BitVec 64) :
    (if ConditionHolds .NE (AddWithCarry32 (((if ip then 0#64 else 1#64) : BitVec 64).setWidth 32)
      (~~~((0#12 : BitVec 12).setWidth 32)) true).2 = true then x else y) = if ip then y else x := by
  cases ip <;> rfl

theorem csel_max (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = true then
      BitVec.ofNat 64 x else BitVec.ofNat 64 y) = BitVec.ofNat 64 (max x y) := by
  rw [cond_hi']
  have e1 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have e2 : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
  rw [e1, e2]
  by_cases h : y < x
  · simp only [h, decide_true, if_true]; rw [show max x y = x by omega]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rw [show max x y = y by omega]

theorem rqIn_ofNat (il mo : Nat) (ip : Bool) :
    BitVec.ofNat 64 (rqIn il mo ip) = if ip then BitVec.ofNat 64 (max il mo) else BitVec.ofNat 64 il := by
  unfold rqIn; cases ip <;> rfl

theorem costP_A2 (nb ab : BitVec 64) (nl ad : Nat) :
    costP (A2 nb ab nl ad) = mallocPhysCost (max nl 1 + 8) + mallocPhysCost (max ad 1 + 8) := by
  simp [costP, A2, blk]
theorem costC_A2 (nb ab : BitVec 64) (nl ad : Nat) :
    costC (A2 nb ab nl ad) = mapCountCost (max nl 1 + 8) + mapCountCost (max ad 1 + 8) := by
  simp [costC, A2, blk]
theorem costB_A2 (nb ab : BitVec 64) (nl ad : Nat) :
    costB (A2 nb ab nl ad) = mapByteCost (max nl 1 + 8) + mapByteCost (max ad 1 + 8) := by
  simp [costB, A2, blk]

/-- **`b_in`**: the input's block, `0x1002c94` to `0x1002cf0`. -/
theorem b_in_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab : BitVec 64}
    {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (S2 p nb ab nl ad) 0x1002c94#64 (A2 nb ab nl ad) p.O p.Q
        (p.b - costP (A2 nb ab nl ad)) (p.n - costC (A2 nb ab nl ad)) (p.t - costB (A2 nb ab nl ad))
        (nl + ad) W)
    (hr : ∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).regs.read 22#5 = ab ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        BlkOk (W b) ab ad (seg p (s b) nl ad))
    (h : ∀ (ib : BitVec 64) (W : Bool → State),
      BAt H E C env p si mo ip s Y (S3 p nb ab ib nl ad il) 0x1002cf0#64
        (A3 nb ab ib nl ad il mo ip) p.O p.Q
        (p.b - costP (A3 nb ab ib nl ad il mo ip)) (p.n - costC (A3 nb ab ib nl ad il mo ip))
        (p.t - costB (A3 nb ab ib nl ad il mo ip)) (nl + ad + il) W →
      (∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).regs.read 22#5 = ab ∧ (W b).regs.read 24#5 = ib ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        BlkOk (W b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (W b) ib (rqIn il mo ip) (seg p (s b) (nl + ad) il)) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have hil : il < 2 ^ 40 + 1 := by have := hY.bnd.2.2.1; unfold maxLen at this; omega
  have hmo : mo < 2 ^ 40 + 1 := by have := hY.bnd.2.2.2; unfold maxLen at this; omega
  have hrq : rqIn il mo ip < 2 ^ 40 + 1 := by unfold rqIn; split <;> omega
  obtain ⟨cP, cC, cB, -, -, cR3, -⟩ := cred_k hz
  obtain ⟨-, -, hq48, hqal, -, -⟩ := fq_scr hz
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.r b).sp
  have hsa : ∀ (w : State), w.sp = fq p → w.spAligned = true := fun w hw => by
    show ((w.sp &&& 0b1111#64) == 0#64) = true
    rw [hw]; exact spAligned_of hqal
  have hA2n : blk nb nl ∈ A2 nb ab nl ad := by simp [A2]
  have hA2a : blk ab ad ∈ A2 nb ab nl ad := by simp [A2]
  have hnbB : ∀ a, InRange nb nl a → InRange (blk nb nl).1 (blk nb nl).2 a :=
    (blk_parts0 (by simpa [blk] using (blk_nf hz (hW.r false) hA2n).1)).1
  have habB : ∀ a, InRange ab ad a → InRange (blk ab ad).1 (blk ab ad).2 a :=
    (blk_parts0 (by simpa [blk] using (blk_nf hz (hW.r false) hA2a).1)).1
  -- ldur x9, [x29, #-24]
  refine xLp htl 0x1c94 .W64 .X64 9#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64)
    (fq p + 0x28#64) (BitVec.ofNat 64 mo) rfl (by decide) (by decide) (by decide) rfl hX0
    (fun b => hW.pc b)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [(hr b).1.x29, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (fq_rw hz (hW.r b) 0x28 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hW.r b).smo) ?_
  intro hX1
  -- ldr w10, [sp, #28]
  refine xLp htl 0x1c98 .W32 .W32 10#5 (.Offset .sp 0x1c#64) (fq p + 0x1c#64)
    (if ip then 0#64 else 1#64) rfl (by decide) (by decide) (by decide) rfl hX1 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hspW b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((W b).sp + _, _) = _
      rw [hspW b])
    (fun b => canRead_rw (fq_rw hz (hW.r b) 0x1c 4 (by omega)))
    (fun b => ld32ip ip (hW.r b).ipf) ?_
  intro hX2
  -- cmp x19, x9
  refine xstepR htl 0x1c9c (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 9#5) .LSL 0)
    (fun b => ((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64))
    (fq p) (pcO 0x1ca0) (fun _ => cmp64 (BitVec.ofNat 64 il) (BitVec.ofNat 64 mo)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1c9c (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (19#5 : BitVec 5) ≠ 10#5 by decide),
        rwn _ _ (show (19#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (9#5 : BitVec 5) ≠ 10#5 by decide),
        rws, (hr b).2.1, hspW b]
      rfl)
    (fun i hi => hX2.low.1 i hi) (fun _ => rfl) ?_
  intro hX3
  -- csel x9, x19, x9, hi
  refine xstepR' htl 0x1ca0 (.condSelect .W64 .CSEL (.gpr 9#5) (.gpr 19#5) (.gpr 9#5) .HI)
    (fun b => (((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64)).write
      9#5 (BitVec.ofNat 64 (max il mo))) (pcO 0x1ca4) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1ca0 (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl]
      simp only [rwn _ _ (show (19#5 : BitVec 5) ≠ 10#5 by decide),
        rwn _ _ (show (19#5 : BitVec 5) ≠ 9#5 by decide), rwn _ _ (show (9#5 : BitVec 5) ≠ 10#5 by decide),
        rws, (hr b).2.1, csel_max il mo (by omega) (by omega)]
      rfl)
    (pubw (R := fun b => ((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64))
      (fun i hi => hX3.low.1 i hi) 9#5 (fun _ => BitVec.ofNat 64 (max il mo)) (fun _ => rfl)) ?_
  intro hX4
  -- cmp w10, #0
  refine xstepR htl 0x1ca4 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0#12 false)
    (fun b => (((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64)).write
      9#5 (BitVec.ofNat 64 (max il mo)))
    (fq p) (pcO 0x1ca8) (fun _ => (AddWithCarry32 (((if ip then 0#64 else 1#64) : BitVec 64).setWidth 32)
      (~~~((0#12 : BitVec 12).setWidth 32)) true).2) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1ca4 (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_cmp32 _ _ _ rfl]
      simp only [rwn _ _ (show (10#5 : BitVec 5) ≠ 9#5 by decide), rws, hspW b]
      rfl)
    (fun i hi => hX4.low.1 i hi) (fun _ => rfl) ?_
  intro hX5
  -- csel x8, x19, x9, ne
  refine xstepR' htl 0x1ca8 (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 19#5) (.gpr 9#5) .NE)
    (fun b => ((((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64)).write
      9#5 (BitVec.ofNat 64 (max il mo))).write 8#5 (BitVec.ofNat 64 (rqIn il mo ip))) (pcO 0x1cac) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1ca8 (by decide) (by decide)) hX5
    (fun _ => rfl)
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl]
      simp only [rwn _ _ (show (19#5 : BitVec 5) ≠ 10#5 by decide),
        rwn _ _ (show (19#5 : BitVec 5) ≠ 9#5 by decide), rws, (hr b).2.1, ne_ip]
      rw [rqIn_ofNat]
      rfl)
    (pubw (R := fun b => (((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5
      (if ip then 0#64 else 1#64)).write 9#5 (BitVec.ofNat 64 (max il mo)))
      (fun i hi => hX5.low.1 i hi) 8#5 (fun _ => BitVec.ofNat 64 (rqIn il mo ip)) (fun _ => rfl)) ?_
  intro hX6
  -- cmp x8, #1
  refine xstepR htl 0x1cac (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false)
    (fun b => ((((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64)).write
      9#5 (BitVec.ofNat 64 (max il mo))).write 8#5 (BitVec.ofNat 64 (rqIn il mo ip)))
    (fq p) (pcO 0x1cb0)
    (fun _ => cmp64 (BitVec.ofNat 64 (rqIn il mo ip)) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1cac (by decide) (by decide)) hX6 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpi _ _ _ rfl]
      simp only [rws, hspW b]
      rfl)
    (fun i hi => hX6.low.1 i hi) (fun _ => rfl) ?_
  intro hX7
  -- csinc x0, x8, xzr, hi
  refine xstepR' htl 0x1cb0 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
    (fun b => (((((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5 (if ip then 0#64 else 1#64)).write
      9#5 (BitVec.ofNat 64 (max il mo))).write 8#5 (BitVec.ofNat 64 (rqIn il mo ip))).write 0#5
      (BitVec.ofNat 64 (max (rqIn il mo ip) 1))) (pcO 0x1cb4) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cb0 (by decide) (by decide)) hX7 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      simp only [rws, csinc_max (rqIn il mo ip) (by omega)]
      rfl)
    (pubw (R := fun b => ((((W b).regs.write 9#5 (BitVec.ofNat 64 mo)).write 10#5
      (if ip then 0#64 else 1#64)).write 9#5 (BitVec.ofNat 64 (max il mo))).write 8#5
      (BitVec.ofNat 64 (rqIn il mo ip)))
      (fun i hi => hX7.low.1 i hi) 0#5 (fun _ => BitVec.ofNat 64 (max (rqIn il mo ip) 1))
      (fun _ => rfl)) ?_
  intro hX8
  -- the malloc and the read loop
  refine bsec hz (M := fun a => InRange nb nl a ∨ InRange ab ad a) (fun a ha => by
      rcases ha with ha | ha
      · exact ((blk_nf hz (hW.r false) hA2n).2 a (hnbB a ha)).2.2.1
      · exact ((blk_nf hz (hW.r false) hA2a).2 a (habB a ha)).2.2.1) (Lx := A2 nb ab nl ad)
    (fun a ha => by
      rcases ha with ha | ha
      · exact ⟨_, hA2n, hnbB a ha⟩
      · exact ⟨_, hA2a, habB a ha⟩) mcI rcI
    (by decide) (c := nl + ad) (m := rqIn il mo ip) (n := il)
    ⟨xi_mono hX8 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ ha => by
        rcases ha with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)⟩,
      fun _ => rfl, fun b => br_eq hz (hW.r b) (hO0 hz _) rfl rfl rfl (hspW b).symm⟩
    (fun b => rws _ _ _) (by unfold rqIn; split <;> omega) (by omega)
    ⟨by rw [costP_A2]; omega, by rw [costC_A2]; omega, by rw [costB_A2]; omega, cR3⟩ ?_
  intro u U hXU hu0 hUbr hMD hK
  have hUW : ∀ b, ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 => by
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at h1
      have n8 : i ≠ 8#5 := fun e => by subst e; simp at h1
      have n9 : i ≠ 9#5 := fun e => by subst e; simp at h1
      have n10 : i ≠ 10#5 := fun e => by subst e; simp at h1
      rw [(hMD b).2.2.1 i h1 h2]
      simp only [rwn _ _ n0, rwn _ _ n8, rwn _ _ n9, rwn _ _ n10]
  -- cbz x0, 1e24 (not taken)
  refine xstepR' htl 0x1cb8 (.cbz .W64 false (.gpr 0#5) 0x16c#64)
    (fun b => (U b).regs) (pcO 0x1cbc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1cb8 (by decide) (by decide)) hXU (fun b => (hMD b).1)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      simp only [(hMD b).2.1, hu0, ↓reduceIte, (hMD b).1]
      rfl)
    (fun i hi => hXU.low.1 i hi) ?_
  intro hX9
  -- mov x24, x0
  refine xstepR' htl 0x1cbc (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 24#5 u) (pcO 0x1cc0) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cbc (by decide) (by decide)) hX9 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [(hMD b).2.1]
      rfl)
    (pubw (R := fun b => (U b).regs) (fun i hi => hX9.low.1 i hi) 24#5 (fun _ => u) (fun _ => rfl)) ?_
  intro hX10
  -- mov x25, x0
  refine xstepR' htl 0x1cc0 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => ((U b).regs.write 24#5 u).write 25#5 u) (pcO 0x1cc4) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cc0 (by decide) (by decide)) hX10 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (0#5 : BitVec 5) ≠ 24#5 by decide), (hMD b).2.1]
      rfl)
    (pubw (R := fun b => (U b).regs.write 24#5 u) (fun i hi => hX10.low.1 i hi) 25#5 (fun _ => u)
      (fun _ => rfl)) ?_
  intro hX11
  -- mov x23, x19
  refine xstepR' htl 0x1cc4 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 19#5) .LSL 0)
    (fun b => (((U b).regs.write 24#5 u).write 25#5 u).write 23#5 (BitVec.ofNat 64 il)) (pcO 0x1cc8)
    rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cc4 (by decide) (by decide)) hX11 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (19#5 : BitVec 5) ≠ 25#5 by decide),
        rwn _ _ (show (19#5 : BitVec 5) ≠ 24#5 by decide),
        hUW b 19#5 (by decide) (by decide), (hr b).2.1]
      rfl)
    (pubw (R := fun b => ((U b).regs.write 24#5 u).write 25#5 u) (fun i hi => hX11.low.1 i hi) 23#5
      (fun _ => BitVec.ofNat 64 il) (fun _ => rfl)) ?_
  intro hX12
  refine treach_congr (U' := fun b => { (U b) with regs := (((U b).regs.write 24#5 u).write 25#5 u).write 23#5 (BitVec.ofNat 64 il), pc := pcO 0x1cc8 })
    (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX12) (fun b => ⟨br_eq hz (hUbr b) (hO0 hz _) rfl rfl rfl rfl, rfl, by
      show ((((U b).regs.write 24#5 u).write 25#5 u).write 23#5 _).read 25#5 = u
      rw [rwn _ _ (by decide), rws], rws _ _ _⟩) ?_
  -- after the loop
  intro V hV hRD
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h1 | (h1 | h1) | h1
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1⟩, fun b => hV.pc b, fun b => ?_⟩ fun b => ?_
  · have := hV.r b
    rw [show A3 nb ab u nl ad il mo ip = A2 nb ab nl ad ++ [blk u (rqIn il mo ip)] from rfl, costP_snoc,
      costC_snoc, costB_snoc, ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]
    exact this
  have hrV := hV.r b
  have hbu : blk u (rqIn il mo ip) ∈ (A2 nb ab nl ad ++ [blk u (rqIn il mo ip)] : Live) := by simp
  have hbu48 : (u - 8#64).toNat + (max (rqIn il mo ip) 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz hrV hbu).1
  have pu := blk_parts0 hbu48
  have hilq : il ≤ rqIn il mo ip := by unfold rqIn; split <;> omega
  have hsub : ∀ a, InRange u il a → InRange u (rqIn il mo ip) a := fun a ha => by
    unfold InRange at *; omega
  have hVU : ∀ a, ¬ InRange u il a → ¬ stackBelow p.stackLo (fq p) a →
      (V b).mem.read8 a = (U b).mem.read8 a := fun a h1 h2 => (hRD b).2.2.1 a h1 h2
  have hVW : ∀ e ∈ A2 nb ab nl ad, ∀ a, InRange e.1 e.2 a → (V b).mem.read8 a = (W b).mem.read8 a :=
    fun e he a ha => (hVU a (fun h' => blk_apart hz hrV he a ha (pu.1 a (hsub a h')))
      (cell_blk hz hrV (List.mem_append_left _ he) a ha).2).trans
      ((hMD b).2.2.2.1 a (Or.inl ⟨e, he, ha⟩))
  have hbn48 : (nb - 8#64).toNat + (max nl 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz hrV (List.mem_append_left _ hA2n)).1
  have hba48 : (ab - 8#64).toNat + (max ad 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz hrV (List.mem_append_left _ hA2a)).1
  -- registers
  have hreg : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
      (V b).regs.read i = (W b).regs.read i := fun i h1 h2 h3 h4 h5 => by
    rw [(hRD b).1 i h1 h2 h5 h3]
    show ((((U b).regs.write 24#5 u).write 25#5 u).write 23#5 _).read i = _
    rw [rwn _ _ h3, rwn _ _ h5, rwn _ _ h4, hUW b i h1 h2]
  have hr1 := (hr b).1
  refine ⟨⟨(hreg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x21,
      (hreg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x26,
      (hreg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x28,
      (hreg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr1.x29⟩,
    (hreg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.1,
    (hreg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.2.1,
    (hreg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.2.2.1,
    (hreg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hr b).2.2.2.2.1,
    ?_, ?_, blkOk_congr hbn48 (seg_le _ _ _ _) (hVW _ hA2n) (hr b).2.2.2.2.2.2.1,
    blkOk_congr hba48 (seg_le _ _ _ _) (hVW _ hA2a) (hr b).2.2.2.2.2.2.2, ⟨?_, ?_⟩⟩
  · rw [(hRD b).1 24#5 (by decide) (by decide) (by decide) (by decide)]
    show ((((U b).regs.write 24#5 u).write 25#5 u).write 23#5 _).read 24#5 = u
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  · have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
    have hc : ∀ a, InRange (fq p + 0x20#64) 8 a → (V b).mem.read8 a = (W b).mem.read8 a := fun a ha => by
      have hF := ((cell20 hz hrV).2 a ha).2
      refine (hVU a (fun h' => (cell_blk hz hrV hbu a (pu.1 a (hsub a h'))).1 hF) fun h' => ?_).trans
        ((hMD b).2.2.2.1 a (Or.inr hF))
      unfold InRange at hF; unfold stackBelow at h'; omega
    rw [read64_congr (P := fun a => InRange (fq p + 0x20#64) 8 a) hc _
      (fun i hi => inRange_off _ _ _ hi (by rw [e2]; omega))]
    exact (hr b).2.2.2.2.2.1
  · rw [← (hMD b).2.2.2.2.1]
    exact readLe_congr fun j hj => hVU _ (fun h' => (pu.2 j hj).2 (hsub _ h'))
      (cell_blk hz hrV hbu _ (pu.2 j hj).1).2
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) (nl + ad) il).length = il := by rw [← hb, readBytes_len]
    rw [hl]; exact hb


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_outb_pf`, the out buffer `0x1002cf0` to `0x1002d14`

```
1cf0 ldr   w8, [sp, #28]           ; ip ? 0 : 1
1cf4 mov   x25, x24                ; in place: ob = ib
1cf8 cbz   w8, 1d14
1cfc ldur  x8, [x29, #-24]         ; mo
1d00 cmp   x8, #1
1d04 csinc x0, x8, xzr, hi         ; max(mo, 1)
1d08 bl    OPENSSL_malloc
1d0c mov   x25, x0
1d10 cbz   x0, 1e24                ; exit(3): excluded
1d14 …
```
GENERIC `bmal`: `OPENSSL_malloc(max m 1)` alone from a body state (the first half of `bsec`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- **GENERIC** `OPENSSL_malloc(max m 1)` from a body state. -/
theorem bmal (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx : Live} (hML : ∀ a, M a → InLive Lx a)
    {obl : Nat} {offm : BitVec 64} (hm : MalCode obl offm)
    {bb nn tt c m : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false) M) (pcO obl) Lx p.O p.Q bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1))
    (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (hglue : ∀ (u : BitVec 64) (U : Bool → State), XI (addMem (drvSec p false) M) U → u ≠ 0#64 →
      (∀ b, BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U b)) →
      MalDone p Lx obl m u W U →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  obtain ⟨hLo, hSc, hCx, hOL⟩ := lf hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hlo' : p.stackLo.toNat + osslStackNeed ≤ (fq p).toNat := by
    simp only [osslStackNeed, heapStackNeed, ctxStackNeed] at hlo ⊢; omega
  refine mal_call hz.hH hz.hO htl hcl hm hW.xi (fun b => hW.pc b) (fun b => (hW.r b).sp) hqal hlo'
    (by omega) h0 (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => b_scr hz (hW.r b) a (hbel a ha)) (fun a ha => Or.inl (Or.inr (hbel a ha)))
    (fun b => b_hooks hz (hW.r b)) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · exact hM a h hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  have hU : ∀ b, BR H E C env p si mo ip (s b) (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    br_mal hz (hW.r b) (hO0 hz Lx) (hpost b)
  refine hglue u U hXU hu0 hU (fun b => ?_)
  have hr := hW.r b
  have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
  have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, n2, -⟩ := hcfp_not hz hr.sp hL'
  refine ⟨(hpost b).pc, (hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => ?_,
    (hpost b).pre, hfr.1⟩
  rcases ha with ha | ha
  · exact ((hpost b).mf a (n1 a (inLive_r ha))).2.2
  · exact ((hpost b).mf a (n2 a ha)).2.2

theorem blkOk_mem {w w' : State} {u : BitVec 64} {m : Nat} {bs : Bytes}
    (hk : BlkOk w u m bs) (h : w'.mem = w.mem) : BlkOk w' u m bs :=
  ⟨by rw [h]; exact hk.pre, by rw [h]; exact hk.bytes⟩

theorem mcO : MalCode 0x1d08 0x3418#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem cbz32_v (s : State) (v : Bool) (h : s.regs.read 8#5 = if v then 0#64 else 1#64) :
    (s.readReg .W32 (.gpr 8#5) == 0#64) = v := by
  cases v <;> simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h]

theorem costP_A3 (nb ab ib : BitVec 64) (nl ad il mo : Nat) (ip : Bool) :
    costP (A3 nb ab ib nl ad il mo ip) = mallocPhysCost (max nl 1 + 8) + mallocPhysCost (max ad 1 + 8) +
      mallocPhysCost (max (rqIn il mo ip) 1 + 8) := by
  simp [costP, A3, blk, Nat.add_assoc]
theorem costC_A3 (nb ab ib : BitVec 64) (nl ad il mo : Nat) (ip : Bool) :
    costC (A3 nb ab ib nl ad il mo ip) = mapCountCost (max nl 1 + 8) + mapCountCost (max ad 1 + 8) +
      mapCountCost (max (rqIn il mo ip) 1 + 8) := by
  simp [costC, A3, blk, Nat.add_assoc]
theorem costB_A3 (nb ab ib : BitVec 64) (nl ad il mo : Nat) (ip : Bool) :
    costB (A3 nb ab ib nl ad il mo ip) = mapByteCost (max nl 1 + 8) + mapByteCost (max ad 1 + 8) +
      mapByteCost (max (rqIn il mo ip) 1 + 8) := by
  simp [costB, A3, blk, Nat.add_assoc]

/-- **`b_outb`**: `xalloc(mo)` unless in place, `0x1002cf0` to `0x1002d14`. -/
theorem b_outb_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib : BitVec 64}
    {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (S3 p nb ab ib nl ad il) 0x1002cf0#64
        (A3 nb ab ib nl ad il mo ip) p.O p.Q
        (p.b - costP (A3 nb ab ib nl ad il mo ip)) (p.n - costC (A3 nb ab ib nl ad il mo ip))
        (p.t - costB (A3 nb ab ib nl ad il mo ip)) (nl + ad + il) W)
    (hr : ∀ b, RgC p si sealing (W b) ∧ (W b).regs.read 19#5 = BitVec.ofNat 64 il ∧
        (W b).regs.read 20#5 = BitVec.ofNat 64 nl ∧ (W b).regs.read 27#5 = BitVec.ofNat 64 ad ∧
        (W b).regs.read 22#5 = ab ∧ (W b).regs.read 24#5 = ib ∧
        (W b).mem.read64 (fq p + 0x20#64) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        BlkOk (W b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (W b) ib (rqIn il mo ip) (seg p (s b) (nl + ad) il))
    (h : ∀ (ob : BitVec 64) (W : Bool → State), BP4 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob W →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have hmo : mo < 2 ^ 40 + 1 := by have := hY.bnd.2.2.2; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, -, -, -, cR4⟩ := cred_k hz
  obtain ⟨-, -, hq48, hqal, -, -⟩ := fq_scr hz
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.r b).sp
  have hsa : ∀ (w : State), w.sp = fq p → w.spAligned = true := fun w hw => by
    show ((w.sp &&& 0b1111#64) == 0#64) = true
    rw [hw]; exact spAligned_of hqal
  -- ldr w8, [sp, #28]
  refine xLp htl 0x1cf0 .W32 .W32 8#5 (.Offset .sp 0x1c#64) (fq p + 0x1c#64)
    (if ip then 0#64 else 1#64) rfl (by decide) (by decide) (by decide) rfl hX0 (fun b => hW.pc b)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hspW b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((W b).sp + _, _) = _
      rw [hspW b])
    (fun b => canRead_rw (fq_rw hz (hW.r b) 0x1c 4 (by omega)))
    (fun b => ld32ip ip (hW.r b).ipf) ?_
  intro hX1
  -- mov x25, x24
  refine xstepR' htl 0x1cf4 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b => ((W b).regs.write 8#5 (if ip then 0#64 else 1#64)).write 25#5 ib) (pcO 0x1cf8) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cf4 (by decide) (by decide)) hX1
    (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (24#5 : BitVec 5) ≠ 8#5 by decide), (hr b).2.2.2.2.2.1]
      rfl)
    (pubw (R := fun b => (W b).regs.write 8#5 (if ip then 0#64 else 1#64))
      (fun i hi => hX1.low.1 i hi) 25#5 (fun _ => ib) (fun _ => rfl)) ?_
  intro hX2
  -- registers 19..29 other than x25 as at W
  have hreg2 : ∀ b, ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 25#5 →
      (((W b).regs.write 8#5 (if ip then 0#64 else 1#64)).write 25#5 ib).read i = (W b).regs.read i :=
    fun b i h1 _ h3 => by rw [rwn _ _ h3, rwn _ _ (fun e => by subst e; simp at h1)]
  cases ip
  · -- not in place: cbz w8 not taken
    rw [if_neg (show ¬ (false = true) by decide)] at cP cC cB
    refine xstepR' htl 0x1cf8 (.cbz .W32 false (.gpr 8#5) 0x1c#64)
      (fun b => ((W b).regs.write 8#5 (if false then 0#64 else 1#64)).write 25#5 ib) (pcO 0x1cfc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cf8 (by decide) (by decide)) hX2
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ false (by
          show (((W b).regs.write 8#5 (if false then 0#64 else 1#64)).write 25#5 ib).read 8#5 = _
          rw [rwn _ _ (by decide), rws])]
        rfl)
      (fun i hi => hX2.low.1 i hi) ?_
    intro hX3
    -- ldur x8, [x29, #-24]
    refine xLp htl 0x1cfc .W64 .X64 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64)
      (fq p + 0x28#64) (BitVec.ofNat 64 mo) rfl (by decide) (by decide) (by decide) rfl hX3
      (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        rw [rwn _ _ (show (29#5 : BitVec 5) ≠ 25#5 by decide), rwn _ _ (show (29#5 : BitVec 5) ≠ 8#5 by decide),
          (hr b).1.x29, BitVec.add_assoc]; rfl)
      (fun b => canRead_rw (fq_rw hz (hW.r b) 0x28 8 (by omega)))
      (fun b => by simp only [ldVal, Mem.readSized]; exact (hW.r b).smo) ?_
    intro hX4
    -- cmp x8, #1
    refine xstepR htl 0x1d00 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false)
      (fun b => (((W b).regs.write 8#5 (if false then 0#64 else 1#64)).write 25#5 ib).write 8#5
        (BitVec.ofNat 64 mo))
      (fq p) (pcO 0x1d04) (fun _ => cmp64 (BitVec.ofNat 64 mo) ((1#12 : BitVec 12).zeroExtend 64)) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nl_29 0x1d00 (by decide) (by decide)) hX4 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpi _ _ _ rfl]
        simp only [rws, hspW b]
        rfl)
      (fun i hi => hX4.low.1 i hi) (fun _ => rfl) ?_
    intro hX5
    -- csinc x0, x8, xzr, hi
    refine xstepR' htl 0x1d04 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
      (fun b => ((((W b).regs.write 8#5 (if false then 0#64 else 1#64)).write 25#5 ib).write 8#5
        (BitVec.ofNat 64 mo)).write 0#5 (BitVec.ofNat 64 (max mo 1))) (pcO 0x1d08) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1d04 (by decide) (by decide)) hX5 (fun _ => rfl)
      (fun b => by
        rw [exec_csincz _ _ _ _ rfl rfl]
        simp only [rws, csinc_max mo (by omega)]
        rfl)
      (pubw (R := fun b => (((W b).regs.write 8#5 (if false then 0#64 else 1#64)).write 25#5 ib).write 8#5
        (BitVec.ofNat 64 mo)) (fun i hi => hX5.low.1 i hi) 0#5 (fun _ => BitVec.ofNat 64 (max mo 1))
        (fun _ => rfl)) ?_
    intro hX6
    have hA3 : ∀ e ∈ A3 nb ab ib nl ad il mo false, ∀ a, InRange e.1 e.2 a → ¬ InImage a :=
      fun e he a ha => ((blk_nf hz (hW.r false) he).2 a ha).2.2.1
    have hA3n : blk nb nl ∈ A3 nb ab ib nl ad il mo false := by simp [A3]
    have hA3a : blk ab ad ∈ A3 nb ab ib nl ad il mo false := by simp [A3]
    have hA3i : blk ib (rqIn il mo false) ∈ A3 nb ab ib nl ad il mo false := by simp [A3]
    have hpB : ∀ {e : BitVec 64 × Nat} {x : BitVec 64} {n : Nat}, e = blk x n →
        e ∈ A3 nb ab ib nl ad il mo false → ∀ a, InRange x n a → InRange e.1 e.2 a := by
      intro e x n he hm a ha
      subst he
      exact (blk_parts0 (by simpa [blk] using (blk_nf hz (hW.r false) hm).1)).1 a ha
    have hMi : ∀ a, InRange ib il a → InRange (blk ib (rqIn il mo false)).1 (blk ib (rqIn il mo false)).2 a :=
      hpB rfl hA3i
    -- the malloc
    refine bmal hz (M := fun a => (InRange nb nl a ∨ InRange ab ad a) ∨ InRange ib il a) (fun a ha => by
        rcases ha with (ha | ha) | ha
        · exact hA3 _ hA3n a (hpB rfl hA3n a ha)
        · exact hA3 _ hA3a a (hpB rfl hA3a a ha)
        · exact hA3 _ hA3i a (hMi a ha)) (Lx := A3 nb ab ib nl ad il mo false)
      (fun a ha => by
        rcases ha with (ha | ha) | ha
        · exact ⟨_, hA3n, hpB rfl hA3n a ha⟩
        · exact ⟨_, hA3a, hpB rfl hA3a a ha⟩
        · exact ⟨_, hA3i, hMi a ha⟩) mcO (c := nl + ad + il) (m := mo)
      ⟨xi_mono hX6 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ ha => by
          rcases ha with ((h1 | h1) | h1) | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h1))
          · exact Or.inr (Or.inr h1)⟩,
        fun _ => rfl, fun b => br_eq hz (hW.r b) (hO0 hz _) rfl rfl rfl (hspW b).symm⟩
      (fun b => rws _ _ _) (by omega)
      ⟨by rw [costP_A3]; omega, by rw [costC_A3]; omega, by rw [costB_A3]; omega, cR4 rfl⟩ ?_
    intro u U hXU hu0 hUbr hMD
    -- mov x25, x0
    refine xstepR' htl 0x1d0c (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
      (fun b => (U b).regs.write 25#5 u) (pcO 0x1d10) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1d0c (by decide) (by decide)) hXU
      (fun b => (hMD b).1)
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, (hMD b).2.1, (hMD b).1]
        rfl)
      (pubw (R := fun b => (U b).regs) (fun i hi => hXU.low.1 i hi) 25#5 (fun _ => u) (fun _ => rfl)) ?_
    intro hX7
    -- cbz x0, 1e24 (not taken)
    refine xstepR' htl 0x1d10 (.cbz .W64 false (.gpr 0#5) 0x114#64)
      (fun b => (U b).regs.write 25#5 u) (pcO 0x1d14) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (nl_29 0x1d10 (by decide) (by decide)) hX7 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl]
        simp only [rwn _ _ (show (0#5 : BitVec 5) ≠ 25#5 by decide), (hMD b).2.1, hu0, ↓reduceIte]
        rfl)
      (fun i hi => hX7.low.1 i hi) ?_
    intro hX8
    refine treach_congr (U' := fun b => { (U b) with regs := (U b).regs.write 25#5 u, pc := pcO 0x1d14 })
      (fun b => rfl) ?_
    have hX8' := xi_congr (U := fun b => { (U b) with regs := (U b).regs.write 25#5 u, pc := pcO 0x1d14 })
      (fun b => rfl) hX8
    -- registers 19..29 other than x25 as at W
    have hregU : ∀ b, ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 25#5 →
        ((U b).regs.write 25#5 u).read i = (W b).regs.read i := fun b i h1 h2 h3 => by
      rw [rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
      show (((((W b).regs.write 8#5 _).write 25#5 ib).write 8#5 _).write 0#5 _).read i = _
      rw [rwn _ _ (fun e => by subst e; simp at h1), rwn _ _ (fun e => by subst e; simp at h1),
        hreg2 b i h1 h2 h3]
    have hkeep : ∀ b, ∀ e ∈ A3 nb ab ib nl ad il mo false, ∀ a, InRange e.1 e.2 a →
        (U b).mem.read8 a = (W b).mem.read8 a := fun b e he a ha =>
      (hMD b).2.2.2.1 a (Or.inl ⟨e, he, ha⟩)
    have hb48 : ∀ {x : BitVec 64} {n : Nat}, blk x n ∈ A3 nb ab ib nl ad il mo false →
        (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 := fun hm => by
      simpa [blk] using (blk_nf hz (hW.r false) hm).1
    refine h u _ ⟨⟨xi_mono hX8' ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ ha => by
        rcases ha with h1 | ((h1 | h1) | h1)
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1⟩, fun _ => rfl, fun b => ?_⟩, fun b => ⟨?_, ?_, ?_, ?_⟩,
      fun b => (hregU b 19#5 (by decide) (by decide) (by decide)).trans (hr b).2.1,
      fun b => (hregU b 20#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.1,
      fun b => (hregU b 27#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.1,
      fun b => (hregU b 22#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.2.1,
      fun b => (hregU b 24#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.2.2.1,
      fun b => rws _ _ _, fun b => ?_,
      fun b => blkOk_congr (hb48 hA3n) (seg_le _ _ _ _) (hkeep b _ hA3n) (hr b).2.2.2.2.2.2.2.1,
      fun b => blkOk_congr (hb48 hA3a) (seg_le _ _ _ _) (hkeep b _ hA3a) (hr b).2.2.2.2.2.2.2.2.1,
      fun b => blkOk_congr (hb48 hA3i) (by simpa [rqIn] using seg_le p (s b) (nl + ad) il)
        (hkeep b _ hA3i) (hr b).2.2.2.2.2.2.2.2.2,
      fun _ b => (hMD b).2.2.2.2.1, fun hc => by cases hc⟩
    · have := br_eq hz (hUbr b) (hO0 hz _) (w' := { (U b) with regs := (U b).regs.write 25#5 u, pc := pcO 0x1d14 }) rfl rfl rfl rfl
      rw [show A4 nb ab ib u nl ad il mo false = A3 nb ab ib nl ad il mo false ++ [blk u mo] from rfl,
        costP_snoc, costC_snoc, costB_snoc, ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]
      exact this
    · exact (hregU b 21#5 (by decide) (by decide) (by decide)).trans (hr b).1.x21
    · exact (hregU b 26#5 (by decide) (by decide) (by decide)).trans (hr b).1.x26
    · exact (hregU b 28#5 (by decide) (by decide) (by decide)).trans (hr b).1.x28
    · exact (hregU b 29#5 (by decide) (by decide) (by decide)).trans (hr b).1.x29
    · have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
      have hc : ∀ a, InRange (fq p + 0x20#64) 8 a → (U b).mem.read8 a = (W b).mem.read8 a :=
        fun a ha => (hMD b).2.2.2.1 a (Or.inr ((cell20 hz (hW.r b)).2 a ha).2)
      show (U b).mem.read64 (fq p + 0x20#64) = nb
      rw [read64_congr (P := fun a => InRange (fq p + 0x20#64) 8 a) hc _
        (fun i hi => inRange_off _ _ _ hi (by rw [e2]; omega))]
      exact (hr b).2.2.2.2.2.2.1
  · -- in place: cbz w8 taken
    refine xstepR' htl 0x1cf8 (.cbz .W32 false (.gpr 8#5) 0x1c#64)
      (fun b => ((W b).regs.write 8#5 (if true then 0#64 else 1#64)).write 25#5 ib) (pcO 0x1d14) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1cf8 (by decide) (by decide)) hX2
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ true (by
          show (((W b).regs.write 8#5 (if true then 0#64 else 1#64)).write 25#5 ib).read 8#5 = _
          rw [rwn _ _ (by decide), rws])]
        rfl)
      (fun i hi => hX2.low.1 i hi) ?_
    intro hX3
    have hA4 : A4 nb ab ib ib nl ad il mo true = A3 nb ab ib nl ad il mo true := by simp [A4]
    refine h ib _ ⟨⟨hX3, fun _ => rfl, fun b => ?_⟩, fun b => ⟨?_, ?_, ?_, ?_⟩,
      fun b => (hreg2 b 19#5 (by decide) (by decide) (by decide)).trans (hr b).2.1,
      fun b => (hreg2 b 20#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.1,
      fun b => (hreg2 b 27#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.1,
      fun b => (hreg2 b 22#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.2.1,
      fun b => (hreg2 b 24#5 (by decide) (by decide) (by decide)).trans (hr b).2.2.2.2.2.1,
      fun b => rws _ _ _, fun b => (hr b).2.2.2.2.2.2.1, fun b => blkOk_mem (hr b).2.2.2.2.2.2.2.1 rfl,
      fun b => blkOk_mem (hr b).2.2.2.2.2.2.2.2.1 rfl, fun b => blkOk_mem (hr b).2.2.2.2.2.2.2.2.2 rfl,
      (fun hc => by cases hc), fun _ => rfl⟩
    · rw [hA4]
      exact br_eq hz (hW.r b) (hO0 hz _) rfl rfl rfl rfl
    · exact (hreg2 b 21#5 (by decide) (by decide) (by decide)).trans (hr b).1.x21
    · exact (hreg2 b 26#5 (by decide) (by decide) (by decide)).trans (hr b).1.x26
    · exact (hreg2 b 28#5 (by decide) (by decide) (by decide)).trans (hr b).1.x28
    · exact (hreg2 b 29#5 (by decide) (by decide) (by decide)).trans (hr b).1.x29


end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): a generic `write(1, buf, len)` call under `XI` (`wr_call`)

The analogue of `rd_call` (SealRdCall) for `IoOk.write`: from any pair at `write`'s entry
(`x0 = 1`, `x1 = buf`, `x2 = len`, return address `ra`, the same `sp0` in both runs) to its return:
`x0 = min len maxRwCount`, the effect `WrEff` per run (memory changed only below `sp0`, the OS state
changed only in its trace), and `XI S` (the bytes written may be secret).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `write(1, buf, len)` leaves, from the call `w` to the return `v`. -/
structure WrEff (lo sp0 : BitVec 64) (len : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 (min len maxRwCount)
  mf : MemFrame (stackBelow lo sp0) w v
  pk : ∀ a, v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a
  ek : EnvKept w v
  dit : v.dit = w.dit
  tp : v.tpidrEl0 = w.tpidrEl0
  os : ∃ t, v.os = { w.os with trace := t }

theorem wr_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites writeAddr) (hne : ra ≠ writeAddr)
    (hpc : ∀ b, (X b).pc = writeAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 1#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hout : ∀ b, StdoutOk (X b))
    (h : ∀ U : Bool → State, XI S U → (∀ b, WrEff lo sp0 len (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := 0 } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  have hrwN : ∀ b, RwN (X b).mem buf (min len maxRwCount) := fun b i hi =>
    (hbuf b _ (by
      unfold InRange
      rw [Q786.toNat_add_ofNat _ _ (by omega)]
      omega)).1
  refine xcall hio.write pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [writeShape]; omega)⟩, by simp [writeShape],
      by simp [writeShape], by simp [writeShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx a ha => ?_, fun x hx => by simp [writeShape] at hx,
      fun x hx a ha hs => ?_, fun x hx => by simp [writeShape] at hx, ⟨?_, ?_, fun a ha => ?_⟩⟩,
      hout b, ?_, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [writeShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [writeShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [writeShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [writeShape, pp] at hx; subst hx
      have hr := (hbuf b a ha).1
      exact ⟨⟨_, hr.1, rfl⟩, hr.2⟩
    · simp [writeShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2 hs
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · exact canRead_rw (hrwN b)
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  have hP : ∀ b, SysPost lo (fun _ => False) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (min len maxRwCount) ∧
      ∃ t, (U b).os = { (X b).os with trace := t } :=
    fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1, _, (hpost b).2.2.2.2⟩
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (stackBelow pp.stackLo (X false).sp)).Sub S := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h
      · exact h
      · apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI S U :=
    xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hP b).1.1.1)
  refine h U hXU (fun b => ⟨?_, fun i h1 h2 => (hP b).1.1.2.2.2.1 i h1 h2,
    fun i h1 h2 => (hP b).1.1.2.2.2.2 i h1 h2, (hP b).2.1, ?_, fun a => (hP b).1.2.2.1 a trivial,
    (hpost b).1, (hpost b).2.1, (hP b).1.2.2.2.1, (hP b).2.2⟩) (fun b => ?_)
  · rw [(hP b).1.1.2.2.1]; exact hsp b
  · refine memFrame_mono (hP b).1.2.1 fun a ha => ?_
    rcases ha with ha | ha
    · exact ha.elim
    · rw [hsp b] at ha; exact ha
  · rw [(hP b).1.1.2.1]; exact hx30 b

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): a generic inlined `write_all` loop (`wr_loop`), with explicit pc and registers

The loop `script.c`'s `write_all` compiles to when inlined, at offset `o` (address
`0x1001000 + o`), cursor `rC`, bytes left `rR`, exit `cbz` offset `offZ`:

```
o+0x00 cbz  xR, offZ              ; all written
o+0x04 mov  w0, #1
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   write
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
```

`write` always transfers `min left maxRwCount > 0` bytes (`IoOk.write`), so the loop never leaves by
the fall-through after `b.gt` (exit(2)); it ends at `o + offZ` with all `n` bytes written. The
caller's state is an abstract invariant `J d b w` (`d` bytes written), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `write`'s effect `WrEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes written from `u`. -/
structure WLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

/-- The loop's instructions at `o`. -/
structure WLCode (o : Nat) (rC rR : BitVec 5) (offZ offbl : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) offZ)
  d1 : decode (word (o + 4)) = some (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = writeAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites writeAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ writeAddr
  lo : 0x1950 ≤ o
  hi : o + 0x24 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29

theorem maxRw_pos : 0 < maxRwCount := by decide

/-- One iteration from the head with `d < n` written: back to the head with
`d + min (n - d) maxRwCount`. -/
theorem wr_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : WLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    {W : Bool → State} (hX : XI S W) (hW : WLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ W' : Bool → State, XI S W' →
      WLHead o rC rR u sp0 n (d + min (n - d) maxRwCount) J W' → TReach k St W' Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb⟩ := hc
  have pW : ∀ i : BitVec 5, ¬ S.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, #1
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((1#16).zeroExtend 64)
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (1#16).zeroExtend 64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 4) hlo' (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 _).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 8) hlo' (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 _).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0xc) hlo' (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl write
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 writeAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x10) hlo' (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 1#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := writeAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) writeAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine wr_call hio htl hcl hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d) ra hra hrne
    (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) hstkS
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro U hXU hU hUpc
  let r := min (n - d) maxRwCount
  have hr0 : 0 < r := by have := maxRw_pos; simp only [r]; omega
  have hrle : r ≤ n - d := Nat.min_le_left _ _
  have hr63 : r < 2 ^ 63 := by simp only [r, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJwr d b _ (U b) (hJX b) hd (hU b)
  have pU : ∀ i : BitVec 5, ¬ S.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x14) hlo' (by omega); simpa using this) hXU hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x18) hlo' (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x1c) hlo' (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt (taken)
  have hcg : ConditionHolds .GT P1 = true := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
    exact decide_eq_true hr0
  refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
    d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hcg, if_pos rfl, pc_back o (by omega)]) pR7 ?_
  intro hY4
  exact hnext _ hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩

/-- The whole loop from its head with `d ≤ n` written: to `o + offZ` with all `n` bytes written. -/
theorem wr_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : WLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    (hdone : ∀ W : Bool → State, XI S W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o) + offZ) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q) :
    ∀ d (W : Bool → State), d ≤ n → XI S W → WLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI S W →
      WLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + o) + offZ) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · have := maxRw_pos
      exact wr_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJwr hX hW hdn
        (fun W' hX' hW' => ih _ W' (by omega) (by omega) hX' hW')
    · exact ih d W (by omega) hd hX hW

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): the output phases' state `BK` and its transport to `BP6`

- `wcS`, `wcO`: the two inlined `write_all` loops of `do_seal_open` (status `0x1002d94`, output
  `0x1002dc8`) as `WLCode`.
- `cells_congr'`, GENERIC `br_step'`: `br_step` also allowing changes in the frame's bytes
  `[fq + 0x30, fq + 0x40)` (none of `Saved`, `mo`, `!ip`).
- `BK … w0 w` (per run, relative to the phase's first state `w0`): `BR` at `w`, memory changed since
  `w0` only below `fq` or at the status byte `fq + 0x3c`, permissions kept, `x22/x24/x25/x29` kept.
  `bk_regs`, `bk_wr` (a `write` call), `bk_st8` (the status byte store) keep it; `bk_bp6` gives `BP6`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem wcS : WLCode 0x1d94 20#5 21#5 0x28#64 0xc018#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem wcO : WLCode 0x1dc8 20#5 19#5 0x2c#64 0xbfe4#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- `cells_congr` with the frame's bytes `[fq + 0x30, fq + 0x40)` free as well. -/
theorem cells_congr' {s0 : State} {m m' : Memory} (hf : (fq p).toNat + 0xa0 ≤ 2 ^ 48)
    (h : ∀ a, InRange (fq p) 0xa0 a → ¬ InRange (fq p + 0x20#64) 8 a → ¬ InRange (fq p + 0x30#64) 0x10 a →
      m'.read8 a = m.read8 a)
    (hsv : Saved p s0 m) :
    Saved p s0 m' ∧ m'.read64 (fq p + 0x28#64) = m.read64 (fq p + 0x28#64) ∧
      m'.read32 (fq p + 0x1c#64) = m.read32 (fq p + 0x1c#64) := by
  have e1 : (fq p + 0x40#64).toNat = (fq p).toNat + 0x40 := toNat_add_ofNat _ 0x40 (by omega)
  have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
  have e3 : (fq p + 0x30#64).toNat = (fq p).toNat + 0x30 := toNat_add_ofNat _ 0x30 (by omega)
  have cin : ∀ c i, c + i < 0x20 ∨ (0x28 ≤ c + i ∧ c + i < 0x30) →
      InRange (fq p) 0xa0 (fq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (fq p + 0x20#64) 8 (fq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i) ∧
      ¬ InRange (fq p + 0x30#64) 0x10 (fq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro c i hci
    have e : (fq p + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = (fq p).toNat + c + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]
    unfold InRange; rw [e, e2, e3]; omega
  refine ⟨saved_congr (by omega) (fun a ha => ?_) hsv, ?_, ?_⟩
  · unfold SaveArea InRange at ha
    refine h a ?_ ?_ ?_ <;> unfold InRange <;> rw [e1] at ha <;> (try rw [e2]) <;> (try rw [e3]) <;> omega
  · rw [show fq p + 0x28#64 = fq p + BitVec.ofNat 64 0x28 from rfl]
    exact read64_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p + 0x20#64) 8 a ∧
        ¬ InRange (fq p + 0x30#64) 0x10 a)
      (fun a ha => h a ha.1 ha.2.1 ha.2.2) _ (fun i hi => cin 0x28 i (by omega))
  · rw [show fq p + 0x1c#64 = fq p + BitVec.ofNat 64 0x1c from rfl]
    exact read32_congr (P := fun a => InRange (fq p) 0xa0 a ∧ ¬ InRange (fq p + 0x20#64) 8 a ∧
        ¬ InRange (fq p + 0x30#64) 0x10 a)
      (fun a ha => h a ha.1 ha.2.1 ha.2.2) _ (fun i hi => cin 0x1c i (by omega))

/-- GENERIC: `br_step` with the frame's bytes `[fq + 0x30, fq + 0x40)` free as well. -/
theorem br_step' (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c c' : Nat} {w w' : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    {F : BitVec 64 → Prop}
    (hF : ∀ a, F a → (DrvScratch p a ∧ (¬ InRange (fq p) 0xa0 a ∨ InRange (fq p + 0x20#64) 8 a ∨
        InRange (fq p + 0x30#64) 0x10 a)) ∨ (InLive Lx a ∧ ¬ InLive O' a))
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hsp : w'.sp = w.sp)
    (hos : w'.os.brk = w.os.brk ∧ w'.os.brkStart = w.os.brkStart ∧
      w'.os.physMemAvail = w.os.physMemAvail ∧ w'.os.sigActions = w.os.sigActions ∧
      w'.os.sigAltStack = w.os.sigAltStack ∧ w'.os.sigMask = w.os.sigMask ∧
      w'.os.sigPending = w.os.sigPending)
    (hfs : w'.os.fs.stdin = w.os.fs.stdin ∧ w'.os.fs.entries = w.os.fs.entries ∧
      ∀ fd, fd ≠ 0#64 → w'.os.fs.fds fd = w.os.fs.fds fd)
    (hfd0 : ∃ e, (Y b).os.fs.fds 0#64 = some e ∧
      w'.os.fs.fds 0#64 = some { e with offset := p.pos + c' })
    (hcle : p.pos + c' ≤ (Y b).os.fs.stdin.length) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c' w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lf hz
  obtain ⟨-, -, hq48, -, hfin, -⟩ := fq_facts hz.he
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hLo' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a := fun a ⟨e, he, ha⟩ =>
    ((hl.2 e he).2 a ha).2.1
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h.1).2
    · exact (hLx a h.1).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  have hcell : ∀ a, InRange (fq p) 0xa0 a → ¬ InRange (fq p + 0x20#64) 8 a →
      ¬ InRange (fq p + 0x30#64) 0x10 a → w'.mem.read8 a = w.mem.read8 a := by
    intro a h1 h2 h3; refine hkeep a fun ha => ?_
    rcases hF a ha with h | h
    · rcases h.2 with h4 | h4 | h4
      · exact h4 h1
      · exact h2 h4
      · exact h3 h4
    · exact (hLx a h.1).1 (hSc a (hfin a h1)).1
  obtain ⟨c1, c2, c3⟩ := cells_congr' hq48 hcell hr.sv
  refine ⟨hsp.trans hr.sp, ?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, hfs.1.trans hr.stdin, hfs.2.1.trans hr.entries,
    fun fd h => (hfs.2.2 fd h).trans (hr.fds fd h), hfd0, hcle,
    ⟨hos.2.1.trans hr.osk.1, hos.2.2.2.1.trans hr.osk.2.1, hos.2.2.2.2.1.trans hr.osk.2.2.1,
      hos.2.2.2.2.2.1.trans hr.osk.2.2.2.1, hos.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩, c1,
    c2.trans hr.smo, c3.trans hr.ipf⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      hos.1, hos.2.1, hos.2.2.1, htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h.1).1
    · exact hL (inLive_r h.1)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact hLo' a (hO' a ha) (hSc a h.1).1
      · exact h.2 ha
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inl ⟨(hLx a h.1).2.2, (hLx a h.1).1, (hLx a h.1).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h.1).1
    · exact (hLx a h.1).2.2 (hCx x hx a ha)

/-- What the output phases may change in memory: the stack below `fq` and the status byte. -/
def GW (p : DrvArgs) (a : BitVec 64) : Prop :=
  stackBelow p.stackLo (fq p) a ∨ InRange (fq p + 0x3c#64) 1 a

/-- The output phases' per-run state, relative to the phase's first state `w0`. -/
structure BK (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si mo : Nat)
    (ip : Bool) (s0 y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat)
    (w0 w : State) : Prop where
  br : BR H E C env p si mo ip s0 y Lx O' Q' bb nn tt c w
  mf : MemFrame (GW p) w0 w
  pv : ∀ a, w.mem.perm a = w0.mem.perm a ∧ w.mem.vmMeta a = w0.mem.vmMeta a
  rg : ∀ i : BitVec 5, (i = 22#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 29#5) → w.regs.read i = w0.regs.read i

theorem bk_refl {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {s0 y w0 : State}
    (h : BR H E C env p si mo ip s0 y Lx O' Q' bb nn tt c w0) :
    BK H E C env p si mo ip s0 y Lx O' Q' bb nn tt c w0 w0 :=
  ⟨h, memFrame_refl _ _, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem bk_regs (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) (ps : PState)
    (hR : ∀ i : BitVec 5, (i = 22#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 29#5) → R.read i = w.regs.read i) :
    BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 { w with regs := R, pc := pc', pstate := ps } :=
  ⟨br_regs hz h.br hO' R pc' ps, h.mf, h.pv, fun i hi => (hR i hi).trans (h.rg i hi)⟩

/-- `BK` after a `write` call from `sp = fq`. -/
theorem bk_wr (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w v : State} {n : Nat}
    (h : BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (he : WrEff p.stackLo (fq p) n w v) :
    BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 v := by
  obtain ⟨t, hos⟩ := he.os
  have hsc := (fq_scr hz).2.1
  refine ⟨br_step' hz h.br hO' (F := stackBelow p.stackLo (fq p)) (fun a ha => Or.inl ⟨hsc a ha, Or.inl ?_⟩)
      he.mf he.pk he.tp (he.sp.trans h.br.sp.symm) ?_ ?_ ?_ h.br.cle, ?_,
    fun a => ⟨(he.pk a).1.trans (h.pv a).1, (he.pk a).2.trans (h.pv a).2⟩,
    fun i hi => (he.keep i (by rcases hi with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hi with rfl | rfl | rfl | rfl <;> decide)).trans (h.rg i hi)⟩
  · unfold stackBelow at ha; unfold InRange; omega
  · rw [hos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hos]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · rw [hos]; exact h.br.fd0
  · refine memFrame_mono (memFrame_trans h.mf he.mf) fun a ha => ?_
    rcases ha with ha | ha
    · exact ha
    · exact Or.inl ha

/-- `BK` after the status byte's store at `fq + 0x3c`. -/
theorem bk_st8 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (v : BitVec 8) (pc' : BitVec 64)
    (hrw : IsRw w.mem (fq p + 0x3c#64)) :
    BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0
      { w with mem := w.mem.write8 (fq p + 0x3c#64) v, pc := pc' } := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have hin := (fq_scr hz).1
  have e3 : (fq p + 0x3c#64).toNat = (fq p).toNat + 0x3c := toNat_add_ofNat _ 0x3c (by omega)
  have hmf : MemFrame (InRange (fq p + 0x3c#64) 1) w { w with mem := w.mem.write8 (fq p + 0x3c#64) v, pc := pc' } :=
    fun a ha => ⟨(write8_pv v hrw a).1, (write8_pv v hrw a).2, by
      show (w.mem.write8 _ v).read8 a = _
      rw [read8_write8, if_neg (fun e => ha (by subst e; unfold InRange; omega))]⟩
  refine ⟨br_step' hz h.br hO' (F := InRange (fq p + 0x3c#64) 1) (fun a ha => Or.inl ⟨hin a ?_, Or.inr (Or.inr ?_)⟩)
      hmf (fun a => write8_pv v hrw a) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
      h.br.fd0 h.br.cle, ?_,
    fun a => ⟨(write8_pv v hrw a).1.trans (h.pv a).1, (write8_pv v hrw a).2.trans (h.pv a).2⟩, h.rg⟩
  · unfold InRange at ha ⊢; rw [e3] at ha; omega
  · have e30 : (fq p + 0x30#64).toNat = (fq p).toNat + 0x30 := toNat_add_ofNat _ 0x30 (by omega)
    unfold InRange at ha ⊢; rw [e3] at ha; rw [e30]; omega
  · refine memFrame_mono (memFrame_trans h.mf hmf) fun a ha => ?_
    rcases ha with ha | ha
    · exact ha
    · exact Or.inr ha

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): `BK` to `BP6` (`bk_bp6`), `BP5` as `BP6` (`bp5_bp6`), frame words under `BK`
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- A frame byte other than the status byte is not in `GW`. -/
theorem gw_not {a : BitVec 64} (h : (fq p).toNat ≤ a.toNat)
    (h2 : a.toNat < (fq p).toNat + 0x3c ∨ (fq p).toNat + 0x3c < a.toNat)
    (hq : (fq p).toNat + 0xa0 ≤ 2 ^ 48) : ¬ GW p a := by
  have e3 : (fq p + 0x3c#64).toNat = (fq p).toNat + 0x3c := toNat_add_ofNat _ 0x3c (by omega)
  rintro (h' | h')
  · unfold stackBelow at h'; omega
  · unfold InRange at h'; rw [e3] at h'; omega

/-- A frame word `[fq + j, fq + j + 8)` below the status byte is kept under `BK`. -/
theorem bk_r64 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : BK H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w0 w) (j : Nat) (hj : j + 8 ≤ 0x3c) :
    w.mem.read64 (fq p + BitVec.ofNat 64 j) = w0.mem.read64 (fq p + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  refine read64_congr (P := fun a => ¬ GW p a) (fun a ha => (h.mf a ha).2.2) _ fun i hi => gw_not ?_ ?_ hq48
  · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- `BP5` as `BP6` at `0x1002d7c`. -/
theorem bp5_bp6 {nb ab ib ob : BitVec 64} {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64}
    {W : Bool → State} (hW : BP5 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 r W) :
    BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002d7c#64 W :=
  ⟨hW.ba, hW.nO, hW.nne, fun b => (hW.rc b).x29, hW.x22, hW.x24, hW.x25, hW.nbm, hW.pn, hW.pa, hW.pi, hW.po,
    hW.oip, hW.orw⟩

/-- `BP6` at `V` from `BP6` at `W` and `BK` from `W` to `V`. -/
theorem bk_bp6 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {pc0 pc : BitVec 64} {W V : Bool → State}
    (hW : BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 pc0 W)
    (hX : XI (S5 p nb ab ib ob nl ad il mo) V) (hpc : ∀ b, (V b).pc = pc)
    (hK : ∀ b, BK H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
      (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
      (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
      (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il)
      (W b) (V b)) :
    BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 pc V := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have kpre : ∀ b (u : BitVec 64) (m : Nat), blk u m ∈ A4 nb ab ib ob nl ad il mo ip →
      readLe (V b).mem (u - 8#64) 8 = readLe (W b).mem (u - 8#64) 8 := by
    intro b u m hu
    have hu' : blk u m ∈ A4 nb ab ib ob nl ad il mo ip ++ N := List.mem_append_left _ hu
    have hbd := (blk_nf hz (hK b).br hu').1
    simp only [blk] at hbd
    refine readLe_congr fun j hj => ((hK b).mf _ ?_).2.2
    have hin : InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) :=
      ((blk_parts0 hbd).2 j hj).1
    obtain ⟨c1, c2⟩ := cell_blk hz (hK b).br hu' _ hin
    have e3 : (fq p + 0x3c#64).toNat = (fq p).toNat + 0x3c := toNat_add_ofNat _ 0x3c (by omega)
    rintro (h' | h')
    · exact c2 h'
    · apply c1; unfold InRange at h' ⊢; rw [e3] at h'; omega
  refine ⟨⟨hX, hpc, fun b => (hK b).br⟩, hW.nO, hW.nne, fun b => ((hK b).rg 29#5 (by simp)).trans (hW.x29 b),
    fun b => ((hK b).rg 22#5 (by simp)).trans (hW.x22 b), fun b => ((hK b).rg 24#5 (by simp)).trans (hW.x24 b),
    fun b => ((hK b).rg 25#5 (by simp)).trans (hW.x25 b),
    fun b => (bk_r64 hz (hK b) 0x20 (by omega)).trans (hW.nbm b),
    fun b => (kpre b nb nl (by simp [A4, A3])).trans (hW.pn b),
    fun b => (kpre b ab ad (by simp [A4, A3])).trans (hW.pa b),
    fun b => (kpre b ib (rqIn il mo ip) (by simp [A4, A3])).trans (hW.pi b),
    fun hip b => (kpre b ob mo (by subst hip; simp [A4])).trans (hW.po hip b), hW.oip,
    fun b a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hW.orw b a ha
  exact ⟨isRw_of_pv ((hK b).pv a).1 ((hK b).pv a).2 h1, h2, h3⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover G): `b_stat_pf`, the status byte and its `write_all`

```
1d7c cmp   w0, #0
1d80 mov   w19, w0
1d84 sub   x20, x29, #4             ; fq + 0x3c
1d88 cset  w8, ne
1d8c mov   w21, #1
1d90 sturb w8, [x29, #-4]
1d94 … write_all loop (x20 cursor, x21 left = 1), exit cbz x21 -> 1dbc
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem s5_closed (nb ab ib ob : BitVec 64) : AfterClosed (S5 p nb ab ib ob nl ad il mo) := by
  unfold S5 S3 S2 S1
  exact afterClosed_addMem (afterClosed_addMem (afterClosed_addMem (afterClosed_addMem
    (afterClosed_drvSec p) _) _) _) _

theorem s5_scr {nb ab ib ob : BitVec 64} {a : BitVec 64} (h : DrvScratch p a) :
    (S5 p nb ab ib ob nl ad il mo).mem a :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

theorem hO_N {L A N O : Live} (hO : ∀ a, InLive O a → InLive L a) :
    ∀ a, InLive (O ++ N) a → InLive (L ++ (A ++ N)) a := by
  rintro a ⟨e, he, ha⟩
  rcases List.mem_append.1 he with he | he
  · exact inLive_l (hO a ⟨e, he, ha⟩)
  · exact inLive_r (inLive_r ⟨e, he, ha⟩)

/-- StdoutOk at any body state. -/
theorem b_out (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w) : StdoutOk w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := tokEntry_drvMem hz.he b
  unfold StdoutOk
  rw [hr.fds 1#64 (by decide), hz.hY.w.os b]; exact ho

theorem e_3c (f : BitVec 64) : f + 0x40#64 - (4#12).zeroExtend 64 = f + 0x3c#64 := by
  rw [show (4#12).zeroExtend 64 = (4#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := f.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem e_3c' (f : BitVec 64) : f + 0x40#64 + 0xfffffffffffffffc#64 = f + 0x3c#64 := by
  rw [BitVec.add_assoc]; rfl

theorem b_stat_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64} {W : Bool → State}
    (hW : BP5 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 r W)
    (h : ∀ V : Bool → State, BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002dbc#64 V →
      (∀ b, (V b).regs.read 19#5 = (r.setWidth 32).zeroExtend 64) →
      (r.setWidth 32 ≠ 0#32 → ∀ b, ((V b).mem.read64 (fq p + 0x30#64)).toNat ≤ mo) →
      (V false).mem.read64 (fq p + 0x30#64) = (V true).mem.read64 (fq p + 0x30#64) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  have hcl := s5_closed (p := p) (nl := nl) (ad := ad) (il := il) (mo := mo) nb ab ib ob
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  have hX := hW.ba.xi
  have hr := hW.ba.r
  have hO' := hO_N (A := A4 nb ab ib ob nl ad il mo ip) (N := N) (lf hz).2.2.2
  have hpc0 : ∀ b, (W b).pc = pcO 0x1d7c := hW.ba.pc
  have h29 : ∀ b, (W b).regs.read 29#5 = fq p + 0x40#64 := fun b => (hW.rc b).x29
  have pW : ∀ i : BitVec 5, ¬ (S5 p nb ab ib ob nl ad il mo).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- cmp w0, #0
  let Fl : PState := flagsWI .SUBS r 0#12
  refine xstepR htl 0x1d7c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (W b).regs)
    (fq p) (pcO 0x1d80) (fun _ => Fl) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1d7c (by decide) (by decide)) hX hpc0
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hW.x0 b, hpc0 b, ← (hr b).sp]; rfl)
    pW (fun _ => rfl) ?_
  intro hX1
  -- mov w19, w0
  let v19 : BitVec 64 := (r.setWidth 32).zeroExtend 64
  let R1 : Bool → RegFile := fun b => (W b).regs.write 19#5 v19
  have pR1 := pubw (R := fun b => (W b).regs) pW 19#5 (fun _ => v19) (fun _ => rfl)
  refine xstepR' htl 0x1d80 (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) R1
    (pcO 0x1d84) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1d80 (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movw _ _ _ rfl rfl]; simp only [hW.x0 b]; rfl) pR1 ?_
  intro hX2
  -- sub x20, x29, #4
  let R2 : Bool → RegFile := fun b => (R1 b).write 20#5 (fq p + 0x3c#64)
  have pR2 := pubw (R := R1) pR1 20#5 (fun _ => fq p + 0x3c#64) (fun _ => rfl)
  refine xstepR' htl 0x1d84 (.addSubImm .W64 .SUB (.gpr 20#5) (.gpr 29#5) 4#12 false) R2
    (pcO 0x1d88) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1d84 (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]
      have e : (R1 b).read 29#5 = fq p + 0x40#64 := by
        simp only [R1]; rw [rwn _ _ (by decide)]; exact h29 b
      simp only [e, e_3c]; rfl) pR2 ?_
  intro hX3
  -- cset w8, ne
  let cs : BitVec 64 := if Fl.z = true then 0#64 else 1#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 cs
  have pR3 := pubw (R := R2) pR2 8#5 (fun _ => cs) (fun _ => rfl)
  refine xstepR' htl 0x1d88 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ) R3
    (pcO 0x1d8c) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1d88 (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      simp only [R3, cs]
      cases hz : Fl.z <;>
      simp [execInstPure, execCondSelect, ConditionHolds, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hz] <;> rfl) pR3 ?_
  intro hX4
  -- mov w21, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 21#5 ((1#16).zeroExtend 64)
  have pR4 := pubw (R := R3) pR3 21#5 (fun _ => (1#16).zeroExtend 64) (fun _ => rfl)
  refine xstepR' htl 0x1d8c (.moveWide .W32 .MOVZ (.gpr 21#5) 1#16 0) R4
    (pcO 0x1d90) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1d8c (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR4 ?_
  intro hX5
  -- sturb w8, [x29, #-4]
  let T5 : Bool → State := fun b => { W b with regs := R4 b, sp := fq p, pc := pcO 0x1d90, pstate := Fl }
  have hX5' : XI (S5 p nb ab ib ob nl ad il mo) T5 := xi_congr (fun b => rfl) hX5
  have hT5r : ∀ b, BR H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
      (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
      (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
      (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) (T5 b) :=
    fun b => by
      have e : T5 b = { W b with regs := R4 b, pc := pcO 0x1d90, pstate := Fl } := by
        simp only [T5]; rw [← (hr b).sp]
      rw [e]; exact br_regs hz (hr b) hO' _ _ _
  have hsc3c : DrvScratch p (fq p + 0x3c#64) := hin _ (by
    have : (fq p + 0x3c#64).toNat = (fq p).toNat + 0x3c := toNat_add_ofNat _ 0x3c (by omega)
    unfold InRange; rw [this]; omega)
  have hrw : ∀ b, RwN (T5 b).mem (fq p + 0x3c#64) 1 := fun b => fq_rw hz (hT5r b) 0x3c 1 (by omega)
  have hso : ∀ b, StoreOk (T5 b).mem (fq p + 0x3c#64) 1 := fun b =>
    storeOk_of_off (hrw b) fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using (b_scr hz (hT5r b) _ hsc3c).2.1
  have h29' : ∀ b, (R4 b).read 29#5 = fq p + 0x40#64 := fun b => by
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact h29 b
  refine treach_congr (U' := T5) (fun b => rfl) ?_
  refine xstepStr htl 0x1d90 .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64)
    (fq p + 0x3c#64) (fun _ => cs) rfl (by decide) (by decide) (nl_29 0x1d90 (by decide) (by decide))
    hX5' (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      simp [T5, h29' b, e_3c'])
    (fun b => hrw b)
    (fun b => by
      simp only [T5, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp only [R4, R3]; rw [rwn _ _ (by decide), rws]) ?_
  have hX6 := xi_store8 hX5' (fq p + 0x3c#64) (fun _ => cs.truncate 8) (pcO 0x1d94) hso
    (Or.inr (s5_scr hsc3c))
  let V0 : Bool → State := fun b =>
    { T5 b with mem := (T5 b).mem.write8 (fq p + 0x3c#64) (cs.truncate 8), pc := pcO 0x1d94 }
  refine treach_congr (U' := V0) (fun b => rfl) ?_
  -- the write loop
  let J : Nat → Bool → State → Prop := fun _ b w =>
    BK H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
      (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
      (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
      (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) (W b) w ∧
    w.regs.read 19#5 = v19
  have e3c : (fq p + 0x3c#64).toNat = (fq p).toNat + 0x3c := toNat_add_ofNat _ 0x3c (by omega)
  have hJ0 : ∀ b, J 0 b (V0 b) := fun b => by
    have hk1 : BK H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
        (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
        (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
        (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) (W b) (T5 b) := by
      have e : T5 b = { W b with regs := R4 b, pc := pcO 0x1d90, pstate := Fl } := by
        simp only [T5]; rw [← (hr b).sp]
      rw [e]
      refine bk_regs hz (bk_refl (hr b)) hO' _ _ _ fun i hi => ?_
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp only [R4, R3, R2, R1] <;>
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    refine ⟨bk_st8 hz hk1 hO' _ _ ((hrw b) 0 (by omega) |> fun h => by simpa using h), ?_⟩
    show (R4 b).read 19#5 = v19
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
  refine wr_loop hio htl hcl wcS (u := fq p + 0x3c#64) (sp0 := fq p) (lo := p.stackLo) (n := 1) (J := J)
    hqal (by simp only [ctxStackNeed] at hlo; omega) (by omega) (fun a ha => s5_scr (hbel a ha))
    (by rw [e3c]; omega) ?_ ?_ ?_ ?_ 0 V0 (by omega) hX6 ⟨fun _ => rfl, fun b => (hT5r b).sp, ?_, ?_, hJ0⟩
  · intro d b w R' pc' ps hJ hR
    refine ⟨bk_regs hz hJ.1 hO' R' pc' ps fun i hi => ?_, ?_⟩
    · rcases hi with rfl | rfl | rfl | rfl <;> exact hR _ (by decide) (by decide) (by decide) (by decide)
    · exact (hR 19#5 (by decide) (by decide) (by decide) (by decide)).trans hJ.2
  · intro d b w hJ hd
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨b_out hz hJ.1.br, fun a ha => ⟨(b_scr hz hJ.1.br a (hbel a ha)).1,
      (b_scr hz hJ.1.br a (hbel a ha)).2.1⟩, fun a ha => ?_⟩
    have ha' : InRange (fq p + 0x3c#64) 1 a := by simpa using ha
    refine ⟨(b_scr hz hJ.1.br a (hin a ?_)).1, ?_⟩
    · unfold InRange at ha' ⊢; rw [e3c] at ha'; omega
    · unfold InRange at ha'; unfold stackBelow; rw [e3c] at ha'; omega
  · intro d b w v hJ hd he
    exact ⟨bk_wr hz hJ.1 hO' he, (he.keep 19#5 (by decide) (by decide)).trans hJ.2⟩
  · intro V hXV hpcV hspV h20V hJV
    refine h V (bk_bp6 hz (bp5_bp6 hW) hXV (fun b => (hpcV b).trans (by decide)) fun b => (hJV b).1)
      (fun b => (hJV b).2) (fun h0 b => ?_) ?_
    · rw [bk_r64 hz (hJV b).1 0x30 (by omega)]; exact hW.olen h0 b
    · rw [bk_r64 hz (hJV false).1 0x30 (by omega), bk_r64 hz (hJV true).1 0x30 (by omega)]; exact hW.cell
  · intro b
    show (R4 b).read 20#5 = _
    simp only [R4, R3, R2]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]; simp
  · intro b
    show (R4 b).read 21#5 = _
    simp only [R4]; rw [rws]; rfl

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover G): `b_outw_pf`, the output's `write_all` on success

```
1dbc cbz  w19, 1df4                 ; the AEAD call failed: nothing to write
1dc0 ldur x19, [x29, #-16]          ; out_len (public)
1dc4 mov  x20, x25                  ; the out buffer
1dc8 … write_all loop (x20 cursor, x19 left), exit cbz x19 -> 1df4
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem cbz32_r (s : State) (r32 : BitVec 32) (h : s.regs.read 19#5 = r32.zeroExtend 64) :
    (s.readReg .W32 (.gpr 19#5) == 0#64) = decide (r32 = 0#32) := by
  rw [rdW32 _ _ rfl, h]
  have e : ((r32.zeroExtend 64).truncate 32).zeroExtend 64 = r32.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := r32.isLt
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  rw [e]
  by_cases hr : r32 = 0#32
  · subst hr; decide
  · have h1 : r32.setWidth 64 ≠ 0#64 := by
      intro e2; apply hr; apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat e2
      have := r32.isLt
      rw [BitVec.toNat_setWidth] at h2
      simp only [BitVec.toNat_ofNat] at h2 ⊢
      omega
    simp [h1, hr]

/-- The out buffer lies below `2^48`. -/
theorem ob_bnd (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {pc : BitVec 64} {W : Bool → State}
    (hW : BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 pc W) :
    ob.toNat + mo ≤ 2 ^ 48 := by
  cases hip : ip
  · have hm : blk ob mo ∈ A4 nb ab ib ob nl ad il mo ip ++ N := by
      apply List.mem_append_left; subst hip; simp [A4]
    have hb := (blk_nf hz (hW.ba.r false) hm).1
    simp only [blk] at hb
    exact (blk_bnd0 hb).2.1
  · have hm : blk ib (rqIn il mo ip) ∈ A4 nb ab ib ob nl ad il mo ip ++ N := by
      apply List.mem_append_left; simp [A4, A3]
    have hb := (blk_nf hz (hW.ba.r false) hm).1
    simp only [blk] at hb
    have := (blk_bnd0 hb).2.1
    rw [hW.oip hip]; rw [hip] at this; simp only [rqIn, if_true] at this; omega

theorem b_outw_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {r32 : BitVec 32} {W : Bool → State}
    (hW : BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002dbc#64 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = r32.zeroExtend 64)
    (hlen : r32 ≠ 0#32 → ∀ b, ((W b).mem.read64 (fq p + 0x30#64)).toNat ≤ mo)
    (hcell : (W false).mem.read64 (fq p + 0x30#64) = (W true).mem.read64 (fq p + 0x30#64))
    (h : ∀ V : Bool → State, BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002df4#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  have hcl := s5_closed (p := p) (nl := nl) (ad := ad) (il := il) (mo := mo) nb ab ib ob
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  have hX := hW.ba.xi
  have hr := hW.ba.r
  have hO' := hO_N (A := A4 nb ab ib ob nl ad il mo ip) (N := N) (lf hz).2.2.2
  have hpc0 : ∀ b, (W b).pc = pcO 0x1dbc := hW.ba.pc
  by_cases hr0 : r32 = 0#32
  · -- cbz w19 (taken)
    refine xstepR' htl 0x1dbc (.cbz .W32 false (.gpr 19#5) 0x38#64) (fun b => (W b).regs)
      (pcO 0x1df4) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (nl_29 0x1dbc (by decide) (by decide)) hX hpc0
      (fun b => by
        rw [exec_cbz32, cbz32_r _ r32 (h19 b), hpc0 b]
        simp only [hr0, decide_true, if_true]; rfl)
      (fun i hi => hX.low.1 i hi) ?_
    intro hX1
    exact h _ (bk_bp6 hz hW hX1 (fun _ => rfl) fun b =>
      bk_regs hz (bk_refl (hr b)) hO' (W b).regs (pcO 0x1df4) (W b).pstate (fun _ _ => rfl))
  -- cbz w19 (not taken)
  refine xstepR' htl 0x1dbc (.cbz .W32 false (.gpr 19#5) 0x38#64) (fun b => (W b).regs)
    (pcO 0x1dc0) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1dbc (by decide) (by decide)) hX hpc0
    (fun b => by
      rw [exec_cbz32, cbz32_r _ r32 (h19 b), hpc0 b]
      simp only [hr0, decide_false, Bool.false_eq_true, if_false]; rfl)
    (fun i hi => hX.low.1 i hi) ?_
  intro hX1
  -- ldur x19, [x29, #-16]
  let ol : BitVec 64 := (W false).mem.read64 (fq p + 0x30#64)
  refine xLp htl 0x1dc0 .W64 .X64 19#5 (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64)
    (fq p + 0x30#64) ol rfl (by decide) (by decide) (by decide) rfl hX1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((W b).regs.read 29#5 + _, _) = _
      rw [hW.x29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (fq_rw hz (hr b) 0x30 8 (by omega)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      cases b
      · rfl
      · exact hcell.symm) ?_
  intro hX2
  -- mov x20, x25
  let R2 : Bool → RegFile := fun b => ((W b).regs.write 19#5 ol).write 20#5 ob
  refine xstepR' htl 0x1dc4 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 25#5) .LSL 0) R2
    (pcO 0x1dc8) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1dc4 (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (25#5 : BitVec 5) ≠ 19#5 by decide), hW.x25 b]
      rfl)
    (pubw (R := fun b => (W b).regs.write 19#5 ol)
      (pubw (R := fun b => (W b).regs) (fun i hi => hX.low.1 i hi) 19#5 (fun _ => ol) (fun _ => rfl))
      20#5 (fun _ => ob) (fun _ => rfl)) ?_
  intro hX3
  let V0 : Bool → State := fun b => { W b with regs := R2 b, pc := pcO 0x1dc8, pstate := (W b).pstate }
  have hX3' : XI (S5 p nb ab ib ob nl ad il mo) V0 := xi_congr (fun b => rfl) hX3
  refine treach_congr (U' := V0) (fun b => rfl) ?_
  -- the write loop
  have hn : ol.toNat ≤ mo := hlen hr0 false
  have hob := ob_bnd hz hW
  let J : Nat → Bool → State → Prop := fun _ b w =>
    BK H E C env p si mo ip (s b) (Y b) (A4 nb ab ib ob nl ad il mo ip ++ N) (p.O ++ N) Q2
      (p.b - costP (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstPhys)
      (p.n - costC (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstCount)
      (p.t - costB (A4 nb ab ib ob nl ad il mo ip) - firstOf N * errFirstBytes) (nl + ad + il) (W b) w
  have hJ0 : ∀ b, J 0 b (V0 b) := fun b =>
    bk_regs hz (bk_refl (hr b)) hO' _ _ _ fun i hi => by
      simp only [R2]
      rcases hi with rfl | rfl | rfl | rfl <;> rw [rwn _ _ (by decide), rwn _ _ (by decide)]
  refine wr_loop hio htl hcl wcO (u := ob) (sp0 := fq p) (lo := p.stackLo) (n := ol.toNat) (J := J)
    hqal (by simp only [ctxStackNeed] at hlo; omega) (by omega) (fun a ha => s5_scr (hbel a ha))
    (by omega) ?_ ?_ ?_ ?_ 0 V0 (by omega) hX3' ⟨fun _ => rfl, fun b => (hr b).sp, ?_, ?_, hJ0⟩
  · intro d b w R' pc' ps hJ hR
    exact bk_regs hz hJ hO' R' pc' ps fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl <;> exact hR _ (by decide) (by decide) (by decide) (by decide)
  · intro d b w hJ hd
    refine ⟨b_out hz hJ.br, fun a ha => ⟨(b_scr hz hJ.br a (hbel a ha)).1,
      (b_scr hz hJ.br a (hbel a ha)).2.1⟩, fun a ha => ?_⟩
    have hod : (ob + BitVec.ofNat 64 d).toNat = ob.toNat + d := toNat_add_ofNat _ _ (by omega)
    have ha' : InRange ob mo a := by unfold InRange at ha ⊢; rw [hod] at ha; omega
    obtain ⟨h1, -, h3⟩ := hW.orw b a ha'
    exact ⟨isRw_of_pv (hJ.pv a).1 (hJ.pv a).2 h1, fun hs => h3 (hbel a hs)⟩
  · intro d b w v hJ hd he
    exact bk_wr hz hJ hO' he
  · intro V hXV hpcV hspV h20V hJV
    exact h V (bk_bp6 hz hW hXV (fun b => (hpcV b).trans (by decide)) hJV)
  · intro b
    show (R2 b).read 20#5 = _
    simp only [R2]; rw [rws]; simp
  · intro b
    show (R2 b).read 19#5 = _
    simp only [R2]; rw [rwn _ _ (by decide), rws]; simp [ol]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `BR` across `OPENSSL_free` (`br_free`)

GENERIC `br_free`: `BR` at the `bl OPENSSL_free` with `Lx = A ++ [blk u m] ++ B` and the call's
`HeapCallPost` (footprint and freed range the block) and allocator invariant at
`eraseIdx (p.L ++ A).length` give `BR` at the return with `Lx = A ++ B` and the block's credits
back. `nfp_free`: what the call leaves alone (the frame, the other live blocks, the queue's
statics).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem pw_mid {X B : Live} {f : BitVec 64 × Nat}
    (h : (X ++ f :: B).Pairwise (fun e g => ∀ a, InRange e.1 e.2 a → ¬ InRange g.1 g.2 a)) :
    ∀ e ∈ X ++ B, ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  intro e he a ha hf
  rw [List.pairwise_append] at h
  rcases List.mem_append.1 he with he | he
  · exact h.2.2 e he f (List.mem_cons_self) a ha hf
  · rw [List.pairwise_cons] at h
    exact h.2.1.1 e he a hf ha

theorem lx_eq (L A B : Live) (f : BitVec 64 × Nat) : L ++ (A ++ [f] ++ B) = (L ++ A) ++ f :: B := by
  simp

theorem hcf_split {L : Live} {lo : BitVec 64} {w : State} {F : BitVec 64 → Prop} {a : BitVec 64}
    (h : HeapCallFp env L lo w F a) : HeapCallFp env L lo w (fun _ => False) a ∨ F a := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr h

/-- What `OPENSSL_free` of `blk u m` from a body state leaves alone. -/
theorem nfp_free (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {A B O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {w : State} {u : BitVec 64}
    (hr : BR H E C env p si mo ip (s b) (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c w) :
    (∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange (u - 8#64) (max m 1 + 8) a) ∧
    (∀ a, InLive (p.L ++ (A ++ B)) a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) ∧
    (∀ a, InRange (fq p) 0xa0 a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) ∧
    (∀ a, ErrStatic a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) := by
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hF : ∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => hr.lx (blk u m) (by simp) a ha
  have hpw := hl.1
  rw [lx_eq] at hpw
  have hd : ∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange (u - 8#64) (max m 1 + 8) a := by
    rintro a ⟨e, he, ha⟩
    refine pw_mid (X := p.L ++ A) (B := B) (f := blk u m) hpw e ?_ a ha
    simpa [List.append_assoc] using he
  have hL' : ∀ a, InLive (p.L ++ (A ++ [blk u m] ++ B)) a → ¬ env.others a ∧ ¬ InImage a :=
    fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, n2, n3⟩ := hcfp_not hz hr.sp hL'
  have sub : ∀ a, InLive (p.L ++ (A ++ B)) a → InLive (p.L ++ (A ++ [blk u m] ++ B)) a := by
    rintro a ⟨e, he, ha⟩
    refine ⟨e, ?_, ha⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl (Or.inl he))
    · exact Or.inr (Or.inr he)
  refine ⟨hF, hd, fun a ha h => ?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · rcases hcf_split h with h | h
    · exact n1 a (sub a ha) h
    · exact hd a ha h
  · rcases hcf_split h with h | h
    · exact n2 a ha h
    · exact (hF a h).2.1 ((lf hz).2.1 a ((fq_scr hz).1 a ha)).1
  · rcases hcf_split h with h | h
    · exact n3 a ha h
    · exact (hF a h).2.2 (errStatic_image ha)

/-- GENERIC: `BR` across `OPENSSL_free(u)` of the body's block `blk u m`. -/
theorem br_free (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {A B O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {w v : State} {u : BitVec 64}
    (hr : BR H E C env p si mo ip (s b) (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (hp : HeapCallPost env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo
      (InRange (u - 8#64) (max m 1 + 8)) (InRange (u - 8#64) (max m 1 + 8)) w v)
    (hi : H env ((p.L ++ (A ++ [blk u m] ++ B)).eraseIdx (p.L ++ A).length) p.R
      (bb + freePhysRefund (max m 1 + 8)) (nn + mapCountCost (max m 1 + 8))
      (tt + mapByteCost (max m 1 + 8)) v)
    (hek : EnvKept w v) :
    BR H E C env p si mo ip (s b) (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
      (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lf hz
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_facts hz.he
  obtain ⟨hF, hd, nL, nQ, nE⟩ := nfp_free hz hr
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w
      (InRange (u - 8#64) (max m 1 + 8)) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.2.1 a ha
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  obtain ⟨c1, c2, c3⟩ := cells_congr hq48 (fun a h1 _ => (hkp a (nQ a h1)).2.2) hr.sv
  have sub : ∀ e ∈ A ++ B, e ∈ A ++ [blk u m] ++ B := fun e he => by
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr he
  refine ⟨hp.1.2.2.1.trans hr.sp, ?_, ?_, fun e he a ha => hr.lx e (sub e he) a ha, ?_, ?_,
    envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩, c1, c2.trans hr.smo, c3.trans hr.ipf⟩
  · have e : (p.L ++ (A ++ [blk u m] ++ B)).eraseIdx (p.L ++ A).length = p.L ++ (A ++ B) := by
      rw [show p.L ++ (A ++ [blk u m] ++ B) = (p.L ++ A) ++ [blk u m] ++ B by simp, eraseIdx_mid]
      simp
    rw [e] at hi
    exact hi
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · refine memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hcf_split h with h | h
      · rcases h with h | h | h | h | h
        · exact Or.inl ⟨fun h' => h.1 (inLive_l h'), h.2.1, h.2.2⟩
        · exact Or.inr (Or.inl h)
        · rw [hr.sp] at h; exact Or.inr (Or.inr (Or.inl ((fq_scr hz).2.1 a h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact h.elim
      · exact Or.inl (hF a h)
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨inLive_l ha, hd a (inLive_l ha)⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha =>
      hkp a (nL a (inLive_l (hCx x hx a ha)))

/-- `BR` with fewer credits. -/
theorem br_mono (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt bb' nn' tt' c : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt c w)
    (h1 : bb' ≤ bb) (h2 : nn' ≤ nn) (h3 : tt' ≤ tt) :
    BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb' nn' tt' c w :=
  { hr with inv := hz.hH.mono env _ _ _ _ _ _ _ _ w hr.inv h1 h2 h3 }

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): GENERIC `OPENSSL_free` of a body block on `BAt` (`bfree`)

`bfree`: from `BAt (addMem (drvSec p false) M)` at a `bl OPENSSL_free` (offset `obl`, `x0 = u`,
`Lx = A ++ [blk u m] ++ B`, the prefix `max m 1`) to the return with `BR` at `Lx = A ++ B`, the
secrets `M` minus the block, registers `x19`-`x29`, the frame and the other live blocks kept.
REUSABLE by any `OPENSSL_free` of a body block (also scatter/gather/do_vec).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The code of the call: `bl OPENSSL_free` at offset `obl`. -/
structure FreeCode (obl : Nat) (offf : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offf)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offf = osslFreeAddr
  ra : BitVec.ofNat 64 (0x1001000 + obl + 4) ∈ returnSites osslFreeAddr
  lo : 0x1950 ≤ obl
  hi : obl + 4 < 0x3000
  al : obl % 4 = 0

/-- **GENERIC** `OPENSSL_free(u)` of the body's block `blk u m`. -/
theorem bfree (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    {M : BitVec 64 → Prop} {A B O' : Live} {u : BitVec 64} {m : Nat}
    (hML : ∀ a, M a → InLive (A ++ [blk u m] ++ B) a)
    (hMp : ∀ a, OsslPrefix u a → ¬ M a)
    {obl : Nat} {offf : BitVec 64} (hfc : FreeCode obl offf)
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false) M) (pcO obl) (A ++ [blk u m] ++ B)
      O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (h0 : ∀ b, (W b).regs.read 0#5 = u)
    (hpre : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ U : Bool → State,
      XI (addMem (drvSec p false) (fun a => M a ∧ ¬ InRange (u - 8#64) (max m 1 + 8) a)) U →
      (∀ b, BR H E C env p si mo ip (s b) (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
        (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c (U b)) →
      (∀ b, (U b).pc = pcO (obl + 4)) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) →
      (∀ b a, InRange (fq p) 0xa0 a ∨ InLive (p.L ++ (A ++ B)) a → (U b).mem.read8 a = (W b).mem.read8 a) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4⟩ := hfc
  obtain ⟨hin, hbel, hq48, hqal, hlo, -⟩ := fq_scr hz
  obtain ⟨hLo, hSc, hCx, -⟩ := lf hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = pcO (obl + 4) := by simp only [r, pcO, Nat.add_assoc]
  have hrne : r ≠ osslFreeAddr := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [r, osslFreeAddr, BitVec.toNat_ofNat] at this
    omega
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.r b).sp
  -- the block
  have hF : ∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => (hW.r false).lx (blk u m) (by simp) a ha
  have hprB : ∀ a, OsslPrefix u a → InRange (u - 8#64) (max m 1 + 8) a := fun a ha => by
    unfold OsslPrefix InRange at ha; unfold InRange; omega
  have hT : ∀ b, BR H E C env p si mo ip (s b) (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c
      (blS r osslFreeAddr (W b)) := fun b =>
    br_regs' hz (hW.r b) (fun a ha => by
      obtain ⟨e, he, hea⟩ := hO' a ha
      refine ⟨e, ?_, hea⟩
      simp only [List.mem_append, List.mem_singleton] at he ⊢
      rcases he with he | he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inl he))
      · exact Or.inr (Or.inr he)) _ _
  refine bl_step htl obl offf osslFreeAddr hdec (by omega) h4 (nl_29 obl hlo1 (by omega)) htgt
    hW.xi.good (fun b => hW.pc b) ?_
  refine xcall_free hz.hO htl env (p.L ++ (A ++ [blk u m] ++ B)) p.R bb nn tt (max m 1)
    (p.L ++ A).length p.stackLo u (xi_bl hW.xi r osslFreeAddr) hcl (fun _ => rfl)
    (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hqal) r
    (fun b => by show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws]) hra hrne
    (fun b => by show ((W b).regs.write 30#5 r).read 0#5 = u; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => (hT b).inv) (fun a ha => ?_) (fun b => ?_) (fun b a ha => ?_) (fun a ha => ?_)
    (fun b => b_hooks hz (hT b)) (fun a ha hs => ?_) ?_ (fun b => hpre b) (fun a ha hs => ?_) ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · show _ ≤ (W b).sp.toNat
      rw [hspW b]; simp only [osslStackNeed, heapStackNeed, ctxStackNeed] at hlo ⊢; omega
    · show (W b).sp.toNat ≤ _
      rw [hspW b]; omega
    · have ha' : stackBelow p.stackLo (fq p) a := by rw [← hspW b]; exact ha
      have := b_scr hz (hW.r b) a (hbel a ha')
      exact ⟨this.1, this.2.1⟩
  · have ha' : stackBelow p.stackLo (fq p) a := by rw [← hspW b]; exact ha
    exact (hSc a (hbel a ha')).1
  · have ha' : stackBelow p.stackLo (fq p) a := by rw [← hspW false]; exact ha
    exact Or.inl (Or.inr (hbel a ha'))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · obtain ⟨e, he, hea⟩ := hML a h
      exact ((blk_nf hz (hW.r false) he).2 a hea).2.2.1 hi
  · simp [blockAt, blk]
  · have hb := hF a (hprB a ha)
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact hb.1 (hCx x hx a hq)
    · exact hb.2.1 (hSc a h).1
    · exact hMp a ha h
  intro U hXU hpost hek
  have hab := fun b => (hpost b).1.1
  refine h U (xi_mono hXU ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩)
    (fun b => br_free hz (hT b) hO' (hpost b).1 (hpost b).2 (hek b).1) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun b a ha => ?_)
  · obtain ⟨h1 | h1, h2⟩ := ha
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
  · rw [(hab b).2.1, ← er]; show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws]
  · rw [(hab b).2.2.2.1 i h1 h2]
    show ((W b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · obtain ⟨-, -, nL, nQ, -⟩ := nfp_free hz (hT b)
    rcases ha with ha | ha
    · exact ((hpost b).1.2.1 a (nQ a ha)).2.2
    · exact ((hpost b).1.2.1 a (nL a ha)).2.2

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `bfree'` (free a buffer's block, its secret bytes gone) and
`bmov0` (`mov x0, xN` on `BAt`)

`bfree'`: `bfree` with the secrets `InRange u m' ∨ R` (`m' ≤ m`, `R` in the other blocks) going to
`R`. GENERIC.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `mov x0, xN` on `BAt`. -/
theorem bmov0 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {S : Secrets}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (o : Nat) (n : BitVec 5) (u : BitVec 64)
    (hdec : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr n) .LSL 0))
    (h1 : 0x1950 ≤ o) (h2 : o + 4 < 0x3000) (h4 : o % 4 = 0) (hn : (n == 31#5) = false)
    (hW : BAt H E C env p si mo ip s Y S (pcO o) Lx O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hu : ∀ b, (W b).regs.read n = u)
    (h : BAt H E C env p si mo ip s Y S (pcO (o + 4)) Lx O' Q' bb nn tt c
      (fun b => { W b with regs := (W b).regs.write 0#5 u, pc := pcO (o + 4) }) →
      TReach k (fun b => TokStop (s b)) (fun b => { W b with regs := (W b).regs.write 0#5 u, pc := pcO (o + 4) })
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  refine xstepR' htl o (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr n) .LSL 0)
    (fun b => (W b).regs.write 0#5 u) (pcO (o + 4)) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (nl_29 o h1 (by omega)) hW.xi (fun b => hW.pc b)
    (fun b => by rw [exec_movx _ _ _ rfl hn, hW.pc b, pc_add4 _ o rfl, hu b])
    (pubw (R := fun b => (W b).regs) (fun i hi => hW.xi.low.1 i hi) 0#5 (fun _ => u) (fun _ => rfl))
    (fun hX => h ⟨hX, fun _ => rfl, fun b => br_regs' hz (hW.r b) hO' _ _⟩)

/-- **GENERIC** `OPENSSL_free(u)` of `blk u m` whose secret bytes are `InRange u m'`. -/
theorem bfree' (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip)
    {R : BitVec 64 → Prop} {A B O' : Live} {u : BitVec 64} {m m' : Nat} (hm : m' ≤ m)
    (hR : ∀ a, R a → InLive (A ++ B) a)
    {obl : Nat} {offf : BitVec 64} (hfc : FreeCode obl offf)
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false) (fun a => InRange u m' a ∨ R a))
      (pcO obl) (A ++ [blk u m] ++ B) O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (h0 : ∀ b, (W b).regs.read 0#5 = u)
    (hpre : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ U : Bool → State, XI (addMem (drvSec p false) R) U →
      (∀ b, BR H E C env p si mo ip (s b) (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
        (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c (U b)) →
      (∀ b, (U b).pc = pcO (obl + 4)) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) →
      (∀ b a, InRange (fq p) 0xa0 a ∨ InLive (p.L ++ (A ++ B)) a → (U b).mem.read8 a = (W b).mem.read8 a) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hmem : blk u m ∈ A ++ [blk u m] ++ B := by simp
  have hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz (hW.r false) hmem).1
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  have hUin : ∀ a, InRange u m' a → InRange (u - 8#64) (max m 1 + 8) a := fun a ha => by
    unfold InRange at *; rw [hue]; have := Nat.le_max_left m 1; omega
  have hsub : ∀ a, InLive (A ++ B) a → InLive (A ++ [blk u m] ++ B) a := by
    rintro a ⟨e, he, hea⟩
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr he
  refine bfree hz (M := fun a => InRange u m' a ∨ R a) (fun a ha => ?_) (fun a ha hM => ?_) hfc hW hO'
    h0 hpre (fun U hX hU hpc hrg hm' => h U (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h,
      fun h => h, fun a ha => ?_⟩) hU hpc hrg hm')
  · rcases ha with ha | ha
    · exact ⟨blk u m, hmem, hUin a ha⟩
    · exact hsub a (hR a ha)
  · have hP : InRange (u - 8#64) (max m 1 + 8) a := by
      unfold OsslPrefix InRange at ha; unfold InRange; omega
    rcases hM with hM | hM
    · unfold OsslPrefix InRange at ha; unfold InRange at hM; rw [hue] at ha; omega
    · exact (nfp_free hz (hW.r false)).2.1 a (inLive_r (hR a hM)) hP
  · rcases ha with ha | ⟨ha | ha, hn⟩
    · exact Or.inl ha
    · exact absurd (hUin a ha) hn
    · exact Or.inr ha

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): the last three `OPENSSL_free`s, `0x1002e04` to `0x1002e1c`

```
1e04 mov  x0, x24          ; in
1e08 bl   OPENSSL_free
1e0c mov  x0, x22          ; ad
1e10 bl   OPENSSL_free
1e14 ldr  x0, [sp, #32]    ; nonce
1e18 bl   OPENSSL_free
1e1c …
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem fcI : FreeCode 0x1e08 0x3390#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcA : FreeCode 0x1e10 0x3388#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcN : FreeCode 0x1e18 0x3380#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcO : FreeCode 0x1e00 0x3398#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- A block's prefix is kept when the block's bytes are. -/
theorem pre_keep {m m' : Memory} {u : BitVec 64} {n : Nat}
    (hb : (u - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48)
    (h : ∀ a, InRange (blk u n).1 (blk u n).2 a → m'.read8 a = m.read8 a) :
    readLe m' (u - 8#64) 8 = readLe m (u - 8#64) 8 :=
  readLe_congr fun j hj => h _ ((blk_parts0 hb).2 j hj).1

/-- A block of `Lx` is in `InLive (p.L ++ Lx)`. -/
theorem blk_live {L Lx : Live} {u : BitVec 64} {n : Nat} (he : blk u n ∈ Lx) :
    ∀ a, InRange (blk u n).1 (blk u n).2 a → InLive (L ++ Lx) a :=
  fun a ha => ⟨_, List.mem_append_right _ he, ha⟩

/-- The frame's cell `fq + 0x20` (the nonce pointer) is kept when the frame is. -/
theorem nb_keep (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {m m' : Memory}
    (h : ∀ a, InRange (fq p) 0xa0 a → m'.read8 a = m.read8 a) :
    m'.read64 (fq p + 0x20#64) = m.read64 (fq p + 0x20#64) := by
  obtain ⟨-, -, hq48, -, -, -⟩ := fq_scr hz
  have e2 : (fq p + 0x20#64).toNat = (fq p).toNat + 0x20 := toNat_add_ofNat _ 0x20 (by omega)
  refine read64_congr (P := fun a => InRange (fq p + 0x20#64) 8 a) (fun a ha => h a ?_) _
    (fun i hi => inRange_off _ _ _ hi (by rw [e2]; omega))
  unfold InRange at ha ⊢; rw [e2] at ha; omega

theorem live_mono {L A B : Live} (h : ∀ e ∈ A, e ∈ B) : ∀ a, InLive (L ++ A) a → InLive (L ++ B) a := by
  rintro a ⟨e, he, hea⟩
  refine ⟨e, ?_, hea⟩
  rcases List.mem_append.1 he with he | he
  · exact List.mem_append_left _ he
  · exact List.mem_append_right _ (h e he)

/-- **The last three frees**, `0x1002e04` to `0x1002e1c`. -/
theorem free3 (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib : BitVec 64}
    {N O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (addMem (drvSec p false)
        (fun a => InRange ib (rqIn il mo ip) a ∨ (InRange ab ad a ∨ (InRange nb nl a ∨ False))))
      (pcO 0x1e04) ([blk nb nl, blk ab ad] ++ [blk ib (rqIn il mo ip)] ++ N) O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ N) a)
    (h22 : ∀ b, (W b).regs.read 22#5 = ab) (h24 : ∀ b, (W b).regs.read 24#5 = ib)
    (hnbm : ∀ b, (W b).mem.read64 (fq p + 0x20#64) = nb)
    (hpn : ∀ b, readLe (W b).mem (nb - 8#64) 8 = max nl 1)
    (hpa : ∀ b, readLe (W b).mem (ab - 8#64) 8 = max ad 1)
    (hpi : ∀ b, readLe (W b).mem (ib - 8#64) 8 = max (rqIn il mo ip) 1)
    (h : ∀ V : Bool → State, BAt H E C env p si mo ip s Y (drvSec p false) 0x1002e1c#64 N O' Q'
        (bb + mallocPhysCost (max (rqIn il mo ip) 1 + 8) + mallocPhysCost (max ad 1 + 8) +
          mallocPhysCost (max nl 1 + 8))
        (nn + mapCountCost (max (rqIn il mo ip) 1 + 8) + mapCountCost (max ad 1 + 8) +
          mapCountCost (max nl 1 + 8))
        (tt + mapByteCost (max (rqIn il mo ip) 1 + 8) + mapByteCost (max ad 1 + 8) +
          mapByteCost (max nl 1 + 8)) c V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hmN : blk nb nl ∈ ([blk nb nl, blk ab ad] ++ [blk ib (rqIn il mo ip)] ++ N) := by simp
  have hmA : blk ab ad ∈ ([blk nb nl, blk ab ad] ++ [blk ib (rqIn il mo ip)] ++ N) := by simp
  have hbN : (nb - 8#64).toNat + (max nl 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz (hW.r false) hmN).1
  have hbA : (ab - 8#64).toNat + (max ad 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (blk_nf hz (hW.r false) hmA).1
  have hOx : ∀ (A : Live), ∀ a, InLive O' a → InLive (p.L ++ (A ++ N)) a := fun A a ha =>
    live_mono (fun e he => List.mem_append_right _ he) a (hO' a ha)
  -- mov x0, x24
  refine bmov0 hz 0x1e04 24#5 ib rfl (by decide) (by decide) (by decide) rfl hW
    (fun a ha => live_mono (fun e he => by simp [he]) a (hO' a ha)) h24 ?_
  intro hW1
  -- free(in)
  refine bfree' hz (A := [blk nb nl, blk ab ad]) (B := N) (m' := rqIn il mo ip) (Nat.le_refl _)
    (R := fun a => InRange ab ad a ∨ (InRange nb nl a ∨ False)) (fun a ha => ?_) fcI hW1
    (hOx _) (fun b => rws _ _ _) (fun b => hpi b) ?_
  · rcases ha with ha | ha | ha
    · exact ⟨_, by simp, (blk_parts0 hbA).1 a ha⟩
    · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
    · exact ha.elim
  intro U1 hX1 hU1 hpc1 hrg1 hm1
  have k1 : ∀ b a, InRange (fq p) 0xa0 a ∨ InLive (p.L ++ ([blk nb nl, blk ab ad] ++ N)) a →
      (U1 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => hm1 b a ha
  -- mov x0, x22
  refine bmov0 hz 0x1e0c 22#5 ab rfl (by decide) (by decide) (by decide) rfl
    ⟨hX1, fun b => hpc1 b, hU1⟩ (hOx _)
    (fun b => (hrg1 b 22#5 (by decide) (by decide)).trans (by
      show ((W b).regs.write 0#5 ib).read 22#5 = ab
      rw [rwn _ _ (by decide)]; exact h22 b)) ?_
  intro hW2
  -- free(ad)
  refine bfree' hz (A := [blk nb nl]) (B := N) (m' := ad) (Nat.le_refl _)
    (R := fun a => InRange nb nl a ∨ False) (fun a ha => ?_) fcA hW2
    (hOx _) (fun b => rws _ _ _) (fun b => ?_) ?_
  · rcases ha with ha | ha
    · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
    · exact ha.elim
  · show readLe (U1 b).mem (ab - 8#64) 8 = max ad 1
    rw [pre_keep hbA (fun a ha => k1 b a (Or.inr (blk_live (by simp) a ha)))]
    exact hpa b
  intro U2 hX2 hU2 hpc2 hrg2 hm2
  -- ldr x0, [sp, #32]
  have hsa : ∀ (w : State), w.sp = fq p → w.spAligned = true := fun w hw => by
    show ((w.sp &&& 0b1111#64) == 0#64) = true
    rw [hw]; exact spAligned_of (fq_scr hz).2.2.2.1
  refine xLp htl 0x1e14 .W64 .X64 0#5 (.Offset .sp 0x20#64) (fq p + 0x20#64) nb rfl (by decide)
    (by decide) (by decide) rfl hX2 (fun b => hpc2 b)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hU2 b).sp)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U2 b).sp + _, _) = _
      rw [(hU2 b).sp])
    (fun b => canRead_rw (fq_rw hz (hU2 b) 0x20 8 (by omega)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [nb_keep hz (fun a ha => hm2 b a (Or.inl ha))]
      show (U1 b).mem.read64 _ = nb
      rw [nb_keep hz (fun a ha => k1 b a (Or.inl ha))]
      exact hnbm b) ?_
  intro hX3
  -- free(nonce)
  refine bfree' hz (A := []) (B := N) (m' := nl) (Nat.le_refl _) (R := fun _ => False)
    (fun a ha => ha.elim) fcN ⟨hX3, fun _ => rfl, fun b => br_regs' hz (hU2 b) (hOx _) _ _⟩
    (hOx []) (fun b => rws _ _ _) (fun b => ?_) ?_
  · show readLe (U2 b).mem (nb - 8#64) 8 = max nl 1
    rw [pre_keep hbN (fun a ha => hm2 b a (Or.inr (blk_live (by simp) a ha)))]
    show readLe (U1 b).mem (nb - 8#64) 8 = max nl 1
    rw [pre_keep hbN (fun a ha => k1 b a (Or.inr (blk_live (by simp) a ha)))]
    exact hpn b
  intro U3 hX4 hU3 hpc3 _ _
  refine h U3 ⟨xi_mono hX4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩,
    fun b => hpc3 b, fun b => hU3 b⟩
  rcases ha with ha | ha
  · exact ha
  · exact ha.elim

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): **`b_free_pf`**, the four `OPENSSL_free`s, `0x1002df4` to
`0x1002e1c`

```
1df4 ldr  w8, [sp, #28]    ; ip ? 0 : 1
1df8 cbz  w8, 1e04
1dfc mov  x0, x25          ; out (not in place)
1e00 bl   OPENSSL_free
1e04 …                     ; free3: in, ad, nonce
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- **`b_free`**: the four `OPENSSL_free`s, `0x1002df4` to `0x1002e1c`. -/
theorem b_free_pf (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002df4#64 W)
    (h : ∀ V : Bool → State,
      BAt H E C env p si mo ip s Y (drvSec p false) 0x1002e1c#64 N (p.O ++ N) Q2
        (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
        (p.t - firstOf N * errFirstBytes) (nl + ad + il) V →
      (p.O ≠ [] → N = []) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨-, -, hq48, hqal, -, -⟩ := fq_scr hz
  have hOL := (lf hz).2.2.2
  have hO : ∀ (A : Live), ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ (A ++ N)) a := by
    rintro A a ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact inLive_l (hOL a ⟨e, he, hea⟩)
    · exact ⟨e, List.mem_append_right _ (List.mem_append_right _ he), hea⟩
  have hO3 : ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ N) a := by
    rintro a ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact inLive_l (hOL a ⟨e, he, hea⟩)
    · exact ⟨e, List.mem_append_right _ he, hea⟩
  have hX0 : XI (addMem (drvSec p false) (fun a => InRange ob mo a ∨ (InRange ib il a ∨
      (InRange ab ad a ∨ (InRange nb nl a ∨ False))))) W :=
    xi_mono hW.ba.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with (((h1 | h1) | h1) | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl h1)⟩
  have hspW : ∀ b, (W b).sp = fq p := fun b => (hW.ba.r b).sp
  have hsa : ∀ (w : State), w.sp = fq p → w.spAligned = true := fun w hw => by
    show ((w.sp &&& 0b1111#64) == 0#64) = true
    rw [hw]; exact spAligned_of hqal
  -- block bounds
  have hbB : ∀ {x : BitVec 64} {n : Nat}, blk x n ∈ A4 nb ab ib ob nl ad il mo ip ++ N →
      (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 := fun hm => by
    simpa [blk] using (blk_nf hz (hW.ba.r false) hm).1
  have hbN := hbB (x := nb) (n := nl) (by simp [A4, A3])
  have hbA := hbB (x := ab) (n := ad) (by simp [A4, A3])
  have hbI := hbB (x := ib) (n := rqIn il mo ip) (by simp [A4, A3])
  -- ldr w8, [sp, #28]
  refine xLp htl 0x1df4 .W32 .W32 8#5 (.Offset .sp 0x1c#64) (fq p + 0x1c#64)
    (if ip then 0#64 else 1#64) rfl (by decide) (by decide) (by decide) rfl hX0
    (fun b => (hW.ba.pc b).trans rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact hsa _ (hspW b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((W b).sp + _, _) = _
      rw [hspW b])
    (fun b => canRead_rw (fq_rw hz (hW.ba.r b) 0x1c 4 (by omega)))
    (fun b => ld32ip ip (hW.ba.r b).ipf) ?_
  intro hX1
  have hsub : ∀ (R : RegFile) (b : Bool) (i : BitVec 5), 19 ≤ i.toNat → (R.write 8#5 (if ip then 0#64 else 1#64)).read i = R.read i :=
    fun R b i h1 => rwn _ _ (fun e => by subst e; simp at h1)
  -- the in-block's secret bytes `InRange ib il` lie in `InRange ib (rqIn il mo ip)`
  have hil : ∀ a, InRange ib il a → InRange ib (rqIn il mo ip) a := fun a ha => by
    unfold InRange at *; unfold rqIn; cases ip <;> simp <;> omega
  cases ip
  · -- not in place: cbz not taken
    refine xstepR' htl 0x1df8 (.cbz .W32 false (.gpr 8#5) 0xc#64)
      (fun b => (W b).regs.write 8#5 (if false then 0#64 else 1#64)) (pcO 0x1dfc) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1df8 (by decide) (by decide)) hX1
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ false (by
          show ((W b).regs.write 8#5 (if false then 0#64 else 1#64)).read 8#5 = _
          rw [rws])]
        rfl)
      (fun i hi => hX1.low.1 i hi) ?_
    intro hX2
    -- mov x0, x25
    refine bmov0 hz 0x1dfc 25#5 ob rfl (by decide) (by decide) (by decide) rfl
      ⟨hX2, fun _ => rfl, fun b => br_regs' hz (hW.ba.r b) (hO _) _ _⟩ (hO _)
      (fun b => (hsub _ b 25#5 (by decide)).trans (hW.x25 b)) ?_
    intro hW3
    -- free(out)
    have hmO : blk ob mo ∈ A4 nb ab ib ob nl ad il mo false ++ N := by simp [A4, A3]
    have hbO := hbB hmO
    refine bfree' hz (A := A3 nb ab ib nl ad il mo false) (B := N) (m' := mo) (Nat.le_refl _)
      (R := fun a => InRange ib il a ∨ (InRange ab ad a ∨ (InRange nb nl a ∨ False)))
      (fun a ha => ?_) fcO hW3 (hO _) (fun b => rws _ _ _) (fun b => hW.po rfl b) ?_
    · rcases ha with ha | ha | ha | ha
      · exact ⟨_, by simp [A3], (blk_parts0 hbI).1 a (hil a ha)⟩
      · exact ⟨_, by simp [A3], (blk_parts0 hbA).1 a ha⟩
      · exact ⟨_, by simp [A3], (blk_parts0 hbN).1 a ha⟩
      · exact ha.elim
    intro U hXU hU hpcU hrgU hmU
    have kU : ∀ b {x : BitVec 64} {n : Nat}, blk x n ∈ A3 nb ab ib nl ad il mo false →
        (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 →
        readLe (U b).mem (x - 8#64) 8 = readLe (W b).mem (x - 8#64) 8 := fun b x n hm hb =>
      pre_keep hb (fun a ha => hmU b a (Or.inr (blk_live (List.mem_append_left _ hm) a ha)))
    refine free3 hz (nb := nb) (ab := ab) (ib := ib) (N := N)
      ⟨xi_mono hXU ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hil a h1))
        · exact Or.inr (Or.inr h1)⟩, fun b => hpcU b, fun b => hU b⟩ hO3
      (fun b => (hrgU b 22#5 (by decide) (by decide)).trans (by
        show (((W b).regs.write 8#5 _).write 0#5 ob).read 22#5 = ab
        rw [rwn _ _ (by decide), hsub _ b 22#5 (by decide)]; exact hW.x22 b))
      (fun b => (hrgU b 24#5 (by decide) (by decide)).trans (by
        show (((W b).regs.write 8#5 _).write 0#5 ob).read 24#5 = ib
        rw [rwn _ _ (by decide), hsub _ b 24#5 (by decide)]; exact hW.x24 b))
      (fun b => (nb_keep hz (fun a ha => hmU b a (Or.inl ha))).trans (hW.nbm b))
      (fun b => (kU b (by simp [A3]) hbN).trans (hW.pn b))
      (fun b => (kU b (by simp [A3]) hbA).trans (hW.pa b))
      (fun b => (kU b (by simp [A3]) hbI).trans (hW.pi b)) ?_
    intro V hV
    refine h V ⟨hV.xi, hV.pc, fun b => br_mono hz (hV.r b) ?_ ?_ ?_⟩ hW.nO
    · rw [show A4 nb ab ib ob nl ad il mo false = A3 nb ab ib nl ad il mo false ++ [blk ob mo] from rfl,
        costP_snoc, costP_A3]
      simp only [blk]; omega
    · rw [show A4 nb ab ib ob nl ad il mo false = A3 nb ab ib nl ad il mo false ++ [blk ob mo] from rfl,
        costC_snoc, costC_A3]
      simp only [blk]; omega
    · rw [show A4 nb ab ib ob nl ad il mo false = A3 nb ab ib nl ad il mo false ++ [blk ob mo] from rfl,
        costB_snoc, costB_A3]
      simp only [blk]; omega
  · -- in place: cbz taken
    have hob : ob = ib := hW.oip rfl
    subst hob
    refine xstepR' htl 0x1df8 (.cbz .W32 false (.gpr 8#5) 0xc#64)
      (fun b => (W b).regs.write 8#5 (if true then 0#64 else 1#64)) (pcO 0x1e04) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (nl_29 0x1df8 (by decide) (by decide)) hX1
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ true (by
          show ((W b).regs.write 8#5 (if true then 0#64 else 1#64)).read 8#5 = _
          rw [rws])]
        rfl)
      (fun i hi => hX1.low.1 i hi) ?_
    intro hX2
    have hA4 : A4 nb ab ob ob nl ad il mo true ++ N = [blk nb nl, blk ab ad] ++ [blk ob (rqIn il mo true)] ++ N := by
      simp [A4, A3]
    have hmo : ∀ a, InRange ob mo a → InRange ob (rqIn il mo true) a := fun a ha => by
      unfold InRange at *; unfold rqIn; simp; omega
    have hbr : ∀ b, BR H E C env p si mo true (s b) (Y b) ([blk nb nl, blk ab ad] ++ [blk ob (rqIn il mo true)] ++ N)
        (p.O ++ N) Q2 (p.b - costP (A4 nb ab ob ob nl ad il mo true) - firstOf N * errFirstPhys)
        (p.n - costC (A4 nb ab ob ob nl ad il mo true) - firstOf N * errFirstCount)
        (p.t - costB (A4 nb ab ob ob nl ad il mo true) - firstOf N * errFirstBytes) (nl + ad + il)
        { W b with regs := (W b).regs.write 8#5 (if true then 0#64 else 1#64), pc := pcO 0x1e04 } := fun b => by
      rw [← hA4]
      exact br_regs' hz (hW.ba.r b) (hO _) _ _
    refine free3 hz (nb := nb) (ab := ab) (ib := ob) (N := N)
      ⟨xi_mono hX2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hmo a h1))
        · exact Or.inr (Or.inl (hil a h1))
        · exact Or.inr (Or.inr h1)⟩, fun _ => rfl, hbr⟩ hO3
      (fun b => (hsub _ b 22#5 (by decide)).trans (hW.x22 b))
      (fun b => (hsub _ b 24#5 (by decide)).trans (hW.x24 b))
      (fun b => hW.nbm b) (fun b => hW.pn b) (fun b => hW.pa b) (fun b => hW.pi b) ?_
    intro V hV
    refine h V ⟨hV.xi, hV.pc, fun b => br_mono hz (hV.r b) ?_ ?_ ?_⟩ hW.nO
    · rw [show A4 nb ab ob ob nl ad il mo true = A3 nb ab ob nl ad il mo true by simp [A4], costP_A3]
      omega
    · rw [show A4 nb ab ob ob nl ad il mo true = A3 nb ab ob nl ad il mo true by simp [A4], costC_A3]
      omega
    · rw [show A4 nb ab ob ob nl ad il mo true = A3 nb ab ob nl ad il mo true by simp [A4], costB_A3]
      omega


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `b_fin` facts — the interpreter's step (`rep_fin`), the
contexts kept (`c_at`), `DrvBlocks` at the next parameter (`drvBlocks_next`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- Any context of the token's entry, at `Y`. -/
theorem c_at (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) (b : Bool) {x : SlotPub}
    (hx : x ∈ p.ctxs) {c : Ctx} (hc : C env x.q c (s b)) : C env x.q c (Y b) := by
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem hz.he b
  have hl := fun a (ha : CtxObj x.q a) => ctxObj_live hz.hH hd hx ha
  have hn := bfp_not hz.hH hd (q := x.q) hl
  refine hz.hC.frame env _ c (s b) (Y b) hc fun a ha => hz.hY.w.fr b a fun h => ?_
  have hL := (hl a ha).1
  have hno := (hn.2.2.2 a hL).1
  rcases h with h | h
  · exact hno (hreg a (Or.inr h)).1
  · exact hno (hreg a (Or.inl (slot_mainFrame h48 h))).1

/-- `DrvBlocks` after the token: the queue's first-use blocks `N` (nonempty, off `p.L`) added. -/
theorem drvBlocks_next {N : Live} {Q' : List (BitVec 32)} (hB : DrvBlocks p)
    (hpw : (p.L ++ N).Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (hne : ∀ e ∈ N, 0 < e.2) (hNL : ∀ e ∈ N, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a) :
    DrvBlocks (errNext p N Q') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have nL : ∀ e ∈ N, e ∉ p.L := fun e he hL =>
    hNL e he e.1 (inRange_self (hne e he)) ⟨e, hL, inRange_self (hne e he)⟩
  have hpN : N.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) :=
    (List.pairwise_append.1 hpw).2.1
  have nN : N.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpN
    intro e f he _ h hef
    subst hef
    exact h e.1 (inRange_self (hne e he)) (inRange_self (hne e he))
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

theorem takeAll3 (stdin : Bytes) (st : St) (a b c : Nat) (h : st.pos + a + b + c ≤ stdin.length) :
    takeAll stdin st [a, b, c] = some ([(stdin.drop st.pos).take a, (stdin.drop (st.pos + a)).take b,
      (stdin.drop (st.pos + a + b)).take c], { st with pos := st.pos + a + b + c }) := by
  have h1 : st.pos + a ≤ stdin.length := by omega
  have h2 : st.pos + a + b ≤ stdin.length := by omega
  simp [takeAll, take?, h1, h2, h]

/-- **The interpreter's step**: every state the entry represents steps on the token (the slot's
context live, the three reads within standard input) to one the body state `w` (`c = nl+ad+il`)
represents at `pNext`. -/
theorem rep_fin (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt : Nat} {w : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) Lx O' Q' bb nn tt (nl + ad + il) w) (N : Live)
    (Q2 : List (BitVec 32)) :
    ∀ st, DrvRep C env p (s b) st → ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧
      DrvRep C env (pNext p N Q2 (nl + ad + il)) w st' := by
  intro st hst
  obtain ⟨y, hy, hyz, -, -, -⟩ := sq_facts hz.hY
  obtain ⟨c, hc, -, -, -, hcz⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hcz' : c.zeroed = false := hcz.trans hyz
  have hle : st.pos + nl + ad + il ≤ (s b).os.fs.stdin.length := by
    have := hr.cle
    rw [hz.hY.w.os b] at this
    rw [hst.1]; omega
  have hbs := takeAll3 (s b).os.fs.stdin st nl ad il hle
  have hrep : DrvRep C env (pNext p N Q2 (nl + ad + il)) w { st with pos := st.pos + nl + ad + il } := by
    refine ⟨by show st.pos + nl + ad + il = p.pos + (nl + ad + il); rw [hst.1]; omega, hst.2.1,
      fun x hx => ?_⟩
    have hr0 := hst.2.2 x hx
    obtain ⟨x1, x2⟩ := x
    cases x1 with
    | none => cases x2 <;> simpa [SlotRep] using hr0
    | some y' =>
      cases x2 with
      | none => simp [SlotRep] at hr0
      | some c' =>
        obtain ⟨h1, r2, r3, r4⟩ := hr0
        have hy' : y' ∈ p.ctxs := mem_ctxs (List.of_mem_zip hx).1
        exact ⟨hr.ck y' hy' c' (c_at hz b hy' h1), r2, r3, r4⟩
  have hsl : slot? st si false = some c := by
    unfold slot?; rw [hc]; simp [hcz']
  unfold tokStep
  rw [hz.hY.tok]
  cases sealing
  · refine ⟨_, some (openOk c (((s b).os.fs.stdin.drop st.pos).take nl)
      (((s b).os.fs.stdin.drop (st.pos + nl)).take ad) (((s b).os.fs.stdin.drop (st.pos + nl + ad)).take il) mo),
      ?_, hrep⟩
    simp only [Option.bind_some, if_false, Bool.false_eq_true, stepTok, hsl, hbs]
    rfl
  · refine ⟨_, none, ?_, hrep⟩
    simp only [Option.bind_some, if_true, stepTok, hsl, hbs]
    rfl

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `TokPostM` at `main`'s next-token tail (`tpm_fin`)

From a body state `w` at the frees' end (`Lx = N`, `O' = p.O ++ N`, the credits less the queue's
first use, standard input `nl + ad + il` on), any state `F` with `w`'s memory, OS state and
thread pointer at `main`'s stack pointer satisfies `TokPostM` at `pNext p N Q2 (nl + ad + il)`,
provided the queue's first-use blocks are nonempty (`hne`; see the progress file: `b_fin`'s
interface lacks this fact).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem tpm_fin (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {N : Live}
    {Q2 : List (BitVec 32)} (hne : ∀ e ∈ N, 0 < e.2) (hN : p.O ≠ [] → N = []) {b : Bool}
    {w F : State}
    (hr : BR H E C env p si mo ip (s b) (Y b) N (p.O ++ N) Q2 (p.b - firstOf N * errFirstPhys)
      (p.n - firstOf N * errFirstCount) (p.t - firstOf N * errFirstBytes) (nl + ad + il) w)
    (hFm : F.mem = w.mem) (hFtp : F.tpidrEl0 = w.tpidrEl0) (hFos : F.os = w.os)
    (hFsp : F.sp = p.sp) (hFst : F.status = .Running) (hFdit : F.dit = true) :
    TokPostM H E env p (pNext p N Q2 (nl + ad + il)) (s b) F := by
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp0 : (s b).sp = p.sp := hd.2.1
  obtain ⟨y, -, -, hyc, hq, -⟩ := sq_facts hz.hY
  have hn := bfp_not hz.hH hd (sq_live hz b)
  obtain ⟨hmf, hpk, htp, hstd⟩ := bfr hz hr
  have hos : (Y b).os = (s b).os := hz.hY.w.os b
  have hOL := (lf hz).2.2.2
  have hLo := (lf hz).1
  have hpr := hz.he.2.2.2.2.1 b
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t :=
    ⟨hpr.2.1, hpr.2.2.1, hpr.2.2.2.1⟩
  -- the allocator and queue at `F`
  have hHF : ∀ G : State, G.mem = w.mem → G.os.brk = w.os.brk → G.os.brkStart = w.os.brkStart →
      G.os.physMemAvail = w.os.physMemAvail → G.tpidrEl0 = w.tpidrEl0 →
      H env (p.L ++ N) p.R (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
        (p.t - firstOf N * errFirstBytes) G := fun G hm h1 h2 h3 h4 =>
    hz.hH.frame env _ _ _ _ _ w G hr.inv ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm], h1, h2, h3, h4⟩
  have hEF : ∀ G : State, G.mem = w.mem → G.tpidrEl0 = w.tpidrEl0 → E env (p.O ++ N) Q2 G :=
    fun G hm h4 => hz.hE.frame env _ _ w G hr.einv ⟨fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, h4⟩
  -- the blocks
  have hpw := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  have hB' : DrvBlocks (errNext p N Q2) :=
    drvBlocks_next hd.2.2.2.2.1 hpw hne (fun e he a ha => (hr.lx e he a ha).1)
  -- memory since the entry
  have kF : ∀ a, ¬ (slot p a ∨ BFp env p (sq p si) a) → F.mem.read8 a = (s b).mem.read8 a :=
    fun a ha => by rw [hFm]; exact (hmf a ha).2.2
  let F' : State := { F with os := { F.os with fs := (s b).os.fs } }
  have hDM := drvMem_genCtx hz.hH hd hyc (p.L ++ N) (p.O ++ N) _ _ _ Q2
    (hHF F' hFm (by show F.os.brk = _; rw [hFos]) (by show F.os.brkStart = _; rw [hFos])
      (by show F.os.physMemAvail = _; rw [hFos]) hFtp)
    (hEF F' hFm hFtp) hB' hFst (hFsp.trans hsp0.symm)
    (fun a ha => by
      show F.mem.perm a = _ ∧ F.mem.vmMeta a = _
      rw [hFm]
      rcases ha with ha | ha | ha
      · exact hpk a (Or.inl ha)
      · exact hpk a (Or.inr (Or.inl ha))
      · exact hpk a (Or.inr (Or.inr ha.1)))
    (fun a ho hns => kF a (fun h => by
      rcases h with h | h
      · exact hns (Or.inl (slot_mainFrame h48 h))
      · exact hn.1 a ho (fun h' => hns (Or.inr h')) h))
    (fun a ha => by show F.mem.read8 a = _; rw [hFm]; exact b_glob hz hr a ha)
    (fun a hL hO hc => kF a (fun h => by
      rcases h with h | h
      · exact (hLo a hL).1 (hreg a (Or.inl (slot_mainFrame h48 h))).1
      · exact hn.2.2.1 a hL hO (by rw [hq]; exact hc) h))
    rfl (hFtp.trans htp)
  obtain ⟨-, -, -, -, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    -, -, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hDM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dIn, dOut, -⟩ := hd
  -- credits
  have hcrd : p.b + drvUsedPhys p ≤ (errNext p N Q2).b + drvUsedPhys (errNext p N Q2) ∧
      p.n + drvUsedCount p ≤ (errNext p N Q2).n + drvUsedCount (errNext p N Q2) ∧
      p.t + drvUsedBytes p ≤ (errNext p N Q2).t + drvUsedBytes (errNext p N Q2) := by
    by_cases hN0 : N = []
    · subst hN0
      simp [errNext, firstOf, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock,
        DrvArgs.ctxs]
    · have hO : p.O = [] := Classical.byContradiction fun h => hN0 (hN h)
      have hcr' := hcr
      simp only [drvNeedPhys, drvNeedCount, drvNeedBytes, errIfFirst, hO, if_true] at hcr'
      simp only [errNext, firstOf, hN0, if_false, drvUsedPhys, drvUsedCount, drvUsedBytes, hO,
        List.nil_append, if_true, DrvArgs.tableBlock, DrvArgs.ctxs]
      omega
  refine ⟨⟨fun a ha => ?_, hFtp.trans htp, ?_, ?_, ?_, fun fd h0 _ => ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, hFdit.trans (tokEntry_drvAt hz.he b).2.1.symm, Or.inl rfl,
    hcrd.1, hcrd.2.1, hcrd.2.2,
    ⟨hFst, hFsp, hHF F hFm (by rw [hFos]) (by rw [hFos]) (by rw [hFos]) hFtp, hEF F hFm hFtp, dB, dPre,
      dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb, ?_, ?_, dReg, dAo, dDis, dExit, dAl,
      dLo, dHi⟩⟩
  · -- the frame
    rw [hFm]
    refine (hmf a fun h => ha ?_)
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 h))))
    · rcases h with h | h | h | h | h | h | h
      · exact Or.inl ⟨h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (hLo a (hOL a h))
      · exact Or.inl (hLo a (sq_live hz b a h).1)
  · rw [hFos, hr.osk.1, hos]
  · rw [hFos, hr.entries, hos]
  · rw [hFos, hstd]
  · rw [hFos, hr.fds fd h0, hos]
  · rw [hFos, hr.osk.2.1, hos]
  · rw [hFos, hr.osk.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.2, hos]
  · -- standard input's descriptor
    obtain ⟨e, he1, he2⟩ := hr.fd0
    obtain ⟨e0, h1, h2, h3, h4⟩ := dIn
    rw [hos, h1] at he1
    cases he1
    exact ⟨{ e with offset := p.pos + (nl + ad + il) }, by rw [hFos]; exact he2, h2, h3, rfl⟩
  · rw [hFos, hr.fds 1#64 (by decide), hos]; exact dOut

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `b_fin_pf'` — `return 1`, the epilogue, `main`'s `cbnz`, the
next-token tail

```
1002e1c mov  w0, #1
1002e20 b    10029bc            ; dso_epi, ret to 0x1001bb0
1001bb0 cbnz w0, 1001c24        ; next_tail19
```
`b_fin_pf'` has `b_fin`'s type plus the hypothesis `hne : ∀ e ∈ N, 0 < e.2` (the queue's
first-use blocks are nonempty), which `DrvBlocks` at the next parameter (`(p.L ++ N).Nodup`)
needs and which `b_fin`'s interface does not carry (see the progress file).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- The epilogue's restored registers `x19`-`x29` other than `x27` are the token entry's. -/
theorem epi_cs (p : DrvArgs) (s0 : State) (R : RegFile) (i : BitVec 5) (h1 : 19 ≤ i.toNat)
    (h2 : i.toNat ≤ 29) (h3 : i ≠ 27#5) : (epiRegs p s0 R).read i = s0.regs.read i := by
  have e : i = BitVec.ofNat 5 i.toNat := by simp
  generalize i.toNat = n at e h1 h2
  subst e
  have : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨
    n = 29 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl h3 | simp [epiRegs, rd_w]

/-- **`b_fin`** with the nonempty first-use blocks `hne`. -/
theorem b_fin_pf' (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {N : Live}
    {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : BAt H E C env p si mo ip s Y (drvSec p false) 0x1002e1c#64 N (p.O ++ N) Q2
        (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
        (p.t - firstOf N * errFirstBytes) (nl + ad + il) W)
    (hN : p.O ≠ [] → N = []) (hne : ∀ e ∈ N, 0 < e.2) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨-, -, hq48, hqal, -, -⟩ := fq_scr hz
  have hd := tokEntry_drvMem hz.he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
    (hd false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- mov w0, #1
  refine xstepR' htl 0x1e1c (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b => (W b).regs.write 0#5 1#64) (pcO 0x1e20) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (nl_29 0x1e1c (by decide) (by decide)) hW.xi (fun b => (hW.pc b).trans rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hW.pc b]; rfl)
    (pubw (R := fun b => (W b).regs) (fun i hi => hW.xi.low.1 i hi) 0#5 (fun _ => 1#64) (fun _ => rfl)) ?_
  intro hX1
  -- b 0x10029bc
  refine xstepR' htl 0x1e20 (.b 0xfffffffffffffb9c#64) (fun b => (W b).regs.write 0#5 1#64)
    0x10029bc#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (nl_29 0x1e20 (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b]
      dsimp only
      rw [show pcO 0x1e20 + 0xfffffffffffffb9c#64 = 0x10029bc#64 by decide])
    (fun i hi => hX1.low.1 i hi) ?_
  intro hX2
  -- the epilogue
  refine dso_epi htl hX2.good (fun _ => rfl) (fun b => (hW.r b).sp) hqal
    (fun b => fq_rw hz (hW.r b) 0x40 0x60 (by omega)) (fun b => (hW.r b).sv) ?_
  let U : Bool → State := fun b =>
    { { { W b with regs := (W b).regs.write 0#5 1#64, pc := pcO 0x1e20 } with
      regs := (W b).regs.write 0#5 1#64, pc := 0x10029bc#64 } with
      regs := epiRegs p (s b) ((W b).regs.write 0#5 1#64), sp := p.sp, pc := 0x1001bb0#64 }
  have hXU : XI (drvSec p false) U := by
    refine xi_congr (fun b => rfl) (xi_regs hX2 (fun b => epiRegs p (s b) ((W b).regs.write 0#5 1#64))
      p.sp 0x1001bb0#64 (fun b => (W b).pstate) (fun i hi => ?_) (fun h => absurd trivial h))
    exact epiRegs_pub p (fun j hj => hz.he.2.2.2.2.2.1 j (by simp [drvSec]; omega))
      (fun j hj => hX2.low.1 j (by simp [drvSec]; omega)) i (by simpa [drvSec] using hi)
  show TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)
  have hx0 : ∀ b, (U b).regs.read 0#5 = 1#64 := fun b => by
    show (epiRegs p (s b) ((W b).regs.write 0#5 1#64)).read 0#5 = 1#64
    simp [epiRegs, rd_w]
  -- cbnz w0, 0x1001c24
  refine xstepR' htl 0xbb0 (.cbz .W32 true (.gpr 0#5) 0x74#64) (fun b => (U b).regs) 0x1001c24#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hXU (fun _ => rfl)
    (fun b => by
      rw [Q788.exec_cbnz32, w32_zero _ _ _ (hx0 b) rfl]
      simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
        if_false]
      rfl)
    (fun i hi => hXU.low.1 i hi) ?_
  intro hF
  refine next_tail19 hz.hH hz.hE hz.hC hz.he (pNext p N Q2 (nl + ad + il)) rfl hF.good hF.il
    (fun _ => rfl) hF.low (fun b i a1 a2 _ a27 => epi_cs p (s b) _ i (by omega) a2 a27)
    (fun b => ?_) (fun b => ?_)
    (fun b => tpm_fin hz hne hN (hW.r b) rfl rfl rfl rfl (hF.good b).2.1 (hF.good b).2.2)
    (fun b st hst => ?_)
  · -- the loop index's slot
    have hreg := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn := bfp_not hz.hH (hd b) (sq_live hz b)
    show (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
    rw [← hz.hY.slotv b]
    refine read64_congr (P := fun a => MainFrame p a)
      (fun a ha => ((hW.r b).mf a (hn.1 a (hreg a (Or.inl ha)).1 (mainFrame_not_scratch ha))).2.2) _
      (fun i hi => ?_)
    unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  · -- argc
    have hreg := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hn := bfp_not hz.hH (hd b) (sq_live hz b)
    show readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
    rw [← (tokEntry_drvAt hz.he b).2.2.2.2.2.2.2.2.2.1]
    refine readLe_congr fun j hj => ((bfr hz (hW.r b)).1 _ ?_).2.2
    have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
      simp only [mainFrameSize] at h48
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]
    have hMF : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange; simp only [mainFrameSize] at h48 ⊢; rw [e]; omega
    rintro (h | h)
    · unfold slot InRange at h
      rw [e, toNat_add_ofNat _ _ (by simp only [mainFrameSize] at h48; omega)] at h
      omega
    · exact hn.1 _ (hreg _ (Or.inl hMF)).1 (mainFrame_not_scratch hMF) h
  · obtain ⟨st', v, h1, h2⟩ := rep_fin hz (hW.r b) N Q2 st hst
    refine ⟨st', v, h1, drvRep_mem hz.hC ?_ h2⟩
    rfl

/-- The frees and the tail from `0x1002df4`, given the nonempty first-use blocks (drop-in for
`b_free ∘ b_fin` once `BP6` carries `nne`). -/
theorem b_tail (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) {nb ab ib ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : BP6 H E C env p s sealing Y si nl ad il mo ip nb ab ib ob N Q2 0x1002df4#64 W)
    (hne : ∀ e ∈ N, 0 < e.2) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  b_free_pf hz hW fun _ hV hN => b_fin_pf' hz hV hN hne

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `dso_body` assembled from the proved phases
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- **`dso_body`**: from the parsed token at `0x1002c0c` to the token's goal. -/
theorem dso_body_of (hz : Env0 k H E C env p s sealing Y si nl ad il mo ip) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
  b_nonce_pf hz fun _ _ h1 r1 => b_ad_pf hz h1 r1 fun _ _ h2 r2 => b_in_pf hz h2 r2 fun _ _ h3 r3 =>
    b_outb_pf hz h3 r3 fun _ _ h4 => b_aead_pf hz h4 fun _ _ _ _ h5 => b_stat_pf hz h5 fun _ h6 x19 ol c6 =>
      b_outw_pf hz h6 x19 ol c6 fun _ h7 => b_tail hz h7 h7.nne

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:` / `open:`: `do_seal_open` = `dso_parse` then `dso_body`
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}

/-- **The parse**, `0x100297c`-`0x1002c08`: the prologue (`pro_l1`), the five fields (`f1`, `f234`,
`f5`) and the in-place tail (`ftail`); every failure is `dso_fail`. -/
theorem dso_parse (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {sealing : Bool} {T : Bool → State}
    (hT : SIn p s T sealing)
    (h : ∀ Y si nl ad il mo ip, PAt p s sealing Y si nl ad il mo ip →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) :=
  pro_l1 hH hE he hT fun _ _ _ hL =>
    f1 hH hE he hL fun _ _ _ _ h1 l1 =>
      f234 hH hE he h1 l1 fun _ _ _ _ h4 l4 =>
        f5 hH hE he h4 l4 fun _ _ _ _ h5 => ftail hH hE he h5 h

/-- `do_seal_open` from its entry, then `main`'s tail (`0x1001bb0`). -/
theorem dso (hk : KernelOk k)
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (hsp : ∀ b, StdinPos p (s b))
    (sealing : Bool) (T : Bool → State) (hT : SIn p s T sealing) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) :=
  dso_parse hH hE he hT (fun _ _ _ _ _ _ _ hY => dso_body_of ⟨hk, hH, hE, hO, hC, he, hsp, hY⟩)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:` / `open:`: the command lemmas (assembly point)

`seal_entry` / `open_entry` reach `do_seal_open` (`SIn`); `dso` runs `do_seal_open` and `main`'s
tail to the token's goal, for both commands (`sealing`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 Q804.New ChachaPolyCt.DrvTok

namespace Q850.Seal

theorem cmd_seal_main {k : State → State} (hk : KernelOk k)
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
    (hsp : ∀ b, StdinPos p (s b)) :
    Q810D.CmdX k H E C env p s 0x1001a88#64 (Pre p 5 litSeal) :=
  fun V hV hpre => seal_entry he (tokLike_tokStop s) V hV hpre
    (fun T hT => dso hk hH hE hO hC he hsp true T hT)

end Q850.Seal

end
end

section
section
/-!
# q850: `cmd_seal_v3`, `cmd_open_v3` from the `do_seal_open` development
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

theorem ChachaPolyCt.DrvTok.cmd_seal_v3_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1001a88#64 (Pre p 5 litSeal) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he =>
    Q810D.cmd_v2_of_X he (Q850.Seal.cmd_seal_main hk hH hE hO hC (Q810D.toV1 he)
      (fun b => (he.2.2.2.2.1 b).2))

end
end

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
          Cmd_v2 k HInv EInv CInv env p s 0x1001a88#64 (Pre p 5 litSeal) := by
  apply ChachaPolyCt.DrvTok.cmd_seal_v3_dev <;> assumption

end
