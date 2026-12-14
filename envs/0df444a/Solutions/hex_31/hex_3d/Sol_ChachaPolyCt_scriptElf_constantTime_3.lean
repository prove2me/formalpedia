-- Prove2me | solution 3 for ChachaPolyCt.scriptElf_constantTime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:46:24.181006+00:00
-- url     : https://prove2.me/submissions/ec0fe87e-140c-4dfc-b2fa-2e186b859b9c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2
import Theorems.hex_6f.hex_6c.Thm_ChachaPolyCt_scriptElf_parse
import Definitions.hex_48.hex_b0.Def_ChachaPolyCt_Goal
import Theorems.hex_7a.hex_d5.Thm_ChachaPolyCt_exists_heapOk_v2
import Theorems.hex_ae.hex_24.Thm_ChachaPolyCt_exists_errOk_of_heapOk_v2
import Theorems.hex_81.hex_e9.Thm_ChachaPolyCt_osslOk_of_heapOk_v2
import Theorems.hex_53.hex_ce.Thm_ChachaPolyCt_exists_ctxOk_of_heapOk_errOk_v2
import Theorems.hex_a2.hex_35.Thm_ChachaPolyCt_drvOk_of_families_v3
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
import Std.Tactic.BVDecide
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2

section
section
/-! # Fixed static regions are in the image (q785; cf. the repo's checks/EnvLayout.lean, no macros) -/

open ChachaPolyCt

namespace Q785

open Arm64

theorem heap_img : ∀ a, HeapStatic a → InImage a := by
  intro a h; simp only [InRange, HeapStatic, InImage, mallocCtxAddr, mallocLockAddr,
    mallocReplacedAddr, BitVec.toNat_ofNat] at *; omega
theorem err_img : ∀ a, ErrStatic a → InImage a := by
  intro a h; simp only [InRange, ErrStatic, InImage, bsslThreadLocalAddr, muslTsdAddr,
    tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega
theorem drv_img : ∀ a, DrvGlobals a → InImage a := by
  intro a h; simp only [InRange, DrvGlobals, InImage, slotsAddr, BitVec.toNat_ofNat] at *; omega
theorem errno_img : ∀ a, InErrno a → InImage a := by
  intro a h; simp only [InRange, InErrno, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega
theorem exit_img : ∀ a, ExitStatics a → InImage a := by
  intro a h; simp only [InRange, ExitStatics, InImage, finiBoundsAddr, oflHeadAddr,
    oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    BitVec.toNat_ofNat] at *; omega
theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InImage,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega
theorem hooks_img : ∀ a, OsslHookBytes a → InImage a := by
  intro a h; simp only [InRange, OsslHookBytes, InImage, osslHooksAddr,
    BitVec.toNat_ofNat] at *; omega

/-- Anything in `others` is in none of the fixed static regions. -/
theorem others_not_static (env : HeapEnv) (a : BitVec 64) (h : env.others a) :
    ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ DrvGlobals a ∧ ¬ InErrno a ∧ ¬ ExitStatics a ∧
      ¬ FrozenStatic a ∧ ¬ InImage a :=
  have hi := env.others_offImage a h
  ⟨fun c => hi (heap_img a c), fun c => hi (err_img a c), fun c => hi (drv_img a c),
    fun c => hi (errno_img a c), fun c => hi (exit_img a c), fun c => hi (frozen_img a c), hi⟩

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun _ h => Or.inl h

theorem got_img : ∀ a, InGot a → InImage a := fun a h => frozen_img a (got_frozen a h)

end Q785

end
end

section
section
/-!
# The goal's constant-time conjunct from the token contract (q766)

`constantTime_of` proves the second conjunct of `Goal` for a kernel `k` from three hypotheses:

* `HStart`: from the loaded image, both runs reach the loop head in a state satisfying `Init`
  (or are already `Good`). This is `StartOk_v2` plus `main`'s prologue, with the facts `MainEntry_v2`
  does not give (`MainEntryGap.lean`).
* `HTok`: M17's `DrvOk`, with `TokPost` strengthened by `Extra`: `PSTATE.DIT` is kept, and the
  context table's capacity stays or doubles. Neither follows from `TokPost`.
* `HEnd`: from `main`'s epilogue the two runs are `Good`. This is the epilogue plus `ExitOk`.

Everything between (the loop, the credit budget, the verdicts, the saved return address and the
trace composition) is proved here.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q766

/-! ## Reachability and traces -/

def Reach (prog : Program) (D : State → Prop) (s : State) : Prop :=
  StepReachesTrace prog (fun x _ => D x) s []

theorem reachT_any {prog : Program} {D : State → Prop} {s : State} {tr tr' : List Effect}
    (h : StepReachesTrace prog (fun x _ => D x) s tr) :
    StepReachesTrace prog (fun x _ => D x) s tr' := by
  induction h generalizing tr' with
  | here h => exact .here h
  | step hr hp _ ih => exact .step hr hp (fun s' hs => ih s' hs)

theorem Reach.bind {prog : Program} {stop D : State → Prop} {s : State}
    (h : Reach prog stop s)
    (k : ∀ s' tr, RunTo prog stop s s' tr → Reach prog D s') : Reach prog D s := by
  unfold Reach at h
  generalize ([] : List Effect) = t at h
  induction h with
  | here h => exact k _ _ (.here h)
  | @step s tr hr hp _ ih =>
    by_cases hs : stop s
    · exact k _ _ (.here hs)
    · refine .step hr hp (fun s' hstep => reachT_any (ih s' hstep (fun s'' tr' hrun => ?_)))
      exact k s'' _ (.step hs hstep hrun)

theorem no_step {prog : Program} {s s' : State} (h : Terminated s) (hs : Step prog s s') :
    False := by
  have : s.status = .Running := by cases hs <;> assumption
  rcases h with ⟨c, h⟩ | ⟨c, h⟩ <;> rw [h] at this <;> cases this

theorem split_run {prog : Program} {stop : State → Prop} (hstop : ∀ s, Terminated s → stop s)
    {s sf : State} {tr : List Effect} (h : StepsTrace prog s sf tr) (ht : Terminated sf) :
    ∃ s' t₁ t₂, RunTo prog stop s s' t₁ ∧ StepsTrace prog s' sf t₂ ∧ tr = t₁ ++ t₂ := by
  induction h with
  | refl s => exact ⟨s, [], [], .here (hstop _ ht), .refl _, rfl⟩
  | @step s1 s2 s3 tr h1 h2 ih =>
    by_cases hs : stop s1
    · exact ⟨s1, [], _, .here hs, .step h1 h2, by simp⟩
    · obtain ⟨s', t₁, t₂, hr, hst, e⟩ := ih ht
      exact ⟨s', _, t₂, .step hs h1 hr, hst, by rw [e, List.append_assoc]⟩

theorem ctTrace_append (a b : List Effect) :
    ctTrace? (a ++ b) = (ctTrace? a).bind fun x => (ctTrace? b).map fun y => x ++ y := by
  unfold ctTrace?
  rw [List.mapM_append]
  cases a.mapM ctEffect? <;> cases b.mapM ctEffect? <;> rfl

theorem ctEquiv_append {a₁ a₂ b₁ b₂ : List Effect} (h : ctTraceEquiv a₁ a₂)
    (g : ctTraceEquiv b₁ b₂) : ctTraceEquiv (a₁ ++ b₁) (a₂ ++ b₂) := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨y, g1, g2⟩ := g
  exact ⟨x ++ y, by rw [ctTrace_append, h1, g1]; rfl, by rw [ctTrace_append, h2, g2]; rfl⟩

/-- Both runs end safely, and their traces to the end are constant-time equivalent. -/
def Good (prog : Program) (s₁ s₂ : State) : Prop :=
  Reach prog Terminated s₁ ∧ Reach prog Terminated s₂ ∧
  ∀ f₁ f₂ t₁ t₂, StepsTrace prog s₁ f₁ t₁ → Terminated f₁ → StepsTrace prog s₂ f₂ t₂ →
    Terminated f₂ → ctTraceEquiv t₁ t₂

theorem good_of_segment {prog : Program} {stop₁ stop₂ : State → Prop} {s₁ s₂ : State}
    (h₁ : ∀ s, Terminated s → stop₁ s) (h₂ : ∀ s, Terminated s → stop₂ s)
    (r₁ : Reach prog stop₁ s₁) (r₂ : Reach prog stop₂ s₂)
    (k : ∀ s₁' s₂' tr₁ tr₂, RunTo prog stop₁ s₁ s₁' tr₁ → RunTo prog stop₂ s₂ s₂' tr₂ →
      ctTraceEquiv tr₁ tr₂ ∧ Good prog s₁' s₂') : Good prog s₁ s₂ := by
  have ex : ∀ stop s, Reach prog stop s → ∃ s' tr, RunTo prog stop s s' tr := by
    intro stop s h
    unfold Reach at h
    generalize ([] : List Effect) = t at h
    induction h with
    | here h => exact ⟨_, _, .here h⟩
    | @step s tr hr hp _ ih =>
      by_cases hs : stop s
      · exact ⟨_, _, .here hs⟩
      · obtain ⟨s', hstep⟩ := hp
        obtain ⟨s'', tr', hrun⟩ := ih s' hstep
        exact ⟨s'', _, .step hs hstep hrun⟩
  obtain ⟨a₂, u₂, e₂⟩ := ex _ _ r₂
  obtain ⟨a₁, u₁, e₁⟩ := ex _ _ r₁
  refine ⟨r₁.bind fun s' tr h => (k s' a₂ tr u₂ h e₂).2.1,
    r₂.bind fun s' tr h => (k a₁ s' u₁ tr e₁ h).2.2.1, fun f₁ f₂ t₁ t₂ x₁ d₁ x₂ d₂ => ?_⟩
  obtain ⟨m₁, v₁, w₁, run₁, rest₁, q₁⟩ := split_run h₁ x₁ d₁
  obtain ⟨m₂, v₂, w₂, run₂, rest₂, q₂⟩ := split_run h₂ x₂ d₂
  obtain ⟨hv, g⟩ := k _ _ _ _ run₁ run₂
  rw [q₁, q₂]
  exact ctEquiv_append hv (g.2.2 _ _ _ _ rest₁ d₁ rest₂ d₂)

theorem good_of_terminated {prog : Program} {s₁ s₂ : State} (h₁ : Terminated s₁)
    (h₂ : Terminated s₂) : Good prog s₁ s₂ := by
  refine ⟨.here h₁, .here h₂, fun f₁ f₂ t₁ t₂ x₁ _ x₂ _ => ?_⟩
  cases x₁ with
  | step h _ => exact (no_step h₁ h).elim
  | refl =>
    cases x₂ with
    | step h _ => exact (no_step h₂ h).elim
    | refl => exact ⟨[], rfl, rfl⟩

/-! ## The interpreter's public part -/

def pubCtx (c : Ctx) : Aead × Nat × Bool := (c.aead, c.tagLen, c.zeroed)

def PubEq (a b : St) : Prop :=
  a.pos = b.pos ∧ a.slots.map (Option.map pubCtx) = b.slots.map (Option.map pubCtx)

/-- Occupied slots. -/
def occ (st : St) : Nat := (st.slots.filterMap id).length

theorem takeAll_spec (sd : Bytes) (ns : List Nat) (st : St) :
    takeAll sd st ns =
      if ns = [] ∨ st.pos + ns.sum ≤ sd.length then
        some ((ns.zipIdx.map fun x => (sd.drop (st.pos + (ns.take x.2).sum)).take x.1),
          { st with pos := st.pos + ns.sum })
      else none := by
  induction ns generalizing st with
  | nil => simp [takeAll]
  | cons n ns ih =>
    rw [takeAll]
    unfold take?
    by_cases h : st.pos + n ≤ sd.length
    · rw [if_pos h]
      simp only [Option.bind_eq_bind, Option.bind_some, ih]
      by_cases g : ns = [] ∨ st.pos + n + ns.sum ≤ sd.length
      · have g' : n :: ns = [] ∨ st.pos + (n :: ns).sum ≤ sd.length := by
          rcases g with rfl | g
          · right; simpa using h
          · right; simp only [List.sum_cons]; omega
        rw [if_pos g, if_pos g']
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
        refine ⟨?_, by simp [Nat.add_assoc]⟩
        rw [List.zipIdx_cons, List.map_cons, List.zipIdx_succ, List.map_map]
        simp [Function.comp_def, Nat.add_assoc]
      · have g' : ¬ (n :: ns = [] ∨ st.pos + (n :: ns).sum ≤ sd.length) := by
          rintro (c | c)
          · cases c
          · exact g (Or.inr (by simp only [List.sum_cons] at c; omega))
        rw [if_neg g, if_neg g']
        rfl
    · rw [if_neg h]
      have g' : ¬ (n :: ns = [] ∨ st.pos + (n :: ns).sum ≤ sd.length) := by
        rintro (c | c)
        · cases c
        · simp only [List.sum_cons] at c; omega
      rw [if_neg g']
      rfl

theorem slot_pub {a b : St} (h : PubEq a b) (s : Nat) (any : Bool) :
    (slot? a s any).map pubCtx = (slot? b s any).map pubCtx := by
  have e : (a.slots[s]?).map (Option.map pubCtx) = (b.slots[s]?).map (Option.map pubCtx) := by
    rw [← List.getElem?_map, ← List.getElem?_map, h.2]
  unfold slot?
  rcases ha : a.slots[s]? with _ | (_ | ca) <;> rcases hb : b.slots[s]? with _ | (_ | cb) <;>
    simp [ha, hb] at e ⊢
  have ez : ca.zeroed = cb.zeroed := congrArg (fun x => x.2.2) e
  rw [ez]
  split <;> simp [e]

def kind (r : Option (St × Option Bool)) : Option Bool := r.map fun x => x.2.isSome

theorem takeAll_length {sd : Bytes} {ns : List Nat} {st st' : St} {bs : List Bytes}
    (h : takeAll sd st ns = some (bs, st')) : bs.length = ns.length := by
  rw [takeAll_spec] at h
  split at h
  · cases h; simp
  · cases h

theorem takeAll_kind (sd : Bytes) (st : St) (ns : List Nat) (hns : ns ≠ [])
    (F : List Bytes × St → Option (St × Option Bool)) (w : Bool)
    (hF : ∀ bs st', bs.length = ns.length → kind (F (bs, st')) = some w) :
    kind ((takeAll sd st ns).bind F) =
      if st.pos + ns.sum ≤ sd.length then some w else none := by
  cases h : takeAll sd st ns with
  | none =>
    rw [takeAll_spec] at h
    split at h
    · cases h
    · rename_i c
      rw [if_neg (fun x => c (Or.inr x))]; rfl
  | some r =>
    obtain ⟨bs, st'⟩ := r
    rw [Option.bind_some, hF bs st' (takeAll_length h)]
    rw [takeAll_spec] at h
    split at h
    · rename_i c
      rcases c with c | c
      · exact absurd c hns
      · rw [if_pos c]
    · cases h

/-- Whether a token stops the driver, and whether it yields a verdict, are public. -/
theorem kind_pub (sd₁ sd₂ : Bytes) (hl : sd₁.length = sd₂.length) {a b : St} (h : PubEq a b)
    (t : Tok) : kind (stepTok sd₁ a t) = kind (stepTok sd₂ b t) := by
  have slotc : ∀ s any, (slot? a s any = none ∧ slot? b s any = none) ∨
      ∃ x y, slot? a s any = some x ∧ slot? b s any = some y := by
    intro s any
    have := slot_pub h s any
    cases ha : slot? a s any <;> cases hb : slot? b s any <;> simp [ha, hb] at this ⊢
  have three : ∀ (l : List Bytes), l.length = 3 → ∃ x y z, l = [x, y, z] := by
    intro l e
    match l, e with
    | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
  have four : ∀ (l : List Bytes), l.length = 4 → ∃ x y z u, l = [x, y, z, u] := by
    intro l e
    match l, e with
    | [x, y, z, u], _ => exact ⟨x, y, z, u, rfl⟩
  cases t with
  | make _ ae k tl =>
    have hlf : lowestFree a.slots = lowestFree b.slots := by
      have key : ∀ l : List (Option Ctx),
          lowestFree l = ((l.map (Option.map pubCtx)).findIdx? (·.isNone)).getD
            (l.map (Option.map pubCtx)).length := by
        intro l
        unfold lowestFree
        rw [List.findIdx?_map, List.length_map]
        congr 2
        funext x
        cases x <;> rfl
      rw [key a.slots, key b.slots, h.2]
    have m : ∀ (sd : Bytes) (st : St), kind (stepTok sd st (.make ‹_› ae k tl)) =
        if st.pos + k ≤ sd.length then some false else none := by
      intro sd st
      simp only [stepTok, take?]
      split
      · simp only [Option.bind_eq_bind, Option.bind_some]
        split <;> rfl
      · rfl
    rw [m, m, h.1, hl]
  | sealCall s n ad i m ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ false (fun _ _ _ => rfl),
      takeAll_kind sd₂ b _ (by simp) _ false (fun _ _ _ => rfl), h.1, hl]
  | scatter s n ad i ex m ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ false (fun _ _ _ => rfl),
      takeAll_kind sd₂ b _ (by simp) _ false (fun _ _ _ => rfl), h.1, hl]
  | sealv s n m ads ios ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ false (fun _ _ _ => rfl),
      takeAll_kind sd₂ b _ (by simp) _ false (fun _ _ _ => rfl), h.1, hl]
  | openCall s n ad i mo ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ true ?_, takeAll_kind sd₂ b _ (by simp) _ true ?_,
      h.1, hl]
    all_goals
      intro bs st' e
      obtain ⟨u, v, w, rfl⟩ := three bs e
      rfl
  | gather s n ad i tl ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ true ?_, takeAll_kind sd₂ b _ (by simp) _ true ?_,
      h.1, hl]
    all_goals
      intro bs st' e
      obtain ⟨u, v, w, z, rfl⟩ := four bs e
      rfl
  | openv s n ads ios ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ true (fun _ _ _ => rfl),
      takeAll_kind sd₂ b _ (by simp) _ true (fun _ _ _ => rfl), h.1, hl]
  | openvd s n tl ads ios ip =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩
    · simp only [e1, e2, Option.bind_none]
    simp only [e1, e2, Option.bind_some]
    rw [takeAll_kind sd₁ a _ (by simp) _ true (fun _ _ _ => rfl),
      takeAll_kind sd₂ b _ (by simp) _ true (fun _ _ _ => rfl), h.1, hl]
  | zero s =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩ <;> simp only [e1, e2] <;> rfl
  | free s =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s true with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩ <;> simp only [e1, e2] <;> rfl
  | aead s =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s true with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩ <;> simp only [e1, e2] <;> rfl
  | getiv s =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩ <;> simp only [e1, e2] <;> rfl
  | taglen s _ _ =>
    simp only [stepTok, Option.bind_eq_bind]
    rcases slotc s false with ⟨e1, e2⟩ | ⟨x, y, e1, e2⟩ <;> simp only [e1, e2] <;> rfl
  | query _ => rfl
  | err => rfl
  | clear => rfl

theorem verdicts_step (sd₁ sd₂ : Bytes) (hl : sd₁.length = sd₂.length) {a b : St}
    (h : PubEq a b) (t : Bytes) (ts : List Bytes)
    (v : verdictsFrom sd₁ a (t :: ts) = verdictsFrom sd₂ b (t :: ts)) :
    tokVerdict sd₁ a t = tokVerdict sd₂ b t ∧
    ∀ a' b' x y, tokStep sd₁ a t = some (a', x) → tokStep sd₂ b t = some (b', y) →
      verdictsFrom sd₁ a' ts = verdictsFrom sd₂ b' ts := by
  unfold verdictsFrom at v
  unfold tokVerdict tokStep
  cases hp : parseTok t with
  | none => simp
  | some tok =>
    rw [hp] at v
    simp only [Option.bind_some] at v ⊢
    have k := kind_pub sd₁ sd₂ hl h tok
    cases e1 : stepTok sd₁ a tok with
    | none =>
      cases e2 : stepTok sd₂ b tok with
      | none => simp
      | some r => simp [e1, e2, kind] at k
    | some r =>
      cases e2 : stepTok sd₂ b tok with
      | none => simp [e1, e2, kind] at k
      | some r' =>
        rw [e1, e2] at v
        rw [e1, e2] at k
        obtain ⟨a', x⟩ := r
        obtain ⟨b', y⟩ := r'
        simp only [kind, Option.map_some, Option.some.injEq] at k
        cases x <;> cases y <;> simp at k v ⊢
        · intro a'' b'' z w h1 _ h2 _
          subst h1 h2
          exact v
        · refine ⟨v.1, ?_⟩
          intro a'' b'' z w h1 _ h2 _
          subst h1 h2
          exact v.2

/-! ## The number of live contexts -/

theorem occ_set_some (l : List (Option Ctx)) (i : Nat) (c : Ctx) :
    ((l.set i (some c)).filterMap id).length ≤ (l.filterMap id).length + 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => cases a <;> simp
    | succ i =>
      have := ih i
      cases a <;> simp <;> omega

theorem occ_set_repl (l : List (Option Ctx)) (i : Nat) (c d : Ctx) (h : l[i]? = some (some d)) :
    ((l.set i (some c)).filterMap id).length = (l.filterMap id).length := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i =>
      have := ih i (by simpa using h)
      cases a <;> simp [this]

theorem occ_set_none (l : List (Option Ctx)) (i : Nat) (d : Ctx) (h : l[i]? = some (some d)) :
    ((l.set i none).filterMap id).length + 1 = (l.filterMap id).length := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ i =>
      have := ih i (by simpa using h)
      cases a <;> simp [this]

theorem slot_some {st : St} {s : Nat} {any : Bool} {c : Ctx} (h : slot? st s any = some c) :
    st.slots[s]? = some (some c) := by
  unfold slot? at h
  split at h
  · rename_i d hd
    split at h
    · cases h; exact hd
    · cases h
  · cases h

theorem takeAll_slots {sd : Bytes} {ns : List Nat} {st st' : St} {bs : List Bytes}
    (h : takeAll sd st ns = some (bs, st')) : st'.slots = st.slots := by
  rw [takeAll_spec] at h
  split at h
  · cases h; rfl
  · cases h

theorem occ_step {sd : Bytes} {st st' : St} {t : Bytes} {v : Option Bool} {c : Nat}
    (h : tokStep sd st t = some (st', v)) (hc : occ st ≤ c) :
    occ st' ≤ (if isMake t then c + 1 else if isFreeTok t then c - 1 else c) := by
  unfold tokStep at h
  unfold isMake isFreeTok
  cases hp : parseTok t with
  | none => rw [hp] at h; cases h
  | some tok =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    have same : st'.slots = st.slots → occ st' ≤ c := fun e => by unfold occ at hc ⊢; rwa [e]
    cases tok with
    | make _ ae k tl =>
      simp only [stepTok, take?, Option.bind_eq_bind] at h
      have base : (((if lowestFree st.slots = st.slots.length then st.slots ++ [none]
          else st.slots).filterMap id).length) = occ st := by
        unfold occ
        split <;> simp
      split at h
      · simp only [Option.bind_some] at h
        show occ st' ≤ c + 1
        split at h
        · cases h
          unfold occ
          exact Nat.le_trans (occ_set_some _ _ _) (by rw [base]; omega)
        · cases h
          unfold occ
          rw [base]; omega
      · simp at h
    | sealCall s n ad i m ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      cases he
      exact same (takeAll_slots ht)
    | scatter s n ad i ex m ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      cases he
      exact same (takeAll_slots ht)
    | sealv s n m ads ios ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      cases he
      exact same (takeAll_slots ht)
    | openCall s n ad i mo ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      refine same ?_
      have : st' = s1 := by
        split at he
        · cases he; rfl
        · cases he
      rw [this]; exact takeAll_slots ht
    | gather s n ad i tl ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      refine same ?_
      have : st' = s1 := by
        split at he
        · cases he; rfl
        · cases he
      rw [this]; exact takeAll_slots ht
    | openv s n ads ios ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      cases he
      exact same (takeAll_slots ht)
    | openvd s n tl ads ios ip =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ⟨bs, s1⟩, ht, he⟩ := h
      cases he
      exact same (takeAll_slots ht)
    | zero s =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, he⟩ := h
      cases he
      show occ _ ≤ c
      unfold occ at hc ⊢
      simp only
      rw [occ_set_repl _ _ _ d (slot_some hd)]; exact hc
    | free s =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, he⟩ := h
      cases he
      show occ _ ≤ c - 1
      have := occ_set_none _ _ d (slot_some hd)
      unfold occ at hc ⊢
      simp only
      omega
    | aead s =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, he⟩ := h
      cases he
      exact same rfl
    | getiv s =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, he⟩ := h
      cases he
      exact same rfl
    | taglen s _ _ =>
      simp only [stepTok, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, he⟩ := h
      cases he
      exact same rfl
    | query _ => cases h; exact same rfl
    | err => cases h; exact same rfl
    | clear => cases h; exact same rfl

/-! ## The context table's capacity and the credit budget -/

theorem go_get (k : Nat) (j c fuel : Nat) (hf : j ≤ fuel) (h : ∀ i < j, c * 2 ^ i < k) :
    (capsUpTo.go k c fuel)[j]? = some (c * 2 ^ j) := by
  induction j generalizing c fuel with
  | zero =>
    cases fuel with
    | zero => simp [capsUpTo.go]
    | succ f => unfold capsUpTo.go; split <;> simp
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : c < k := by simpa using h 0 (by omega)
      unfold capsUpTo.go
      rw [if_neg (by omega), List.getElem?_cons_succ, ih (2 * c) f (by omega)]
      · rw [Nat.pow_succ]; congr 1; ac_rfl
      · intro i hi
        have := h (i + 1) (by omega)
        rwa [Nat.pow_succ, show c * (2 ^ i * 2) = 2 * c * 2 ^ i by ac_rfl] at this

theorem grow_get (k j : Nat) (hk : k ≠ 0) (h : ∀ i < j, 4 * 2 ^ i < k) :
    (growReqs 16 k)[j]? = some ⟨16 * (4 * 2 ^ j), decide (j ≠ 0)⟩ := by
  have hj : j ≤ k + 1 := by
    cases j with
    | zero => omega
    | succ n =>
      have h1 := h n (by omega)
      have h2 : n < 2 ^ n := Nat.lt_two_pow_self
      omega
  have : (capsUpTo k)[j]? = some (4 * 2 ^ j) := by
    unfold capsUpTo
    rw [if_neg hk]
    exact go_get k j 4 (k + 1) hj h
  unfold growReqs
  rw [List.getElem?_map, List.getElem?_zipIdx, this]
  simp

theorem le_sum_get (l : List Req) (f : Req → Nat) (j : Nat) (a : Req) (h : l[j]? = some a) :
    f a ≤ (l.map f).sum := by
  induction l generalizing j with
  | nil => simp at h
  | cons x l ih =>
    cases j with
    | zero => simp at h; subst h; simp
    | succ j =>
      have := ih j (by simpa using h)
      simp; omega

theorem le_sum_get2 (l : List Req) (f : Req → Nat) (j : Nat) (a b : Req) (h : l[j]? = some a)
    (g : l[j + 1]? = some b) : f a + f b ≤ (l.map f).sum := by
  induction l generalizing j with
  | nil => simp at h
  | cons x l ih =>
    cases j with
    | zero =>
      simp at h; subst h
      have := le_sum_get l f 0 b (by simpa using g)
      simp; omega
    | succ j =>
      have := ih j (by simpa using h) (by simpa using g)
      simp; omega

/-- The capacities the table can have in a script with at most `peak` live contexts. -/
def CapOk (peak cap : Nat) : Prop :=
  cap = 0 ∨ ∃ m, cap = 4 * 2 ^ m ∧ ∀ i < m, 4 * 2 ^ i < peak + 1

/-- The table's capacity after a token: unchanged, or grown as `tableGrowReqs` asks. -/
def CapStep (p p' : DrvArgs) : Prop :=
  p'.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p'.cap = if p.cap = 0 then 4 else 2 * p.cap)

theorem full_of_grow (p : DrvArgs) (h : tableGrowReqs p ≠ []) :
    p.ctxs.length = p.cap := by
  unfold tableGrowReqs at h
  split at h
  · rename_i c
    obtain ⟨_, c1, c2⟩ := c
    have : ∀ x ∈ p.slots, x.isNone = false := by
      unfold lowestFreePub at c1
      cases e : p.slots.findIdx? (·.isNone) with
      | none => rw [List.findIdx?_eq_none_iff] at e; exact e
      | some i =>
        rw [e] at c1
        rw [List.findIdx?_eq_some_iff_getElem] at e
        obtain ⟨hi, _⟩ := e
        simp at c1; omega
    have len : p.ctxs.length = p.slots.length := by
      unfold DrvArgs.ctxs
      have : ∀ l : List (Option SlotPub), (∀ x ∈ l, x.isNone = false) →
          (l.filterMap id).length = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          cases a with
          | none => simpa using h none (by simp)
          | some a => simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      exact this _ ‹_›
    omega
  · exact absurd rfl h

theorem capStep_ok {peak : Nat} {p p' : DrvArgs} (hc : CapOk peak p.cap) (hl : p.ctxs.length ≤ peak)
    (h : CapStep p p') : CapOk peak p'.cap := by
  rcases h with h | ⟨hg, h⟩
  · rwa [h]
  have hfull := full_of_grow p hg
  rw [h]
  by_cases c0 : p.cap = 0
  · rw [if_pos c0]; exact Or.inr ⟨0, rfl, fun i hi => by omega⟩
  rw [if_neg c0]
  rcases hc with hc | ⟨m, hm, hi⟩
  · exact absurd hc c0
  refine Or.inr ⟨m + 1, by rw [hm, Nat.pow_succ]; omega, fun i hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | h'
  · exact hi i h'
  · subst h'; omega

/-- The three table facts for one additive cost `f` with `f` of a growing request at least that
of the same size. -/
theorem table_credit (p : DrvArgs) (peak : Nat) (hc : CapOk peak p.cap) (hl : p.ctxs.length ≤ peak)
    (f : Req → Nat) (used : Nat → Nat) (hu : ∀ sz g, used sz ≤ f ⟨sz, g⟩) :
    ((tableGrowReqs p).map f).sum + (p.tableBlock.map fun e => used e.2).getD 0 ≤
      ((growReqs 16 (peak + 1)).map f).sum := by
  have hk : peak + 1 ≠ 0 := by omega
  have tb : (p.tableBlock.map fun e => used e.2).getD 0 =
      if p.cap = 0 then 0 else used (16 * p.cap) := by
    unfold DrvArgs.tableBlock; split <;> rfl
  rw [tb]
  by_cases hg : tableGrowReqs p = []
  · rw [hg]
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    split
    · exact Nat.zero_le _
    rcases hc with hc | ⟨m, hm, hi⟩
    · omega
    have g := grow_get (peak + 1) m hk hi
    rw [hm]
    exact Nat.le_trans (hu _ _) (le_sum_get _ f m _ g)
  have hfull := full_of_grow p hg
  have e : tableGrowReqs p = [⟨16 * (if p.cap = 0 then 4 else 2 * p.cap), decide (p.cap ≠ 0)⟩] := by
    revert hg
    unfold tableGrowReqs
    split
    · intro _; rfl
    · intro h; exact absurd rfl h
  rw [e]
  by_cases c0 : p.cap = 0
  · simp only [c0, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have g := grow_get (peak + 1) 0 hk (fun i hi => by omega)
    exact le_sum_get _ f 0 _ (by simpa using g)
  rcases hc with hc | ⟨m, hm, hi⟩
  · exact absurd hc c0
  have g := grow_get (peak + 1) m hk hi
  have g' := grow_get (peak + 1) (m + 1) hk (fun i hi' => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | h'
    · exact hi i h'
    · subst h'; omega)
  have two := le_sum_get2 _ f m _ _ g g'
  simp only [c0, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 := hu (16 * p.cap) (decide (m ≠ 0))
  have e2 : 16 * (4 * 2 ^ (m + 1)) = 16 * (2 * p.cap) := by rw [hm, Nat.pow_succ]; omega
  have e3 : decide (m + 1 ≠ 0) = decide (p.cap ≠ 0) := by simp [c0]
  rw [e2, e3, show 16 * (4 * 2 ^ m) = 16 * p.cap by rw [hm]] at two
  omega

theorem le_foldl_max (l : List Nat) (a x : Nat) (h : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using h
  | cons y l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- The credit invariant of a loop head for the script `args`. -/
structure Credits (args : List Bytes) (p : DrvArgs) : Prop where
  phys : budgetPhys args ≤ p.b + drvUsedPhys p
  count : budgetCount args ≤ p.n + drvUsedCount p
  bytes : budgetBytes args ≤ p.t + drvUsedBytes p
  req : p.R = budgetR args
  cap : CapOk (peakCtx args) p.cap

theorem enough (args : List Bytes) (p : DrvArgs) (h : Credits args p) (ht : p.tok ∈ args)
    (hl : p.ctxs.length ≤ peakCtx args) :
    drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t ∧ 400 ≤ p.R ∧
    ∀ r ∈ drvReqs p, r.size ≤ p.R := by
  have mx : ∀ g : Bytes → Nat, g p.tok ≤ (args.map g).foldl max 0 :=
    fun g => le_foldl_max _ _ _ (Or.inl (List.mem_map_of_mem ht))
  have ctx : ∀ c : Nat, p.ctxs.length * c ≤ peakCtx args * c := fun c => Nat.mul_le_mul_right c hl
  have osz : (oReq parsedReqs.ctxSize').size = ctxSize + 8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have t := table_credit p _ h.cap hl (fun r => mallocPhysCost r.size) mallocPhysCost
      (fun _ _ => Nat.le_refl _)
    have m := mx (fun t => reqsPhys (tokReqs t))
    have c := ctx (mallocPhysCost (ctxSize + 8))
    have b := h.phys
    unfold budgetPhys at b
    rw [osz] at b
    unfold drvNeedPhys drvReqs errIfFirst
    unfold drvUsedPhys at b
    rw [List.map_append, List.sum_append]
    unfold reqsPhys tableReqs at b
    unfold reqsPhys at m
    split <;> split at b <;> first | omega | contradiction
  · have t := table_credit p _ h.cap hl (fun r => mapCountCost r.size + if r.grow then 4 else 0)
      mapCountCost (fun _ _ => Nat.le_add_right _ _)
    have m := mx (fun t => reqsCount (tokReqs t))
    have c := ctx (mapCountCost (ctxSize + 8))
    have b := h.count
    unfold budgetCount at b
    rw [osz] at b
    unfold drvNeedCount drvReqs errIfFirst
    unfold drvUsedCount at b
    unfold reqsCount tableReqs at b
    unfold reqsCount at m ⊢
    rw [List.map_append, List.sum_append]
    split <;> split at b <;> first | omega | contradiction
  · have t := table_credit p _ h.cap hl (fun r => mapByteCost r.size) mapByteCost
      (fun _ _ => Nat.le_refl _)
    have m := mx (fun t => reqsBytes (tokReqs t))
    have c := ctx (mapByteCost (ctxSize + 8))
    have b := h.bytes
    unfold budgetBytes at b
    rw [osz] at b
    unfold drvNeedBytes drvReqs errIfFirst
    unfold drvUsedBytes at b
    unfold reqsBytes tableReqs at b
    unfold reqsBytes at m ⊢
    rw [List.map_append, List.sum_append]
    split <;> split at b <;> first | omega | contradiction
  · rw [h.req]
    exact Nat.le_trans (by omega : 400 ≤ 584) (le_foldl_max _ _ _ (Or.inr (Nat.le_refl _)))
  · intro r hr
    rw [h.req]
    refine le_foldl_max _ _ _ (Or.inl (List.mem_map_of_mem ?_))
    unfold scriptReqs
    rw [List.mem_append]
    rcases List.mem_append.mp hr with hr | hr
    · left
      have hg : tableGrowReqs p ≠ [] := List.ne_nil_of_mem hr
      have hfull := full_of_grow p hg
      have e : r = ⟨16 * (if p.cap = 0 then 4 else 2 * p.cap), decide (p.cap ≠ 0)⟩ := by
        revert hr
        unfold tableGrowReqs
        split
        · intro hr; simpa using hr
        · intro hr; simp at hr
      have hk : peakCtx args + 1 ≠ 0 := by omega
      unfold tableReqs
      rw [e]
      by_cases c0 : p.cap = 0
      · have g := grow_get (peakCtx args + 1) 0 hk (fun i hi => by omega)
        simp only [c0, if_true]
        exact List.mem_of_getElem? (i := 0) (by simpa using g)
      rcases h.cap with hc | ⟨m, hm, hi⟩
      · exact absurd hc c0
      have g' := grow_get (peakCtx args + 1) (m + 1) hk (fun i hi' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | h'
        · exact hi i h'
        · subst h'; omega)
      have e2 : 16 * (4 * 2 ^ (m + 1)) = 16 * (2 * p.cap) := by rw [hm, Nat.pow_succ]; omega
      have e3 : decide (m + 1 ≠ 0) = decide (p.cap ≠ 0) := by simp [c0]
      rw [e2, e3] at g'
      simp only [c0, if_false]
      exact List.mem_of_getElem? g'
    · right
      exact List.mem_flatMap.mpr ⟨_, ht, hr⟩

/-! ## The loop -/

abbrev HI := HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop
abbrev EI := HeapEnv → Live → List (BitVec 32) → State → Prop
abbrev CI := HeapEnv → BitVec 64 → Ctx → State → Prop

/-- `main`'s saved return address is in place. -/
def SavedRet (p : DrvArgs) (s : State) : Prop :=
  readLe s.mem (p.sp + 0xa8#64) 8 = mainRet.toNat

/-- Two runs at a loop head. -/
structure AtLoop (HInv : HI) (EInv : EI) (CInv : CI) (args : List Bytes) (env : HeapEnv)
    (p : DrvArgs) (s₁ s₂ : State) : Prop where
  pc₁ : s₁.pc = loopHead
  at₁ : DrvAt HInv EInv env p s₁
  at₂ : DrvAt HInv EInv env p s₂
  img₁ : ImageLoaded s₁
  img₂ : ImageLoaded s₂
  low : LowEq (drvSec p false) s₁ s₂
  ret₁ : SavedRet p s₁
  ret₂ : SavedRet p s₂
  args_eq : p.args = args
  interp : ∃ a b, DrvRep CInv env p s₁ a ∧ DrvRep CInv env p s₂ b ∧
    verdictsFrom s₁.os.fs.stdin a (args.drop (p.i - 1)) =
      verdictsFrom s₂.os.fs.stdin b (args.drop (p.i - 1))
  credits : Credits args p
  live : ∃ c, p.ctxs.length ≤ c ∧ ctxPeakFrom (args.drop (p.i - 1)) c ≤ peakCtx args
  spos : StdinPos p s₁

/-- Two runs at `main`'s epilogue. -/
structure AtEnd (HInv : HI) (EInv : EI) (env : HeapEnv) (p : DrvArgs) (s₁ s₂ : State) : Prop where
  pc₁ : s₁.pc = mainEpilogue
  mem₁ : DrvMem HInv EInv env p s₁
  mem₂ : DrvMem HInv EInv env p s₂
  dit₁ : s₁.dit = true
  img₁ : ImageLoaded s₁
  img₂ : ImageLoaded s₂
  low : LowEq (drvSec p true) s₁ s₂
  ret₁ : SavedRet p s₁
  ret₂ : SavedRet p s₂

theorem saved_frame (HInv : HI) (EInv : EI) (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State)
    (hm : DrvMem HInv EInv env p s₀) (hsp : p'.sp = p.sp) (hf : DrvFrame env p s₀ s)
    (h : SavedRet p s₀) : SavedRet p' s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg, _, _, _, _, _, hsmall⟩ := hm
  unfold mainFrameSize at hsmall
  have byte : ∀ a : BitVec 64, p.sp.toNat + 0xa8 ≤ a.toNat → a.toNat < p.sp.toNat + 0xb0 →
      s.mem.read8 a = s₀.mem.read8 a := by
    intro a h1 h2
    have fr : MainFrame p a := by
      unfold MainFrame InRange mainFrameSize; omega
    have own := hreg a (Or.inl fr)
    have ns := Q785.others_not_static env a own.1
    refine (hf.1 a ?_).2.2
    rintro (c | c | c | c | c | c | c)
    · exact c.1 own.1
    · exact ns.1 c
    · unfold DrvScratch stackBelow at c; omega
    · unfold MainLocals InRange mainLocalsSize at c; omega
    · exact ns.2.2.1 c
    · exact ns.2.1 c
    · exact ns.2.2.2.1 c
  have rd : ∀ n (a : BitVec 64), p.sp.toNat + 0xa8 ≤ a.toNat →
      a.toNat + n ≤ p.sp.toNat + 0xb0 → readLe s.mem a n = readLe s₀.mem a n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro a h1 h2
      have e : (a + 1#64).toNat = a.toNat + 1 := by
        rw [BitVec.toNat_add]
        show (a.toNat + 1) % 2 ^ 64 = _
        omega
      simp only [readLe]
      rw [byte a h1 (by omega), ih (a + 1#64) (by omega) (by omega)]
  have e : (p.sp + 0xa8#64).toNat = p.sp.toNat + 0xa8 := by
    rw [BitVec.toNat_add]
    show (p.sp.toNat + 0xa8) % 2 ^ 64 = _
    omega
  unfold SavedRet at h ⊢
  rw [hsp, rd 8 _ (by omega) (by omega)]
  exact h

theorem rep_pub {CInv : CI} {env : HeapEnv} {p : DrvArgs} {s₁ s₂ : State} {a b : St}
    (h₁ : DrvRep CInv env p s₁ a) (h₂ : DrvRep CInv env p s₂ b) : PubEq a b := by
  refine ⟨h₁.1.trans h₂.1.symm, ?_⟩
  have key : ∀ (s : State) (l : List (Option SlotPub)) (c : List (Option Ctx)),
      c.length = l.length → (∀ x ∈ l.zip c, SlotRep CInv env s x.1 x.2) →
      c.map (Option.map pubCtx) =
        l.map (Option.map fun x => (x.aead, x.tagLen, x.zeroed)) := by
    intro s l
    induction l with
    | nil => intro c hc _; cases c <;> simp_all
    | cons x l ih =>
      intro c hc h
      cases c with
      | nil => simp at hc
      | cons y c =>
        have h0 := h (x, y) (by simp)
        have := ih c (by simpa using hc) (fun z hz => h z (by simp [hz]))
        simp only [List.map_cons, this, List.cons.injEq, and_true]
        cases x <;> cases y <;> simp only [SlotRep] at h0 <;> try rfl
        obtain ⟨_, e1, e2, e3⟩ := h0
        simp [pubCtx, e1, e2, e3]
  rw [key s₁ p.slots a.slots h₁.2.1 h₁.2.2, key s₂ p.slots b.slots h₂.2.1 h₂.2.2]

theorem rep_occ {CInv : CI} {env : HeapEnv} {p : DrvArgs} {s : State} {a : St}
    (h : DrvRep CInv env p s a) : p.ctxs.length = occ a := by
  have key : ∀ (l : List (Option SlotPub)) (c : List (Option Ctx)),
      c.length = l.length → (∀ x ∈ l.zip c, SlotRep CInv env s x.1 x.2) →
      (l.filterMap id).length = (c.filterMap id).length := by
    intro l
    induction l with
    | nil => intro c hc _; cases c <;> simp_all
    | cons x l ih =>
      intro c hc h
      cases c with
      | nil => simp at hc
      | cons y c =>
        have h0 := h (x, y) (by simp)
        have := ih c (by simpa using hc) (fun z hz => h z (by simp [hz]))
        cases x <;> cases y <;> simp only [SlotRep] at h0 <;> simp [this]
  exact key p.slots a.slots h.2.1 h.2.2

theorem loop_good (prog : Program) (HInv : HI) (EInv : EI) (CInv : CI)
    (HTok : DrvOk_v2 prog HInv EInv CInv) (args : List Bytes) (env : HeapEnv)
    (HEnd : ∀ p s₁ s₂, AtEnd HInv EInv env p s₁ s₂ → Good prog s₁ s₂) :
    ∀ n p s₁ s₂, args.length + 1 - p.i = n → AtLoop HInv EInv CInv args env p s₁ s₂ →
      Good prog s₁ s₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro p s₁ s₂ hn h
  obtain ⟨a, b, ra, rb, hv⟩ := h.interp
  have hi1 : 1 ≤ p.i := h.at₁.2.2.2.2.2.2.2.2.2.2.1
  have hi2 : p.i ≤ args.length := h.args_eq ▸ h.at₁.2.2.2.2.2.2.2.2.2.2.2
  have hlt : p.i - 1 < args.length := by omega
  have htok : p.tok = args[p.i - 1] := by
    unfold DrvArgs.tok
    rw [h.args_eq, List.getElem?_eq_getElem hlt]; rfl
  have hdrop : args.drop (p.i - 1) = p.tok :: args.drop p.i := by
    rw [htok, List.drop_eq_getElem_cons hlt]
    congr 2; omega
  have hlen : s₁.os.fs.stdin.length = s₂.os.fs.stdin.length :=
    h.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpub := rep_pub ra rb
  rw [hdrop] at hv
  obtain ⟨hverd, hrest⟩ := verdicts_step _ _ hlen hpub _ _ hv
  obtain ⟨c, hc, hpeak⟩ := h.live
  rw [hdrop] at hpeak
  have hcpeak : c ≤ peakCtx args := Nat.le_trans (Nat.le_max_left _ _) hpeak
  have hmem : p.tok ∈ args := by rw [htok]; exact List.getElem_mem hlt
  obtain ⟨e1, e2, e3, e4, e5⟩ := enough args p h.credits hmem (Nat.le_trans hc hcpeak)
  let q : DrvArgs := { p with v := tokVerdict s₁.os.fs.stdin a p.tok }
  have pre₁ : TokPre_v2 HInv EInv CInv env q s₁ := ⟨⟨h.at₁, e1, e2, e3, e4, e5, a, ra, rfl⟩, h.spos⟩
  have pre₂ : TokPre_v2 HInv EInv CInv env q s₂ :=
    ⟨⟨h.at₂, e1, e2, e3, e4, e5, b, rb, hverd.symm⟩, by
      show p.pos ≤ s₂.os.fs.stdin.length; rw [← hlen]; exact h.spos⟩
  have run₁ : s₁.status = .Running := h.at₁.1.1
  have run₂ : s₂.status = .Running := h.at₂.1.1
  have pc₂ : s₂.pc = loopHead := by rw [← h.low.2.2.2.2.2.2.2.2.1]; exact h.pc₁
  have nostop : ∀ s : State, s.status = .Running → s.pc = loopHead → ¬ TokStop s s := by
    intro s r pc
    rintro (⟨_, _, ⟨_, x⟩ | x⟩ | t)
    · have : ∀ y : BitVec 64, y ≠ y + 1#64 := by
        intro y hy
        have := congrArg (fun z => z - y) hy
        simp [BitVec.add_comm y, BitVec.add_sub_cancel] at this
      exact this _ x
    · rw [pc] at x; exact absurd x (by decide)
    · rcases t with ⟨_, t⟩ | ⟨_, t⟩ <;> rw [r] at t <;> cases t
  obtain ⟨reach₁, rel⟩ := HTok env q s₁ s₂ h.pc₁ run₁ h.img₁ h.img₂ (nostop s₁ run₁ h.pc₁)
    (nostop s₂ run₂ pc₂) pre₁ pre₂ h.low
  have sym : LowEq (drvSec q false) s₂ s₂ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨reach₂, _⟩ := HTok env q s₂ s₂ pc₂ run₂ h.img₂ h.img₂ (nostop s₂ run₂ pc₂)
    (nostop s₂ run₂ pc₂) pre₂ pre₂ sym
  refine good_of_segment (fun s t => Or.inr t) (fun s t => Or.inr t) reach₁ reach₂
    (fun s₁' s₂' tr₁ tr₂ x₁ x₂ => ?_)
  obtain ⟨hct, img₁', img₂', p', low', post₁, post₂⟩ := rel s₁' s₂' tr₁ tr₂ x₁ x₂
  refine ⟨hct, ?_⟩
  have stopped : ∀ {s₀ s : State} {tr}, RunTo prog (TokStop s₀) s₀ s tr → TokStop s₀ s := by
    intro s₀ s tr x
    have : ∀ (stop : State → Prop) (u w : State) (t : List Effect), RunTo prog stop u w t → stop w := by
      intro stop u w t x
      induction x with
      | here h => exact h
      | step _ _ _ ih => exact ih
    exact this _ _ _ _ x
  have hstatus : s₁'.status = s₂'.status := low'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc : s₁'.pc = s₂'.pc := low'.2.2.2.2.2.2.2.2.1
  rcases stopped x₁ with ⟨r₁', _, hwhere⟩ | term
  rotate_left
  · refine good_of_terminated term ?_
    unfold Terminated at term ⊢
    rwa [← hstatus]
  have r₂' : s₂'.status = .Running := hstatus ▸ r₁'
  have spos' : StdinPos p' s₁' := post₁.2 r₁'
  obtain ⟨fr₁, a1, _, a3, a4, _, aR, dit₁, cap₁, cr1, cr2, cr3, mem₁', loop₁⟩ := post₁.1 r₁'
  obtain ⟨fr₂, _, _, _, _, _, _, _, _, _, _, _, mem₂', loop₂⟩ := post₂.1 r₂'
  have hsp : p'.sp = q.sp := a4
  have ret₁' : SavedRet p' s₁' := saved_frame HInv EInv env q p' s₁ s₁' h.at₁.1 hsp fr₁ h.ret₁
  have ret₂' : SavedRet p' s₂' := saved_frame HInv EInv env q p' s₂ s₂' h.at₂.1 hsp fr₂ h.ret₂
  have low'' : LowEq (drvSec p' (decide (s₁'.pc = mainEpilogue))) s₁' s₂' := by
    have e : drvSecOut p' s₁' = drvSec p' (decide (s₁'.pc = mainEpilogue)) := by
      unfold drvSecOut; rw [if_pos r₁']
    rw [← e]; exact low'
  rcases hwhere with ⟨lh, _⟩ | ep
  rotate_left
  · rw [decide_eq_true ep] at low''
    exact HEnd p' s₁' s₂' ⟨ep, mem₁', mem₂', dit₁.trans h.at₁.2.1, img₁', img₂', low'', ret₁',
      ret₂'⟩
  have ne : s₁'.pc ≠ mainEpilogue := by rw [lh]; decide
  rw [decide_eq_false ne] at low''
  have lh₂ : s₂'.pc = loopHead := hpc ▸ lh
  obtain ⟨pi₁, at₁', next₁⟩ := loop₁ lh
  obtain ⟨_, at₂', next₂⟩ := loop₂ lh₂
  obtain ⟨a', va, sa, ra'⟩ := next₁ a ra
  obtain ⟨b', vb, sb, rb'⟩ := next₂ b rb
  have hocc : occ a ≤ c := by rw [← rep_occ ra]; exact hc
  have live' : p'.ctxs.length ≤
      (if isMake p.tok then c + 1 else if isFreeTok p.tok then c - 1 else c) := by
    rw [rep_occ ra']; exact occ_step sa hocc
  have credits' : Credits args p' := by
    have ci := h.credits
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.le_trans ci.phys cr1
    · exact Nat.le_trans ci.count cr2
    · exact Nat.le_trans ci.bytes cr3
    · exact aR.trans ci.req
    · exact capStep_ok (p := q) ci.cap (Nat.le_trans hc hcpeak) cap₁
  have pi' : p'.i = p.i + 1 := pi₁
  have hsd₁ : s₁'.os.fs.stdin = s₁.os.fs.stdin := fr₁.2.2.2.2.1
  have hsd₂ : s₂'.os.fs.stdin = s₂.os.fs.stdin := fr₂.2.2.2.2.1
  have idx : p'.i - 1 = p.i := by omega
  refine IH (args.length + 1 - p'.i) (by omega) p' s₁' s₂' rfl
    ⟨lh, at₁', at₂', img₁', img₂', low'', ret₁', ret₂', a3.trans h.args_eq,
      ⟨a', b', ra', rb', ?_⟩, credits', ⟨_, live', ?_⟩, spos'⟩
  · rw [idx, hsd₁, hsd₂]; exact hrest a' b' va vb sa sb
  · rw [idx]
    exact Nat.le_trans (Nat.le_max_right _ _) hpeak

/-! ## The goal's second conjunct -/

/-- The allocator environment keeps off `__libc` (a state-independent clause of `HeapEnvOk`). -/
def EnvLibc (env : HeapEnv) : Prop := ∀ a, env.others a → ¬ InRange libcAddr 0x68 a

theorem constantTime_of (k : State → State) (HInv : HI) (EInv : EI) (CInv : CI)
    (HTok : DrvOk_v2 (kernelProgram k) HInv EInv CInv)
    (HStart : ∀ i₁ i₂ s₁ s₂, ctPre i₁ → ctPre i₂ → ctPub i₁ = ctPub i₂ →
      scriptImg.loadState i₁ = .ok s₁ → scriptImg.loadState i₂ = .ok s₂ →
      (∀ env p a b, EnvLibc env → AtLoop HInv EInv CInv i₁.argv.tail env p a b →
        Good (kernelProgram k) a b) →
      Good (kernelProgram k) s₁ s₂)
    (HEnd : ∀ env p s₁ s₂, EnvLibc env → AtEnd HInv EInv env p s₁ s₂ →
      Good (kernelProgram k) s₁ s₂) :
    ElfConstantTime scriptElf ctPre ctPub (kernelProgram k) := by
  have good : ∀ i₁ i₂ s₁ s₂, ctPre i₁ → ctPre i₂ → ctPub i₁ = ctPub i₂ →
      scriptImg.loadState i₁ = .ok s₁ → scriptImg.loadState i₂ = .ok s₂ →
      Good (kernelProgram k) s₁ s₂ := by
    intro i₁ i₂ s₁ s₂ p₁ p₂ hp l₁ l₂
    exact HStart i₁ i₂ s₁ s₂ p₁ p₂ hp l₁ l₂ fun env p a b he g =>
      loop_good _ HInv EInv CInv HTok _ env (HEnd env · · · he) _ p a b rfl g
  refine ⟨scriptImg, ChachaPolyCt.scriptElf_parse, fun i hi => ?_, ?_⟩
  · obtain ⟨s0, hs0⟩ := hi.2.1
    refine ⟨s0, hs0, ?_⟩
    have r := (good i i s0 s0 hi hi rfl hs0 hs0).1
    clear hs0
    have : ∀ (s : State) (t : List Effect),
        StepReachesTrace (kernelProgram k) (fun x _ => Terminated x) s t →
        StepReachesTrace (kernelProgram k) (fun sf tr =>
          (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s t := by
      intro s t h
      induction h with
      | @here s tr h =>
        refine .here (Or.inl ?_)
        rcases h with ⟨c, h⟩ | ⟨c, h⟩
        · exact ⟨_, Or.inl ⟨c, h, rfl⟩, trivial, trivial⟩
        · exact ⟨_, Or.inr ⟨c, h, rfl⟩, trivial, trivial⟩
      | step hr hp _ ih => exact .step hr hp ih
    exact this _ [] r
  · intro i₁ i₂ a b o₁ o₂ t₁ t₂ p₁ p₂ hp l₁ x₁ l₂ x₂
    have term : ∀ (f : State) (o : ProcessOutcome), ProcessTerminatedOutcome f o → Terminated f := by
      intro f o h
      unfold ProcessTerminatedOutcome at h
      unfold Terminated
      cases e : f.status <;> rw [e] at h <;> simp at h ⊢
    obtain ⟨f₁, y₁, d₁⟩ := x₁
    obtain ⟨f₂, y₂, d₂⟩ := x₂
    exact (good i₁ i₂ a b p₁ p₂ hp l₁ l₂).2.2 f₁ f₂ t₁ t₂ y₁ (term _ _ d₁) y₂ (term _ _ d₂)

end Q766

end
end

section
section
open Arm64 Arm64.Process ChachaPolyCt

namespace Q758

theorem foldl_len (l : List Bytes) (n : Nat) :
    l.foldl (fun n s => n + (s.length + 1)) n = n + (l.map fun a => a.length + 1).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem foldl_len' (l : List Bytes) (n : Nat) :
    l.foldl (fun n s => n + s.length + 1) n = n + (l.map fun a => a.length + 1).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem len_le_sum (l : List Bytes) : l.length ≤ (l.map fun a => a.length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp; omega

theorem pack_len (base : BitVec 64) (l : List (List (BitVec 8))) :
    (packCStringList base l).2.1.length = (l.map fun a => a.length + 1).sum ∧
    (packCStringList base l).2.2.length = l.length := by
  unfold packCStringList
  have key : ∀ (l : List (List (BitVec 8))) (a : Nat × List (BitVec 8) × List (BitVec 64)),
      (l.foldl (fun (x : Nat × List (BitVec 8) × List (BitVec 64)) s =>
        (x.1 + (s ++ [0#8]).length, x.2.1 ++ (s ++ [0#8]), x.2.2 ++ [base + BitVec.ofNat 64 x.1])) a).2.1.length
          = a.2.1.length + (l.map fun a => a.length + 1).sum ∧
      (l.foldl (fun (x : Nat × List (BitVec 8) × List (BitVec 64)) s =>
        (x.1 + (s ++ [0#8]).length, x.2.1 ++ (s ++ [0#8]), x.2.2 ++ [base + BitVec.ofNat 64 x.1])) a).2.2.length
          = a.2.2.length + l.length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons s l ih =>
      intro a
      simp only [List.foldl_cons]
      refine ⟨?_, ?_⟩
      · rw [(ih _).1]; simp; omega
      · rw [(ih _).2]; simp; omega
  have h := key l (0, [], [])
  simpa using h

theorem scriptArg_eq (args : List Bytes) : scriptArgBytes args =
    1 + ((asciiBytes "script").length + 1) + (args.map fun a => a.length + 1).sum +
      8 * (args.length + 1) := rfl

/-- The witness input of the non-vacuity conjunct. -/
def wit (args : List Bytes) : ProcessInputs :=
  { argv := asciiBytes "script" :: args
    init := { stackSize := STACK_SIZE_MAX
              physMemAvail := budgetPhys args + heapInitReserve + vaReserveBytes (budgetCount args) } }

theorem wit_valid (args : List Bytes) (h : ScriptFits args) : (wit args).Valid := by
  obtain ⟨h0, hlen, harg, _, _⟩ := h
  have hs : asciiBytes "script" = [0x73#8, 0x63#8, 0x72#8, 0x69#8, 0x70#8, 0x74#8] := by decide
  refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [wit]
  · intro s hs'
    simp only [wit, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · rw [hs]; decide
    · intro hm; exact h0 s hs' _ hm rfl
  · intro s hs'; simp [wit] at hs'
  · simp [wit]
  · intro s hs'
    simp only [wit, List.append_nil, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · rw [hs]; decide
    · exact hlen s hs'
  · show ([] : List (BitVec 8)).length < PATH_MAX
    decide
  · show argBytes (wit args) ≤ argLimit STACK_SIZE_MAX
    refine Nat.le_trans (Nat.le_of_eq ?_) harg
    rw [scriptArg_eq]
    simp only [argBytes, wit, List.foldl_cons, List.foldl_nil, foldl_len, List.length_nil,
      List.length_cons, hs]
    omega
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · show AuxvValid ({} : AuxvConfig)
      decide
    · show defaultStackTop.toNat % Obj.pageSize = 0 ∧ defaultStackTop.toNat ≤ TASK_SIZE
      decide
    · show STACK_SIZE_MAX % Obj.pageSize = 0 ∧ STACK_SIZE_MAX ≤ defaultStackTop.toNat
      decide
    · show STK_LIM ≤ STACK_SIZE_MAX
      decide
    · show STACK_SIZE_MAX ≤ STACK_SIZE_MAX
      exact Nat.le_refl _
    · show STACK_BASE_MIN ≤ defaultStackTop.toNat - STACK_SIZE_MAX
      decide
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [wit]

/-- The third conjunct of the goal, from two facts about the image `scriptImg`. -/
theorem nonvacuous (img : ElfImage) (himg : img = scriptImg)
    (hwf : img.WellFormed = true) (hbrk : img.brkStart.toNat ≤ 2 ^ 32) :
    ∀ args, ScriptFits args → ∃ i, ctPre i ∧ i.argv.tail = args := by
  intro args h
  refine ⟨wit args, ⟨wit_valid args h, ?_, by simp [wit], ?_, ?_, ?_⟩, by simp [wit]⟩
  rotate_left
  · exact Nat.le_refl _
  · exact h.2.2.2.1
  · have := h.2.2.2.2
    show stackImageBound (asciiBytes "script" :: args) [] [] + driverStackNeed ≤ STACK_SIZE_MAX
    omega
  have hv := wit_valid args h
  have harg := h.2.2.1
  have hsum : ((wit args).argv.map fun a => a.length + 1).sum ≤ 6291456 := by
    have e : argLimit STACK_SIZE_MAX = 6291456 := by decide
    have hs : (asciiBytes "script").length = 6 := by decide
    rw [e, scriptArg_eq, hs] at harg
    rw [show (wit args).argv = asciiBytes "script" :: args from rfl, List.map_cons, List.sum_cons, hs]
    exact (show 6 + 1 + (args.map fun a : Bytes => a.length + 1).sum ≤ 6291456 by omega)
  have hcnt : (wit args).argv.length ≤ 6291456 := Nat.le_trans (len_le_sum _) hsum
  have hb : ∃ r, buildInitialStack img (wit args) = .ok r := by
    unfold buildInitialStack
    have e1 : ((wit args).init.auxv.randomBytes.length != 16) = false := by
      have : ({ stackSize := STACK_SIZE_MAX } : ProcessInit).auxv.randomBytes.length = 16 := by
        decide
      simpa [wit] using this
    have e2 : (wit args).argv.any (fun s => s.contains 0#8) = false := by
      rw [List.any_eq_false]
      intro s hs
      simpa using hv.1.no_nul.1 s hs
    have e3 : (wit args).envp = [] := rfl
    have e4 : (wit args).execfn = [] := rfl
    have c1 : ((wit args).init.stackTop.toNat % Obj.pageSize != 0 || (wit args).init.stackSize == 0 ||
        (wit args).init.stackSize % Obj.pageSize != 0) = false := by
      show (defaultStackTop.toNat % Obj.pageSize != 0 || STACK_SIZE_MAX == 0 ||
        STACK_SIZE_MAX % Obj.pageSize != 0) = false
      decide
    have hbig : 2 ^ 32 + STACK_SIZE_MAX ≤ defaultStackTop.toNat := by decide
    have c2 : ¬ (wit args).init.stackSize > (wit args).init.stackTop.toNat := by
      show ¬ STACK_SIZE_MAX > defaultStackTop.toNat
      omega
    have c3 : ¬ img.brkStart.toNat > (wit args).init.stackTop.toNat - (wit args).init.stackSize := by
      show ¬ img.brkStart.toNat > defaultStackTop.toNat - STACK_SIZE_MAX
      omega
    have hsz : (wit args).init.stackSize = 134217728 := by
      show STACK_SIZE_MAX = _
      decide
    simp only [e1, e2, e3, e4, c1, if_neg c2, if_neg c3, List.any_nil, List.contains_nil,
      Bool.false_eq_true, ↓reduceIte]
    have hfold : List.foldl (fun n s => n + s.length + 1) 0 (wit args).argv ≤ 6291456 := by
      rw [foldl_len', Nat.zero_add]; exact hsum
    have h5 : ¬ 16 + alignUp16 ([97#8, 97#8, 114#8, 99#8, 104#8, 54#8, 52#8, 0#8].length +
        List.foldl (fun n s => n + s.length + 1) 0 (wit args).argv +
        List.foldl (fun n s => n + s.length + 1) 0 ([] : List Bytes) + ([] ++ [0#8] : Bytes).length +
        (List.replicate 8 0#8).length) > (wit args).init.stackSize := by
      rw [hsz]
      simp only [List.foldl_nil, List.length_cons, List.length_nil, List.length_replicate,
        List.nil_append, alignUp16]
      omega
    rw [if_neg h5]
    have hflat : ∀ l : List (BitVec 64), (l.flatMap (Obj.bytesLE 8)).length = 8 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        have : (Obj.bytesLE 8 a).length = 8 := by simp [Obj.bytesLE]
        simp only [List.flatMap_cons, List.length_append, List.length_cons, this, ih]; omega
    have halign : ∀ n, alignUp16 n ≤ n + 15 := fun n => by unfold alignUp16; omega
    have hrand : (wit args).init.auxv.randomBytes.length = 16 := by
      show ({ stackSize := STACK_SIZE_MAX } : ProcessInit).auxv.randomBytes.length = 16
      decide
    have hextra : (wit args).init.auxv.extra = [] := rfl
    refine ⟨_, if_neg fun h6 => ?_⟩
    rw [List.length_append, hflat] at h6
    have := halign (8 + List.foldl (fun n s => n + s.length + 1) 0 (wit args).argv + 0 + 1 + 8)
    split at h6 <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, (pack_len _ _).1, (pack_len _ _).2, hextra, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, e3, e4, List.map_nil, List.sum_nil, hrand, hsz,
        List.foldl_nil] at h6 <;>
      have := halign (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        List.foldl (fun n s => n + s.length + 1) 0 (wit args).argv + 0 + (0 + (0 + 1)) + 8) <;>
      omega
  obtain ⟨⟨sp, reg⟩, hb⟩ := hb
  have hload : ∃ s0, img.loadState (wit args) = .ok s0 := by
    unfold ElfImage.loadState
    have d1 : (wit args).dirs = [] := rfl
    have d2 : (wit args).files = [] := rfl
    simp only [hwf, d1, d2, List.any_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb]
    exact ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ := hload
  exact ⟨s0, himg ▸ hs0⟩

end Q758

namespace Q766

theorem scriptImg_wellFormed : scriptImg.WellFormed = true := by
  have hl : ∀ o n, (fileBytes o n).length = n := by intro o n; simp [fileBytes]
  have e : ∀ r ∈ scriptImg.segments, r.bytes.length =
      if r.start = 0x1000000#64 then 0x1000 else if r.start = 0x1001000#64 then 0xe000
      else if r.start = 0x100f000#64 then 0x1000 else 0x2000 := by
    intro r hr
    simp only [scriptImg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [List.length_append, List.length_replicate, hl] <;> rfl
  simp only [ElfImage.WellFormed, regionsDisjointAndAligned, regionAlignedValid, entryInExecRegion, scriptImg,
    List.length_append, List.length_replicate, hl, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, List.isEmpty_cons]
  decide

/-- The third conjunct of the goal, in full. -/
theorem nonVacuity : ∀ args, ScriptFits args → ∃ i, ctPre i ∧ i.argv.tail = args :=
  Q758.nonvacuous scriptImg rfl scriptImg_wellFormed (by decide)

end Q766

end
end

section
section
open Arm64 Arm64.Process ChachaPolyCt

namespace Q758

/-! The proposed repair: `PlacementView` also compares the status. -/

def PlacementView' (s₁ s₂ : State) : Prop :=
  PlacementView s₁ s₂ ∧ s₁.status = s₂.status

def KernelOk' (k : State → State) : Prop :=
  (∀ s, Syscall.standard s (k s)) ∧
  (∀ s₁ s₂, AtPlacementCall s₁ → PlacementView' s₁ s₂ →
    (k s₁).regs.read 0 = (k s₂).regs.read 0 ∧ (k s₁).status = (k s₂).status)

/-! ## Every modeled syscall has a successor -/

theorem total_sched (s : State) : ∃ s', execSchedGetaffinityRel s s' := by
  unfold execSchedGetaffinityRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · by_cases h : (s.readReg32 Reg.x1 * 8#32).toNat < 1
    · refine ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_pos h]
    · refine ⟨(s.writeReg64 Reg.x0 (-ENOMEM)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_neg h]
      exact Or.inl rfl

theorem total_clock (s : State) : ∃ s', execClockGettimeRel s s' := by
  unfold execClockGettimeRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, ⟨0, 0⟩, rfl⟩

theorem total_getrandom (s : State) : ∃ s', execGetrandomRel s s' := by
  unfold execGetrandomRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

theorem ite_two {α : Type} {c : Prop} [Decidable c] {R : α → α → Prop} {a b x y : α}
    (h₁ : c → R a b) (h₂ : ¬ c → R x y) : R (if c then a else x) (if c then b else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h₁ h
  · rw [if_neg h, if_neg h]; exact h₂ h

/-! ## The two placing calls, made deterministic -/

open Classical in
noncomputable def kmmap (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := Arm64.pageAlignUp len
    if _h : ∃ base, ValidMmapAddr s.mem base size then
      execMmapAt s (@Classical.epsilon (BitVec 64) ⟨0⟩ fun base => ValidMmapAddr s.mem base size)
        size prot
    else s.setStatus .OutOfMemory

theorem kmmap_rel (s : State) : execMmapRel s (kmmap s) := by
  unfold execMmapRel kmmap
  dsimp only
  by_cases c1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((s.readReg64 Reg.x1).toNat == 0) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
  · rw [if_pos c3, if_pos c3]
    by_cases c4 : ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
        decide ((s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR) ||
        !decide ((s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true
    · rw [if_pos c4, if_pos c4]
    rw [if_neg c4, if_neg c4]
    by_cases c5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
        (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
    · rw [if_pos c5, if_pos c5]
    rw [if_neg c5, if_neg c5]
  · rw [if_neg c3, if_neg c3]
    by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
    · rw [dif_pos h]
      exact Or.inl ⟨_, Classical.epsilon_spec h, rfl⟩
    · rw [dif_neg h]
      exact Or.inr ⟨h, rfl⟩

def kmremap (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC

theorem kmremap_rel (s : State) : execMremapRel s (kmremap s) := by
  unfold execMremapRel kmremap
  dsimp only
  by_cases c1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
      (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : ((s.readReg64 Reg.x1).toNat == 0 ||
      !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  exact Or.inl rfl

theorem total_std (s : State) : ∃ s', Syscall.standard s s' := by
  have key : ∀ p ∈ Syscall.standardTable, ∀ t : State, ∃ t', p.2 t t' := by
    intro p hp
    unfold Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable
      Syscall.allocTable Syscall.signalsTable Syscall.timeTable Syscall.randomTable
      Syscall.miscTable at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with rfl | hp
    all_goals try subst hp
    all_goals intro t
    all_goals first
      | exact ⟨_, rfl⟩
      | exact total_sched t
      | exact total_clock t
      | exact total_getrandom t
      | exact ⟨_, kmmap_rel t⟩
      | exact ⟨_, kmremap_rel t⟩
  unfold Syscall.standard Syscall.dispatch
  split
  · rename_i _ h heq
    exact key _ (List.mem_of_find?_eq_some heq) s
  · exact ⟨_, rfl⟩

theorem std_mmap (s : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.standard s (kmmap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 222#64) = some (SYS_MMAP, execMmapRel) := by rfl
  rw [hfind]
  exact kmmap_rel s

theorem std_mremap (s : State) (h : s.readReg64 Reg.x8 = 216#64) :
    Syscall.standard s (kmremap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 216#64) = some (SYS_MREMAP, execMremapRel) := by
    rfl
  rw [hfind]
  exact kmremap_rel s

noncomputable def kern (s : State) : State :=
  if s.readReg64 Reg.x8 = 222#64 then kmmap s
  else if s.readReg64 Reg.x8 = 216#64 then kmremap s
  else Classical.choose (total_std s)

theorem allPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool)
    (n : Nat) : ∀ a, m₁.allPerm p a n = m₂.allPerm p a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; simp only [Mem.allPerm, h, ih]

theorem countPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countPerm p a n = m₂.countPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.countPerm, h, ih]

theorem mmapAt_congr (s₁ s₂ : State) (h0 : s₁.regs.read 0 = s₂.regs.read 0)
    (hst : s₁.status = s₂.status) (hp : s₁.physMemAvail = s₂.physMemAvail)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (b₁ b₂ : Memory) (r : Nat) :
    (execMmapAt s₁ base size prot b₁ r).regs.read 0 =
      (execMmapAt s₂ base size prot b₂ r).regs.read 0 ∧
    (execMmapAt s₁ base size prot b₁ r).status = (execMmapAt s₂ base size prot b₂ r).status := by
  unfold execMmapAt
  rw [hp]
  split
  · dsimp only
    split
    · exact ⟨rfl, hst⟩
    · exact ⟨rfl, hst⟩
  split
  · exact ⟨h0, rfl⟩
  · exact ⟨rfl, hst⟩

def R (u v : State) : Prop := u.regs.read 0 = v.regs.read 0 ∧ u.status = v.status

theorem kmmap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmmap s₁).regs.read 0 = (kmmap s₂).regs.read 0 ∧ (kmmap s₁).status = (kmmap s₂).status := by
  obtain ⟨⟨hr, hperm, _, hphys, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h5 : s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5 := hr 5 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  have hvalid : ∀ size, (fun base => ValidMmapAddr s₁.mem base size) =
      (fun base => ValidMmapAddr s₂.mem base size) := by
    intro size
    funext base
    unfold ValidMmapAddr Mem.canMap
    rw [allPerm_congr _ _ hperm]
  have hex : ∀ size, (∃ base, ValidMmapAddr s₁.mem base size) =
      (∃ base, ValidMmapAddr s₂.mem base size) := fun size => congrArg Exists (hvalid size)
  unfold kmmap
  dsimp only
  simp only [h0, h1, h2, h3, h5, Mem.countRw, countPerm_congr _ _ hperm,
    allPerm_congr _ _ hperm, hvalid, hex]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ?_) fun _ => ?_
  · refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
    exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
  · by_cases h : ∃ base, ValidMmapAddr s₂.mem base (Arm64.pageAlignUp (s₂.readReg64 Reg.x1).toNat)
    · have h' : ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_pos h', dif_pos h]
      exact mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
    · have h' : ¬ ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_neg h', dif_neg h]
      exact ⟨h00, rfl⟩

theorem kmremap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmremap s₁).regs.read 0 = (kmremap s₂).regs.read 0 ∧
      (kmremap s₁).status = (kmremap s₂).status := by
  obtain ⟨⟨hr, _, _, _, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  unfold kmremap
  dsimp only
  simp only [h0, h1, h2, h3]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ⟨rfl, hst⟩

/-- Under the repaired view a deterministic kernel exists. -/
theorem exists_kernelOk' : ∃ k, KernelOk' k := by
  refine ⟨kern, fun s => ?_, fun s₁ s₂ hat h => ?_⟩
  · unfold kern
    split
    · exact std_mmap s ‹_›
    split
    · exact std_mremap s ‹_›
    · exact Classical.choose_spec (total_std s)
  · have h8 : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := h.1.1 8 (Or.inr (by decide))
    have hat' : s₁.readReg64 Reg.x8 = 222#64 ∨ s₁.readReg64 Reg.x8 = 216#64 := hat
    unfold kern
    rw [← h8]
    rcases hat' with e | e
    · simp only [e, if_true]
      exact kmmap_congr s₁ s₂ h
    · simp only [e, show (216#64 : BitVec 64) ≠ 222#64 by decide, if_false, if_true]
      exact kmremap_congr s₁ s₂ h

end Q758

/-- Session 10: with `PlacementView` comparing the status, the witness kernel satisfies `KernelOk`. -/
theorem ChachaPolyCt.exists_kernelOk : ∃ k, KernelOk k := by
  obtain ⟨k, h1, h2⟩ := Q758.exists_kernelOk'
  exact ⟨k, h1, fun s₁ s₂ hat hv => h2 s₁ s₂ hat ⟨hv, hv.2.2.2.2⟩⟩

end
end

section
section
/-!
# q773 Blueprint: the goal `scriptElf_constantTime` from the milestones

`hEnd`: from `main`'s epilogue (two runs, `AtEnd`), the epilogue, the return to `mainRet`, the `bl exit`
and `ExitOk` end both runs with equivalent traces.
`hStart`: from two loaded images (same public view), `StartOk_v2` reaches `main`, and `main`'s prologue
reaches the first loop head (`AtLoop`) or, for `argc < 2`, the epilogue (`AtEnd`, then `hEnd`).
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q773

/-! ## The prologue of `main` (0x1001704 to the loop head 0x1001758, or to the epilogue via
0x1002940 when `argc < 2` as a signed 32-bit value) -/

/-- Where the prologue run stops. -/
def PStop (s : State) : Prop :=
  (s.status = .Running ∧ (s.pc = loopHead ∨ s.pc = mainEpilogue)) ∨ Terminated s

/-- What the prologue needs at `main`'s entry. -/
def PEntry (s : State) : Prop :=
  s.status = .Running ∧ s.pc = mainAddr ∧ ImageLoaded s ∧ s.sp.toNat % 16 = 0 ∧
  0x100 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
  ∀ a, stackBelow (s.sp - 0x100#64) s.sp a → IsRw s.mem a ∧ ¬ InGot a

/-- `w0` is less than 2 as a signed 32-bit value. -/
def ArgcLt2 (x : BitVec 64) : Prop := x.toNat % 2 ^ 32 < 2 ∨ 2 ^ 31 ≤ x.toNat % 2 ^ 32

/-- The state after the prologue, from the entry state `s₀`. -/
def AfterPrologue (s₀ s : State) : Prop :=
  s.status = .Running ∧ s.sp = s₀.sp - 0x100#64 ∧ s.dit = true ∧ s.tpidrEl0 = s₀.tpidrEl0 ∧
  s.os = s₀.os ∧ s.exclFails = s₀.exclFails ∧ ImageLoaded s ∧
  (∀ a, s.mem.perm a = s₀.mem.perm a) ∧ (∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
  (∀ a, ¬ stackBelow (s₀.sp - 0x100#64) s₀.sp a → s.mem.read8 a = s₀.mem.read8 a) ∧
  readLe s.mem (s.sp + 0xa8#64) 8 = (s₀.regs.read 30).toNat ∧
  (ArgcLt2 (s₀.regs.read 0) → s.pc = mainEpilogue ∧ s.regs.read 0 = 0#64) ∧
  (¬ ArgcLt2 (s₀.regs.read 0) →
     s.pc = loopHead ∧ s.regs.read 20 = 10#64 ∧ s.regs.read 21 = BitVec.ofNat 64 maxLen ∧
     s.regs.read 22 = 0x199999999999999a#64 ∧ s.regs.read 24 = 1#64 ∧
     s.regs.read 25 = s₀.regs.read 1 ∧ s.regs.read 26 = newStrAddr ∧
     s.regs.read 29 = s.sp + 0xa0#64 ∧
     readLe s.mem (s.sp + 0x78#64) 8 = (s₀.regs.read 0).toNat % 2 ^ 32)

/-! ## The epilogue and `exit` -/

/-! ## Start, from the loaded image -/

end Q773

end
end

section
section
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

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

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem toNat_add_ofNat (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- The code segment as `m` holds it. Preserved by every write outside `[0x1001000, 0x100f000)`. -/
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

/-- Fetch from a memory holding the code: `a = 0x1001000 + o`. -/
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

end Q770

end
end

section
section
/-!
# Framework for `StartOk_v2` (q770)

`StartOk_v2` is relational, but the two start states differ only in the contents of standard input,
which startup never touches. Here:

* `Runs k s t`: a run from `s` to `t` that is the same for every operating-system state
  `o` (so for every standard input), with a fixed trace free of `.varTime`;
* `Runs.step`, `Runs.setTid`: single instruction steps (the latter the only system call of startup);
* `startOk_of_single`: `StartOk_v2` follows from `SingleStart`, a statement about ONE run.
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

abbrev St := Arm64.State

/-- Replace the operating-system state. -/
def setOs (o : LinuxOsState) (s : St) : St := { s with os := o }

def NoVar (tr : List Effect) : Prop := ∀ e ∈ tr, e ≠ .varTime

theorem noVar_append {a b : List Effect} (ha : NoVar a) (hb : NoVar b) : NoVar (a ++ b) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact ha e h
  · exact hb e h

end Q770

end
end

section
section
/-!
# `StartOk_v2` reduces to a statement about one run (q770)
-/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q770

def setStdin (x : Bytes) (o : LinuxOsState) : LinuxOsState := { o with fs := { o.fs with stdin := x } }

/-- The loader uses standard input only to fill `fs.stdin`. -/
theorem loadState_stdin (img : ElfImage) (i : ProcessInputs) (x : Bytes) :
    img.loadState { i with stdin := x } =
      (img.loadState i).map (fun s => setOs (setStdin x s.os) s) := by
  have e : buildInitialStack img { i with stdin := x } = buildInitialStack img i := rfl
  unfold ElfImage.loadState
  simp only [e]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases buildInitialStack img i with
  | error m => rfl
  | ok r => rfl

theorem ctTraceEquiv_self {tr : List Effect} (h : NoVar tr) : ctTraceEquiv tr tr := by
  have : ∃ e, ctTrace? tr = some e := by
    unfold ctTrace?
    induction tr with
    | nil => exact ⟨[], rfl⟩
    | cons a l ih =>
      obtain ⟨e, he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have ha : ∃ b, ctEffect? a = some b := by
        have := h a List.mem_cons_self
        unfold ctEffect?
        split
        · exact absurd rfl this
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := ha
      exact ⟨b :: e, by rw [List.mapM_cons, hb, he]; rfl⟩
  obtain ⟨e, he⟩ := this
  exact ⟨e, he, he⟩

end Q770

end
end

section
section
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.write8 Mem.read8
  by_cases h : b = a <;> simp [h]

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.write8 Mem.perm
  by_cases h : b = a
  · subst h
    simp only [if_true]
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y <;> rfl
  · simp [h]

theorem vmMeta_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) (h : m.metaReadable a = true) :
    (m.write8 a v).vmMeta b = m.vmMeta b := by
  unfold Mem.write8 Mem.vmMeta
  by_cases hb : b = a
  · subst hb
    simp only [if_true]
    unfold Mem.metaReadable at h
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y with
      | none => rfl
      | some pv =>
        obtain ⟨p, ⟨lf, an⟩⟩ := pv
        rw [hc] at h
        have : lf = false := by
          cases lf
          · rfl
          · exact absurd h (by simp [VmMeta.readable])
        subst this
        rfl
  · simp [hb]

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

/-- `m` differs from `m₀` only in bytes of `F`; permissions and metadata are those of `m₀`. -/
def Inv (F : BitVec 64 → Prop) (m₀ m : Memory) : Prop :=
  (∀ a, m.perm a = m₀.perm a) ∧ (∀ a, m.vmMeta a = m₀.vmMeta a) ∧
  (∀ a, ¬ F a → m.read8 a = m₀.read8 a)

theorem Inv.refl (F : BitVec 64 → Prop) (m : Memory) : Inv F m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Inv.write8 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 8) (ha : F a) :
    Inv F m₀ (m.write8 a v) := by
  have hr : m.metaReadable a = true := by
    rw [metaReadable_eq m₀ m a (h.2.1 a)]; exact (hF a ha).2
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [perm_write8]; exact h.1 b
  · rw [vmMeta_write8 _ _ _ _ hr]; exact h.2.1 b
  · rw [read8_write8, if_neg (fun e => hb (by rw [e]; exact ha))]; exact h.2.2 b hb

theorem Inv.write64 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
    (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((h.write8 hF _ _ (ha 0 (by omega))).write8 hF _ _ (ha 1 (by omega))).write8 hF _ _
    (ha 2 (by omega))).write8 hF _ _ (ha 3 (by omega))).write8 hF _ _ (ha 4 (by omega))).write8 hF _ _
    (ha 5 (by omega))).write8 hF _ _ (ha 6 (by omega))).write8 hF _ _ (ha 7 (by omega)))

theorem add_one_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem allPerm_of (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allPerm p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem allMeta_of (m : Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (a + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem Inv.canWrite {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsRw m₀ (a + BitVec.ofNat 64 i)) : m.canWrite a n = true := by
  refine allPerm_of _ _ _ _ (fun i hi => ?_)
  rw [h.1, (ha i hi).1]; rfl

theorem Inv.canRead {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsReadable m₀ (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_of _ _ _ _ (fun i hi => ?_), allMeta_of _ _ _ (fun i hi => ?_)]
  · rfl
  · rw [metaReadable_eq m₀ m _ (h.2.1 _)]; exact (ha i hi).2
  · obtain ⟨⟨p, hp, hr⟩, _⟩ := ha i hi
    rw [h.1, hp]; exact hr

theorem IsRw.readable {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem Inv.code {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (hc : Code m₀) : Code m := by
  intro i hi
  have c := hc i hi
  refine ⟨by rw [h.1]; exact c.1, ?_⟩
  rw [h.2.2 _ (fun f => ?_)]
  · exact c.2
  · have := (hF _ f).1
    rw [c.1] at this
    exact absurd this (by decide)

theorem Inv.image {F : BitVec 64 → Prop} {m₀ : Memory} {s s' : State} (h : Inv F m₀ s'.mem)
    (hF : ∀ a, F a → IsRw m₀ a) (hG : ∀ a, F a → ¬ InGot a) (hs : s.mem = m₀)
    (hI : ImageLoaded s) : ImageLoaded s' := by
  subst hs
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨p, mr, rd⟩ := hI.1 r hr hfr i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => ?_)]
    · exact rd
    · have := (hF _ f).1
      rw [p] at this
      rw [Option.some.inj this] at hfr
      exact absurd hfr (by decide)
  · obtain ⟨p, mr, rd⟩ := hI.2 i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => hG _ f ?_)]
    · exact rd
    · have hg : gotLen = 0x68 := rfl
      have hga : gotAddr.toNat = 0x100fe10 := rfl
      unfold InGot
      rw [toNat_add_ofNat _ _ (by omega)]
      omega

/-! ## 64-bit loads after stores -/

theorem add_ofNat_inj (a : BitVec 64) (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j ↔ i = j := by
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro h; rw [h]

theorem concat_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | h | h | h | h | h | h | h
  all_goals
    repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  have key : ∀ i, i < 8 → (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold Mem.write64
    simp (disch := omega) only [read8_write8, add_ofNat_inj,
      show ∀ n : Nat, (a + (n : BitVec 64)) = a + BitVec.ofNat 64 n from fun _ => rfl]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> simp
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega),
    key 5 (by omega), key 6 (by omega), key 7 (by omega)]
  exact concat_extract v

theorem read8_write64_other (m : Memory) (b w x : BitVec 64)
    (h : ∀ j, j < 8 → x ≠ b + BitVec.ofNat 64 j) : (m.write64 b w).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem read64_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read64_write64_disj (m : Memory) (a b w : BitVec 64)
    (h : ∀ i, i < 8 → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write64 b w).read64 a = m.read64 a :=
  read64_congr _ _ _ (fun i hi => read8_write64_other _ _ _ _ (h i hi))

/-- Distinct 8-byte slots at offsets `p`, `q` from `sp` (offsets as 64-bit words). -/
theorem slot_ne (sp p q : BitVec 64)
    (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → ∀ j, j < 8 → sp + p + BitVec.ofNat 64 i ≠ sp + q + BitVec.ofNat 64 j := by
  intro i hi j hj e
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

/-! ## States -/

def mk (e : State) (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory) :
    State :=
  { e with regs := ⟨r⟩, sp := sp, pc := pc, pstate := ps, mem := m }

def upd (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = i then v else r j

variable (k : State → State) (e : State)

variable {k e}

/-! ## Instruction forms -/

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

theorem spal (h : sp.toNat % 16 = 0) : (mk e r sp pc ps m).spAligned = true := by
  have : sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  unfold CpuState.spAligned
  simpa [mk] using this

theorem instEffects_cov (s s' : State) (inst : Instr) (h : s.dit = true)
    (c : isDitCovered inst = true) : instEffects s s' inst = instEffectsBase s s' inst := by
  simp only [instEffects, h, c, Bool.and_self, if_true]

theorem rd_gpr (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := by
  show (if n == 31#5 then 0#64 else r n) = r n
  rw [h]; rfl

theorem wr_gpr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := by
  unfold CpuState.writeReg64 mk
  simp only [h]
  rfl

theorem rd_sp : (mk e r sp pc ps m).readReg64 .sp = sp := rfl

variable {s' : State} {tr : List Effect}

theorem add_eval (x y : BitVec 64) : evalAddSub .W64 .ADD x y none = (x + y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)) = x + y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-! Loads and stores -/

end Forms

end Q770

end
end

section
section
/-!
# Startup (q770): symbolic-execution framework

`sx`: one instruction of a `Runs`; `ex_*`: the effect of each instruction form on `mk`.
`A n` is the address `n`.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instructions that commute with the operating-system state and are not variable-time -/

/-! ## Addresses -/

def A (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

theorem A_toNat (n : Nat) (h : n < 2 ^ 64) : (A n).toNat = n := by
  unfold A; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## The program counter -/

def P (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

/-! ## One step -/

/-! ## Instruction forms -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

theorem adv (h : pc + 4#64 = npc) : (mk e r sp pc ps m).advancePC = mk e r sp npc ps m := by
  subst h; rfl

theorem rd (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := rd_gpr n h

theorem wr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := wr_gpr d h v

theorem wr64 (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg .W64 (.gpr d) v = mk e (upd r d v) sp pc ps m := wr_gpr d h v

theorem rd64 (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg .W64 (.gpr n) = r n := rd_gpr n h

/-- The 32-bit view of a value. -/
def w32 (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

theorem rd32 (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg .W32 (.gpr n) = w32 (r n) := by
  show w32 ((mk e r sp pc ps m).readReg64 (.gpr n)) = _
  rw [rd n h]

theorem wr32 (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg .W32 (.gpr d) v = mk e (upd r d (w32 v)) sp pc ps m := by
  unfold CpuState.writeReg
  exact wr d h _

theorem ex_movz (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : Nat) (hd : (d == 31#5) = false)
    (hv : (imm.zeroExtend 64) <<< hw = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure, execMoveWide, hv, wr64 d hd, adv hn]

theorem ex_movz32 (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (v : Nat) (hd : (d == 31#5) = false)
    (hv : w32 ((imm.zeroExtend 64) <<< hw) = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm hw) (mk e r sp pc ps m)
      = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure, execMoveWide, wr32 d hd, hv, adv hn]

theorem sub_eval (x y : BitVec 64) : evalAddSub .W64 .SUB x y none = (x - y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)) = x - y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

/-- `add xd, xn, #imm` (xn may be `sp`). -/
theorem ex_addi (d : BitVec 5) (n : Reg) (imm : BitVec 12) (x y v : BitVec 64)
    (hd : (d == 31#5) = false) (hx : (mk e r sp pc ps m).readReg64 n = x)
    (hy : imm.zeroExtend 64 = y) (hv : x + y = v) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) n imm false) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have hx' : (mk e r sp pc ps m).readReg .W64 n = x := hx
  simp only [execInstPure, execAddSubImm, hx', Bool.false_eq_true, if_false, hy, add_eval,
    wr64 d hd, adv hn]

def cmpF32 (x y : BitVec 64) : PState := ((evalAddSub .W32 .SUBS x y none).2).getD PState.zero

theorem ex_cmpi32 (n : BitVec 5) (imm : BitVec 12) (x y : BitVec 64) (hx : (n == 31#5) = false)
    (hy : imm.zeroExtend 64 = y) (hv : w32 (r n) = x) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mk e r sp pc ps m)
      = mk e r sp npc (cmpF32 x y) m := by
  subst hv
  have h : (evalAddSub .W32 .SUBS (w32 (r n)) y none).2 = some (cmpF32 (w32 (r n)) y) := rfl
  simp only [execInstPure, execAddSubImm, rd32 n hx, Bool.false_eq_true, if_false, hy, h]
  exact adv (e := e) (r := r) (sp := sp) (ps := cmpF32 (w32 (r n)) y) (m := m) hn

theorem ex_adr (page : Bool) (d : BitVec 5) (off : BitVec 64) (v : Nat)
    (hd : (d == 31#5) = false)
    (hv : (if page then pc &&& 0xfffffffffffff000#64 else pc) + off = A v) (hn : pc + 4#64 = npc) :
    execInstPure (.adr page (.gpr d) off) (mk e r sp pc ps m) = mk e (upd r d (A v)) sp npc ps m := by
  simp only [execInstPure]
  show ((mk e r sp pc ps m).writeReg64 (.gpr d)
    ((if page then pc &&& 0xfffffffffffff000#64 else pc) + off)).advancePC = _
  rw [hv, wr d hd, adv hn]

theorem ex_b (off : BitVec 64) (hn : pc + off = npc) :
    execInstPure (.b off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  subst hn; rfl

theorem ex_bl (off lr : BitVec 64) (hl : pc + 4#64 = lr) (hn : pc + off = npc) :
    execInstPure (.bl off) (mk e r sp pc ps m) = mk e (upd r 30#5 lr) sp npc ps m := by
  subst hn hl; rfl

theorem ex_ret (n : BitVec 5) (hx : (n == 31#5) = false) (hv : r n = npc) :
    execInstPure (.ret (.gpr n)) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  simp only [execInstPure, rd n hx, hv]; rfl

theorem ex_bcond_t (c : CondCode) (off : BitVec 64) (h : ConditionHolds c ps = true)
    (hn : pc + off = npc) :
    execInstPure (.bCond c off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  have h' : ConditionHolds c (mk e r sp pc ps m).pstate = true := h
  simp only [execInstPure, h', if_true]
  subst hn; rfl

theorem ex_bcond_f (c : CondCode) (off : BitVec 64) (h : ConditionHolds c ps = false)
    (hn : pc + 4#64 = npc) :
    execInstPure (.bCond c off) (mk e r sp pc ps m) = mk e r sp npc ps m := by
  have h' : ConditionHolds c (mk e r sp pc ps m).pstate = false := h
  simp only [execInstPure, h', Bool.false_eq_true, if_false]
  exact adv hn

/-! Logical and arithmetic, register -/

theorem ex_mov (d n : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : r n = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e0 : (mk e r sp pc ps m).readReg .W64 .xzr = 0#64 := rfl
  have e1 : shiftVal .W64 (r n) .LSL 0 = r n := by
    show r n <<< 0 = r n
    exact BitVec.shiftLeft_zero _
  have e2 : evalLogical .W64 .ORR 0#64 (r n) (mk e r sp pc ps m).pstate = (r n, none) := by
    show (0#64 ||| r n, none) = (r n, none)
    rw [BitVec.zero_or]
  simp only [execInstPure, execLogicalShift, e0, rd64 n hx, e1, e2, wr64 d hd, adv hn]

theorem w32_w32 (x : BitVec 64) : w32 (w32 x) = w32 x := by
  unfold w32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32 <;> simp [BitVec.getLsbD_setWidth, h, hi]

theorem ex_mov32 (d n : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : w32 (r n) = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e0 : (mk e r sp pc ps m).readReg .W32 .xzr = 0#64 := rfl
  have e1 : shiftVal .W32 (w32 (r n)) .LSL 0 = w32 (r n) := by
    show (((w32 (r n)).setWidth 32) <<< (0 % 32)).setWidth 64 = w32 (r n)
    rw [Nat.zero_mod, BitVec.shiftLeft_zero]
    exact w32_w32 _
  have e2 : evalLogical .W32 .ORR 0#64 (w32 (r n)) (mk e r sp pc ps m).pstate
      = (w32 (r n), none) := by
    refine Prod.ext ?_ rfl
    show w32 (0#64 ||| w32 (r n)) = w32 (r n)
    rw [BitVec.zero_or, w32_w32]
  simp only [execInstPure, execLogicalShift, e0, rd32 n hx, e1, e2, wr32 d hd, w32_w32, adv hn]

/-! System registers -/

/-! Loads and stores -/

theorem aligned (h : sp.toNat % 16 = 0) (a : AddrMode) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  generalize a.baseReg = b
  cases b with
  | sp => exact spal h
  | gpr n => rfl
  | xzr => rfl

theorem ex_ldp (a b : BitVec 5) (am : AddrMode) (ea eb va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hea : evalAddrMode (mk e r sp pc ps m) am = (ea, none))
    (heb : ea + 8#64 = eb) (hr : m.canRead ea 8 = true) (hr2 : m.canRead eb 8 = true)
    (hva : m.read64 ea = va) (hvb : m.read64 eb = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.ldp .W64 false (.gpr a) (.gpr b) am) (mk e r sp pc ps m)
      = mk e (upd (upd r a va) b vb) sp npc ps m := by
  have hr' : (mk e r sp pc ps m).mem.canRead ea 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canRead eb 8 = true := hr2
  simp only [execInstPure, execLdp, aligned hs am, hea, MemWidth.bytes, heb, hr', hr2',
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  show (((mk e r sp pc ps m).writeReg .W64 (.gpr a) (m.read64 ea)).writeReg .W64 (.gpr b)
    (m.read64 eb)).advancePC = _
  rw [hva, hvb, wr64 a ha, wr64 b hb, adv hn]

theorem ex_str (sz : MemWidth) (t : BitVec 5) (a : AddrMode) (ea v : BitVec 64)
    (hs : sp.toNat % 16 = 0) (ha : evalAddrMode (mk e r sp pc ps m) a = (ea, none))
    (hr : m.canWrite ea sz.bytes = true) (hv : r t = v) (ht : (t == 31#5) = false)
    (hn : pc + 4#64 = npc) :
    execInstPure (.str sz (.gpr t) a) (mk e r sp pc ps m)
      = mk e r sp npc ps (m.writeSized sz ea v) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea sz.bytes = true := hr
  simp only [execInstPure, execStr, aligned hs a, ha, hr', Bool.not_true, Bool.false_eq_true,
    if_false, rd t ht, hv]
  exact adv (e := e) (r := r) (sp := sp) (ps := ps) (m := m.writeSized sz ea v) hn

theorem ex_stp (a b : BitVec 5) (am : AddrMode) (ea eb va vb : BitVec 64)
    (hs : sp.toNat % 16 = 0) (hea : evalAddrMode (mk e r sp pc ps m) am = (ea, none))
    (heb : ea + 8#64 = eb) (hr : m.canWrite ea 8 = true) (hr2 : m.canWrite eb 8 = true)
    (hva : r a = va) (hvb : r b = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.stp .W64 (.gpr a) (.gpr b) am) (mk e r sp pc ps m)
      = mk e r sp npc ps ((m.write64 ea va).write64 eb vb) := by
  have hr' : (mk e r sp pc ps m).mem.canWrite ea 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canWrite eb 8 = true := hr2
  simp only [execInstPure, execStp, aligned hs am, hea, MemWidth.bytes, heb, hr', hr2',
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, rd a ha, rd b hb, hva, hvb]
  exact adv (e := e) (r := r) (sp := sp) (ps := ps) (m := (m.write64 ea va).write64 eb vb) hn

theorem am_off (n : Reg) (off x ea : BitVec 64) (h : (mk e r sp pc ps m).readReg64 n = x)
    (he : x + off = ea) : evalAddrMode (mk e r sp pc ps m) (.Offset n off) = (ea, none) := by
  show ((mk e r sp pc ps m).readReg64 n + off, none) = _
  rw [h, he]

theorem am_uns (n : Reg) (off x ea : BitVec 64) (h : (mk e r sp pc ps m).readReg64 n = x)
    (he : x + off = ea) : evalAddrMode (mk e r sp pc ps m) (.UnscaledOffset n off) = (ea, none) := by
  show ((mk e r sp pc ps m).readReg64 n + off, none) = _
  rw [h, he]

end Forms

/-! ## Flags of a comparison -/

end Q770

end
end

section
section
/-!
# M3: musl's `read` and `write` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## Helpers -/

/-! ## The kernel's `read` and `write` -/

/-! ## The supervisor-call steps -/

variable {k : State → State} {e : State} {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64}
  {ps : PState} {m : Memory} {s' : State} {tr : List Effect}

/-! ## The two paths

For both, the run is computed for any entry state with the given public values; the effect trace
is an explicit function of those values and the system call's effects. -/

section Path

variable (k : State → State) (e : State) (r0 : BitVec 5 → BitVec 64) (sp0 buf lo : BitVec 64)

end Path

/-! ## The contracts -/

end Q770

end
end

section
section
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

theorem toNat_append_mul {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem readLe_8 (m : Memory) (a : BitVec 64) : readLe m a 8 = (m.read64 a).toNat := by
  unfold readLe readLe readLe readLe readLe readLe readLe readLe readLe Mem.read64
  simp only [toNat_append_mul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

/-- A load of a slot that a later store at another offset from `sp` does not touch. -/
theorem rd_off (m : Memory) (sp p q w : BitVec 64)
    (h : (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      q.toNat + 8 ≤ 2 ^ 64) : (m.write64 (sp + q) w).read64 (sp + p) = m.read64 (sp + p) :=
  read64_write64_disj _ _ _ _ (slot_ne _ _ _ h.1 h.2.1 h.2.2)

/-! ## The path -/

/-! ## The contract -/

end Q770

end
end

section
section
/-!
# q773 Part P: `main`'s prologue

One explicit run from each entry state (`runA` for `argc < 2`, through the `b.lt` to the
epilogue; `runB` otherwise, to the loop head), with an explicit trace `preT`. The trace depends on
the entry state only through `PSTATE.DIT`, the stack pointer, the registers, and (while DIT may be
clear) the bytes the frame stores read back, which agree in two runs whose memories agree
bytewise (`preT_cong`). The end states are `mk`-states agreeing on everything `LowEq` asks.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q773.PartP

open Q770

/-! ## The `b.lt` flag test -/

theorem sx33 (y : BitVec 32) : (y.signExtend 33).toNat = if y.toNat < 2 ^ 31 then y.toNat else y.toNat + 2 ^ 32 := by
  rw [BitVec.toNat_signExtend]
  have := y.isLt
  rw [BitVec.msb_eq_decide]
  by_cases h : y.toNat < 2 ^ 31
  · simp [h]; split <;> omega
  · simp [h]; split <;> omega

theorem lt_flag (x : BitVec 64) :
    ConditionHolds .LT (cmpF32 (w32 x) 2#64) =
      decide (x.toNat % 2 ^ 32 < 2 ∨ 2 ^ 31 ≤ x.toNat % 2 ^ 32) := by
  have key : ConditionHolds .LT (cmpF32 (w32 x) 2#64) =
      (1#33 + ((~~~((2#64).truncate 32)).signExtend 33 + ((w32 x).truncate 32).signExtend 33)).msb := by
    show (_ != _) = _
    simp only [cmpF32, evalAddSub, AddWithCarry32, Option.getD_some, if_true]
    cases (1#33 + ((~~~((2#64).truncate 32)).signExtend 33 + ((w32 x).truncate 32).signExtend 33)).msb <;> simp
  rw [key, BitVec.msb_eq_decide]
  have h1 : (~~~((2#64).truncate 32) : BitVec 32).signExtend 33 = 0x1fffffffd#33 := by decide
  have h2 : ((w32 x).truncate 32).toNat = x.toNat % 2 ^ 32 := by
    simp [w32, BitVec.toNat_setWidth]
  rw [h1]
  simp only [BitVec.toNat_add, sx33, h2]
  have := x.isLt
  by_cases h : x.toNat % 2 ^ 32 < 2 ^ 31
  · simp only [h, if_true]; simp; rw [← Bool.decide_or, decide_eq_decide]; omega
  · simp only [h, if_false]; simp; rw [← Bool.decide_or, decide_eq_decide]; omega

/-! ## One step of a run to `PStop` -/

theorem gp {k : State → State} {s t u : State} {tr eff : List Effect} (o : Nat) (inst : Instr)
    (hrun : s.status = .Running) (hc : Code s.mem) (hpc : s.pc = P o)
    (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0) (hno : o ≠ 0x758 ∧ o ≠ 0x194c)
    (hdec : decode (word o) = some inst) (hns : inst ≠ .system false 0#16)
    (hex : execInstPure inst s = t) (heff : instEffects s t inst = eff)
    (hrest : RunTo (kernelProgram k) PStop t u tr) :
    RunTo (kernelProgram k) PStop s u (.pc (P o) :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem s.mem s.pc = some inst := by
    rw [fetch _ hc s.pc o hpc ho.1 ho.2, hdec]
  have hP : (P o).toNat = 0x1001000 + o := by
    unfold P; rw [BitVec.toNat_ofNat]; omega
  have hstop : ¬ PStop s := by
    rintro (⟨_, h | h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpc] at h
      have := congrArg BitVec.toNat h
      rw [hP] at this
      have e : loopHead.toNat = 0x1001758 := rfl
      omega
    · rw [hpc] at h
      have := congrArg BitVec.toNat h
      rw [hP] at this
      have e : mainEpilogue.toNat = 0x100294c := rfl
      omega
    · rw [hrun] at h; cases h
    · rw [hrun] at h; cases h
  have hstep : Step (kernelProgram k) s t := by
    rw [← hex]; exact Step.exec hrun hf hns
  have := RunTo.step hstop hstep hrest
  have eq : stepEffects (kernelProgram k) s t = .pc (P o) :: eff := by
    unfold stepEffects; rw [hf, hpc]; dsimp only; rw [heff]
  rwa [eq] at this

/-! ## Effects -/

def nd (d : Bool) (base : List Effect) (vals : List (BitVec 64)) : List Effect :=
  if d then base else base ++ [.nonDit vals]

def mdw (m : Memory) (a b : BitVec 64) : List (BitVec 64) :=
  packBytesLE (m.readBytes a 8) ++ packBytesLE (m.readBytes b 8)

theorem packBytesLE_ne (b : BitVec 8) (bs : List (BitVec 8)) : packBytesLE (b :: bs) ≠ [] := by
  rw [packBytesLE]; exact List.cons_ne_nil _ _

theorem mdw_ne (m : Memory) (a b : BitVec 64) : mdw m a b ≠ [] := by
  unfold mdw
  intro h
  exact packBytesLE_ne _ _ (List.append_eq_nil_iff.1 h).1

theorem ie_nd {s t : State} {inst : Instr} {base : List Effect} {vals : List (BitVec 64)}
    (hc : isDitCovered inst = true) (hb : instEffectsBase s t inst = base)
    (hv : nonDitDataVals s t inst base = vals) (hne : vals ≠ []) :
    instEffects s t inst = nd s.dit base vals := by
  unfold instEffects nd
  simp only [hc, Bool.and_true, hb, hv]

theorem ie_nil {s t : State} {inst : Instr} {base : List Effect}
    (hb : instEffectsBase s t inst = base) (hv : nonDitDataVals s t inst base = []) :
    instEffects s t inst = base := by
  unfold instEffects
  simp only [hb, hv]
  split <;> rfl

theorem ie_stp {s t : State} (a b : BitVec 5) (am : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned s am = true) (hea : (evalAddrMode s am).1 = ea)
    (hw : s.mem.canWrite ea 8 = true) (hw2 : s.mem.canWrite (ea + 8#64) 8 = true) :
    instEffects s t (.stp .W64 (.gpr a) (.gpr b) am) =
      nd s.dit [.memWrite ea 8, .memWrite (ea + 8#64) 8] (mdw t.mem ea (ea + 8#64)) := by
  have hb : instEffectsBase s t (.stp .W64 (.gpr a) (.gpr b) am) =
      [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
    simp only [instEffectsBase, pairMemWidth, hal, hea, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hw, hw2]
    rfl
  refine ie_nd rfl hb ?_ (mdw_ne _ _ _)
  simp [nonDitDataVals, memDataWords, mdw]


theorem ie_str {s t : State} (t' : BitVec 5) (am : AddrMode) (ea : BitVec 64)
    (hd : s.dit = true) (hal : checkAddrSPAligned s am = true) (hea : (evalAddrMode s am).1 = ea)
    (hw : s.mem.canWrite ea 8 = true) :
    instEffects s t (.str .X64 (.gpr t') am) = [.memWrite ea 8] := by
  rw [instEffects_cov _ _ _ hd rfl]
  simp only [instEffectsBase, hal, hea, MemWidth.bytes, hw, Bool.not_true, Bool.false_eq_true,
    if_false, if_true]

/-! ## Instruction forms not in q770 -/

section Forms

variable {e : State} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

theorem ex_subsp (imm : BitVec 12) (y v : BitVec 64) (hy : imm.zeroExtend 64 = y)
    (hv : sp - y = v) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) (mk e r sp pc ps m)
      = mk e r v npc ps m := by
  subst hv
  have hx : (mk e r sp pc ps m).readReg .W64 .sp = sp := rfl
  simp only [execInstPure, execAddSubImm, hx, Bool.false_eq_true, if_false, sub_eval, hy]
  subst hn; rfl

theorem ex_orri (d : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : pc + 4#64 = npc) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mk e r sp pc ps m)
      = mk e (upd r d mask) sp npc ps m := by
  have e0 : (mk e r sp pc ps m).readReg .W64 .xzr = 0#64 := rfl
  have e2 : evalLogical .W64 .ORR 0#64 mask (mk e r sp pc ps m).pstate = (mask, none) := by
    show (0#64 ||| mask, none) = (mask, none)
    rw [BitVec.zero_or]
  simp only [execInstPure, execLogicalImm, e0, e2, wr64 d hd, adv hn]

theorem ex_eori (d n : BitVec 5) (mask v : BitVec 64) (hd : (d == 31#5) = false)
    (hx : (n == 31#5) = false) (hv : r n ^^^ mask = v) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalImm .W64 .EOR (.gpr d) (.gpr n) mask) (mk e r sp pc ps m)
      = mk e (upd r d v) sp npc ps m := by
  subst hv
  have e2 : evalLogical .W64 .EOR (r n) mask (mk e r sp pc ps m).pstate = (r n ^^^ mask, none) := rfl
  simp only [execInstPure, execLogicalImm, rd64 n hx, e2, wr64 d hd, adv hn]

theorem ex_movwzr (d : BitVec 5) (hd : (d == 31#5) = false) (hn : pc + 4#64 = npc) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) (mk e r sp pc ps m)
      = mk e (upd r d 0#64) sp npc ps m := by
  have e0 : (mk e r sp pc ps m).readReg .W32 .xzr = 0#64 := rfl
  have e1 : shiftVal .W32 0#64 .LSL 0 = 0#64 := rfl
  have e2 : evalLogical .W32 .ORR 0#64 0#64 (mk e r sp pc ps m).pstate = (0#64, none) := rfl
  simp only [execInstPure, execLogicalShift, e0, e1, e2, wr32 d hd, adv hn]
  rfl

theorem ex_stp' (a b : BitVec 5) (am : AddrMode) (ea eb va vb : BitVec 64) (m' : Memory)
    (hs : sp.toNat % 16 = 0) (hea : evalAddrMode (mk e r sp pc ps m) am = (ea, none))
    (heb : ea + 8#64 = eb) (hr : m.canWrite ea 8 = true) (hr2 : m.canWrite eb 8 = true)
    (hva : r a = va) (hvb : r b = vb)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hn : pc + 4#64 = npc)
    (hm : (m.write64 ea va).write64 eb vb = m') :
    execInstPure (.stp .W64 (.gpr a) (.gpr b) am) (mk e r sp pc ps m)
      = mk e r sp npc ps m' := by
  rw [ex_stp a b am ea eb va vb hs hea heb hr hr2 hva hvb ha hb hn, hm]

theorem ex_msrdit (hn : pc + 4#64 = npc) :
    execInstPure (.msrDitImm 1#4) (mk e r sp pc ps m) = mk { e with dit := true } r sp npc ps m := by
  subst hn; rfl

end Forms

/-! ## The stack frame -/

theorem stk (sp0 a : BitVec 64) (c : Nat) (hs : 0x100 ≤ sp0.toNat)
    (ha : a.toNat = (sp0 - 0x100#64).toNat + c) (hc : c + 8 ≤ 0x100) :
    ∀ i, i < 8 → stackBelow (sp0 - 0x100#64) sp0 (a + BitVec.ofNat 64 i) := by
  intro i hi
  have h1 : (sp0 - 0x100#64).toNat = sp0.toNat - 0x100 := by
    rw [BitVec.toNat_sub]; simp; omega
  have := sp0.isLt
  unfold stackBelow
  rw [toNat_add_ofNat _ _ (by omega)]
  omega


/-! ## The explicit run -/

abbrev mm (m : Memory) (a va vb : BitVec 64) : Memory := (m.write64 a va).write64 (a + 8#64) vb

abbrev m1 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm M (s1 + 0xa0#64) (r 29) (r 30)
abbrev m2 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm (m1 M s1 r) (s1 + 0xb0#64) (r 28) (r 27)
abbrev m3 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm (m2 M s1 r) (s1 + 0xc0#64) (r 26) (r 25)
abbrev m4 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm (m3 M s1 r) (s1 + 0xd0#64) (r 24) (r 23)
abbrev m5 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm (m4 M s1 r) (s1 + 0xe0#64) (r 22) (r 21)
abbrev m6 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  mm (m5 M s1 r) (s1 + 0xf0#64) (r 20) (r 19)
abbrev m7 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) : Memory :=
  (m6 M s1 r).writeSized .X64 (s1 + 0xa0#64 + 0xffffffffffffffd8#64) (w32 (r 0))

abbrev stpE (d : Bool) (m : Memory) (a : BitVec 64) : List Effect :=
  nd d [.memWrite a 8, .memWrite (a + 8#64) 8] (mdw m a (a + 8#64))

def preT (d : Bool) (sp0 s1 : BitVec 64) (r : BitVec 5 → BitVec 64) (M : Memory)
    (rest : List Effect) : List Effect :=
  .pc (P 0x704) :: nd d [] [sp0] ++
  (.pc (P 0x708) :: stpE d (m1 M s1 r) (s1 + 0xa0#64) ++
  (.pc (P 0x70c) :: nd d [] [w32 (r 0)] ++
  (.pc (P 0x710) :: nd d [] [s1] ++
  (.pc (P 0x714) :: stpE d (m2 M s1 r) (s1 + 0xb0#64) ++
  (.pc (P 0x718) :: stpE d (m3 M s1 r) (s1 + 0xc0#64) ++
  (.pc (P 0x71c) :: stpE d (m4 M s1 r) (s1 + 0xd0#64) ++
  (.pc (P 0x720) :: stpE d (m5 M s1 r) (s1 + 0xe0#64) ++
  (.pc (P 0x724) :: stpE d (m6 M s1 r) (s1 + 0xf0#64) ++
  (.pc (P 0x728) :: [] ++ rest)))))))))

def restA : List Effect :=
  .pc (P 0x72c) :: [] ++ (.pc (P 0x1940) :: [] ++ (.pc (P 0x1944) :: [] ++ []))

def restB (s1 : BitVec 64) : List Effect :=
  .pc (P 0x72c) :: [] ++ (.pc (P 0x730) :: [] ++ (.pc (P 0x734) :: [] ++
  (.pc (P 0x738) :: [] ++ (.pc (P 0x73c) :: [] ++ (.pc (P 0x740) :: [] ++
  (.pc (P 0x744) :: [] ++ (.pc (P 0x748) :: [] ++ (.pc (P 0x74c) :: [] ++
  (.pc (P 0x750) :: [] ++
  (.pc (P 0x754) :: [.memWrite (s1 + 0xa0#64 + 0xffffffffffffffd8#64) 8] ++ []))))))))))

def r1 (r : BitVec 5 → BitVec 64) (s1 : BitVec 64) : BitVec 5 → BitVec 64 := upd r 29 (s1 + 0xa0#64)

def rA (r : BitVec 5 → BitVec 64) (s1 : BitVec 64) : BitVec 5 → BitVec 64 := upd (r1 r s1) 0 0#64

def rB (r : BitVec 5 → BitVec 64) (s1 : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd (upd (r1 r s1) 22 0x9999999999999999#64) 25 (r 1))
    26 (A 0x1000000)) 26 (A 0x100030c)) 8 (w32 (r 0))) 21 (A 0x10000000000))
    22 (0x9999999999999999#64 ^^^ 0x8000000000000003#64)) 20 (A 10)) 24 (A 1)

def psC (r : BitVec 5 → BitVec 64) : PState := cmpF32 (w32 (r 0)) 2#64

def TA (e : State) : State :=
  mk { e with dit := true } (rA e.regs.regs (e.sp - 0x100#64)) (e.sp - 0x100#64) (P 0x194c)
    (psC e.regs.regs) (m6 e.mem (e.sp - 0x100#64) e.regs.regs)

def TB (e : State) : State :=
  mk { e with dit := true } (rB e.regs.regs (e.sp - 0x100#64)) (e.sp - 0x100#64) (P 0x758)
    (psC e.regs.regs) (m7 e.mem (e.sp - 0x100#64) e.regs.regs)

/-- The facts of the entry state the run uses. -/
structure Frame (e : State) : Prop where
  run : e.status = .Running
  code : Code e.mem
  al : (e.sp - 0x100#64).toNat % 16 = 0
  s1n : (e.sp - 0x100#64).toNat + 0x100 = e.sp.toNat
  hi : e.sp.toNat ≤ 2 ^ 48
  inv : ∀ (a : BitVec 64) (c : Nat), a.toNat = (e.sp - 0x100#64).toNat + c → c + 8 ≤ 0x100 →
    ∀ m (v : BitVec 64), Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem m →
    Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem (m.write64 a v)
  cw : ∀ (a : BitVec 64) (c : Nat), a.toNat = (e.sp - 0x100#64).toNat + c → c + 8 ≤ 0x100 →
    ∀ m, Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem m → m.canWrite a 8 = true
  code' : ∀ m, Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem m → Code m

theorem frame (e : State) (h : PEntry e) : Frame e := by
  obtain ⟨hrun, _, himg, hal, hlo, hhi, hst⟩ := h
  have s1n : (e.sp - 0x100#64).toNat + 0x100 = e.sp.toNat := by
    rw [BitVec.toNat_sub]; simp; omega
  have hF : ∀ a, stackBelow (e.sp - 0x100#64) e.sp a → IsRw e.mem a := fun a h => (hst a h).1
  refine ⟨hrun, code_of_loaded himg, by omega, s1n, hhi, ?_, ?_,
    fun m I => I.code hF (code_of_loaded himg)⟩
  · intro a c ha hc m v I
    exact I.write64 hF _ _ (fun i hi => stk e.sp a c hlo (by omega) hc i hi)
  · intro a c ha hc m I
    exact I.canWrite _ _ (fun i hi => hF _ (stk e.sp a c hlo (by omega) hc i hi))

set_option maxHeartbeats 2000000 in
theorem runA (k : State → State) (e : State) (h : PEntry e) (fr : Frame e)
    (hl : ArgcLt2 (e.regs.read 0)) :
    RunTo (kernelProgram k) PStop e (TA e)
      (preT e.dit e.sp (e.sp - 0x100#64) e.regs.regs e.mem restA) := by
  have start : mk e e.regs.regs e.sp (P 0x704) e.pstate e.mem = e := by
    have : P 0x704 = e.pc := by rw [h.2.1]; rfl
    rw [this]; rfl
  refine Eq.mpr (congrArg (fun s => RunTo (kernelProgram k) PStop s (TA e) _) start.symm) ?_
  have hrun := fr.run
  have hc0 := fr.code
  have hal := fr.al
  have s1n := fr.s1n
  have hhi := fr.hi
  have inv := fr.inv
  have cw := fr.cw
  have cd := fr.code'
  have hlt : ConditionHolds .LT (psC e.regs.regs) = true := by
    unfold psC; rw [lt_flag]; exact decide_eq_true hl
  unfold TA preT restA
  generalize hs1 : e.sp - 0x100#64 = s1 at *
  generalize e.regs.regs = r at *
  generalize e.mem = M at *
  have tn : ∀ c : Nat, c < 0x100 → (s1 + BitVec.ofNat 64 c).toNat = s1.toNat + c :=
    fun c hc => toNat_add_ofNat _ _ (by omega)
  have tn8 : ∀ c : Nat, c + 8 < 0x100 →
      (s1 + BitVec.ofNat 64 c + 8#64).toNat = s1.toNat + (c + 8) := by
    intro c hc
    rw [toNat_add_ofNat _ 8 (by rw [tn c (by omega)]; omega), tn c (by omega)]
    omega
  let F := stackBelow s1 e.sp
  have I0 : Inv F M M := Inv.refl _ _
  have I1 : Inv F M (m1 M s1 r) :=
    inv _ _ (tn8 0xa0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xa0 (by omega)) (by omega) _ _ I0)
  have I2 : Inv F M (m2 M s1 r) :=
    inv _ _ (tn8 0xb0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xb0 (by omega)) (by omega) _ _ I1)
  have I3 : Inv F M (m3 M s1 r) :=
    inv _ _ (tn8 0xc0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xc0 (by omega)) (by omega) _ _ I2)
  have I4 : Inv F M (m4 M s1 r) :=
    inv _ _ (tn8 0xd0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xd0 (by omega)) (by omega) _ _ I3)
  have I5 : Inv F M (m5 M s1 r) :=
    inv _ _ (tn8 0xe0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xe0 (by omega)) (by omega) _ _ I4)
  have I6 : Inv F M (m6 M s1 r) :=
    inv _ _ (tn8 0xf0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xf0 (by omega)) (by omega) _ _ I5)
  have w : ∀ c : Nat, c + 16 ≤ 0x100 → ∀ m, Inv F M m →
      m.canWrite (s1 + BitVec.ofNat 64 c) 8 = true ∧ m.canWrite (s1 + BitVec.ofNat 64 c + 8#64) 8 = true :=
    fun c hc m I => ⟨cw _ _ (tn c (by omega)) (by omega) _ I, cw _ _ (tn8 c (by omega)) (by omega) _ I⟩
  have ns : (8#5 == 31#5) = false := rfl
  refine gp 0x704 _ hrun hc0 rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_subsp (npc := P 0x708) 0x100#12 0x100#64 _ rfl hs1 rfl) (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x708 _ hrun hc0 rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x70c) 29 30 (.Offset .sp 0xa0#64) (s1 + 0xa0#64) _ (r 29) (r 30) (m1 M s1 r) hal (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xa0 (by omega) _ I0).1 (w 0xa0 (by omega) _ I0).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 29 30 (.Offset .sp 0xa0#64) (s1 + 0xa0#64) (aligned hal _) rfl (w 0xa0 (by omega) _ I0).1 (w 0xa0 (by omega) _ I0).2).trans ?_
    rfl
  refine gp 0x70c _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_cmpi32 (npc := P 0x710) 0 0x002#12 (w32 (r 0)) 2#64 rfl rfl rfl rfl)
    (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x710 _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_addi (npc := P 0x714) 29 .sp 0xa0#12 s1 0xa0#64 (s1 + 0xa0#64) rfl rfl rfl rfl rfl)
    (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x714 _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x718) 28 27 (.Offset .sp 0xb0#64) (s1 + 0xb0#64) _ (r 28) (r 27) (m2 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xb0 (by omega) _ I1).1 (w 0xb0 (by omega) _ I1).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 28 27 (.Offset .sp 0xb0#64) (s1 + 0xb0#64) (aligned hal _) rfl (w 0xb0 (by omega) _ I1).1 (w 0xb0 (by omega) _ I1).2).trans ?_
    rfl
  refine gp 0x718 _ hrun (cd _ I2) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x71c) 26 25 (.Offset .sp 0xc0#64) (s1 + 0xc0#64) _ (r 26) (r 25) (m3 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xc0 (by omega) _ I2).1 (w 0xc0 (by omega) _ I2).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 26 25 (.Offset .sp 0xc0#64) (s1 + 0xc0#64) (aligned hal _) rfl (w 0xc0 (by omega) _ I2).1 (w 0xc0 (by omega) _ I2).2).trans ?_
    rfl
  refine gp 0x71c _ hrun (cd _ I3) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x720) 24 23 (.Offset .sp 0xd0#64) (s1 + 0xd0#64) _ (r 24) (r 23) (m4 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xd0 (by omega) _ I3).1 (w 0xd0 (by omega) _ I3).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 24 23 (.Offset .sp 0xd0#64) (s1 + 0xd0#64) (aligned hal _) rfl (w 0xd0 (by omega) _ I3).1 (w 0xd0 (by omega) _ I3).2).trans ?_
    rfl
  refine gp 0x720 _ hrun (cd _ I4) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x724) 22 21 (.Offset .sp 0xe0#64) (s1 + 0xe0#64) _ (r 22) (r 21) (m5 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xe0 (by omega) _ I4).1 (w 0xe0 (by omega) _ I4).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 22 21 (.Offset .sp 0xe0#64) (s1 + 0xe0#64) (aligned hal _) rfl (w 0xe0 (by omega) _ I4).1 (w 0xe0 (by omega) _ I4).2).trans ?_
    rfl
  refine gp 0x724 _ hrun (cd _ I5) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x728) 20 19 (.Offset .sp 0xf0#64) (s1 + 0xf0#64) _ (r 20) (r 19) (m6 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xf0 (by omega) _ I5).1 (w 0xf0 (by omega) _ I5).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 20 19 (.Offset .sp 0xf0#64) (s1 + 0xf0#64) (aligned hal _) rfl (w 0xf0 (by omega) _ I5).1 (w 0xf0 (by omega) _ I5).2).trans ?_
    rfl
  refine gp 0x728 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_msrdit (npc := P 0x72c) rfl) (ie_nil rfl rfl) ?_
  refine gp 0x72c _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_bcond_t (npc := P 0x1940) .LT 0x1214#64 hlt rfl) rfl ?_
  refine gp 0x1940 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_movwzr (npc := P 0x1944) 0 rfl rfl) rfl ?_
  refine gp 0x1944 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_b (npc := P 0x194c) 0x8#64 rfl) rfl ?_
  exact RunTo.here (Or.inl ⟨hrun, Or.inr rfl⟩)


theorem v_adr : (if true then P 0x738 &&& 0xfffffffffffff000#64 else P 0x738) + 0xfffffffffffff000#64
    = A 0x1000000 := by decide
theorem v_add : A 0x1000000 + (0x30c#12).zeroExtend 64 = A 0x100030c := by decide
theorem v_movz : ((0x0100#16).zeroExtend 64) <<< 32 = A 0x10000000000 := by decide
theorem v_movz10 : w32 (((0xa#16).zeroExtend 64) <<< 0) = A 10 := by decide
theorem v_movz1 : w32 (((0x1#16).zeroExtend 64) <<< 0) = A 1 := by decide

set_option maxHeartbeats 2000000 in
theorem runB (k : State → State) (e : State) (h : PEntry e) (fr : Frame e)
    (hl : ¬ ArgcLt2 (e.regs.read 0)) :
    RunTo (kernelProgram k) PStop e (TB e)
      (preT e.dit e.sp (e.sp - 0x100#64) e.regs.regs e.mem (restB (e.sp - 0x100#64))) := by
  have start : mk e e.regs.regs e.sp (P 0x704) e.pstate e.mem = e := by
    have : P 0x704 = e.pc := by rw [h.2.1]; rfl
    rw [this]; rfl
  refine Eq.mpr (congrArg (fun s => RunTo (kernelProgram k) PStop s (TB e) _) start.symm) ?_
  have hrun := fr.run
  have hc0 := fr.code
  have hal := fr.al
  have s1n := fr.s1n
  have hhi := fr.hi
  have inv := fr.inv
  have cw := fr.cw
  have cd := fr.code'
  have hlt : ConditionHolds .LT (psC e.regs.regs) = false := by
    unfold psC; rw [lt_flag]; exact decide_eq_false hl
  unfold TB preT restB
  generalize hs1 : e.sp - 0x100#64 = s1 at *
  generalize e.regs.regs = r at *
  generalize e.mem = M at *
  have tn : ∀ c : Nat, c < 0x100 → (s1 + BitVec.ofNat 64 c).toNat = s1.toNat + c :=
    fun c hc => toNat_add_ofNat _ _ (by omega)
  have tn8 : ∀ c : Nat, c + 8 < 0x100 →
      (s1 + BitVec.ofNat 64 c + 8#64).toNat = s1.toNat + (c + 8) := by
    intro c hc
    rw [toNat_add_ofNat _ 8 (by rw [tn c (by omega)]; omega), tn c (by omega)]
    omega
  let F := stackBelow s1 e.sp
  have I0 : Inv F M M := Inv.refl _ _
  have I1 : Inv F M (m1 M s1 r) :=
    inv _ _ (tn8 0xa0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xa0 (by omega)) (by omega) _ _ I0)
  have I2 : Inv F M (m2 M s1 r) :=
    inv _ _ (tn8 0xb0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xb0 (by omega)) (by omega) _ _ I1)
  have I3 : Inv F M (m3 M s1 r) :=
    inv _ _ (tn8 0xc0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xc0 (by omega)) (by omega) _ _ I2)
  have I4 : Inv F M (m4 M s1 r) :=
    inv _ _ (tn8 0xd0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xd0 (by omega)) (by omega) _ _ I3)
  have I5 : Inv F M (m5 M s1 r) :=
    inv _ _ (tn8 0xe0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xe0 (by omega)) (by omega) _ _ I4)
  have I6 : Inv F M (m6 M s1 r) :=
    inv _ _ (tn8 0xf0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xf0 (by omega)) (by omega) _ _ I5)
  have w : ∀ c : Nat, c + 16 ≤ 0x100 → ∀ m, Inv F M m →
      m.canWrite (s1 + BitVec.ofNat 64 c) 8 = true ∧ m.canWrite (s1 + BitVec.ofNat 64 c + 8#64) 8 = true :=
    fun c hc m I => ⟨cw _ _ (tn c (by omega)) (by omega) _ I, cw _ _ (tn8 c (by omega)) (by omega) _ I⟩
  have ns : (8#5 == 31#5) = false := rfl
  refine gp 0x704 _ hrun hc0 rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_subsp (npc := P 0x708) 0x100#12 0x100#64 _ rfl hs1 rfl) (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x708 _ hrun hc0 rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x70c) 29 30 (.Offset .sp 0xa0#64) (s1 + 0xa0#64) _ (r 29) (r 30) (m1 M s1 r) hal (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xa0 (by omega) _ I0).1 (w 0xa0 (by omega) _ I0).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 29 30 (.Offset .sp 0xa0#64) (s1 + 0xa0#64) (aligned hal _) rfl (w 0xa0 (by omega) _ I0).1 (w 0xa0 (by omega) _ I0).2).trans ?_
    rfl
  refine gp 0x70c _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_cmpi32 (npc := P 0x710) 0 0x002#12 (w32 (r 0)) 2#64 rfl rfl rfl rfl)
    (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x710 _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_addi (npc := P 0x714) 29 .sp 0xa0#12 s1 0xa0#64 (s1 + 0xa0#64) rfl rfl rfl rfl rfl)
    (ie_nd rfl rfl rfl (List.cons_ne_nil _ _)) ?_
  refine gp 0x714 _ hrun (cd _ I1) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x718) 28 27 (.Offset .sp 0xb0#64) (s1 + 0xb0#64) _ (r 28) (r 27) (m2 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xb0 (by omega) _ I1).1 (w 0xb0 (by omega) _ I1).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 28 27 (.Offset .sp 0xb0#64) (s1 + 0xb0#64) (aligned hal _) rfl (w 0xb0 (by omega) _ I1).1 (w 0xb0 (by omega) _ I1).2).trans ?_
    rfl
  refine gp 0x718 _ hrun (cd _ I2) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x71c) 26 25 (.Offset .sp 0xc0#64) (s1 + 0xc0#64) _ (r 26) (r 25) (m3 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xc0 (by omega) _ I2).1 (w 0xc0 (by omega) _ I2).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 26 25 (.Offset .sp 0xc0#64) (s1 + 0xc0#64) (aligned hal _) rfl (w 0xc0 (by omega) _ I2).1 (w 0xc0 (by omega) _ I2).2).trans ?_
    rfl
  refine gp 0x71c _ hrun (cd _ I3) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x720) 24 23 (.Offset .sp 0xd0#64) (s1 + 0xd0#64) _ (r 24) (r 23) (m4 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xd0 (by omega) _ I3).1 (w 0xd0 (by omega) _ I3).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 24 23 (.Offset .sp 0xd0#64) (s1 + 0xd0#64) (aligned hal _) rfl (w 0xd0 (by omega) _ I3).1 (w 0xd0 (by omega) _ I3).2).trans ?_
    rfl
  refine gp 0x720 _ hrun (cd _ I4) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x724) 22 21 (.Offset .sp 0xe0#64) (s1 + 0xe0#64) _ (r 22) (r 21) (m5 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xe0 (by omega) _ I4).1 (w 0xe0 (by omega) _ I4).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 22 21 (.Offset .sp 0xe0#64) (s1 + 0xe0#64) (aligned hal _) rfl (w 0xe0 (by omega) _ I4).1 (w 0xe0 (by omega) _ I4).2).trans ?_
    rfl
  refine gp 0x724 _ hrun (cd _ I5) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_stp' (npc := P 0x728) 20 19 (.Offset .sp 0xf0#64) (s1 + 0xf0#64) _ (r 20) (r 19) (m6 M s1 r) hal
      (am_off .sp _ _ _ rfl rfl) rfl
      (w 0xf0 (by omega) _ I5).1 (w 0xf0 (by omega) _ I5).2 rfl rfl rfl rfl rfl rfl) ?_ ?_
  · refine (ie_stp 20 19 (.Offset .sp 0xf0#64) (s1 + 0xf0#64) (aligned hal _) rfl (w 0xf0 (by omega) _ I5).1 (w 0xf0 (by omega) _ I5).2).trans ?_
    rfl
  refine gp 0x728 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_msrdit (npc := P 0x72c) rfl) (ie_nil rfl rfl) ?_
  have e78 : s1 + 0xa0#64 + 0xffffffffffffffd8#64 = s1 + 0x78#64 := by
    rw [BitVec.add_assoc]; rfl
  have ea : (s1 + 0xa0#64 + 0xffffffffffffffd8#64).toNat = s1.toNat + 0x78 := by
    rw [e78]; exact tn 0x78 (by omega)
  have hw : (m6 M s1 r).canWrite (s1 + 0xa0#64 + 0xffffffffffffffd8#64) 8 = true :=
    cw _ 0x78 ea (by omega) _ I6
  refine gp 0x72c _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_bcond_f (npc := P 0x730) .LT 0x1214#64 hlt rfl) rfl ?_
  refine gp 0x730 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_orri (npc := P 0x734) 22 0x9999999999999999#64 rfl rfl) rfl ?_
  refine gp 0x734 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_mov (npc := P 0x738) 25 1 (r 1) rfl rfl rfl rfl) rfl ?_
  refine gp 0x738 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_adr (npc := P 0x73c) true 26 0xfffffffffffff000#64 0x1000000 rfl v_adr rfl) rfl ?_
  refine gp 0x73c _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_addi (npc := P 0x740) 26 (.gpr 26) 0x30c#12 (A 0x1000000) _ (A 0x100030c) rfl rfl rfl
      v_add rfl) rfl ?_
  refine gp 0x740 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_mov32 (npc := P 0x744) 8 0 (w32 (r 0)) rfl rfl rfl rfl) rfl ?_
  refine gp 0x744 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_movz (npc := P 0x748) 21 0x0100#16 32 0x10000000000 rfl v_movz rfl) rfl ?_
  refine gp 0x748 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_eori (npc := P 0x74c) 22 22 0x8000000000000003#64
      (0x9999999999999999#64 ^^^ 0x8000000000000003#64) rfl rfl rfl rfl) rfl ?_
  refine gp 0x74c _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_movz32 (npc := P 0x750) 20 0xa#16 0 10 rfl v_movz10 rfl) rfl ?_
  refine gp 0x750 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_movz32 (npc := P 0x754) 24 0x1#16 0 1 rfl v_movz1 rfl) rfl ?_
  refine gp 0x754 _ hrun (cd _ I6) rfl (by decide) (by decide) (by decide +kernel) (by exact Instr.noConfusion)
    (ex_str (npc := P 0x758) .X64 8 (.UnscaledOffset (.gpr 29) 0xffffffffffffffd8#64)
      (s1 + 0xa0#64 + 0xffffffffffffffd8#64) (w32 (r 0)) hal (am_uns (.gpr 29) _ (s1 + 0xa0#64) _ rfl rfl)
      hw rfl rfl rfl) ?_ ?_
  · exact ie_str 8 (.UnscaledOffset (.gpr 29) 0xffffffffffffffd8#64)
      (s1 + 0xa0#64 + 0xffffffffffffffd8#64) (by rfl) (aligned hal _) (by rfl) hw
  exact RunTo.here (Or.inl ⟨hrun, Or.inl rfl⟩)


/-! ## Memory congruence -/

def ME (A B : Memory) : Prop := ∀ a, A.read8 a = B.read8 a

theorem ME.w8 {A B : Memory} (h : ME A B) (x : BitVec 64) (v : BitVec 8) :
    ME (A.write8 x v) (B.write8 x v) := by
  intro a; rw [read8_write8, read8_write8, h]

theorem ME.w64 {A B : Memory} (h : ME A B) (x v : BitVec 64) :
    ME (A.write64 x v) (B.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ME.wmm {A B : Memory} (h : ME A B) (a va vb : BitVec 64) : ME (mm A a va vb) (mm B a va vb) :=
  (h.w64 _ _).w64 _ _

theorem ME.rb {A B : Memory} (h : ME A B) (a : BitVec 64) (n : Nat) :
    A.readBytes a n = B.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.readBytes, h a, ih]

theorem ME.dw {A B : Memory} (h : ME A B) (a b : BitVec 64) : mdw A a b = mdw B a b := by
  unfold mdw; rw [h.rb, h.rb]

theorem preT_cong (d : Bool) (sp0 s1 : BitVec 64) (r : BitVec 5 → BitVec 64) {A B : Memory}
    (h : ME A B) (rest : List Effect) : preT d sp0 s1 r A rest = preT d sp0 s1 r B rest := by
  have h1 : ME (m1 A s1 r) (m1 B s1 r) := h.wmm _ _ _
  have h2 : ME (m2 A s1 r) (m2 B s1 r) := h1.wmm _ _ _
  have h3 : ME (m3 A s1 r) (m3 B s1 r) := h2.wmm _ _ _
  have h4 : ME (m4 A s1 r) (m4 B s1 r) := h3.wmm _ _ _
  have h5 : ME (m5 A s1 r) (m5 B s1 r) := h4.wmm _ _ _
  have h6 : ME (m6 A s1 r) (m6 B s1 r) := h5.wmm _ _ _
  unfold preT stpE
  rw [h1.dw, h2.dw, h3.dw, h4.dw, h5.dw, h6.dw]

theorem nv_nil : NoVar [] := fun _ h => absurd h List.not_mem_nil

theorem nv_cons {x : Effect} {l : List Effect} (hx : x ≠ .varTime) (h : NoVar l) : NoVar (x :: l) := by
  intro y hy
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy]; exact hx
  · exact h y hy

theorem nv_step {a : BitVec 64} {X R : List Effect} (hX : NoVar X) (hR : NoVar R) :
    NoVar (.pc a :: X ++ R) :=
  nv_cons (fun h => by cases h) (noVar_append hX hR)

theorem nv_nd {d : Bool} {base : List Effect} {vals : List (BitVec 64)} (hb : NoVar base) :
    NoVar (nd d base vals) := by
  unfold nd
  cases d
  · exact noVar_append hb (nv_cons (fun h => by cases h) nv_nil)
  · exact hb

theorem nv_w (a : BitVec 64) (n : Nat) (l : List Effect) (h : NoVar l) : NoVar (.memWrite a n :: l) :=
  nv_cons (fun h => by cases h) h

theorem noVar_preT (d : Bool) (sp0 s1 : BitVec 64) (r : BitVec 5 → BitVec 64) (M : Memory)
    (rest : List Effect) (h : NoVar rest) : NoVar (preT d sp0 s1 r M rest) := by
  unfold preT stpE
  repeat' (first | exact h | exact nv_nil | apply nv_step | apply nv_nd | apply nv_w)

theorem noVar_restA : NoVar restA := by
  unfold restA
  repeat' (first | exact nv_nil | apply nv_step | apply nv_w)

theorem noVar_restB (s1 : BitVec 64) : NoVar (restB s1) := by
  unfold restB
  repeat' (first | exact nv_nil | apply nv_step | apply nv_w)


theorem m7_eq (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) :
    m7 M s1 r = (m6 M s1 r).write64 (s1 + 0xa0#64 + 0xffffffffffffffd8#64) (w32 (r 0)) := rfl

/-! ## The frame writes keep permissions, metadata and every byte outside the frame -/

theorem inv67 (e : State) (fr : Frame e) :
    Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem (m6 e.mem (e.sp - 0x100#64) e.regs.regs) ∧
    Inv (stackBelow (e.sp - 0x100#64) e.sp) e.mem (m7 e.mem (e.sp - 0x100#64) e.regs.regs) := by
  have s1n := fr.s1n
  have hhi := fr.hi
  have inv := fr.inv
  generalize e.sp - 0x100#64 = s1 at *
  generalize e.regs.regs = r
  generalize e.mem = M at *
  have tn : ∀ c : Nat, c < 0x100 → (s1 + BitVec.ofNat 64 c).toNat = s1.toNat + c :=
    fun c hc => toNat_add_ofNat _ _ (by omega)
  have tn8 : ∀ c : Nat, c + 8 < 0x100 →
      (s1 + BitVec.ofNat 64 c + 8#64).toNat = s1.toNat + (c + 8) := by
    intro c hc
    rw [toNat_add_ofNat _ 8 (by rw [tn c (by omega)]; omega), tn c (by omega)]
    omega
  let F := stackBelow s1 e.sp
  have I0 : Inv F M M := Inv.refl _ _
  have I1 : Inv F M (m1 M s1 r) :=
    inv _ _ (tn8 0xa0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xa0 (by omega)) (by omega) _ _ I0)
  have I2 : Inv F M (m2 M s1 r) :=
    inv _ _ (tn8 0xb0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xb0 (by omega)) (by omega) _ _ I1)
  have I3 : Inv F M (m3 M s1 r) :=
    inv _ _ (tn8 0xc0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xc0 (by omega)) (by omega) _ _ I2)
  have I4 : Inv F M (m4 M s1 r) :=
    inv _ _ (tn8 0xd0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xd0 (by omega)) (by omega) _ _ I3)
  have I5 : Inv F M (m5 M s1 r) :=
    inv _ _ (tn8 0xe0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xe0 (by omega)) (by omega) _ _ I4)
  have I6 : Inv F M (m6 M s1 r) :=
    inv _ _ (tn8 0xf0 (by omega)) (by omega) _ _ (inv _ _ (tn 0xf0 (by omega)) (by omega) _ _ I5)
  have e78 : s1 + 0xa0#64 + 0xffffffffffffffd8#64 = s1 + 0x78#64 := by
    rw [BitVec.add_assoc]; rfl
  have ea : (s1 + 0xa0#64 + 0xffffffffffffffd8#64).toNat = s1.toNat + 0x78 := by
    rw [e78]; exact tn 0x78 (by omega)
  rw [m7_eq]
  exact ⟨I6, inv _ _ ea (by omega) _ _ I6⟩

theorem me67 {A B : Memory} (h : ME A B) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) :
    ME (m6 A s1 r) (m6 B s1 r) ∧ ME (m7 A s1 r) (m7 B s1 r) := by
  have h6 : ME (m6 A s1 r) (m6 B s1 r) :=
    (((((h.wmm _ _ _).wmm _ _ _).wmm _ _ _).wmm _ _ _).wmm _ _ _).wmm _ _ _
  rw [m7_eq, m7_eq]
  exact ⟨h6, h6.w64 _ _⟩

theorem v_eor : 0x9999999999999999#64 ^^^ 0x8000000000000003#64 = 0x199999999999999a#64 := by decide

theorem rd_a8 (M : Memory) (s1 : BitVec 64) (r : BitVec 5 → BitVec 64) :
    (m6 M s1 r).read64 (s1 + 0xa8#64) = r 30 := by
  simp (disch := decide) only [m6, m5, m4, m3, m2, m1, mm, BitVec.add_assoc, BitVec.reduceAdd, rd_off,
    read64_write64_same]

theorem apA (e : State) (h : PEntry e) (hl : ArgcLt2 (e.regs.read 0)) : AfterPrologue e (TA e) := by
  have fr := frame e h
  have I := (inv67 e fr).1
  have hF : ∀ a, stackBelow (e.sp - 0x100#64) e.sp a → IsRw e.mem a := fun a h' => (h.2.2.2.2.2.2 a h').1
  have hG : ∀ a, stackBelow (e.sp - 0x100#64) e.sp a → ¬ InGot a := fun a h' => (h.2.2.2.2.2.2 a h').2
  refine ⟨fr.run, rfl, rfl, rfl, rfl, rfl, Inv.image (s := e) (s' := TA e) I hF hG rfl h.2.2.1,
    I.1, I.2.1, I.2.2, ?_, fun _ => ⟨rfl, rfl⟩, fun h' => absurd hl h'⟩
  show readLe (m6 e.mem (e.sp - 0x100#64) e.regs.regs) (e.sp - 0x100#64 + 0xa8#64) 8 = _
  rw [readLe_8, rd_a8]
  rfl

theorem apB (e : State) (h : PEntry e) (hl : ¬ ArgcLt2 (e.regs.read 0)) : AfterPrologue e (TB e) := by
  have fr := frame e h
  have I := (inv67 e fr).2
  have hF : ∀ a, stackBelow (e.sp - 0x100#64) e.sp a → IsRw e.mem a := fun a h' => (h.2.2.2.2.2.2 a h').1
  have hG : ∀ a, stackBelow (e.sp - 0x100#64) e.sp a → ¬ InGot a := fun a h' => (h.2.2.2.2.2.2 a h').2
  have e78 : e.sp - 0x100#64 + 0xa0#64 + 0xffffffffffffffd8#64 = e.sp - 0x100#64 + 0x78#64 := by
    rw [BitVec.add_assoc]; rfl
  have m7e : m7 e.mem (e.sp - 0x100#64) e.regs.regs =
      (m6 e.mem (e.sp - 0x100#64) e.regs.regs).write64 (e.sp - 0x100#64 + 0x78#64) (w32 (e.regs.regs 0)) := by
    rw [← e78]; rfl
  refine ⟨fr.run, rfl, rfl, rfl, rfl, rfl, Inv.image (s := e) (s' := TB e) I hF hG rfl h.2.2.1,
    I.1, I.2.1, I.2.2, ?_, fun h' => absurd h' hl, fun _ => ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩⟩
  · show readLe (m7 e.mem (e.sp - 0x100#64) e.regs.regs) (e.sp - 0x100#64 + 0xa8#64) 8 = _
    rw [readLe_8, m7e, rd_off _ _ _ _ _ (by decide), rd_a8]
    rfl
  · show (0x9999999999999999#64 ^^^ 0x8000000000000003#64) = _
    exact v_eor
  · show readLe (m7 e.mem (e.sp - 0x100#64) e.regs.regs) (e.sp - 0x100#64 + 0x78#64) 8 = _
    rw [readLe_8, m7e, read64_write64_same]
    show (w32 (e.regs.regs 0)).toNat = _
    simp only [w32, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))


/-! ## The two runs -/

theorem low_mk (e₁ e₂ : State) (low : LowEq Secrets.none e₁ e₂) (r : BitVec 5 → BitVec 64)
    (sp pc : BitVec 64) (ps : PState) (m₁ m₂ : Memory)
    (p1 : ∀ a, m₁.perm a = e₁.mem.perm a) (p2 : ∀ a, m₂.perm a = e₂.mem.perm a)
    (v1 : ∀ a, m₁.vmMeta a = e₁.mem.vmMeta a) (v2 : ∀ a, m₂.vmMeta a = e₂.mem.vmMeta a)
    (hm : ME m₁ m₂) :
    LowEq Secrets.none (mk { e₁ with dit := true } r sp pc ps m₁)
      (mk { e₂ with dit := true } r sp pc ps m₂) := by
  obtain ⟨_, l2, l3, _, l5, l6, _, _, _, l10, l11, _, l13, l14, l15⟩ := low
  refine ⟨fun _ _ => rfl, l2, l3, fun _ => rfl, fun a => ?_, fun a => ?_, fun a _ => hm a, rfl, rfl,
    l10, l11, rfl, l13, l14, l15⟩
  · show m₁.perm a = m₂.perm a
    rw [p1, p2]; exact l5 a
  · show m₁.vmMeta a = m₂.vmMeta a
    rw [v1, v2]; exact l6 a

theorem prologue (k : State → State) (s₁ s₂ : State) (h₁ : PEntry s₁) (h₂ : PEntry s₂)
    (low : LowEq Secrets.none s₁ s₂) :
    ∃ t₁ t₂ tr₁ tr₂, RunTo (kernelProgram k) PStop s₁ t₁ tr₁ ∧
      RunTo (kernelProgram k) PStop s₂ t₂ tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
      LowEq Secrets.none t₁ t₂ ∧ AfterPrologue s₁ t₁ ∧ AfterPrologue s₂ t₂ := by
  have hr : s₂.regs.regs = s₁.regs.regs := funext fun i => (low.1 i (fun h => h)).symm
  have hsp : s₂.sp = s₁.sp := low.2.2.2.2.2.2.2.1.symm
  have hd : s₂.dit = s₁.dit := low.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hme : ME s₁.mem s₂.mem := fun a => low.2.2.2.2.2.2.1 a (fun h => h)
  have fr₁ := frame s₁ h₁
  have fr₂ := frame s₂ h₂
  have I₁ := inv67 s₁ fr₁
  have I₂ := inv67 s₂ fr₂
  rw [hsp, hr] at I₂
  have M := me67 hme (s₁.sp - 0x100#64) s₁.regs.regs
  have hr0 : s₂.regs.read 0 = s₁.regs.read 0 := congrFun hr 0
  by_cases hl : ArgcLt2 (s₁.regs.read 0)
  · have hl2 : ArgcLt2 (s₂.regs.read 0) := by rw [hr0]; exact hl
    refine ⟨TA s₁, TA s₂, _, _, runA k s₁ h₁ fr₁ hl, runA k s₂ h₂ fr₂ hl2, ?_, ?_,
      apA s₁ h₁ hl, apA s₂ h₂ hl2⟩
    · rw [hd, hsp, hr, ← preT_cong _ _ _ _ hme]
      exact ctTraceEquiv_self (noVar_preT _ _ _ _ _ _ noVar_restA)
    · have e2 : TA s₂ = mk { s₂ with dit := true } (rA s₁.regs.regs (s₁.sp - 0x100#64))
          (s₁.sp - 0x100#64) (P 0x194c) (psC s₁.regs.regs) (m6 s₂.mem (s₁.sp - 0x100#64) s₁.regs.regs) := by
        unfold TA; rw [hr, hsp]
      rw [e2]
      exact low_mk s₁ s₂ low _ _ _ _ _ _ I₁.1.1 I₂.1.1 I₁.1.2.1 I₂.1.2.1 M.1
  · have hl2 : ¬ ArgcLt2 (s₂.regs.read 0) := by rw [hr0]; exact hl
    refine ⟨TB s₁, TB s₂, _, _, runB k s₁ h₁ fr₁ hl, runB k s₂ h₂ fr₂ hl2, ?_, ?_,
      apB s₁ h₁ hl, apB s₂ h₂ hl2⟩
    · rw [hd, hsp, hr, ← preT_cong _ _ _ _ hme]
      exact ctTraceEquiv_self (noVar_preT _ _ _ _ _ _ (noVar_restB _))
    · have e2 : TB s₂ = mk { s₂ with dit := true } (rB s₁.regs.regs (s₁.sp - 0x100#64))
          (s₁.sp - 0x100#64) (P 0x758) (psC s₁.regs.regs) (m7 s₂.mem (s₁.sp - 0x100#64) s₁.regs.regs) := by
        unfold TB; rw [hr, hsp]
      rw [e2]
      exact low_mk s₁ s₂ low _ _ _ _ _ _ I₁.2.1 I₂.2.1 I₁.2.2.1 I₂.2.2.1 M.2

end Q773.PartP

end
end

section
section
open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q773.PartE
open Q770

def EStop (s : State) : Prop := (s.status = .Running ∧ s.pc = exitAddr) ∨ Terminated s

theorem st {k : State → State} {e : State} {r r' : BitVec 5 → BitVec 64}
    {sp sp' pc pc' : BitVec 64} {ps ps' : PState} {m m' : Memory} {u : State}
    {tr eff : List Effect} (o : Nat) (inst : Instr)
    (he : e.status = .Running) (hdit : e.dit = true) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0)
    (hne : pc ≠ exitAddr)
    (hdec : decode (word o) = some inst) (hns : inst ≠ .system false 0#16)
    (hcov : isDitCovered inst = true)
    (hex : execInstPure inst (mk e r sp pc ps m) = mk e r' sp' pc' ps' m')
    (heff : instEffectsBase (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') inst = eff)
    (hrest : RunTo (kernelProgram k) EStop (mk e r' sp' pc' ps' m') u tr) :
    RunTo (kernelProgram k) EStop (mk e r sp pc ps m) u (.pc pc :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem m pc = some inst := by
    rw [fetch _ hc pc o hpc ho.1 ho.2, hdec]
  have hstop : ¬ EStop (mk e r sp pc ps m) := by
    rintro (⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · exact hne h
    · have h' : e.status = .Exited c := h
      rw [he] at h'; cases h'
    · have h' : e.status = .Signaled c := h
      rw [he] at h'; cases h'
  have hstep : Step (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') := by
    rw [← hex]
    exact Step.exec (prog := kernelProgram k) (s := mk e r sp pc ps m) he hf hns
  have := RunTo.step (stop := EStop) hstop hstep hrest
  have eq : stepEffects (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m')
      = .pc pc :: eff := by
    unfold stepEffects
    have hf' : (kernelProgram k).fetchMem (mk e r sp pc ps m).mem (mk e r sp pc ps m).pc
        = some inst := hf
    rw [hf']
    show Effect.pc pc :: instEffects (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') inst = _
    rw [instEffects_cov (mk e r sp pc ps m) _ inst hdit hcov, heff]
  rw [eq] at this
  exact this

section
variable {e : State} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

theorem eff_ldp {s' : State} (a b : BitVec 5) (off eb : BitVec 64) (hs : sp.toNat % 16 = 0)
    (heb : sp + off + 8#64 = eb)
    (hr : m.canRead (sp + off) 8 = true) (hr2 : m.canRead eb 8 = true) :
    instEffectsBase (mk e r sp pc ps m) s' (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off))
      = [.memRead (sp + off) 8, .memRead eb 8] := by
  subst heb
  have hr' : (mk e r sp pc ps m).mem.canRead (sp + off) 8 = true := hr
  have hr2' : (mk e r sp pc ps m).mem.canRead (sp + off + 8#64) 8 = true := hr2
  have hea : (evalAddrMode (mk e r sp pc ps m) (.Offset .sp off)).1 = sp + off := rfl
  simp only [instEffectsBase, aligned hs, hea, Bool.not_true, Bool.false_eq_true, if_false]
  show (if (mk e r sp pc ps m).mem.canRead (sp + off) 8 &&
      (mk e r sp pc ps m).mem.canRead (sp + off + 8#64) 8 then _ else _) = _
  rw [hr', hr2']
  rfl

theorem ex_addsp (imm : BitVec 12) (hn : pc + 4#64 = npc) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) (mk e r sp pc ps m)
      = mk e r (sp + imm.zeroExtend 64) npc ps m := by
  subst hn
  simp only [execInstPure, execAddSubImm, Bool.false_eq_true, if_false]
  show ((mk e r sp pc ps m).writeReg .W64 .sp (evalAddSub .W64 .ADD sp (imm.zeroExtend 64) none).1).advancePC = _
  rw [add_eval]
  rfl

end


/-- The registers at `exit`'s entry. -/
def epiR (r : BitVec 5 → BitVec 64) (m : Memory) (sp : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd r
    20 (m.read64 (sp + 0xf0#64))) 19 (m.read64 (sp + 0xf8#64)))
    22 (m.read64 (sp + 0xe0#64))) 21 (m.read64 (sp + 0xe8#64)))
    24 (m.read64 (sp + 0xd0#64))) 23 (m.read64 (sp + 0xd8#64)))
    26 (m.read64 (sp + 0xc0#64))) 25 (m.read64 (sp + 0xc8#64)))
    28 (m.read64 (sp + 0xb0#64))) 27 (m.read64 (sp + 0xb8#64)))
    29 (m.read64 (sp + 0xa0#64))) 30 (m.read64 (sp + 0xa8#64)))
    30 0x100adb0#64

def epiTrace (sp : BitVec 64) : List Effect :=
  .pc (P 0x194c) :: [.memRead (sp + 0xf0#64) 8, .memRead (sp + 0xf8#64) 8] ++
  (.pc (P 0x1950) :: [.memRead (sp + 0xe0#64) 8, .memRead (sp + 0xe8#64) 8] ++
  (.pc (P 0x1954) :: [.memRead (sp + 0xd0#64) 8, .memRead (sp + 0xd8#64) 8] ++
  (.pc (P 0x1958) :: [.memRead (sp + 0xc0#64) 8, .memRead (sp + 0xc8#64) 8] ++
  (.pc (P 0x195c) :: [.memRead (sp + 0xb0#64) 8, .memRead (sp + 0xb8#64) 8] ++
  (.pc (P 0x1960) :: [.memRead (sp + 0xa0#64) 8, .memRead (sp + 0xa8#64) 8] ++
  (.pc (P 0x1964) :: [] ++
  (.pc (P 0x1968) :: [] ++
  (.pc (P 0x9dac) :: [] ++ []))))))))

theorem frame_rd (m : Memory) (sp c : BitVec 64) (h48 : sp.toNat + 0x100 ≤ 2 ^ 48)
    (hc : c.toNat + 8 ≤ 0x100) (hfr : ∀ a, InRange sp 0x100 a → IsReadable m a) :
    m.canRead (sp + c) 8 = true :=
  Inv.canRead (Inv.refl (fun _ => False) m) _ 8 (fun i hi => hfr _ (by
    unfold InRange
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega))

theorem epi_run (k : State → State) (s : State) (hrun : s.status = .Running)
    (hpc : s.pc = mainEpilogue) (hdit : s.dit = true) (hc : Code s.mem)
    (hal : s.sp.toNat % 16 = 0) (h48 : s.sp.toNat + 0x100 ≤ 2 ^ 48)
    (hfr : ∀ a, InRange s.sp 0x100 a → IsReadable s.mem a)
    (hret : s.mem.read64 (s.sp + 0xa8#64) = mainRet) :
    RunTo (kernelProgram k) EStop s
      (mk s (epiR s.regs.regs s.mem s.sp) (s.sp + 0x100#64) exitAddr s.pstate s.mem)
      (epiTrace s.sp) := by
  generalize hR : s.regs.regs = r
  generalize hS : s.sp = sp at hal h48 hfr hret
  generalize hM : s.mem = m at hc hfr hret
  generalize hP : s.pstate = ps
  have e0 : mk s r sp (P 0x194c) ps m = s := by
    subst hR hS hM hP
    unfold mk
    rw [show P 0x194c = s.pc by rw [hpc]; rfl]
  rw [← e0]
  have cr : ∀ c : BitVec 64, c.toNat + 8 ≤ 0x100 → m.canRead (sp + c) 8 = true :=
    fun c hc => frame_rd m sp c h48 hc hfr
  have a8 : ∀ c d : BitVec 64, c + 8#64 = d → sp + c + 8#64 = sp + d := fun c d h => by
    rw [BitVec.add_assoc, h]
  refine st 0x194c _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 20 19 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xf8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xf8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x1950 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 22 21 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xe8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xe8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x1954 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 24 23 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xd8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xd8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x1958 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 26 25 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xc8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xc8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x195c _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 28 27 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xb8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xb8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x1960 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ldp 29 30 _ _ _ _ _ hal (am_off .sp _ _ _ rd_sp rfl) (a8 _ 0xa8#64 rfl)
      (cr _ (by decide)) (cr _ (by decide)) rfl rfl rfl rfl rfl)
    (eff_ldp _ _ _ _ hal (a8 _ 0xa8#64 rfl) (cr _ (by decide)) (cr _ (by decide))) ?_
  refine st 0x1964 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_addsp _ rfl) rfl ?_
  refine st 0x1968 _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_ret 30 rfl (npc := P 0x9dac) (by rw [upd, if_pos rfl, hret]; rfl)) rfl ?_
  refine st 0x9dac _ hrun hdit hc rfl (by decide) (by decide) rfl (by decide) rfl
    (ex_bl _ _ rfl (npc := exitAddr) rfl) rfl ?_
  exact .here (Or.inl ⟨hrun, rfl⟩)


/-! ## Segment 2: `exit` -/

/-- The state at `exit`'s entry. -/
def atExit (s : State) : State :=
  mk s (epiR s.regs.regs s.mem s.sp) (s.sp + 0x100#64) exitAddr s.pstate s.mem

/-- The secrets at `exit`'s entry: `drvSec p true` without the bytes `exit` reads. -/
def exSec (p : DrvArgs) : Secrets :=
  { drvSec p true with mem := fun a => (drvSec p true).mem a ∧ ¬ ExitBytes a }

def exArgs (p : DrvArgs) : PlainArgs Unit := ⟨exSec p, p.stackLo, ()⟩

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem epiR_30 (r : BitVec 5 → BitVec 64) (m : Memory) (sp : BitVec 64) :
    epiR r m sp 30 = 0x100adb0#64 := by
  simp [epiR, upd]

theorem epiR_congr (r₁ r₂ : BitVec 5 → BitVec 64) (m : Memory) (sp : BitVec 64) (i : BitVec 5)
    (h : r₁ i = r₂ i) : epiR r₁ m sp i = epiR r₂ m sp i := by
  unfold epiR upd
  rw [h]

theorem epiR_mem (r : BitVec 5 → BitVec 64) (m₁ m₂ : Memory) (sp : BitVec 64)
    (h : ∀ c : BitVec 64, c.toNat + 8 ≤ 0x100 → m₁.read64 (sp + c) = m₂.read64 (sp + c)) :
    epiR r m₁ sp = epiR r m₂ sp := by
  unfold epiR
  rw [h 0xf0#64 (by decide), h 0xf8#64 (by decide), h 0xe0#64 (by decide),
    h 0xe8#64 (by decide), h 0xd0#64 (by decide), h 0xd8#64 (by decide),
    h 0xc0#64 (by decide), h 0xc8#64 (by decide), h 0xb0#64 (by decide),
    h 0xb8#64 (by decide), h 0xa0#64 (by decide), h 0xa8#64 (by decide)]

section
variable {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI} {env : HeapEnv} {p : DrvArgs}
  {s : State}

/-- Bytes of `others` hold no context object. -/
theorem others_noCtx (hH : HeapOk_v2 (kernelProgram k) HInv) (hm : DrvMem HInv EInv env p s)
    (a : BitVec 64) (ha : env.others a) : ¬ ∃ x ∈ p.ctxs, CtxObj x.q a := by
  rintro ⟨x, hx, _, hin⟩
  obtain ⟨_, _, hinv, _, hblk, _⟩ := hm
  obtain ⟨_, _, _, _, hctx, _⟩ := hblk
  obtain ⟨_, hl⟩ := hH.live _ _ _ _ _ _ _ hinv
  obtain ⟨hb48, hin'⟩ := hl _ (hctx x hx).1
  refine (hin' a ?_).2.1 ha
  unfold ctxBlock at hb48 ⊢
  unfold InRange at hin ⊢
  simp only [] at hb48 ⊢
  have hq := x.q.isLt
  rw [BitVec.toNat_sub] at hb48 ⊢
  simp only [BitVec.toNat_ofNat] at hb48 ⊢
  omega

/-- Context objects lie off the image. -/
theorem ctx_offImage (hH : HeapOk_v2 (kernelProgram k) HInv) (hm : DrvMem HInv EInv env p s)
    (a : BitVec 64) (hc : ∃ x ∈ p.ctxs, CtxObj x.q a) : ¬ InImage a := by
  obtain ⟨x, hx, _, hin⟩ := hc
  obtain ⟨_, _, hinv, _, hblk, _⟩ := hm
  obtain ⟨_, _, _, _, hctx, _⟩ := hblk
  obtain ⟨_, hl⟩ := hH.live _ _ _ _ _ _ _ hinv
  obtain ⟨hb48, hin'⟩ := hl _ (hctx x hx).1
  refine (hin' a ?_).2.2
  unfold ctxBlock at hb48 ⊢
  unfold InRange at hin ⊢
  simp only [] at hb48 ⊢
  have hq := x.q.isLt
  rw [BitVec.toNat_sub] at hb48 ⊢
  simp only [BitVec.toNat_ofNat] at hb48 ⊢
  omega

theorem frame_pub (hH : HeapOk_v2 (kernelProgram k) HInv) (hm : DrvMem HInv EInv env p s)
    (a : BitVec 64) (ha : MainFrame p a) : ¬ (drvSec p true).mem a := by
  rintro (hc | hd)
  · exact others_noCtx hH hm a ((hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl ha)).1) hc
  · have h1 : p.sp.toNat ≤ a.toNat := ha.1
    have h2 : a.toNat < p.sp.toNat := hd.2
    omega


theorem sp_exit (hm : DrvMem HInv EInv env p s) :
    (atExit s).sp.toNat = p.sp.toNat + 0x100 := by
  have h27 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp := hm.2.1
  show (s.sp + 0x100#64).toNat = _
  rw [hsp, BitVec.toNat_add]
  have : mainFrameSize = 0x100 := rfl
  simp only [BitVec.toNat_ofNat]
  omega

theorem pre_exit (hL : Q766.EnvLibc env) (hm : DrvMem HInv EInv env p s) (hdit : s.dit = true) :
    EnvOk (atExit s) ∧ (atExit s).dit = true ∧ (atExit s).sp.toNat % 16 = 0 ∧
    (atExit s).regs.read 30 ∈ returnSites exitAddr ∧
    (ExitView (atExit s) ∧ (∀ a, ExitBytes a → ¬ (exArgs p).sec.mem a) ∧
      ¬ (exArgs p).sec.regs 0 ∧ StackOk (exArgs p).stackLo exitStackNeed (atExit s)) := by
  have hsp := sp_exit hm
  have hreg := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hview := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h25 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h26 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hns : drvStackNeed = 65536 := rfl
  have hxs : exitStackNeed = 1024 := rfl
  have h27 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have : mainFrameSize = 0x100 := rfl
  refine ⟨hm.2.2.2.2.2.2.2.1, hdit, ?_, ?_, hview, fun a ha h => h.2 ha, fun h => h.2 ⟨rfl, rfl⟩,
    ⟨?_, by rw [hsp]; omega, ?_⟩⟩
  · rw [hsp]; omega
  · show epiR s.regs.regs s.mem s.sp 30 ∈ returnSites exitAddr
    rw [epiR_30]
    decide +kernel
  · show p.stackLo.toNat + exitStackNeed ≤ _
    rw [hsp]; omega
  · intro a ⟨hlo, hhi⟩
    have hlo' : p.stackLo.toNat ≤ a.toNat := hlo
    rw [hsp] at hhi
    have hF : MainFrame p a ∨ DrvScratch p a := by
      by_cases h : a.toNat < p.sp.toNat
      · exact Or.inr ⟨hlo', h⟩
      · exact Or.inl ⟨by omega, by show a.toNat < p.sp.toNat + 0x100; omega⟩
    obtain ⟨ho, hrw⟩ := hreg a hF
    exact ⟨hrw, env.others_offImage a ho⟩


theorem frame_in (hm : DrvMem HInv EInv env p s) (c : BitVec 64) (hc : c.toNat + 8 ≤ 0x100)
    (i : Nat) (hi : i < 8) : MainFrame p (s.sp + c + BitVec.ofNat 64 i) := by
  have h27 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp := hm.2.1
  have : mainFrameSize = 0x100 := rfl
  show InRange p.sp mainFrameSize _
  unfold InRange
  rw [hsp]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem run_of (hm : DrvMem HInv EInv env p s) (hpc : s.pc = mainEpilogue) (hdit : s.dit = true)
    (himg : ImageLoaded s) (hret : Q766.SavedRet p s) :
    RunTo (kernelProgram k) EStop s (atExit s) (epiTrace p.sp) := by
  have hsp := hm.2.1
  have h25 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h27 := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have : mainFrameSize = 0x100 := rfl
  rw [← hsp]
  refine epi_run k s hm.1 hpc hdit (code_of_loaded himg) (by rw [hsp]; exact h25)
    (by rw [hsp]; omega) (fun a ha => IsRw.readable (hreg a (Or.inl (by rw [hsp] at ha; exact ha))).2) ?_
  apply BitVec.eq_of_toNat_eq
  rw [← readLe_8, hsp]
  exact hret

end

theorem low_exit {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI} {env : HeapEnv}
    {p : DrvArgs} {s₁ s₂ : State} (hH : HeapOk_v2 (kernelProgram k) HInv)
    (hm₁ : DrvMem HInv EInv env p s₁) (hm₂ : DrvMem HInv EInv env p s₂)
    (low : LowEq (drvSec p true) s₁ s₂) : LowEq (exSec p) (atExit s₁) (atExit s₂) := by
  obtain ⟨lr, lvlo, lvhi, lfl, lperm, lmeta, lmem, lsp, _, ltp, lfpsr, ldit, lexcl, lstat, los⟩ :=
    low
  have hfr : ∀ c : BitVec 64, c.toNat + 8 ≤ 0x100 →
      s₁.mem.read64 (s₁.sp + c) = s₂.mem.read64 (s₁.sp + c) := fun c hc =>
    read64_congr _ _ _ (fun i hi => lmem _ (frame_pub hH hm₁ _ (frame_in hm₁ c hc i hi)))
  have hmem : ∀ a, ¬ (exSec p).mem a → s₁.mem.read8 a = s₂.mem.read8 a := by
    intro a ha
    by_cases hs : (drvSec p true).mem a
    · have hE : ExitBytes a := Classical.byContradiction fun hE => ha ⟨hs, hE⟩
      rcases hE with hE | hlib
      · exfalso
        have hi := Q785.exit_img a hE
        rcases hs with hc | hd
        · exact ctx_offImage hH hm₁ a hc hi
        · exact env.others_offImage a
            (hm₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inr hd)).1 hi
      · have ea : a = libcAddr + 3#64 := by
          apply BitVec.eq_of_toNat_eq
          unfold InRange at hlib
          omega
        subst ea
        rw [hm₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,
          hm₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1]
    · exact lmem a hs
  refine ⟨fun i hi => ?_, lvlo, lvhi, lfl, lperm, lmeta, hmem, ?_, rfl, ltp, lfpsr, ldit, lexcl,
    lstat, los⟩
  · show epiR s₁.regs.regs s₁.mem s₁.sp i = epiR s₂.regs.regs s₂.mem s₂.sp i
    rw [← lsp, epiR_mem _ s₁.mem s₂.mem _ hfr]
    exact epiR_congr _ _ _ _ i (lr i hi)
  · show s₁.sp + 0x100#64 = s₂.sp + 0x100#64
    rw [lsp]

theorem nstop (s : State) (h : s.status = .Running) : ¬ CallStop (atExit s) (atExit s) := by
  rintro (⟨_, h', _⟩ | ⟨c, h'⟩ | ⟨c, h'⟩)
  · have e : exitAddr = epiR s.regs.regs s.mem s.sp 30 := h'
    rw [epiR_30] at e
    exact absurd e (by decide)
  · have h'' : s.status = .Exited c := h'
    rw [h] at h''; cases h''
  · have h'' : s.status = .Signaled c := h'
    rw [h] at h''; cases h''

theorem hEnd (k : State → State) (hk : KernelOk k) (HInv : Q766.HI) (EInv : Q766.EI)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hX : ExitOk (kernelProgram k)) :
    ∀ env p s₁ s₂, Q766.EnvLibc env → Q766.AtEnd HInv EInv env p s₁ s₂ →
      Q766.Good (kernelProgram k) s₁ s₂ := by
  intro env p s₁ s₂ hL hA
  have low := hA.low
  have hm₁ := hA.mem₁
  have hm₂ := hA.mem₂
  have hpc₂ : s₂.pc = mainEpilogue := by rw [← low.2.2.2.2.2.2.2.2.1]; exact hA.pc₁
  have hdit₂ : s₂.dit = true := by rw [← low.2.2.2.2.2.2.2.2.2.2.2.1]; exact hA.dit₁
  have R₁ := run_of (k := k) hm₁ hA.pc₁ hA.dit₁ hA.img₁ hA.ret₁
  have R₂ := run_of (k := k) hm₂ hpc₂ hdit₂ hA.img₂ hA.ret₂
  refine Q766.good_of_segment (stop₁ := EStop) (stop₂ := EStop) (fun _ h => Or.inr h)
    (fun _ h => Or.inr h) (reaches_of_runTo k R₁ []) (reaches_of_runTo k R₂ []) ?_
  intro s₁' s₂' tr₁ tr₂ q₁ q₂
  obtain ⟨e₁, f₁⟩ := runTo_det k R₁ q₁
  obtain ⟨e₂, f₂⟩ := runTo_det k R₂ q₂
  subst e₁ e₂ f₁ f₂
  refine ⟨by unfold epiTrace ctTraceEquiv; exact ⟨_, rfl, rfl⟩, ?_⟩
  have pre₁ := pre_exit hL hm₁ hA.dit₁
  have pre₂ := pre_exit hL hm₂ hdit₂
  have img₁ : ImageLoaded (atExit s₁) := hA.img₁
  have img₂ : ImageLoaded (atExit s₂) := hA.img₂
  have X12 := hX.1 (exArgs p) (atExit s₁) (atExit s₂) rfl hm₁.1 img₁ img₂ (nstop s₁ hm₁.1)
    (nstop s₂ hm₂.1) pre₁ pre₂ (low_exit hH hm₁ hm₂ low)
  have X11 := hX.1 (exArgs p) (atExit s₁) (atExit s₁) rfl hm₁.1 img₁ img₁ (nstop s₁ hm₁.1)
    (nstop s₁ hm₁.1) pre₁ pre₁ (lowEq_refl _ _)
  have X22 := hX.1 (exArgs p) (atExit s₂) (atExit s₂) rfl hm₂.1 img₂ img₂ (nstop s₂ hm₂.1)
    (nstop s₂ hm₂.1) pre₂ pre₂ (lowEq_refl _ _)
  refine Q766.good_of_segment (stop₁ := CallStop (atExit s₁)) (stop₂ := CallStop (atExit s₂))
    (fun _ h => Or.inr h) (fun _ h => Or.inr h) X11.1 X22.1 ?_
  intro a b ta tb qa qb
  obtain ⟨hct, _, _, _, _, post₁, post₂⟩ := X12.2 a b ta tb qa qb
  exact ⟨hct, Q766.good_of_terminated (Or.inl ⟨_, post₁.2.2⟩) (Or.inl ⟨_, post₂.2.2⟩)⟩

end Q773.PartE

end
end

section
section
/-!
# Startup (q770): memory

`Base B T m0`: what startup needs of the loaded memory `m0` (stack `[B, T)`, startup frames in
`[B, B+4096)`). `OK B m0 m`: `m` differs from `m0` only in the startup footprint.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable {B T : Nat} {m0 m : Memory}

/-! ## Reads after writes -/

/-! The forms the simplifier uses. -/

section Simp

variable (m : Memory) (a b : Nat) (v : BitVec 64) (w : BitVec 32) (x : BitVec 8) (q : BitVec 128)

end Simp

/-! ## Reads of the loaded memory preserved by `OK` -/

end Q770

end
end

section
section
/-!
# Startup (q770): the loaded state
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Strings on the initial stack -/

def strBytes (l : List (List (BitVec 8))) : List (BitVec 8) := l.flatMap fun s => s ++ [0#8]

def strLen (l : List (List (BitVec 8))) : Nat := (l.map fun s => s.length + 1).sum

theorem length_strBytes (l : List (List (BitVec 8))) : (strBytes l).length = strLen l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [strBytes, strLen, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons, List.length_singleton] at ih ⊢
    omega

def strAddrs : Nat → List (List (BitVec 8)) → List Nat
  | _, [] => []
  | b, s :: l => b :: strAddrs (b + (s.length + 1)) l

theorem length_strAddrs (b : Nat) (l : List (List (BitVec 8))) :
    (strAddrs b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons s l ih => simp [strAddrs, ih]

theorem packC_eq (base : BitVec 64) (l : List (List (BitVec 8))) (off : Nat)
    (bs : List (BitVec 8)) (as : List (BitVec 64)) :
    l.foldl (fun (x : Nat × List (BitVec 8) × List (BitVec 64)) s =>
      let entry := s ++ [0#8]
      let addr := base + BitVec.ofNat 64 x.1
      (x.1 + entry.length, x.2.1 ++ entry, x.2.2 ++ [addr])) (off, bs, as)
    = (off + strLen l, bs ++ strBytes l,
        as ++ (strAddrs off l).map fun n => base + BitVec.ofNat 64 n) := by
  induction l generalizing off bs as with
  | nil => simp [strLen, strBytes, strAddrs]
  | cons s l ih =>
    rw [List.foldl_cons]
    simp only []
    rw [ih]
    simp [strLen, strBytes, strAddrs, Nat.add_assoc]

theorem packC (base : BitVec 64) (l : List (List (BitVec 8))) :
    packCStringList base l
      = (strLen l, strBytes l, (strAddrs 0 l).map fun n => base + BitVec.ofNat 64 n) := by
  unfold packCStringList
  have := packC_eq base l 0 [] []
  simp only [Nat.zero_add, List.nil_append] at this
  exact this

theorem strAddrs_shift (b : Nat) (l : List (List (BitVec 8))) :
    (strAddrs 0 l).map (fun n => b + n) = strAddrs b l := by
  have : ∀ c, (strAddrs c l).map (fun n => b + n) = strAddrs (b + c) l := by
    induction l with
    | nil => intro; rfl
    | cons s l ih => intro c; simp [strAddrs, ih, Nat.add_assoc]
  simpa using this 0

theorem foldl_len (l : List (List (BitVec 8))) (n : Nat) :
    l.foldl (fun n s => n + s.length + 1) n = n + strLen l := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih =>
    rw [List.foldl_cons, ih]
    simp [strLen]
    omega

/-! ## The layout -/

variable (i : ProcessInputs)

def top : Nat := i.init.stackTop.toNat

def upperRaw : Nat := 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8

/-- The base of the strings area (the `AT_RANDOM` bytes). -/
def infoB : Nat := top i - (16 + alignUp16 (upperRaw i))

def platA : Nat := infoB i + 16 + (alignUp16 (upperRaw i) - upperRaw i)

def argvB : Nat := platA i + 8

def envpB : Nat := argvB i + strLen i.argv

def execA : Nat := envpB i + strLen i.envp

def auxPairs : List (Nat × Nat) :=
  [(3, 0x1000040), (4, 56), (5, 8), (6, 4096), (7, 0), (8, 0), (9, 0x10016c0),
   (11, i.init.auxv.uid.toNat), (12, i.init.auxv.euid.toNat), (13, i.init.auxv.gid.toNat),
   (14, i.init.auxv.egid.toNat), (15, platA i), (16, i.init.auxv.hwcap.toNat), (17, 100),
   (23, i.init.auxv.secure.toNat), (25, infoB i), (26, i.init.auxv.hwcap2.toNat), (31, execA i)] ++
  i.init.auxv.extra.map (fun p => (p.1.toNat, p.2.toNat))

def headW : List Nat :=
  [i.argv.length] ++ strAddrs (argvB i) i.argv ++ [0] ++ strAddrs (envpB i) i.envp ++ [0]

def auxW : List Nat := (auxPairs i ++ [(0, 0)]).flatMap fun (p : Nat × Nat) => [p.1, p.2]

def rawW : List Nat := headW i ++ auxW i

def words : List Nat := if (rawW i).length % 2 == 0 then rawW i else rawW i ++ [0]

def sp0 : Nat := infoB i - 8 * (words i).length

def tableB : List (BitVec 8) := (words i).flatMap fun w => Obj.bytesLE 8 (A w)

def infoBytesL : List (BitVec 8) :=
  i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
  [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8] ++ strBytes i.argv ++
  strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8

def stackBytes : List (BitVec 8) := tableB i ++ infoBytesL i

def stackReg : Snapshot.Region := { start := A (sp0 i), perm := Perm.rw, bytes := stackBytes i }

def botS : Nat := top i - i.init.stackSize

def loadMem : Memory :=
  (⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).mapZero (A (botS i))
    i.init.stackSize

def loaded : St :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := A (sp0 i), pc := scriptImg.entry,
    pstate := PState.zero, mem := loadMem i, tpidrEl0 := 0#64, exclFails := i.init.exclFails,
    status := .Running,
    os := { brkStart := scriptImg.brkStart, brk := scriptImg.brkStart,
            physMemAvail := i.init.physMemAvail, fs := initFsState i, trace := [],
            sigMask := 0#64, sigPending := 0#64 } }

theorem add_A (n k : Nat) : A n + BitVec.ofNat 64 k = A (n + k) := by
  unfold A; rw [BitVec.ofNat_add]

theorem ofNat_toNat (x : BitVec 64) : A x.toNat = x := by unfold A; simp

theorem packC_A (b : Nat) (l : List (List (BitVec 8))) :
    packCStringList (A b) l = (strLen l, strBytes l, (strAddrs b l).map A) := by
  rw [packC]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [← strAddrs_shift b l, List.map_map]
  exact List.map_congr_left (fun n _ => add_A b n)

theorem table_words : ([BitVec.ofNat 64 i.argv.length] ++ (strAddrs (argvB i) i.argv).map A ++ [0#64]
      ++ (strAddrs (envpB i) i.envp).map A ++ [0#64]) = (headW i).map A := by
  simp [headW, A]

theorem aux_words (h1 : platA i < 2 ^ 64) (h2 : infoB i < 2 ^ 64) (h3 : execA i < 2 ^ 64) :
    (([ (AuxvTag.phdr, scriptImg.phdrVaddr), (AuxvTag.phent, BitVec.ofNat 64 scriptImg.phent),
        (AuxvTag.phnum, BitVec.ofNat 64 scriptImg.phnum), (AuxvTag.pagesz, BitVec.ofNat 64 Obj.pageSize),
        (AuxvTag.base, 0#64), (AuxvTag.flags, 0#64), (AuxvTag.entry, scriptImg.entry),
        (AuxvTag.uid, i.init.auxv.uid), (AuxvTag.euid, i.init.auxv.euid),
        (AuxvTag.gid, i.init.auxv.gid), (AuxvTag.egid, i.init.auxv.egid),
        (AuxvTag.platform, A (platA i)), (AuxvTag.hwcap, i.init.auxv.hwcap), (AuxvTag.clktck, 100#64),
        (AuxvTag.secure, i.init.auxv.secure), (AuxvTag.random, A (infoB i)),
        (AuxvTag.hwcap2, i.init.auxv.hwcap2), (AuxvTag.execfn, A (execA i)) ] ++
      i.init.auxv.extra ++ [ (AuxvTag.null, 0#64) ]).flatMap fun x => [x.1, x.2])
      = (auxW i).map A := by
  have h : ∀ l : List (BitVec 64 × BitVec 64), (l.flatMap fun x => [x.1, x.2])
      = ((l.map fun p => (p.1.toNat, p.2.toNat)).flatMap fun p => [p.1, p.2]).map A := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, List.map_nil, ih, ofNat_toNat]
  rw [h]
  unfold auxW
  congr 2
  rw [List.map_append, List.map_append]
  unfold auxPairs
  congr 1
  congr 1
  simp only [List.map_cons, List.map_nil, A_toNat _ h1, A_toNat _ h2, A_toNat _ h3]
  rfl

/-! ## What `ctPre` gives -/

structure Bnds (i : ProcessInputs) : Prop where
  topLe : top i ≤ 2 ^ 48
  botGe : 2 ^ 38 ≤ botS i
  size : i.init.stackSize ≤ 2 ^ 27
  sizeLe : i.init.stackSize ≤ top i
  low : botS i + 2 ^ 20 + 2 ^ 15 ≤ sp0 i
  le : sp0 i + 64 ≤ infoB i
  info : infoB i + 16 + alignUp16 (upperRaw i) = top i
  al : sp0 i % 16 = 0
  rnd : i.init.auxv.randomBytes.length = 16

theorem strLen_append (a b : List (List (BitVec 8))) : strLen (a ++ b) = strLen a + strLen b := by
  simp [strLen]

theorem sum9 (l : List (List (BitVec 8))) : (l.map fun a => a.length + 9).sum = strLen l + 8 * l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [strLen, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem length_auxW (i : ProcessInputs) : (auxW i).length = 2 * (19 + i.init.auxv.extra.length) := by
  have h : ∀ l : List (Nat × Nat), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  unfold auxW
  rw [h]
  simp [auxPairs]
  omega

theorem length_headW (i : ProcessInputs) : (headW i).length = i.argv.length + i.envp.length + 3 := by
  simp [headW, length_strAddrs]
  omega

theorem length_words (i : ProcessInputs) :
    (words i).length = (rawW i).length + (rawW i).length % 2 := by
  unfold words
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    omega
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [List.length_append, List.length_singleton]
    omega

theorem bnds (i : ProcessInputs) (h : ctPre i) : Bnds i := by
  obtain ⟨⟨hargs, ⟨haux, hstk⟩, _⟩, _, _, _, _, hs⟩ := h
  have htop : top i % 4096 = 0 ∧ top i ≤ 2 ^ 48 := hstk.top_aligned
  have hsz : i.init.stackSize % 4096 = 0 ∧ i.init.stackSize ≤ top i := hstk.size_aligned
  have hfl : 8 * 1024 * 1024 ≤ i.init.stackSize := hstk.size_floor
  have hce : i.init.stackSize ≤ 128 * 1024 * 1024 := hstk.size_ceil
  have hbf : 2 ^ 38 ≤ top i - i.init.stackSize := hstk.base_floor
  have hex : i.init.auxv.extra.length ≤ 6 := haux.extra_le
  unfold stackImageBound driverStackNeed at hs
  rw [sum9, strLen_append, List.length_append] at hs
  have hU : alignUp16 (upperRaw i) % 16 = 0 ∧ upperRaw i ≤ alignUp16 (upperRaw i) ∧
      alignUp16 (upperRaw i) ≤ upperRaw i + 15 := by
    unfold alignUp16; omega
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have hw := length_words i
  have hr : (rawW i).length = i.argv.length + i.envp.length + 3 + 2 * (19 + i.init.auxv.extra.length) := by
    unfold rawW
    rw [List.length_append, length_headW, length_auxW]
  have hib : infoB i = top i - (16 + alignUp16 (upperRaw i)) := rfl
  have hsp : sp0 i = infoB i - 8 * (words i).length := rfl
  have hbot : botS i = top i - i.init.stackSize := rfl
  refine ⟨htop.2, by omega, by omega, hsz.2, by omega, by omega, by omega, by omega, haux.random16⟩

theorem length_tableB (i : ProcessInputs) : (tableB i).length = 8 * (words i).length := by
  unfold tableB
  generalize words i = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [Obj.bytesLE]
    omega

theorem length_infoBytes (i : ProcessInputs) (h : Bnds i) :
    (infoBytesL i).length = 16 + alignUp16 (upperRaw i) := by
  have hu : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
  have : upperRaw i ≤ alignUp16 (upperRaw i) := by unfold alignUp16; omega
  unfold infoBytesL
  simp only [List.length_append, List.length_replicate, length_strBytes, h.rnd,
    List.length_cons, List.length_nil]
  omega

theorem length_stackBytes (i : ProcessInputs) (h : Bnds i) :
    (stackBytes i).length = top i - sp0 i := by
  have h1 := h.info
  have h2 := h.le
  have h3 : sp0 i = infoB i - 8 * (words i).length := rfl
  unfold stackBytes
  rw [List.length_append, length_tableB, length_infoBytes i h]
  have hw := length_words i
  have h4 := h.low
  omega

/-! ## `loadState` -/

theorem build_eq (i : ProcessInputs) (hp : ctPre i) :
    buildInitialStack scriptImg i = .ok (A (sp0 i), stackReg i) := by
  have hb := bnds i hp
  have h1 := hb.info
  have h2 := hb.le
  have h3 := hb.topLe
  have h4 := hb.size
  have h5 := hb.sizeLe
  have h6 := hb.botGe
  have h7 := hb.low
  have hU : upperRaw i ≤ alignUp16 (upperRaw i) := by unfold alignUp16; omega
  have hpl : platA i < 2 ^ 64 := by unfold platA; omega
  have hib : infoB i < 2 ^ 64 := by omega
  have hex : execA i < 2 ^ 64 := by
    have : upperRaw i = 8 + strLen i.argv + strLen i.envp + (i.execfn.length + 1) + 8 := rfl
    unfold execA envpB argvB platA; omega
  obtain ⟨⟨hargs, ⟨haux, hstk⟩, _⟩, _⟩ := hp
  have htop : top i % 4096 = 0 ∧ top i ≤ 2 ^ 48 := hstk.top_aligned
  have hsz : i.init.stackSize % 4096 = 0 ∧ i.init.stackSize ≤ top i := hstk.size_aligned
  have hfl : 8 * 1024 * 1024 ≤ i.init.stackSize := hstk.size_floor
  have c1 : (i.init.auxv.randomBytes.length != 16) = false := by rw [hb.rnd]; rfl
  have nz : ∀ l : List (BitVec 8), 0#8 ∉ l → l.contains 0#8 = false := by
    intro l h
    simpa using h
  have c2 : (i.argv.any fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs; rw [nz s (hargs.no_nul.1 s hs)]; exact Bool.false_ne_true
  have c3 : (i.envp.any fun s => s.contains 0#8) = false := by
    rw [List.any_eq_false]
    intro s hs; rw [nz s (hargs.no_nul.2.1 s hs)]; exact Bool.false_ne_true
  have c4 : i.execfn.contains 0#8 = false := nz _ hargs.no_nul.2.2
  have c5 : (i.init.stackTop.toNat % Obj.pageSize != 0 || i.init.stackSize == 0 ||
      i.init.stackSize % Obj.pageSize != 0) = false := by
    have e : Obj.pageSize = 4096 := rfl
    have a : i.init.stackTop.toNat % 4096 = 0 := htop.1
    have b : (i.init.stackSize == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [e, a, hsz.1, b]; rfl
  have c6 : ¬ i.init.stackSize > i.init.stackTop.toNat := by
    have := hsz.2; unfold top at this; omega
  have c7 : ¬ scriptImg.brkStart.toNat > i.init.stackTop.toNat - i.init.stackSize := by
    have e : scriptImg.brkStart.toNat = 0x1012000 := rfl
    have : botS i = i.init.stackTop.toNat - i.init.stackSize := rfl
    omega
  have c8 : ¬ 16 + alignUp16 (upperRaw i) > i.init.stackSize := by
    have e : top i - i.init.stackSize = botS i := rfl
    have : infoB i = top i - (16 + alignUp16 (upperRaw i)) := rfl
    omega
  have c9 : ¬ (tableB i).length + (infoBytesL i).length > i.init.stackSize := by
    have a := length_stackBytes i hb
    unfold stackBytes at a
    rw [List.length_append] at a
    have e : top i - i.init.stackSize = botS i := rfl
    omega
  have eL : List.length ([0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8]) = 8 := rfl
  have eU : 8 + List.foldl (fun n s => n + s.length + 1) 0 i.argv +
      List.foldl (fun n s => n + s.length + 1) 0 i.envp + (i.execfn ++ [0#8]).length +
      (List.replicate 8 0#8).length = upperRaw i := by
    rw [foldl_len, foldl_len]
    simp [upperRaw]
  have eI : BitVec.ofNat 64 (i.init.stackTop.toNat - (16 + alignUp16 (upperRaw i)))
      = A (infoB i) := rfl
  have eP : A (infoB i) + BitVec.ofNat 64 (16 + (alignUp16 (upperRaw i) - upperRaw i))
      = A (platA i) := by
    rw [add_A]; unfold platA; rw [Nat.add_assoc]
  have eA : A (platA i) + BitVec.ofNat 64 8 = A (argvB i) := add_A _ _
  have eE : A (argvB i) + BitVec.ofNat 64 (strLen i.argv) = A (envpB i) := add_A _ _
  have eX : A (envpB i) + BitVec.ofNat 64 (strLen i.envp) = A (execA i) := add_A _ _
  have eAux := aux_words i hpl hib hex
  have eH : ([BitVec.ofNat 64 i.argv.length] ++ (strAddrs (argvB i) i.argv).map A ++ [0#64]
      ++ (strAddrs (envpB i) i.envp).map A ++ [0#64]) = (headW i).map A := table_words i
  have eW : (if (((headW i ++ auxW i).map A).length % 2 == 0) = true then (headW i ++ auxW i).map A
      else (headW i ++ auxW i).map A ++ [0#64]) = (words i).map A := by
    unfold words rawW
    rw [List.length_map]
    split
    · rfl
    · rw [List.map_append (l₁ := headW i ++ auxW i)]; rfl
  have eT : ((words i).map A).flatMap (Obj.bytesLE 8) = tableB i := by
    unfold tableB; rw [List.flatMap_map]
  have eS : BitVec.ofNat 64 (i.init.stackTop.toNat - (16 + alignUp16 (upperRaw i)) - (tableB i).length)
      = A (sp0 i) := by
    rw [length_tableB]; rfl
  have eB : i.init.auxv.randomBytes ++ List.replicate (alignUp16 (upperRaw i) - upperRaw i) 0#8 ++
      [0x61#8, 0x61#8, 0x72#8, 0x63#8, 0x68#8, 0x36#8, 0x34#8, 0x00#8] ++ strBytes i.argv ++
      strBytes i.envp ++ (i.execfn ++ [0#8]) ++ List.replicate 8 0#8 = infoBytesL i := rfl
  unfold buildInitialStack
  simp only [c1, c2, c3, c4, c5, Bool.false_eq_true, if_false, if_neg c6, if_neg c7, bind,
    Except.bind, pure, Except.pure, eL, eU, if_neg c8, eI, eP, eA, packC_A, eE, eX, eB]
  simp only [eAux, eH, ← List.map_append, eW, eT, if_neg c9, eS]
  rfl

theorem loadState_eq (i : ProcessInputs) (s : St) (hp : ctPre i)
    (h : scriptImg.loadState i = .ok s) : s = loaded i := by
  unfold ElfImage.loadState at h
  rw [build_eq i hp] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  iterate 3 (split at h; · cases h)
  exact (Except.ok.inj h).symm


end Q770

end
end

section
section
/-!
# Startup (q770): the loaded memory
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

variable (i : ProcessInputs)

theorem sub_A (a st : Nat) (ha : a < 2 ^ 64) (hs : st < 2 ^ 64) :
    (A a - A st).toNat = if st ≤ a then a - st else 2 ^ 64 + a - st := by
  rw [BitVec.toNat_sub, A_toNat _ ha, A_toNat _ hs]
  split
  · rw [show 2 ^ 64 - st + a = (a - st) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

def sg (st : Nat) (perm : Perm) (bytes : List (BitVec 8)) (na : Nat) : Snapshot.Region :=
  { start := A st, perm := perm, bytes := bytes, nonAnonLen := na }

theorem segs : scriptImg.segments = [
    sg 0x1000000 { r := true, w := false, x := false } (fileBytes 0x0 0x1000) 0x1000,
    sg 0x1001000 { r := true, w := false, x := true } (fileBytes 0x0 0xe000) 0xe000,
    sg 0x100f000 { r := true, w := true, x := false }
      (fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8) 0x1000,
    sg 0x1010000 { r := true, w := true, x := false }
      (fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8) 0x1000] := rfl

theorem find_skip (st : Nat) (perm : Perm) (bs : List (BitVec 8)) (na a : Nat)
    (l : List Snapshot.Region) (ha : a < 2 ^ 64) (hs : st + bs.length < 2 ^ 63)
    (h : a < st ∨ st + bs.length ≤ a) :
    Snapshot.loadCellAt (sg st perm bs na :: l) (A a) = Snapshot.loadCellAt l (A a) := by
  unfold Snapshot.loadCellAt
  rw [List.findSome?_cons]
  have : ¬ (A a - (sg st perm bs na).start).toNat < (sg st perm bs na).bytes.length := by
    show ¬ (A a - A st).toNat < bs.length
    rw [sub_A _ _ ha (by omega)]
    split <;> omega
  simp only [dif_neg this]

theorem find_hit (st : Nat) (perm : Perm) (bs : List (BitVec 8)) (na a : Nat)
    (l : List Snapshot.Region) (ha : a < 2 ^ 64) (h1 : st ≤ a) (h2 : a < st + bs.length) :
    Snapshot.loadCellAt (sg st perm bs na :: l) (A a)
      = some (some (perm, { lazyFree := false, anon := if a - st < na then false else true }),
          bs.getD (a - st) 0#8) := by
  have hst : st < 2 ^ 64 := by omega
  unfold Snapshot.loadCellAt
  rw [List.findSome?_cons]
  have e : (A a - (sg st perm bs na).start).toNat = a - st := by
    show (A a - A st).toNat = a - st
    rw [sub_A _ _ ha hst, if_pos h1]
  have : (A a - (sg st perm bs na).start).toNat < (sg st perm bs na).bytes.length := by
    rw [e]; show a - st < bs.length; omega
  have g : bs.getD (a - st) 0#8 = bs[a - st]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  simp only [dif_pos this]
  rw [g]
  simp only [sg] at e ⊢
  simp only [e]

theorem len_s2 : (fileBytes 0xd000 0xe78 ++ List.replicate 0x188 0#8).length = 0x1000 := by
  rw [List.length_append, len_fileBytes, List.length_replicate]

theorem len_s3 : (fileBytes 0xd000 0xf78 ++ List.replicate 0x1088 0#8).length = 0x2000 := by
  rw [List.length_append, len_fileBytes, List.length_replicate]

theorem getD_pad (o n k j : Nat) :
    (fileBytes o n ++ List.replicate k 0#8).getD j 0#8
      = if j < n then scriptElfAt (o + j) else 0#8 := by
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len_fileBytes]; exact h),
      ← List.getD_eq_getElem?_getD, getD_fileBytes _ _ _ h]
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len_fileBytes]; omega),
      List.getElem?_replicate]
    split <;> rfl

/-- The cell of the image-and-stack memory in an image region. -/
theorem cell_image (a : Nat) (h : 0x1000000 ≤ a ∧ a < 0x1012000) :
    Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) =
      if a < 0x1001000 then
        some (some ({ r := true, w := false, x := false }, { lazyFree := false, anon := false }),
          scriptElfAt (a - 0x1000000))
      else if a < 0x100f000 then
        some (some ({ r := true, w := false, x := true }, { lazyFree := false, anon := false }),
          scriptElfAt (a - 0x1001000))
      else if a < 0x1010000 then
        some (some (Perm.rw, { lazyFree := false, anon := false }),
          if a - 0x100f000 < 0xe78 then scriptElfAt (0xd000 + (a - 0x100f000)) else 0#8)
      else
        some (some (Perm.rw, { lazyFree := false, anon := if a - 0x1010000 < 0x1000 then false else true }),
          if a - 0x1010000 < 0xf78 then scriptElfAt (0xd000 + (a - 0x1010000)) else 0#8) := by
  have ha : a < 2 ^ 64 := by omega
  rw [segs]
  simp only [List.cons_append, List.nil_append]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_fileBytes]; omega)]
    have : a - 0x1000000 < 0x1000 := by omega
    rw [if_pos this, ← Nat.zero_add (a - 0x1000000), getD_fileBytes _ _ _ (by omega)]
    simp only [Nat.zero_add]
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega)]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_fileBytes]; omega)]
    have : a - 0x1001000 < 0xe000 := by omega
    rw [if_pos this, getD_fileBytes _ _ _ this, Nat.zero_add]
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_fileBytes]; omega) (by rw [len_fileBytes]; omega)]
  split
  · rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_s2]; omega)]
    have : a - 0x100f000 < 0x1000 := by omega
    rw [if_pos this, getD_pad]
    rfl
  rw [find_skip _ _ _ _ _ _ ha (by rw [len_s2]; omega) (by rw [len_s2]; omega)]
  rw [find_hit _ _ _ _ _ _ ha (by omega) (by rw [len_s3]; omega), getD_pad]
  rfl

/-! ## The loaded memory, region by region -/

variable {i}

theorem load_cells (a : BitVec 64) :
    (loadMem i).cells a =
      if (a - A (botS i)).toNat < i.init.stackSize &&
          !((⟨Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i])⟩ : Memory).perm a).mapped then
        some (some (Perm.rw, VmMeta.defaultMeta), 0#8)
      else Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) a := rfl

theorem cells_image (hb : Bnds i) (a : Nat) (h : 0x1000000 ≤ a ∧ a < 0x1012000) :
    (loadMem i).cells (A a) = Snapshot.loadCellAt (scriptImg.segments ++ [stackReg i]) (A a) := by
  have h1 := hb.botGe
  have h2 := hb.topLe
  have h3 := hb.sizeLe
  have h4 : botS i = top i - i.init.stackSize := rfl
  have h5 := hb.size
  rw [load_cells, if_neg]
  rw [sub_A _ _ (by omega) (by omega), if_neg (by omega)]
  have : ¬ 2 ^ 64 + a - botS i < i.init.stackSize := by omega
  simp [this]

theorem rw_of_cell {m : Memory} {a : BitVec 64} {vm : LinuxVmMeta} {v : BitVec 8}
    (h : m.cells a = some (some (Perm.rw, vm), v)) (hv : vm.lazyFree = false) :
    IsRw m a ∧ m.read8 a = v := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Mem.perm; rw [h]
  · unfold Mem.metaReadable; rw [h]
    simp [VmMeta.readable, hv]
  · unfold Mem.read8; rw [h]

theorem ro_of_cell {m : Memory} {a : BitVec 64} {p : Perm} {vm : LinuxVmMeta} {v : BitVec 8}
    (h : m.cells a = some (some (p, vm), v)) (hv : vm.lazyFree = false) :
    m.perm a = some p ∧ m.metaReadable a = true ∧ m.read8 a = v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [h]
  · unfold Mem.metaReadable; rw [h]
    simp [VmMeta.readable, hv]
  · unfold Mem.read8; rw [h]

theorem load_ro (hb : Bnds i) (a : Nat) (h1 : 0x1000000 ≤ a) (h2 : a < 0x1001000) :
    (loadMem i).perm (A a) = some { r := true, w := false, x := false } ∧
    (loadMem i).metaReadable (A a) = true ∧
    (loadMem i).read8 (A a) = scriptElfAt (a - 0x1000000) := by
  refine ro_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
  rw [cells_image hb a ⟨h1, by omega⟩, cell_image i a ⟨h1, by omega⟩, if_pos h2]

theorem load_code (hb : Bnds i) (a : Nat) (h1 : 0x1001000 ≤ a) (h2 : a < 0x100f000) :
    (loadMem i).perm (A a) = some { r := true, w := false, x := true } ∧
    (loadMem i).metaReadable (A a) = true ∧
    (loadMem i).read8 (A a) = scriptElfAt (a - 0x1001000) := by
  refine ro_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
  rw [cells_image hb a ⟨by omega, by omega⟩, cell_image i a ⟨by omega, by omega⟩,
    if_neg (by omega), if_pos h2]

/-- The initial byte of the data segments. -/
def dataB (a : Nat) : BitVec 8 :=
  if a < 0x1010000 then
    (if a - 0x100f000 < 0xe78 then scriptElfAt (0xd000 + (a - 0x100f000)) else 0#8)
  else (if a - 0x1010000 < 0xf78 then scriptElfAt (0xd000 + (a - 0x1010000)) else 0#8)

theorem load_data (hb : Bnds i) (a : Nat) (h1 : 0x100f000 ≤ a) (h2 : a < 0x1012000) :
    IsRw (loadMem i) (A a) ∧ (loadMem i).read8 (A a) = dataB a := by
  unfold dataB
  by_cases h : a < 0x1010000
  · refine rw_of_cell (vm := { lazyFree := false, anon := false }) ?_ rfl
    rw [cells_image hb a ⟨by omega, h2⟩, cell_image i a ⟨by omega, h2⟩, if_neg (by omega),
      if_neg (by omega), if_pos h, if_pos h]
  · refine rw_of_cell (vm := { lazyFree := false, anon := if a - 0x1010000 < 0x1000 then false else true }) ?_ rfl
    rw [cells_image hb a ⟨by omega, h2⟩, cell_image i a ⟨by omega, h2⟩, if_neg (by omega),
      if_neg (by omega), if_neg h, if_neg h]

end Q770

end
end

section
section
/-!
# Startup (q770): reachability, the system call, the initial stack and data
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Reading words from bytes -/

/-! ## The initial stack -/

section Stack

variable {i : ProcessInputs}

end Stack

/-! ## The initial data -/

end Q770

end
end

section
section
/-!
# Startup (q770), stage 1: `_start`, `__libc_start_main` up to `bl __init_libc`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory that differs from the loaded one only in the startup frames -/

section

variable {B T : Nat} {m0 m : Memory}

end

/-! ## Stage 1 -/

end Q770

end
end

section
section
/-!
# Startup (q770): `memset(aux, 0, 304)`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Address arithmetic -/

/-! ## SIMD stores of zero -/

section Forms

variable {e : St} {r : BitVec 5 → BitVec 64} {sp pc npc : BitVec 64} {ps : PState} {m : Memory}

end Forms

/-! ## Zeroed intervals -/

/-! ## The `dc zva` loop -/

/-! ## `memset` -/

end Q770

end
end

section
section
/-!
# Startup (q770): `__init_libc` up to the end of the `auxv` scan
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Bytes startup leaves as loaded -/

/-! ## The `envp` scan -/

/-! ## The `auxv` scan -/

/-! ## From `__init_libc`'s entry to the end of the `auxv` scan -/

end Q770

end
end

section
section
/-!
# Startup (q770): `libc` fields and `__progname`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

end Q770

end
end

section
section
/-!
# Startup (q770): `static_init_tls`, `__copy_tls`, `__init_tp`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The invariant during TLS set-up -/

section

variable {B T C : Nat} {m0 m1 m : Memory}

end

/-! ## The program-header loop -/

/-! ## `__init_tp` -/

end Q770

end
end

section
section
/-!
# Startup (q770): `static_init_tls`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

end Q770

end
end

section
section
/-!
# Startup (q770): from `_start` to `main`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

end Q770

end
end

section
section
/-!
# Startup (q770): the loaded memory, its words and strings
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Little-endian reads -/

/-! ## Lists -/

/-! ## The initial stack -/

section

variable {i : ProcessInputs}

end

/-! ## What startup reads from the image -/

/-! ## The `auxv` values -/

end Q770

end
end

section
section
/-!
# Startup (q770): `MainEntry_v2` at the end of the run
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

namespace Env

variable {i : ProcessInputs} {m : Memory}

end Env

/-! ## `argv` -/

section

variable {i : ProcessInputs} {m : Memory}

end

/-! ## The `auxv` pairs -/

end Q770

end
end

section
section
/-!
# Startup (q770): assembly of `SingleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## The loaded state satisfies `ImageLoaded` -/

theorem fileBytes_getD (off n i : Nat) (h : i < n) :
    (fileBytes off n).getD i 0#8 = scriptElfAt (off + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem length_fileBytes (off n : Nat) : (fileBytes off n).length = n := by
  unfold fileBytes; rw [List.length_map, List.length_range]

theorem imageLoaded_loaded {i : ProcessInputs} (hb : Bnds i) : ImageLoaded (loaded i) := by
  refine ⟨fun r hr hfr j hj => ?_, fun j hj => ?_⟩
  · show (loadMem i).perm _ = _ ∧ (loadMem i).metaReadable _ = _ ∧ (loadMem i).read8 _ = _
    rw [segs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with c | c | c | c <;> subst c
    · simp only [sg, length_fileBytes] at hj ⊢
      rw [add_A]
      obtain ⟨p, mr, rd⟩ := load_ro hb (0x1000000 + j) (by omega) (by omega)
      refine ⟨p, mr, ?_⟩
      rw [rd, fileBytes_getD _ _ _ hj, show 0x1000000 + j - 0x1000000 = 0x0 + j by omega]
    · simp only [sg, length_fileBytes] at hj ⊢
      rw [add_A]
      obtain ⟨p, mr, rd⟩ := load_code hb (0x1001000 + j) (by omega) (by omega)
      refine ⟨p, mr, ?_⟩
      rw [rd, fileBytes_getD _ _ _ hj, show 0x1001000 + j - 0x1001000 = 0x0 + j by omega]
    · exact absurd (show ({ r := true, w := true, x := false } : Perm).frozen = true from hfr)
        (by decide)
    · exact absurd (show ({ r := true, w := true, x := false } : Perm).frozen = true from hfr)
        (by decide)
  · show (loadMem i).perm _ = _ ∧ (loadMem i).metaReadable _ = _ ∧ (loadMem i).read8 _ = _
    have hj' : j < 0x68 := hj
    have e : gotAddr + BitVec.ofNat 64 j = A (0x100fe10 + j) := add_A 0x100fe10 j
    rw [e]
    obtain ⟨p, rd⟩ := load_data hb (0x100fe10 + j) (by omega) (by omega)
    refine ⟨p.1, p.2, ?_⟩
    rw [rd]
    unfold dataB
    rw [if_pos (by omega), if_pos (by omega)]
    have hl : gotOff + j < scriptElfLen := by
      have : gotOff + 0x68 ≤ scriptElfLen := by decide
      omega
    unfold scriptElf
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
      Option.getD_some]
    refine congrArg scriptElfAt ?_
    have g : gotOff = 0xde10 := rfl
    omega

/-! ## The `auxv` values -/

/-! ## `MainEntry_v2` -/

section

variable {i : ProcessInputs} {m : Memory}

end

end Q770

end
end

section
section
/-!
# Startup (q770): the layout and `singleStart`
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

section

variable {i : ProcessInputs} {t : St}

/-! ## Each region as an interval of addresses -/

/-! ## Layout -/

/-! ## `MainEntry_v2` -/

end

/-! ## `singleStart` -/

end Q770

end
end

section
section
/-!
# q773 Part S: start, from the loaded image to the loop

`StartOk_v2` runs both loaded images to `main` (nothing secret, the two states agree everywhere but
standard input's contents), `main`'s prologue (Part P) runs to the loop head or the epilogue, and
the driver's state there (`DrvMem`, `DrvAt`) is read off `MainEntry_v2` at `main`: the prologue changes
only the 0x100 bytes below `sp`, which lie in `MainStack`, owned by other code and disjoint from
every other region of the layout.
-/

open Arm64 Arm64.Process ChachaPolyCt

set_option maxRecDepth 100000

namespace Q773.PartS

/-! ## Low equivalence -/

theorem lowEq_refl (s : State) : LowEq Secrets.none s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem lowEq_of_none {S : Secrets} {s₁ s₂ : State} (h : LowEq Secrets.none s₁ s₂) :
    LowEq S s₁ s₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun i _ => h1 i id, fun i _ => h2 i id, fun i _ => h3 i id, fun _ => h4 id, h5, h6,
    fun a _ => h7 a id, h8⟩

/-! ## Memory reads -/

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [readLe]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih]
    intro j hj
    have e : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j)]
    rw [e]
    exact h (j + 1) (by omega)

theorem readLe_zero {m : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, m.read8 (a + BitVec.ofNat 64 j) = 0#8) : readLe m a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [readLe]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih]
    · rfl
    intro j hj
    have e : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j)]
    rw [e]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.1 hj)

theorem toNat_add {a : BitVec 64} {j : Nat} (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt h]

theorem eq_add_sub {a x : BitVec 64} (h : a.toNat ≤ x.toNat) :
    x = a + BitVec.ofNat 64 (x.toNat - a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [toNat_add (by omega)]
  omega

theorem isRw_of {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a := by
  refine ⟨by rw [hp]; exact h.1, ?_⟩
  rw [Q770.metaReadable_eq m m' a hv]; exact h.2

theorem isReadable_of {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a := by
  refine ⟨by rw [hp]; exact h.1, ?_⟩
  rw [Q770.metaReadable_eq m m' a hv]; exact h.2

/-! ## Pairwise disjointness under smaller regions -/

/-! ## The layout at `main` -/

/-- `MainLayout_v2`'s allocator environment, with the facts the driver's state needs. -/
structure Lay (env : HeapEnv) (argv : List Bytes) (m : State) : Prop where
  heo : HeapEnvOk_v2 env m
  own : ∀ a, MainStack m a ∨ MainArgvMem m argv a → env.others a
  dj : RegionsDisjoint (MainStack m) (MainArgvMem m argv)

theorem lay_of {argv : List Bytes} {m : State} (h : MainLayout_v2 argv m) :
    ∃ env, Lay env argv m := by
  obtain ⟨env, h1, h2, h3⟩ := h
  exact ⟨env, ⟨h1, h2, h3⟩⟩

theorem libc_img (a : BitVec 64) (h : InRange libcAddr 0x68 a) : InImage a := by
  unfold InImage InRange at *
  have e : libcAddr.toNat = 0x1010f78 := rfl
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  omega

section
variable {env : HeapEnv} {argv : List Bytes} {m : State}

/-- The image is apart from the stack (`others` is off the image). -/
theorem Lay.nI (L : Lay env argv m) (a : BitVec 64) (h : InImage a) : ¬ MainStack m a :=
  fun hs => env.others_offImage a (L.own a (Or.inl hs)) h

theorem Lay.nG (L : Lay env argv m) (a : BitVec 64) (h : DrvGlobals a) : ¬ MainStack m a :=
  L.nI a (Q785.drv_img a h)

theorem Lay.nA (L : Lay env argv m) (a : BitVec 64) (h : MainArgvMem m argv a) :
    ¬ MainStack m a := fun hs => L.dj a hs h

theorem Lay.nE (L : Lay env argv m) (a : BitVec 64) (h : ErrStatic a) : ¬ MainStack m a :=
  L.nI a (Q785.err_img a h)

theorem Lay.nH (L : Lay env argv m) (a : BitVec 64) (h : OsslHookBytes a) : ¬ MainStack m a :=
  L.nI a (Q785.hooks_img a h)

theorem Lay.nX (L : Lay env argv m) (a : BitVec 64) (h : ExitStatics a) : ¬ MainStack m a :=
  L.nI a (Q785.exit_img a h)

theorem Lay.nL (L : Lay env argv m) (a : BitVec 64) (h : InRange libcAddr 0x68 a) :
    ¬ MainStack m a :=
  L.nI a (libc_img a h)

end

/-! ## The prologue's frame -/

/-- What the prologue keeps of the state at `main` (`m`, one of the two runs' entry states, or the
other one's: they agree everywhere but in standard input's contents). -/
structure Fr (m t : State) : Prop where
  run : t.status = .Running
  sp : t.sp = m.sp - 0x100#64
  perm : ∀ a, t.mem.perm a = m.mem.perm a
  vm : ∀ a, t.mem.vmMeta a = m.mem.vmMeta a
  mem : ∀ a, ¬ stackBelow (m.sp - 0x100#64) m.sp a → t.mem.read8 a = m.mem.read8 a
  tp : t.tpidrEl0 = m.tpidrEl0
  fds : t.os.fs.fds = m.os.fs.fds
  brk : t.os.brk = m.os.brk
  brkStart : t.os.brkStart = m.os.brkStart
  phys : t.physMemAvail = m.physMemAvail

theorem sub_toNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]
  omega

theorem chg_stack {m : State} (hbig : driverStackNeed ≤ m.sp.toNat) {a : BitVec 64}
    (h : stackBelow (m.sp - 0x100#64) m.sp a) : MainStack m a := by
  unfold stackBelow at h
  unfold MainStack stackBelow
  have e1 := sub_toNat (x := m.sp) (n := 0x100) (by unfold driverStackNeed at hbig; omega)
  have e2 := sub_toNat (x := m.sp) (n := driverStackNeed) hbig
  have e3 : (0x100#64 : BitVec 64) = BitVec.ofNat 64 0x100 := rfl
  rw [e3, e1] at h
  rw [e2]
  unfold driverStackNeed at *
  omega

theorem Fr.keep {m t : State} (F : Fr m t) (hbig : driverStackNeed ≤ m.sp.toNat) (a : BitVec 64)
    (h : ¬ MainStack m a) : t.mem.read8 a = m.mem.read8 a :=
  F.mem a (fun hc => h (chg_stack hbig hc))

theorem fr_of {m m' t : State} (low : LowEq Secrets.none m m') (h : Q773.AfterPrologue m' t) :
    Fr m t := by
  obtain ⟨_, _, _, _, h5, h6, h7, h8, _, h10, _, _, _, _, h16⟩ := low
  obtain ⟨o1, o2, _, o4, _, _, _, _, _, _, o11⟩ := h16
  obtain ⟨a1, a2, _, a4, a5, _, _, a8, a9, a10, _⟩ := h
  refine ⟨a1, by rw [a2, h8], fun a => by rw [a8, h5], fun a => by rw [a9, h6], ?_, by rw [a4, h10],
    by rw [a5, o4], by rw [a5, o2], by rw [a5, o1], ?_⟩
  · intro a ha
    rw [a10 a (by rw [← h8]; exact ha), h7 a id]
  · show t.os.physMemAvail = m.os.physMemAvail
    rw [a5, o11]

/-! ## The driver's parameter at the first loop head -/

/-- `argv[1..]`'s pointers, read from memory. -/
def argpOf (m : State) (n : Nat) : List (BitVec 64) :=
  (List.range n).map fun j =>
    BitVec.ofNat 64 (readLe m.mem (m.regs.read 1 + BitVec.ofNat 64 (8 * (j + 1))) 8)

def pOf (m : State) (args : List Bytes) : DrvArgs where
  L := []
  R := budgetR args
  b := budgetPhys args
  n := budgetCount args
  t := budgetBytes args
  O := []
  Q := []
  argv := m.regs.read 1
  argp := argpOf m args.length
  args := args
  i := 1
  tab := 0#64
  cap := 0
  slots := []
  pos := 0
  v := none
  sp := m.sp - 0x100#64
  stackLo := m.sp - BitVec.ofNat 64 driverStackNeed

/-! ## The representations -/

section
variable {i : ProcessInputs} {s₀ m t : State} {env : HeapEnv}

theorem heap_t {k : State → State} {HInv : Q766.HI} (hH : HeapOk_v2 (kernelProgram k) HInv)
    (pre : ctPre i) (hme : MainEntry_v2 (ctPub i) s₀ m) (hph : m.physMemAvail = i.init.physMemAvail)
    (L : Lay env i.argv m) (F : Fr m t) :
    HInv env [] (budgetR i.argv.tail) (budgetPhys i.argv.tail) (budgetCount i.argv.tail)
      (budgetBytes i.argv.tail) t := by
  obtain ⟨_, _, _, -, hhi, -, -, -, -, -, -, -, -, -, -, -, -, -, hmw, -, hbig, -, -⟩ := hme
  obtain ⟨_, _, _, hphys, hva, _⟩ := pre
  apply hH.frame env [] _ _ _ _ m t
  · exact hH.init env m _ _ _ _ startIntervals (startBytes i.init.stackSize) hhi L.heo
      (by rw [hph]; exact hphys) hmw hva
  · exact ⟨fun a => ⟨F.perm a, F.vm a⟩,
      fun a _ ho _ => F.keep hbig a (fun hs => ho (L.own a (Or.inl hs))),
      F.brk, F.brkStart, F.phys, F.tp⟩

theorem err_t {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI}
    (hE : ErrOk (kernelProgram k) HInv EInv)
    (hme : MainEntry_v2 (ctPub i) s₀ m) (L : Lay env i.argv m) (F : Fr m t) :
    EInv env [] [] t := by
  obtain ⟨_, _, _, -, -, hei, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbig, -, -⟩ := hme
  apply hE.frame env [] [] m t
    (hE.init env m hei)
  refine ⟨fun a h => ?_, F.tp⟩
  rcases h with h | ⟨e, he, _⟩
  · exact ⟨F.perm a, F.vm a, F.keep hbig a (L.nE a h)⟩
  · cases he

theorem hooks_t (hme : MainEntry_v2 (ctPub i) s₀ m) (L : Lay env i.argv m) (F : Fr m t) :
    OsslHooksOff t := by
  obtain ⟨_, _, _, -, -, -, -, hk, -, -, -, -, -, -, -, -, -, -, -, -, hbig, -, -⟩ := hme
  intro a h
  obtain ⟨h2, h3⟩ := hk a h
  exact ⟨isReadable_of (F.perm a) (F.vm a) h2, by rw [F.keep hbig a (L.nH a h)]; exact h3⟩

theorem glob {a : BitVec 64} {o j : Nat} (ha : a.toNat = 0x1011008 + o) (h : o + j < 24) :
    DrvGlobals (a + BitVec.ofNat 64 j) := by
  unfold DrvGlobals InRange
  have e : slotsAddr.toNat = 0x1011008 := rfl
  rw [toNat_add (by omega), e, ha]
  omega

theorem globals_t (hme : MainEntry_v2 (ctPub i) s₀ m) (L : Lay env i.argv m) (F : Fr m t) :
    readLe t.mem slotsAddr 8 = 0 ∧ readLe t.mem nslotsAddr 8 = 0 ∧ readLe t.mem capAddr 8 = 0 := by
  obtain ⟨_, _, _, -, -, -, -, -, hgl, -, -, -, -, -, -, -, -, -, -, -, hbig, -, -⟩ := hme
  have z : ∀ x, DrvGlobals x → t.mem.read8 x = 0#8 := fun x hx => by
    rw [F.keep hbig x (L.nG x hx)]; exact (hgl x hx).2
  exact ⟨readLe_zero fun j hj => z _ (glob (o := 0) rfl (by omega)),
    readLe_zero fun j hj => z _ (glob (o := 8) rfl (by omega)),
    readLe_zero fun j hj => z _ (glob (o := 16) rfl (by omega))⟩

end

/-! ## `argv` -/

theorem getD_tail (l : List Bytes) (j : Nat) : l.tail.getD j [] = l.getD (j + 1) [] := by
  cases l <;> simp

theorem argv_facts {m : State} {argv : List Bytes} (h : MainArgv m argv) :
    ∃ argp : List (BitVec 64), argp.length = argv.length ∧
    (m.regs.read 1).toNat + 8 * (argv.length + 1) ≤ 2 ^ 48 ∧
    (∀ j < 8 * (argv.length + 1), IsReadable m.mem (m.regs.read 1 + BitVec.ofNat 64 j)) ∧
    ∀ (j : Nat) (h : j < argp.length),
      readLe m.mem (m.regs.read 1 + BitVec.ofNat 64 (8 * j)) 8 = (argp[j]'h).toNat ∧
      CStrAt m.mem (argp[j]'h) ((argv.getD j []).takeWhile (· ≠ 0#8)) ∧
      (argp[j]'h).toNat + ((argv.getD j []).takeWhile (· ≠ 0#8)).length + 1 ≤ 2 ^ 48 := by
  obtain ⟨argp, hl, _, _, hb, hr, hj⟩ := h
  exact ⟨argp, hl, hb, hr, fun j h => ⟨(hj j h).1, (hj j h).2.1, (hj j h).2.2.2⟩⟩

theorem cstr_length (b : Bytes) : (cstr b).length = (b.takeWhile (· ≠ 0#8)).length + 1 := by
  unfold cstr; rw [List.length_append]; rfl

section
variable {i : ProcessInputs} {s₀ m t : State} {env : HeapEnv}

theorem argvMem_sub {a : BitVec 64} (h : ArgvMem (pOf m i.argv.tail) a) :
    MainArgvMem m i.argv a := by
  have tl : i.argv.tail.length = i.argv.length - 1 := List.length_tail
  rcases h with h | ⟨j, hj, h⟩
  · left
    unfold InRange at h ⊢
    simp only [pOf] at h
    omega
  · right
    simp only [pOf, argpOf, List.length_map, List.length_range] at hj
    refine ⟨j + 1, by omega, ?_⟩
    simp only [pOf, argpOf, List.getElem_map, List.getElem_range] at h
    rw [cstr_length, getD_tail] at h
    exact h

theorem argvAt_t (hme : MainEntry_v2 (ctPub i) s₀ m) (L : Lay env i.argv m) (F : Fr m t) :
    ArgvAt t (pOf m i.argv.tail) ∧
    (pOf m i.argv.tail).argv.toNat + 8 * ((pOf m i.argv.tail).args.length + 1) ≤ 2 ^ 48 ∧
    (∀ (j : Nat) (h : j < (pOf m i.argv.tail).argp.length),
      ((pOf m i.argv.tail).argp[j]'h).toNat +
        (cstr ((pOf m i.argv.tail).args.getD j [])).length ≤ 2 ^ 48) := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, harg, -, -, -, -, -, -, -, -, -, hbig, -, -⟩ := hme
  replace harg : MainArgv m i.argv := harg
  obtain ⟨argp, hl, hb, hr, hj⟩ := argv_facts harg
  have tl : i.argv.tail.length = i.argv.length - 1 := List.length_tail
  have wk : ∀ j, j + 1 < i.argv.length →
      readLe t.mem (m.regs.read 1 + BitVec.ofNat 64 (8 * (j + 1))) 8 =
        readLe m.mem (m.regs.read 1 + BitVec.ofNat 64 (8 * (j + 1))) 8 := by
    intro j hj1
    apply readLe_congr
    intro q hq
    apply F.keep hbig
    apply L.nA
    left
    unfold InRange
    rw [toNat_add (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)]
    omega
  have sk : ∀ j (h : j + 1 < argp.length) q,
      q < ((i.argv.getD (j + 1) []).takeWhile (· ≠ 0#8)).length + 1 →
      t.mem.read8 (argp[j + 1] + BitVec.ofNat 64 q) = m.mem.read8 (argp[j + 1] + BitVec.ofNat 64 q) := by
    intro j h q hq
    apply F.keep hbig
    apply L.nA
    right
    refine ⟨j + 1, by omega, ?_⟩
    rw [(hj (j + 1) h).1]
    have e : BitVec.ofNat 64 (argp[j + 1]).toNat = argp[j + 1] := by simp
    rw [e]
    have := (hj (j + 1) h).2.2
    unfold InRange
    rw [toNat_add (by omega)]
    omega
  have ev : ∀ j (h1 : j + 1 < argp.length),
      BitVec.ofNat 64 (readLe m.mem (m.regs.read 1 + BitVec.ofNat 64 (8 * (j + 1))) 8) =
        argp[j + 1] := by
    intro j h1
    rw [(hj (j + 1) h1).1]; simp
  refine ⟨⟨by simp [pOf, argpOf], fun j h => ?_, ?_⟩, ?_, ?_⟩
  · simp only [pOf, argpOf, List.length_map, List.length_range] at h
    have h1 : j + 1 < argp.length := by omega
    refine ⟨?_, ?_⟩
    · simp only [pOf, argpOf, List.getElem_map, List.getElem_range]
      rw [wk j (by omega), ev j h1, (hj (j + 1) h1).1]
    · simp only [pOf, argpOf, List.getElem_map, List.getElem_range]
      rw [ev j h1, getD_tail, cstr_length, readBytes_congr (sk j h1)]
      exact (hj (j + 1) h1).2.1.2.2.1
  · rintro a (ha | ⟨j, h, ha⟩)
    · apply isReadable_of (F.perm a) (F.vm a)
      simp only [pOf] at ha
      rw [eq_add_sub ha.1]
      apply hr
      unfold InRange at ha
      omega
    · apply isReadable_of (F.perm a) (F.vm a)
      simp only [pOf, argpOf, List.length_map, List.length_range] at h
      have h1 : j + 1 < argp.length := by omega
      simp only [pOf, argpOf, List.getElem_map, List.getElem_range] at ha
      rw [ev j h1, cstr_length, getD_tail] at ha
      unfold InRange at ha
      rw [eq_add_sub ha.1]
      exact (hj (j + 1) h1).2.1.2.2.2 _ (by omega)
  · simp only [pOf]; omega
  · intro j h
    simp only [pOf, argpOf, List.length_map, List.length_range] at h
    have h1 : j + 1 < argp.length := by omega
    simp only [pOf, argpOf, List.getElem_map, List.getElem_range]
    rw [ev j h1, getD_tail, cstr_length]
    have := (hj (j + 1) h1).2.2
    omega

end

/-! ## The exit path's view, the regions, the whole `DrvMem` -/

theorem ex_in {a base : BitVec 64} {len : Nat} (o n : Nat) (hR : ∀ x, InRange base len x → ExitStatics x)
    (ha : a.toNat = base.toNat + o) (h : o + n ≤ len) (hb : base.toNat + len < 2 ^ 64) :
    ∀ j < n, ExitStatics (a + BitVec.ofNat 64 j) := by
  intro j hj
  apply hR
  unfold InRange
  rw [toNat_add (by omega), ha]
  omega

section
variable {i : ProcessInputs} {s₀ m t : State} {env : HeapEnv}

theorem exitView_t (hme : MainEntry_v2 (ctPub i) s₀ m) (L : Lay env i.argv m) (F : Fr m t) :
    ExitView t := by
  obtain ⟨_, _, _, -, -, -, hev, -, -, -, -, -, -, -, -, -, -, -, -, -, hbig, -, -⟩ := hme
  obtain ⟨hrd, hlk, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hev
  have rk : ∀ (a : BitVec 64) n, (∀ j < n, ExitStatics (a + BitVec.ofNat 64 j)) →
      readLe t.mem a n = readLe m.mem a n :=
    fun a n h => readLe_congr fun j hj => F.keep hbig _ (L.nX _ (h j hj))
  have fi : ∀ x, InRange finiBoundsAddr 16 x → ExitStatics x := fun x h => Or.inl h
  have oh : ∀ x, InRange oflHeadAddr 8 x → ExitStatics x := fun x h => Or.inr (Or.inl h)
  have ol : ∀ x, InRange oflLockAddr 4 x → ExitStatics x := fun x h => Or.inr (Or.inr (Or.inl h))
  have si : ∀ x, InRange stdinUsedAddr 8 x → ExitStatics x :=
    fun x h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  have so : ∀ x, InRange stdoutUsedAddr 8 x → ExitStatics x :=
    fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have se : ∀ x, InRange stderrUsedAddr 8 x → ExitStatics x :=
    fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have sf : ∀ x, InRange stderrFileAddr 0xe8 x → ExitStatics x :=
    fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  refine ⟨fun a h => isReadable_of (F.perm a) (F.vm a) (hrd a h),
    fun a h => isRw_of (F.perm a) (F.vm a) (hlk a h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rk _ 8 (ex_in 0 8 fi rfl (by decide) (by decide)),
      rk _ 8 (ex_in 8 8 fi rfl (by decide) (by decide))]; exact e1
  · rw [rk _ 8 (ex_in 0 8 oh rfl (by decide) (by decide))]; exact e2
  · rw [rk _ 4 (ex_in 0 4 ol rfl (by decide) (by decide))]; exact e3
  · rw [F.keep hbig _ (L.nL _ ⟨by decide, by decide⟩)]; exact e4
  · rw [rk _ 8 (ex_in 0 8 si rfl (by decide) (by decide))]; exact e5
  · rw [rk _ 8 (ex_in 0 8 so rfl (by decide) (by decide))]; exact e6
  · rw [rk _ 8 (ex_in 0 8 se rfl (by decide) (by decide))]; exact e7
  · rw [rk _ 4 (ex_in 0x8c 4 sf rfl (by decide) (by decide))]; exact e8
  · rw [rk _ 8 (ex_in 0x8 8 sf rfl (by decide) (by decide)),
      rk _ 8 (ex_in 0x10 8 sf rfl (by decide) (by decide))]; exact e9
  · rw [rk _ 8 (ex_in 0x28 8 sf rfl (by decide) (by decide)),
      rk _ 8 (ex_in 0x38 8 sf rfl (by decide) (by decide))]; exact e10

theorem frame_sub {l : List Bytes} (hbig : driverStackNeed ≤ m.sp.toNat) {a : BitVec 64}
    (h : MainFrame (pOf m l) a ∨ DrvScratch (pOf m l) a) : MainStack m a := by
  have e1 := sub_toNat (x := m.sp) (n := 0x100) (by unfold driverStackNeed at hbig; omega)
  have e2 := sub_toNat (x := m.sp) (n := driverStackNeed) hbig
  have e3 : (0x100#64 : BitVec 64) = BitVec.ofNat 64 0x100 := rfl
  unfold MainStack stackBelow
  rw [e2]
  rcases h with h | h
  · unfold MainFrame InRange mainFrameSize at h
    simp only [pOf] at h
    rw [e3, e1] at h
    unfold driverStackNeed at *; omega
  · unfold DrvScratch stackBelow at h
    simp only [pOf] at h
    rw [e3, e1, e2] at h
    unfold driverStackNeed at *; omega

theorem drvMem_t {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (pre : ctPre i) (hme : MainEntry_v2 (ctPub i) s₀ m) (hph : m.physMemAvail = i.init.physMemAvail)
    (L : Lay env i.argv m) (F : Fr m t) :
    DrvMem HInv EInv env (pOf m i.argv.tail) t := by
  have hme' := hme
  obtain ⟨_, _, _, henv, -, -, -, -, hgl, -, -, -, hsi, hso, -, -, -, -, -, hal, hbig, htop, hstk⟩ := hme'
  obtain ⟨g1, g2, g3⟩ := globals_t hme L F
  obtain ⟨hA, hB, hC⟩ := argvAt_t hme L F
  have e1 := sub_toNat (x := m.sp) (n := 0x100) (by unfold driverStackNeed at hbig; omega)
  have e2 := sub_toNat (x := m.sp) (n := driverStackNeed) hbig
  have e3 : (0x100#64 : BitVec 64) = BitVec.ofNat 64 0x100 := rfl
  obtain ⟨ei, i1, i2, i3, i4⟩ := hsi
  obtain ⟨eo, o1, o2, o3⟩ := hso
  refine ⟨F.run, F.sp, heap_t hH pre hme hph L F, err_t hE hme L F, ?_, ?_, hooks_t hme L F,
    ⟨by rw [F.tp]; exact henv.1, fun a h => isRw_of (F.perm a) (F.vm a) (henv.2.1 a h),
      fun a h => by
        rw [F.keep hbig a (L.nI a (Q785.frozen_img a (Or.inr (Or.inr (Or.inl h)))))]
        exact henv.2.2 a h⟩,
    g1, g2, g3, Nat.le_refl 0, fun _ => rfl, fun j h => (Nat.not_lt_zero j h).elim, hA, hB, hC,
    ⟨ei, by rw [F.fds]; exact i1, i2, i3, i4⟩, ⟨eo, by rw [F.fds]; exact o1, o2, o3⟩, ?_, ?_, ?_,
    exitView_t hme L F, ?_, ?_, ?_⟩
  · simp [DrvBlocks, DrvArgs.ctxs, DrvArgs.tableBlock, pOf]
  · intro x hx; simp [DrvArgs.ctxs, pOf] at hx
  · intro a h
    have hs := frame_sub hbig h
    exact ⟨L.own a (Or.inl hs), isRw_of (F.perm a) (F.vm a) (hstk.2.2 a hs).1⟩
  · intro a h
    exact L.own a (Or.inr (argvMem_sub h))
  · intro a h1 h2
    exact L.dj a (frame_sub hbig h1) (argvMem_sub h2)
  · show (m.sp - 0x100#64).toNat % 16 = 0
    rw [e3, e1]; omega
  · show (m.sp - BitVec.ofNat 64 driverStackNeed).toNat + drvStackNeed ≤ (m.sp - 0x100#64).toNat
    rw [e2, e3, e1]; unfold drvStackNeed driverStackNeed at *; omega
  · show (m.sp - 0x100#64).toNat + mainFrameSize ≤ 2 ^ 48
    rw [e3, e1]; unfold mainFrameSize driverStackNeed at *; omega

end

/-! ## `argc` -/

theorem argc_lt {i : ProcessInputs} (pre : ctPre i) : i.argv.length < 2 ^ 31 := by
  have hb := Q770.bnds i pre
  obtain ⟨_, _, _, _, _, hst⟩ := pre
  have hs := hb.size
  unfold stackImageBound at hst
  rw [Q770.sum9, Q770.strLen_append, List.length_append] at hst
  unfold driverStackNeed at hst
  omega

/-! ## The first loop head, or the epilogue -/

section
variable {i : ProcessInputs} {s₁ m₁ m₂ t₁ t₂ : State}

theorem final {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI} {CInv : Q766.CI}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (HEnd : ∀ env p s₁ s₂, Q766.EnvLibc env → Q766.AtEnd HInv EInv env p s₁ s₂ →
      Q766.Good (kernelProgram k) s₁ s₂)
    (HLoop : ∀ env p a b, Q766.EnvLibc env → Q766.AtLoop HInv EInv CInv i.argv.tail env p a b →
      Q766.Good (kernelProgram k) a b)
    (pre : ctPre i) (hme : MainEntry_v2 (ctPub i) s₁ m₁)
    (hph : m₁.physMemAvail = i.init.physMemAvail)
    (lowm : LowEq Secrets.none m₁ m₂) (lowt : LowEq Secrets.none t₁ t₂)
    (a₁ : Q773.AfterPrologue m₁ t₁) (a₂ : Q773.AfterPrologue m₂ t₂)
    (hv : verdicts i.argv.tail t₁.os.fs.stdin = verdicts i.argv.tail t₂.os.fs.stdin) :
    Q766.Good (kernelProgram k) t₁ t₂ := by
  have hme' := hme
  obtain ⟨_, _, hx30, -, -, -, -, -, -, hx0, -, hlay, -, -, -, -, -, -, -, -, -, -, -⟩ := hme'
  obtain ⟨env, L⟩ := lay_of hlay
  have F₁ := fr_of (lowEq_refl m₁) a₁
  have F₂ := fr_of lowm a₂
  have M₁ := drvMem_t hH hE pre hme hph L F₁
  have M₂ := drvMem_t hH hE pre hme hph L F₂
  have elibc : Q766.EnvLibc env := fun a h hl => env.others_offImage a h (libc_img a hl)
  have hlt := argc_lt pre
  have hne : i.argv ≠ [] := pre.2.2.1
  have tl : i.argv.tail.length = i.argv.length - 1 := List.length_tail
  have hpos : 0 < i.argv.length := List.length_pos_iff.2 hne
  have r0 : m₂.regs.read 0 = m₁.regs.read 0 := (lowm.1 0 id).symm
  have r1 : m₂.regs.read 1 = m₁.regs.read 1 := (lowm.1 1 id).symm
  have r30 : m₂.regs.read 30 = m₁.regs.read 30 := (lowm.1 30 id).symm
  have x0n : (m₁.regs.read 0).toNat % 2 ^ 32 = i.argv.length := by
    rw [hx0]
    show (BitVec.ofNat 64 i.argv.length).toNat % 2 ^ 32 = i.argv.length
    rw [BitVec.toNat_ofNat]
    omega
  have ret : ∀ {m t : State}, Q773.AfterPrologue m t → Fr m₁ t → m.regs.read 30 = m₁.regs.read 30 →
      Q766.SavedRet (pOf m₁ i.argv.tail) t := by
    intro m t a F r
    obtain ⟨_, _, _, _, _, _, _, _, _, _, a11, _⟩ := a
    show readLe t.mem ((m₁.sp - 0x100#64) + 0xa8#64) 8 = mainRet.toNat
    rw [← F.sp, a11, r, hx30]
  by_cases hc : Q773.ArgcLt2 (m₁.regs.read 0)
  · obtain ⟨_, _, d₁, _, _, _, i₁, _, _, _, _, e₁, _⟩ := id a₁
    obtain ⟨_, _, _, _, _, _, i₂, _, _, _, _, _, _⟩ := id a₂
    refine HEnd env _ t₁ t₂ elibc ⟨(e₁ hc).1, M₁, M₂, d₁, i₁, i₂, lowEq_of_none lowt,
      ret a₁ F₁ rfl, ret a₂ F₂ r30⟩
  · have dat : ∀ {m t : State}, Q773.AfterPrologue m t → Fr m₁ t →
        m.regs.read 0 = m₁.regs.read 0 → m.regs.read 1 = m₁.regs.read 1 →
        DrvMem HInv EInv env (pOf m₁ i.argv.tail) t →
        t.pc = loopHead ∧ DrvAt HInv EInv env (pOf m₁ i.argv.tail) t := by
      intro m t a F q0 q1 M
      obtain ⟨_, _, d, _, _, _, _, _, _, _, _, _, e⟩ := a
      rw [q0] at e
      obtain ⟨p1, p20, p21, p22, p24, p25, p26, p29, p78⟩ := e hc
      refine ⟨p1, M, d, p20, p21, p22, p24, by rw [p25, q1]; rfl, p26,
        by rw [p29, F.sp]; rfl, ?_, Nat.le_refl 1, ?_⟩
      · show readLe t.mem ((m₁.sp - 0x100#64) + 0x78#64) 8 = i.argv.tail.length + 1
        rw [← F.sp, p78, x0n]
        omega
      · show 1 ≤ i.argv.tail.length
        unfold Q773.ArgcLt2 at hc
        rw [x0n] at hc
        omega
    obtain ⟨pc₁, at₁⟩ := dat a₁ F₁ rfl rfl M₁
    obtain ⟨_, at₂⟩ := dat a₂ F₂ r0 r1 M₂
    obtain ⟨_, _, _, _, _, _, i₁, _⟩ := id a₁
    obtain ⟨_, _, _, _, _, _, i₂, _⟩ := id a₂
    refine HLoop env _ t₁ t₂ elibc ⟨pc₁, at₁, at₂, i₁, i₂, lowEq_of_none lowt,
      ret a₁ F₁ rfl, ret a₂ F₂ r30, rfl,
      ⟨⟨[], 0⟩, ⟨[], 0⟩, ⟨rfl, rfl, fun x hx => by simp at hx⟩, ⟨rfl, rfl, fun x hx => by simp at hx⟩,
        hv⟩, ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, rfl, Or.inl rfl⟩,
      ⟨0, Nat.le_refl 0, Nat.le_refl _⟩, Nat.zero_le _⟩

end

/-! ## The loaded images -/

theorem stdin_loaded {i : ProcessInputs} {s : State} (l : scriptImg.loadState i = .ok s) :
    s.os.fs.stdin = i.stdin := by
  have := Q770.loadState_stdin scriptImg i i.stdin
  have e0 : ({ i with stdin := i.stdin } : ProcessInputs) = i := rfl
  rw [e0, l] at this
  exact congrArg (fun s : State => s.os.fs.stdin) (Except.ok.inj this)

theorem start_facts {i₁ i₂ : ProcessInputs} {s₁ s₂ : State} (pre₁ : ctPre i₁) (pre₂ : ctPre i₂)
    (hp : ctPub i₁ = ctPub i₂)
    (l₁ : scriptImg.loadState i₁ = .ok s₁) (l₂ : scriptImg.loadState i₂ = .ok s₂) :
    LowEq Secrets.none s₁ s₂ ∧ ImageLoaded s₁ ∧ ImageLoaded s₂ ∧ s₁.pc = startAddr ∧
      s₂.pc = startAddr ∧ s₁.status = .Running ∧ s₂.status = .Running ∧
      s₁.physMemAvail = i₁.init.physMemAvail := by
  have e₁ := Q770.loadState_eq i₁ s₁ pre₁ l₁
  have e₂ := Q770.loadState_eq i₂ s₂ pre₂ l₂
  have hpub : ctPub i₂ = ctPub i₁ := hp.symm
  have ei : i₂ = { i₁ with stdin := i₂.stdin } := by
    have a := congrArg CtPub.argv hpub
    have b := congrArg CtPub.envp hpub
    have c := congrArg CtPub.execfn hpub
    have d := congrArg CtPub.files hpub
    have e := congrArg CtPub.dirs hpub
    have f := congrArg CtPub.init hpub
    obtain ⟨_, _, _, _, _, _, _⟩ := i₁
    obtain ⟨_, _, _, _, _, _, _⟩ := i₂
    simp only [ctPub] at a b c d e f
    subst a b c d e f
    rfl
  have hlen : i₂.stdin.length = i₁.stdin.length := congrArg CtPub.stdinLen hpub
  have es : s₂ = Q770.setOs (Q770.setStdin i₂.stdin s₁.os) s₁ := by
    have := Q770.loadState_stdin scriptImg i₁ i₂.stdin
    rw [← ei, l₁, l₂] at this
    exact Except.ok.inj this
  have pcE : scriptImg.entry = startAddr := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [es]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show s₁.os.fs.stdin.length = i₂.stdin.length
    rw [stdin_loaded l₁, hlen]
  · rw [e₁]; exact Q770.imageLoaded_loaded (Q770.bnds i₁ pre₁)
  · rw [e₂]; exact Q770.imageLoaded_loaded (Q770.bnds i₂ pre₂)
  · rw [e₁]; exact pcE
  · rw [e₂]; exact pcE
  · rw [e₁]; rfl
  · rw [e₂]; rfl
  · rw [e₁]; rfl

theorem pentry {p : CtPub} {s₀ m : State} (me : MainEntry_v2 p s₀ m) (mi : ImageLoaded m) :
    Q773.PEntry m := by
  obtain ⟨h1, h2, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, hbig, htop, hstk⟩ := me
  refine ⟨h1, h2, mi, hal, by unfold driverStackNeed at hbig; omega, htop, fun a ha => ?_⟩
  have hs := chg_stack hbig ha
  exact ⟨(hstk.2.2 a hs).1, fun hg => (hstk.2.2 a hs).2 (Q785.got_img a hg)⟩

/-! ## From `main` -/

theorem after_main {k : State → State} {HInv : Q766.HI} {EInv : Q766.EI} {CInv : Q766.CI}
    {i₁ i₂ : ProcessInputs} {s₁ s₂ m₁ m₂ : State}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (HEnd : ∀ env p s₁ s₂, Q766.EnvLibc env → Q766.AtEnd HInv EInv env p s₁ s₂ →
      Q766.Good (kernelProgram k) s₁ s₂)
    (HLoop : ∀ env p a b, Q766.EnvLibc env → Q766.AtLoop HInv EInv CInv i₁.argv.tail env p a b →
      Q766.Good (kernelProgram k) a b)
    (pre : ctPre i₁) (hp : ctPub i₁ = ctPub i₂)
    (sd₁ : s₁.os.fs.stdin = i₁.stdin) (sd₂ : s₂.os.fs.stdin = i₂.stdin)
    (ph : s₁.physMemAvail = i₁.init.physMemAvail)
    (me₁ : MainEntry_v2 (ctPub i₁) s₁ m₁) (me₂ : MainEntry_v2 (ctPub i₁) s₂ m₂)
    (mi₁ : ImageLoaded m₁) (mi₂ : ImageLoaded m₂) (lowm : LowEq Secrets.none m₁ m₂) :
    Q766.Good (kernelProgram k) m₁ m₂ := by
  obtain ⟨t₁, t₂, u₁, u₂, q₁, q₂, eqv, lowt, a₁, a₂⟩ :=
    Q773.PartP.prologue k m₁ m₂ (pentry me₁ mi₁) (pentry me₂ mi₂) lowm
  refine Q766.good_of_segment (stop₁ := Q773.PStop) (stop₂ := Q773.PStop)
    (fun s h => Or.inr h) (fun s h => Or.inr h)
    (Q770.reaches_of_runTo k q₁ []) (Q770.reaches_of_runTo k q₂ []) ?_
  intro v₁ v₂ w₁ w₂ x₁ x₂
  obtain ⟨e₁, f₁⟩ := Q770.runTo_det k q₁ x₁
  obtain ⟨e₂, f₂⟩ := Q770.runTo_det k q₂ x₂
  subst e₁ e₂ f₁ f₂
  refine ⟨eqv, final hH hE HEnd HLoop pre me₁ ?_ lowm lowt a₁ a₂ ?_⟩
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := me₁
    rw [h16, ph]
  · obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := me₁
    obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, g14, -⟩ := me₂
    obtain ⟨_, _, _, _, o₁, _⟩ := a₁
    obtain ⟨_, _, _, _, o₂, _⟩ := a₂
    rw [o₁, o₂, h14, g14, sd₁, sd₂]
    have ev := congrArg CtPub.verdicts hp
    have ea := congrArg CtPub.argv hp
    simp only [ctPub] at ev ea
    rw [ev, ea]

/-! ## Part S -/

theorem hStart (k : State → State) (hk : KernelOk k) (HInv : Q766.HI) (EInv : Q766.EI)
    (CInv : Q766.CI)
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hS : StartOk_v2 (kernelProgram k))
    (HEnd : ∀ env p s₁ s₂, Q766.EnvLibc env → Q766.AtEnd HInv EInv env p s₁ s₂ →
      Q766.Good (kernelProgram k) s₁ s₂) :
    ∀ i₁ i₂ s₁ s₂, ctPre i₁ → ctPre i₂ → ctPub i₁ = ctPub i₂ →
      scriptImg.loadState i₁ = .ok s₁ → scriptImg.loadState i₂ = .ok s₂ →
      (∀ env p a b, Q766.EnvLibc env → Q766.AtLoop HInv EInv CInv i₁.argv.tail env p a b →
        Q766.Good (kernelProgram k) a b) →
      Q766.Good (kernelProgram k) s₁ s₂ := by
  intro i₁ i₂ s₁ s₂ pre₁ pre₂ hp l₁ l₂ HLoop
  obtain ⟨low, im₁, im₂, pc₁, pc₂, st₁, st₂, ph₁⟩ := start_facts pre₁ pre₂ hp l₁ l₂
  have nstop : ∀ s : State, s.pc = startAddr → s.status = .Running → ¬ MainStop s s := by
    intro s hpc hst h
    rcases h with ⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩
    · rw [hpc] at h; exact absurd h (by decide)
    · rw [hst] at h; cases h
    · rw [hst] at h; cases h
  have pre₁' : StartPre (ctPub i₁) s₁ := ⟨i₁, rfl, pre₁, l₁⟩
  have pre₂' : StartPre (ctPub i₁) s₂ := ⟨i₂, hp.symm, pre₂, l₂⟩
  obtain ⟨r₁, H⟩ := hS (ctPub i₁) s₁ s₂ pc₁ st₁ im₁ im₂ (nstop s₁ pc₁ st₁) (nstop s₂ pc₂ st₂)
    pre₁' pre₂' low
  have r₂ := (hS (ctPub i₁) s₂ s₂ pc₂ st₂ im₂ im₂ (nstop s₂ pc₂ st₂) (nstop s₂ pc₂ st₂)
    pre₂' pre₂' (lowEq_refl s₂)).1
  refine Q766.good_of_segment (stop₁ := MainStop s₁) (stop₂ := MainStop s₂)
    (fun s h => Or.inr h) (fun s h => Or.inr h) r₁ r₂ ?_
  intro m₁ m₂ tr₁ tr₂ run₁ run₂
  obtain ⟨heq, mi₁, mi₂, _, lowm, me₁, me₂⟩ := H m₁ m₂ tr₁ tr₂ run₁ run₂
  exact ⟨heq, after_main hH hE HEnd HLoop pre₁ hp (stdin_loaded l₁) (stdin_loaded l₂) ph₁
    me₁ me₂ mi₁ mi₂ lowm⟩

end Q773.PartS

end
end

section
section
/-! The goal `ChachaPolyCt.scriptElf_constantTime` from the milestone stubs (q773). -/

open Arm64 Arm64.Process ChachaPolyCt

namespace Q773

theorem goal_final : Goal := by
  refine ⟨exists_kernelOk, fun k hk => ?_, Q766.nonVacuity⟩
  obtain ⟨HInv, hH⟩ := exists_heapOk_v2 k hk
  obtain ⟨EInv, hE⟩ := exists_errOk_of_heapOk_v2 k hk HInv hH
  have hO := osslOk_of_heapOk_v2 k hk HInv hH
  obtain ⟨CInv, hC⟩ := exists_ctxOk_of_heapOk_errOk_v2 k hk HInv EInv hH hE
  have hD := drvOk_of_families_v3 k hk HInv EInv CInv hH hE hO hC
  obtain ⟨hS, hX⟩ := startOk_and_exitOk_v2 k hk
  have HEnd := PartE.hEnd k hk HInv EInv hH hX
  exact Q766.constantTime_of k HInv EInv CInv hD
    (PartS.hStart k hk HInv EInv CInv hH hE hS HEnd) HEnd

end Q773

end
end

section
section
open ChachaPolyCt

theorem ChachaPolyCt.scriptElf_constantTime_dev : Goal := Q773.goal_final

end
end

section
open ChachaPolyCt
open ChachaPolyCt

theorem solution :
    Goal := by
  apply ChachaPolyCt.scriptElf_constantTime_dev <;> assumption

end
