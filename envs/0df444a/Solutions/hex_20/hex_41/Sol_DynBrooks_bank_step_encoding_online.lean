-- Prove2me | solution 1 for DynBrooks.bank_step_encoding_online
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:26:48.187636+00:00
-- url     : https://prove2.me/submissions/de012bac-2fee-4710-aa98-d59b7c346f3d

import Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding

open DynBrooks DynApproxIdx.Main

private def First {α : Type*} (p : α → Prop) (s : ℕ → α) (n : ℕ) : Prop :=
  p (s n) ∧ ∀ i < n, ¬p (s i)

open Classical in
private noncomputable def firstResult {α : Type*} (p : α → Prop) (s : ℕ → α) : Option α :=
  if h : ∃ t, p (s t) then some (s (Nat.find h)) else none

private theorem firstResult_some {α : Type*} {p : α → Prop} {s : ℕ → α} {x : α} :
    firstResult p s = some x ↔ ∃ n, First p s n ∧ s n = x := by
  classical
  unfold firstResult
  split
  next h =>
    constructor
    · intro he
      exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ hl => Nat.find_min h hl⟩,Option.some.inj he⟩
    · rintro ⟨n,⟨hn,prior⟩,rfl⟩
      have eq : Nat.find h = n :=
        le_antisymm (Nat.find_min' h hn) (le_of_not_gt (fun less => prior _ less (Nat.find_spec h)))
      rw [eq]
  next h =>
    constructor
    · simp
    · rintro ⟨n,⟨hn,_⟩,_⟩
      exact (h ⟨n,hn⟩).elim

private theorem physical_first {P : Program} {w} {ω : ℕ → BitVec w} {s q : Config w} :
    complete P ω s = some q ↔ ∃ n, First (IsCompleted P) (run P ω s) n ∧ run P ω s n = q :=
  firstResult_some

private theorem bank_first {L : BankProgram} {w} {ω : ℕ → BitVec w} {s q : BankConfig w} :
    bankComplete L ω s = some q ↔
      ∃ n, First (BankCompleted L) (bankRun L ω s) n ∧ bankRun L ω s n = q :=
  firstResult_some

private theorem elapsed {P : Program} {w} {ω : ℕ → BitVec w} {s : Config w} {n}
    (h : First (IsCompleted P) (run P ω s) n) : time P ω s = (n : ℕ∞) := by
  apply le_antisymm
  · exact iInf_le_of_le n (iInf_le_of_le h.1 le_rfl)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact_mod_cast (show n ≤ t from le_of_not_gt (fun hlt => h.2 t hlt ht))

private theorem run_add' {P : Program} {w} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b) = run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem bank_succ {L : BankProgram} {w} {ω : ℕ → BitVec w} (s : BankConfig w) (t : ℕ) :
    bankRun L ω s (t+1) = bankStep L ω (bankRun L ω s t) := Function.iterate_succ_apply' _ _ _

private theorem bank_tail {L : BankProgram} {w} {ω : ℕ → BitVec w} (s : BankConfig w) (t : ℕ) :
    bankRun L ω s (t+1) = bankRun L ω (bankStep L ω s) t := Function.iterate_succ_apply _ _ _

private theorem leReal_mono {n : ℕ∞} {a b : ℝ} (h : LeReal n a) (hle : a ≤ b) : LeReal n b := by
  obtain ⟨m,hm,ha⟩ := h
  exact ⟨m,hm,ha.trans hle⟩

private theorem reflected {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ}
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w) (n : ℕ) :
    ∀ {b s}, B.rel b s → First (IsCompleted P) (run P ω s) n →
      ∃ r, First (BankCompleted L) (bankRun L ω b) r ∧
        B.rel (bankRun L ω b r) (run P ω s n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b s hr first
    by_cases stopped : BankCompleted L b
    · have hdone : IsCompleted P (run P ω s 0) := (B.completed hr).2 stopped
      have hn : n = 0 := by
        by_contra hn
        exact first.2 0 (by omega) hdone
      subst n
      exact ⟨0,⟨stopped,fun i hi => (Nat.not_lt_zero i hi).elim⟩,hr⟩
    obtain (⟨stall,_⟩|⟨t,tpos,hr',early,_⟩) := B.advance ω hr stopped
    · exact (stall n first.1).elim
    have le : t ≤ n := le_of_not_gt (fun hlt => early n hlt first.1)
    let m := n-t
    have add : t+m = n := by dsimp [m]; omega
    have hm : First (IsCompleted P) (run P ω (run P ω s t)) m := by
      refine ⟨by rw [← run_add',add]; exact first.1,?_⟩
      intro i hi
      rw [← run_add']
      exact first.2 _ (by omega)
    obtain ⟨r,hfirst,hrEnd⟩ := ih m (by omega) hr' hm
    refine ⟨r+1,⟨?_,?_⟩,?_⟩
    · rw [bank_tail]
      exact hfirst.1
    · intro i hi
      cases i with
      | zero => exact stopped
      | succ i =>
        rw [bank_tail]
        exact hfirst.2 i (by omega)
    · rw [bank_tail,←add,run_add']
      exact hrEnd

/-- Simulate all bank ticks up to a specified boundary. The prefix invariants
retain the first physical read and the cost of every physical intermediate state. -/
private theorem follow {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w) {b s} (hr : B.rel b s)
    (h : ℕ) (S : ℝ) (r : ℕ)
    (active : ∀ a < r, ¬ BankCompleted L (bankRun L ω b a))
    (bounds : ∀ a ≤ r, let z := (bankRun L ω b a).cells.support.card
      bankFits E w z ∧ Nat.clog 2 (z+2) ≤ h ∧ (z : ℝ) ≤ S) :
    ∃ n, B.rel (bankRun L ω b r) (run P ω s n) ∧
      (∀ a < n, ¬ IsCompleted P (run P ω s a)) ∧
      (n : ℝ) ≤ C*((h:ℝ)+1)^2 * r ∧
      ∀ a ≤ n, LeReal (usedCells (run P ω s a)) (C*(1+S)) := by
  induction r with
  | zero =>
    refine ⟨0,hr,fun a ha => (Nat.not_lt_zero a ha).elim,by simp,?_⟩
    intro a ha
    have : a = 0 := by omega
    subst a
    apply leReal_mono (B.boundarySpace hr)
    gcongr
    exact (bounds 0 le_rfl).2.2
  | succ r ih =>
    obtain ⟨n,here,inside,clock,space⟩ := ih (fun a ha => active a (by omega))
      (fun a ha => bounds a (by omega))
    let v := bankRun L ω b r
    let v' := bankStep L ω v
    let x := v.cells.support.card
    let y := v'.cells.support.card
    have bx : bankFits E w x ∧ Nat.clog 2 (x+2) ≤ h ∧ (x : ℝ) ≤ S := bounds r (by omega)
    have by' : bankFits E w y ∧ Nat.clog 2 (y+2) ≤ h ∧ (y : ℝ) ≤ S := by
      simpa only [bank_succ] using bounds (r+1) le_rfl
    have cap : bankFits E w x ∧ bankFits E w y := ⟨bx.1,by'.1⟩
    obtain (⟨_,reject⟩|⟨t,_,hr',middle,charge⟩) := B.advance ω here (active r (by omega))
    · exact (reject cap).elim
    have maxh : Nat.clog 2 (max x y+2) ≤ h := by
      rcases le_total x y with hxy|hyx
      · simpa only [max_eq_right hxy] using by'.2.1
      · simpa only [max_eq_left hyx] using bx.2.1
    have maxS : ((max x y : ℕ) : ℝ) ≤ S := by
      rw [Nat.cast_max]
      exact max_le bx.2.2 by'.2.2
    obtain ⟨ltime,lspace⟩ := charge cap
    have tcost : (t : ℝ) ≤ C*((h:ℝ)+1)^2 := by
      refine ltime.trans ?_
      gcongr
    refine ⟨n+t,?_,?_,?_,?_⟩
    · rw [bank_succ,run_add']
      exact hr'
    · intro a ha
      by_cases small : a < n
      · exact inside a small
      obtain ⟨u,rfl⟩ : ∃ u, a = n+u := ⟨a-n,by omega⟩
      rw [run_add']
      exact middle u (by omega)
    · rw [Nat.cast_add,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add clock tcost
    · intro a ha
      by_cases small : a ≤ n
      · exact space a small
      obtain ⟨u,rfl⟩ : ∃ u, a = n+u := ⟨a-n,by omega⟩
      rw [run_add']
      refine leReal_mono (lspace u (by omega)) ?_
      gcongr

private theorem bank_to_physical {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w) {b s b'} (hr : B.rel b s)
    (fin : bankComplete L ω b = some b')
    (fits : ∀ n, (∀ a < n, ¬ BankCompleted L (bankRun L ω b a)) →
      bankFits E w (bankRun L ω b n).cells.support.card) :
    ∃ s', complete P ω s = some s' ∧ B.rel b' s' := by
  obtain ⟨r,hfirst,rfl⟩ := bank_first.mp fin
  let sz := fun n => (bankRun L ω b n).cells.support.card
  let M := (Finset.range (r+1)).sup sz
  have bounded (a : ℕ) (ha : a ≤ r) : sz a ≤ M :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  obtain ⟨n,rel,early,_,_⟩ := follow hC B ω hr (Nat.clog 2 (M+2)) M r hfirst.2
    (fun a ha => ⟨fits a (fun i hi => hfirst.2 i (by omega)),
      Nat.clog_mono_right 2 (Nat.add_le_add_right (bounded a ha) _),by exact_mod_cast bounded a ha⟩)
  refine ⟨_,physical_first.mpr ⟨n,⟨(B.completed rel).2 hfirst.1,early⟩,rfl⟩,rel⟩

private theorem physical_to_bank {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ}
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w) {b s s'} (hr : B.rel b s)
    (fin : complete P ω s = some s') :
    ∃ b', bankComplete L ω b = some b' ∧ B.rel b' s' := by
  obtain ⟨n,hfirst,rfl⟩ := physical_first.mp fin
  obtain ⟨r,first,rel⟩ := reflected B ω n hr hfirst
  exact ⟨_,bank_first.mpr ⟨r,first,rfl⟩,rel⟩

@[simp] private theorem bank_from_nil {L : BankProgram} {w} {ω : ℕ → BitVec w}
    (v : Option (BankConfig w)) : bankStateFrom L ω v [] = v := by
  cases v <;> rfl

@[simp] private theorem physical_from_nil {P : Program} {w} {ω : ℕ → BitVec w}
    (v : Option (Config w)) : stateFrom P ω v [] = v := by
  cases v <;> rfl

private theorem bank_from_one {L : BankProgram} {w} {ω : ℕ → BitVec w}
    (v : Option (BankConfig w)) (x : List ℕ) :
    bankStateFrom L ω v [x] = v.bind (fun b => bankComplete L ω (bankFeed b x)) := by
  cases v with
  | none => rfl
  | some b => exact bank_from_nil _

private theorem physical_from_one {P : Program} {w} {ω : ℕ → BitVec w}
    (v : Option (Config w)) (x : List ℕ) :
    stateFrom P ω v [x] = v.bind (fun b => complete P ω (feed b x)) := by
  cases v with
  | none => rfl
  | some b => exact physical_from_nil _

private theorem bank_from_append {L : BankProgram} {w} {ω : ℕ → BitVec w}
    (xs ys : List (List ℕ)) (v : Option (BankConfig w)) :
    bankStateFrom L ω v (xs++ys) = bankStateFrom L ω (bankStateFrom L ω v xs) ys := by
  induction xs generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | none => cases ys <;> rfl
    | some v => exact ih _

private theorem physical_from_append {P : Program} {w} {ω : ℕ → BitVec w}
    (xs ys : List (List ℕ)) (v : Option (Config w)) :
    stateFrom P ω v (xs++ys) = stateFrom P ω (stateFrom P ω v xs) ys := by
  induction xs generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | none => cases ys <;> rfl
    | some v => exact ih _

private theorem bank_end (L : BankProgram) {w} (ω : ℕ → BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (n : ℕ) (hn : n ≤ ops.length) :
    (bankStart L ω inp ops n).bind (bankComplete L ω) =
      bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take n) := by
  cases n with
  | zero =>
    simp [bankStart]
  | succ i =>
    have hi : i < ops.length := by omega
    rw [List.take_succ_eq_append_getElem hi,bank_from_append,bank_from_one]
    simp only [bankStart,List.getElem?_eq_getElem hi]
    cases bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) <;> rfl

private theorem physical_end (P : Program) {w} (ω : ℕ → BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (n : ℕ) (hn : n ≤ ops.length) :
    (opStart P ω inp ops n).bind (complete P ω) = stateAt P ω inp ops n := by
  unfold stateAt
  cases n with
  | zero =>
    simp [opStart]
  | succ i =>
    have hi : i < ops.length := by omega
    rw [List.take_succ_eq_append_getElem hi,physical_from_append,physical_from_one]
    simp only [opStart,stateAt,List.getElem?_eq_getElem hi]
    cases stateFrom P ω (complete P ω (initConfig w inp)) (ops.take i) <;> rfl

private theorem next_bank_start (L : BankProgram) {w} (ω : ℕ → BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (i : ℕ) (hi : i < ops.length) :
    bankStart L ω inp ops (i+1) =
      ((bankStart L ω inp ops i).bind (bankComplete L ω)).map (fun c => bankFeed c ops[i]) := by
  rw [bank_end L ω inp ops i (by omega)]
  simp only [bankStart,List.getElem?_eq_getElem hi]
  cases bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) <;> rfl

private theorem next_physical_start (P : Program) {w} (ω : ℕ → BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) (i : ℕ) (hi : i < ops.length) :
    opStart P ω inp ops (i+1) =
      ((opStart P ω inp ops i).bind (complete P ω)).map (fun c => feed c ops[i]) := by
  rw [physical_end P ω inp ops i (by omega)]
  simp only [opStart,List.getElem?_eq_getElem hi]
  cases stateAt P ω inp ops i <;> rfl

private theorem reflected_start {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ}
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w)
    (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) :
    ∀ {s}, opStart P ω inp ops j = some s → ∃ b, bankStart L ω inp ops j = some b ∧ B.rel b s := by
  induction j with
  | zero =>
    intro s hs
    cases hs
    exact ⟨_,rfl,B.init inp⟩
  | succ i ih =>
    intro s hs
    by_cases hi : i < ops.length
    · rw [next_physical_start P ω inp ops i hi] at hs
      obtain ⟨s',hs',rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨v,hv,hfin⟩ := Option.bind_eq_some_iff.mp hs'
      obtain ⟨b,hb,hr⟩ := ih hv
      obtain ⟨b',hb',rel⟩ := physical_to_bank B ω hr hfin
      refine ⟨_,?_,B.feed rel _⟩
      rw [next_bank_start L ω inp ops i hi,hb]
      simp [hb']
    · rw [opStart,List.getElem?_eq_none (by omega : ops.length ≤ i)] at hs
      cases e : stateAt P ω inp ops i <;> simp [e] at hs

private theorem simulated_start {L : BankProgram} {P : Program} {E w : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (B : BankStepEncoding L P E C w) (ω : ℕ → BitVec w)
    (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ)
    (trace : BankTrace L ω inp ops j (fun _ z => bankFits E w z)) :
    ∀ {b}, bankStart L ω inp ops j = some b → ∃ s, opStart P ω inp ops j = some s ∧ B.rel b s := by
  induction j with
  | zero =>
    intro b hb
    cases hb
    exact ⟨_,rfl,B.init inp⟩
  | succ i ih =>
    intro b hb
    by_cases hi : i < ops.length
    · rw [next_bank_start L ω inp ops i hi] at hb
      obtain ⟨b',hb',rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨v,hv,hfin⟩ := Option.bind_eq_some_iff.mp hb'
      obtain ⟨s,hs,hr⟩ := ih (fun q hq => trace q (by omega)) hv
      obtain ⟨s',hs',rel⟩ := bank_to_physical hC B ω hr hfin (trace i (by omega) v hv)
      refine ⟨_,?_,B.feed rel _⟩
      rw [next_physical_start P ω inp ops i hi,hs]
      simp [hs']
    · rw [bankStart,List.getElem?_eq_none (by omega : ops.length ≤ i)] at hb
      cases e : bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i) <;> simp [e] at hb

theorem solution (L : BankProgram) (P : Program) (E : ℕ) (C : ℝ) (w : ℕ)
    (hC : 0 ≤ C) (machine : BankStepEncoding L P E C w) :
    ∀ (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ),
      (∀ out, opOutput P ω inp ops j = some out → bankOutput L ω inp ops j = some out) ∧
      ∀ (T S : ℝ) (h : ℕ), BankTrace L ω inp ops j (fun _ z => bankFits E w z) →
        BankTrace L ω inp ops j (fun i z => i = j → Nat.clog 2 (z+2) ≤ h) →
        BankWithin L ω inp ops j T S →
        WithinBounds P ω inp ops j (C*((h:ℝ)+1)^2*(1+T)) (C*(1+S)) := by
  intro ω inp ops j
  constructor
  · intro out hout
    unfold opOutput at hout
    cases hs : opStart P ω inp ops j with
    | none => simp [hs] at hout
    | some s =>
      rw [hs] at hout
      obtain ⟨q,hfin,hout⟩ := Option.map_eq_some_iff.mp hout
      obtain ⟨b,hb,rel⟩ := reflected_start machine ω inp ops j hs
      obtain ⟨b',hb',rel'⟩ := physical_to_bank machine ω rel hfin
      simp [bankOutput,hb,hb',← machine.output rel,← machine.output rel',hout]
  · intro T S h cap height within
    obtain ⟨b,r,hb,done,active,rtime,space⟩ := within
    obtain ⟨s,hs,rel⟩ := simulated_start hC machine ω inp ops j cap hb
    obtain ⟨n,rel',early,clock,bound⟩ := follow hC machine ω rel h S r active (by
      intro a ha
      have prior : ∀ i < a, ¬ BankCompleted L (bankRun L ω b i) :=
        fun i hi => active i (by omega)
      exact ⟨cap j le_rfl b hb a prior,height j le_rfl b hb a prior rfl,space a ha⟩)
    have cost := elapsed (show First (IsCompleted P) (run P ω s) n from
      ⟨(machine.completed rel').2 done,early⟩)
    refine ⟨s,hs,⟨n,cost,clock.trans ?_⟩,?_⟩
    · gcongr
      linarith
    · intro a ha
      rw [cost] at ha
      exact bound a (ENat.natCast_le_natCast.mp ha)
