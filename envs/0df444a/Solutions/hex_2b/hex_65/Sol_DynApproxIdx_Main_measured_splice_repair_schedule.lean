-- Prove2me | solution 1 for DynApproxIdx.Main.measured_splice_repair_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:31:00.641895+00:00
-- url     : https://prove2.me/submissions/d6bd89bf-77c6-4db4-a9e8-b28dfc4a22ea

import Definitions.hex_e3.hex_c2.Def_DynApproxIdx_Main_MeasuredCompanionSweep

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.SignatureArena (Bin)

private theorem round_comm {α : Type} (f : α→α) (h : ℕ) (x : α) : rounds f (h+1) x=rounds f h (f x) := by
  induction h with
  | zero=>rfl
  | succ h ih=>exact congrArg f ih

private theorem each_grows {α : Type} (step : ℕ→α→α) (seen : α→Finset ℕ) (always : ∀i s, seen s ⊆ seen (step i s)) (i n : ℕ) (s : α) :
    seen s ⊆ seen (sweep step i n s) := by
  induction n generalizing s i with
  | zero=>exact fun _ h=>h
  | succ n ih=>exact (always i s).trans (ih _ _)

private theorem repeated_grows {α : Type} (step : α→α) (seen : α→Finset ℕ) (grow : ∀s, seen s ⊆ seen (step s)) (h : ℕ) (s : α) :
    seen s ⊆ seen (rounds step h s) := by
  induction h with
  | zero=>exact fun _ h=>h
  | succ h ih=>exact ih.trans (grow _)

private theorem at_visit {α : Type} (step : ℕ→α→α) (seen : α→Finset ℕ) (always : ∀i s,seen s ⊆ seen (step i s))
    (p z i n : ℕ) (s : α) (inside : i ≤ p ∧ p < i+n)
    (action : ∀cur,seen s ⊆ seen cur → z∈seen (step p cur)) : z∈seen (sweep step i n s) := by
  induction n generalizing s i with
  | zero=>omega
  | succ n ih=>
    by_cases first : i=p
    · subst i;exact each_grows step seen always _ n _ (action s (fun _ h=>h))
    · exact ih (i+1) (step i s) (by omega) (fun u hu=>action u ((always i s).trans hu))

private theorem ask_grows (lo p : ℕ) (s : Finset ℕ) : s ⊆ ask lo p s := by unfold ask;split <;> simp
private theorem asked (lo p : ℕ) (s : Finset ℕ) (new : lo ≤ p) : p∈ask lo p s := by simp [ask,new]
private theorem grow_grows (m : ℕ→ℕ) (lo p : ℕ) (s : Finset ℕ) : s ⊆ grow m lo p s := by
  unfold grow;split
  · exact (ask_grows ..).trans (ask_grows ..)
  · exact fun _ h=>h

private theorem down_grows (m : ℕ→ℕ) (lo hi : ℕ) (s : Finset ℕ) : s ⊆ down m lo hi s :=
  each_grows _ id (grow_grows m lo) lo (hi-lo) s

private theorem down_children (m : ℕ→ℕ) (lo hi p : ℕ) (s : Finset ℕ) (active : p∈s) (inside : lo ≤ p ∧ p<hi) (tag : m p≠0) :
    (lo ≤ m (p+5) → m (p+5)∈down m lo hi s) ∧ (lo ≤ m (p+6) → m (p+6)∈down m lo hi s) := by
  constructor
  · intro hn;apply at_visit (grow m lo) id (grow_grows m lo) p _ lo (hi-lo) s ⟨inside.1,by omega⟩
    intro state ge
    have ok : p∈state ∧ m p≠0 := ⟨ge active,tag⟩
    simp only [id_eq,grow,if_pos ok]
    exact (ask_grows lo (m (p+6)) _ ) (asked lo _ state hn)
  · intro hn;apply at_visit (grow m lo) id (grow_grows m lo) p _ lo (hi-lo) s ⟨inside.1,by omega⟩
    intro state ge
    have ok : p∈state ∧ m p≠0 := ⟨ge active,tag⟩
    simp only [id_eq,grow,if_pos ok]
    exact asked lo _ _ hn

private theorem head {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩

private theorem demand_run (B R lo hi : ℕ) (m : ℕ→ℕ) (old : Finset ℕ) (h : ℕ) (t : Bin) (p : ℕ) (s : Finset ℕ)
    (heap : SignatureArena.placed B R hi m p t) (cached : previous m lo old p t) (tall : depth t ≤ h)
    (first : p∈old ∨ p∈s) : askedFor m old (rounds (down m lo hi) h s) p t := by
  by_cases prior : p∈old
  · cases t <;> exact Or.inl prior
  have now:=first.resolve_left prior
  induction h generalizing t p s with
  | zero=>
    cases t with
    | tip k n=>exact Or.inr ⟨now,trivial⟩
    | fork ar a b=>simp [depth] at tall
  | succ h ih=>
    have cur : p∈rounds (down m lo hi) (h+1) s := repeated_grows (down m lo hi) id (down_grows m lo hi) _ s now
    cases t with
    | tip k n=>exact Or.inr ⟨cur,trivial⟩
    | fork ar a b=>
      have bounds:=head _ heap
      have age : lo ≤ p := by by_contra younger;exact prior (by simpa [previous,show p<lo by omega] using cached)
      have tag : m p=1 := bounds.2.2 0
      obtain ⟨lc,rc⟩:=down_children m lo hi p s now ⟨age,by omega⟩ (by omega)
      have children : previous m lo old (m (p+5)) a ∧ previous m lo old (m (p+6)) b := by
        simpa [previous,Nat.not_lt.mpr age] using cached
      have enters {c : Bin} {q : ℕ} (haveOld : previous m lo old q c) (new : lo ≤ q → q∈down m lo hi s) :
          q∈old ∨ q∈down m lo hi s := by
        by_cases age' : q<lo
        · exact Or.inl (by cases c <;> simpa [previous,age'] using haveOld)
        · exact Or.inr (new (by omega))
      change 1+max (depth a) (depth b) ≤ h+1 at tall
      have leftEntry:=enters children.1 lc
      have rightEntry:=enters children.2 rc
      have childOk (c : Bin) (q : ℕ) (cp : SignatureArena.placed B R hi m q c) (know : previous m lo old q c)
          (heightOk : depth c ≤ h) (started : q∈old ∨ q∈down m lo hi s) :
          askedFor m old (rounds (down m lo hi) h (down m lo hi s)) q c := by
        by_cases ready : q∈old
        · cases c <;> exact Or.inl ready
        · exact ih c q (down m lo hi s) cp know heightOk started ready (started.resolve_left ready)
      refine Or.inr ⟨cur,?_,?_⟩
      · rw [round_comm];exact childOk a _ heap.2.2.2.1 children.1 (by omega) leftEntry
      · rw [round_comm];exact childOk b _ heap.2.2.2.2 children.2 (by omega) rightEntry

private theorem fill_grows (m : ℕ→ℕ) (known : Finset ℕ) (p : ℕ) (s : State) : s.done ⊆ (fill m known p s).done := by
  unfold fill;split <;> simp
private theorem up_grows (m : ℕ→ℕ) (lo hi : ℕ) (known : Finset ℕ) (s : State) : s.done ⊆ (up m lo hi known s).done :=
  each_grows _ State.done (fill_grows m known) _ _ s

private theorem enabled (m : ℕ→ℕ) (lo hi p : ℕ) (known : Finset ℕ) (s : State) (range : lo ≤ p ∧ p<hi) (marked : p∈known)
    (openGate : unlocked m s.done p) : p∈(up m lo hi known s).done := by
  apply at_visit (fill m known) State.done (fill_grows m known) p p lo (hi-lo) s ⟨range.1,by omega⟩
  intro cur more
  by_cases already : p∈cur.done
  · exact fill_grows _ _ _ _ already
  · have g : unlocked m cur.done p := openGate.elim Or.inl (fun g=>Or.inr ⟨more g.1,more g.2⟩)
    simp [fill,marked,already,show m p=0 ∨ m (p+5)∈cur.done ∧ m (p+6)∈cur.done from g]

private theorem filled (B R lo hi : ℕ) (m : ℕ→ℕ) (old known : Finset ℕ) (s : State) (initial : old ⊆ s.done)
    (h : ℕ) (t : Bin) (p : ℕ) (heap : SignatureArena.placed B R hi m p t)
    (cached : previous m lo old p t) (marked : askedFor m old known p t) (tall : depth t ≤ h) :
    p∈(rounds (up m lo hi known) (h+1) s).done := by
  have up (h : ℕ) : s.done ⊆ (rounds (up m lo hi known) h s).done :=
    repeated_grows _ State.done (up_grows m lo hi known) h s
  induction h generalizing t p with
  | zero=>
    cases t with
    | tip k n=>
      rcases marked with prior|active
      · exact up 1 (initial prior)
      · by_cases aged : p<lo
        · exact up 1 (initial (by simpa [previous,aged] using cached))
        · have H:=head _ heap
          exact enabled m lo hi p known s ⟨by omega,by omega⟩ active.1 (Or.inl (H.2.2 0))
    | fork ar a b=>simp [depth] at tall
  | succ h ih=>
    cases t with
    | tip k n=>
      rcases marked with prior|active
      · exact up _ (initial prior)
      · by_cases aged : p<lo
        · exact up _ (initial (by simpa [previous,aged] using cached))
        · have H:=head _ heap
          exact enabled m lo hi p known _ ⟨by omega,by omega⟩ active.1 (Or.inl (H.2.2 0))
    | fork ar a b=>
      rcases marked with prior|active
      · exact up _ (initial prior)
      · by_cases aged : p<lo
        · exact up _ (initial (by simpa [previous,aged] using cached))
        · have H:=head _ heap
          have children : previous m lo old (m (p+5)) a ∧ previous m lo old (m (p+6)) b := by simpa [previous,aged] using cached
          change 1+max (depth a) (depth b) ≤ h+1 at tall
          exact enabled m lo hi p known _ ⟨by omega,by omega⟩ active.1
            (Or.inr ⟨ih a _ heap.2.2.2.1 children.1 active.2.1 (by omega),ih b _ heap.2.2.2.2 children.2 active.2.2 (by omega)⟩)

private theorem legal_append {m lo hi asked s mid t one two} (a : Legal m lo hi asked s one mid) (b : Legal m lo hi asked mid two t) :
    Legal m lo hi asked s (one++two) t := by
  induction a with
  | nil _=>exact b
  | cons range h fresh allow _ ih=>exact .cons range h fresh allow (ih b)

private theorem fill_legal (m : ℕ→ℕ) (lo hi p : ℕ) (known : Finset ℕ) (s : State) (ok : lo ≤ p ∧ p<hi) :
    ∃ call,(fill m known p s).callsRev=call.reverse++s.callsRev ∧ Legal m lo hi known s.done call (fill m known p s).done := by
  unfold fill;split
  next v=>exact ⟨[p],rfl,.cons ok v.1 v.2.1 v.2.2 (.nil _)⟩
  next=>exact ⟨[],rfl,.nil _⟩

private theorem sweep_legal (m : ℕ→ℕ) (lo hi i n : ℕ) (known : Finset ℕ) (s : State) (low : lo ≤ i) (cap : i+n ≤ hi) :
    let d:=sweep (fill m known) i n s
    ∃ call,d.callsRev=call.reverse++s.callsRev ∧ Legal m lo hi known s.done call d.done := by
  induction n generalizing i s with
  | zero=>exact ⟨[],rfl,.nil _⟩
  | succ n ih=>
    obtain ⟨a,asrc,act⟩:=fill_legal m lo hi i known s ⟨low,by omega⟩
    obtain ⟨b,bsrc,rest⟩:=ih (i+1) (fill m known i s) (by omega) (by omega)
    exact ⟨a++b,by simp only [sweep,bsrc,asrc,List.reverse_append,List.append_assoc],legal_append act rest⟩

private theorem rounds_legal (m : ℕ→ℕ) (lo hi h : ℕ) (known : Finset ℕ) (s : State) (order : lo ≤ hi) :
    let d:=rounds (up m lo hi known) h s
    ∃ call,d.callsRev=call.reverse++s.callsRev ∧ Legal m lo hi known s.done call d.done := by
  induction h with
  | zero=>exact ⟨[],rfl,.nil _⟩
  | succ h ih=>
    obtain ⟨a,asrc,act⟩:=ih
    obtain ⟨b,bsrc,rest⟩:=sweep_legal m lo hi lo (hi-lo) known (rounds (up m lo hi known) h s) (by omega) (by omega)
    change (up m lo hi known (rounds (up m lo hi known) h s)).callsRev=_ at bsrc
    exact ⟨a++b,by simp only [rounds,bsrc,asrc,List.reverse_append,List.append_assoc],legal_append act rest⟩

private theorem once {m lo hi asked s f call} (legal : Legal m lo hi asked s call f) :
    call.Nodup ∧ (∀p∈call,p∈Finset.Ico lo hi ∧ p∈asked ∧ p∉s) ∧ f=s∪call.toFinset := by
  induction legal with
  | nil _=>simp
  | @cons s f p rest range wanted fresh allow next ih=>
    obtain ⟨nd,inside,final⟩:=ih
    refine ⟨List.nodup_cons.mpr ⟨fun h=>(inside p h).2.2 (Finset.mem_insert_self ..),nd⟩,?_,?_⟩
    · intro q h;rcases List.mem_cons.mp h with rfl|belong
      · exact ⟨Finset.mem_Ico.mpr range,wanted,fresh⟩
      · exact ⟨(inside q belong).1,(inside q belong).2.1,fun v=>(inside q belong).2.2 (Finset.mem_insert_of_mem v)⟩
    · rw [final];ext x;simp

private theorem node_root (m : ℕ→ℕ) (p : ℕ) (t : Bin) : p∈nodes m p t := by cases t <;> simp [nodes]

private theorem edges (B R hi : ℕ) (m : ℕ→ℕ) (p : ℕ) (t : Bin) (heap : SignatureArena.placed B R hi m p t) :
    ∀ q∈nodes m p t, m q≠0 → m (q+5)∈nodes m p t ∧ m (q+6)∈nodes m p t := by
  induction t generalizing p with
  | tip k n=>
    intro q inside tag;simp only [nodes,Finset.mem_singleton] at inside
    subst q;exact False.elim (tag ((head _ heap).2.2 0))
  | fork ar a b ia ib=>
    intro q inside tag
    simp only [nodes,Finset.mem_insert,Finset.mem_union] at inside ⊢
    rcases inside with rfl|inLeft|inRight
    · exact ⟨Or.inr (Or.inl (node_root ..)),Or.inr (Or.inr (node_root ..))⟩
    · have h:=ia _ heap.2.2.2.1 q inLeft tag
      exact ⟨Or.inr (Or.inl h.1),Or.inr (Or.inl h.2)⟩
    · have h:=ib _ heap.2.2.2.2 q inRight tag
      exact ⟨Or.inr (Or.inr h.1),Or.inr (Or.inr h.2)⟩

private theorem maintain {α : Type} (f : ℕ→α→α) (P : α→Prop) (hold : ∀j s,P s → P (f j s)) (i n : ℕ) (s : α) (init : P s) :
    P (sweep f i n s) := by
  induction n generalizing s i with
  | zero=>exact init
  | succ n ih=>exact ih _ _ (hold i s init)

private theorem repeated {α : Type} (f : α→α) (P : α→Prop) (hold : ∀s,P s → P (f s)) (n : ℕ) (s : α) (init : P s) :
    P (rounds f n s) := by
  induction n with
  | zero=>exact init
  | succ n ih=>exact hold _ ih

private theorem exact_nodes (B R lo hi : ℕ) (m : ℕ→ℕ) (p h : ℕ) (t : Bin) (heap : SignatureArena.placed B R hi m p t) :
    demands m lo hi p h ⊆ nodes m p t := by
  let members:=nodes m p t
  have insertOk (z : ℕ) (n : Finset ℕ) (inside : z∈members) (sub : n ⊆ members) : ask lo z n ⊆ members := by
    unfold ask;split
    · exact Finset.insert_subset inside sub
    · exact sub
  have growth (i : ℕ) (s : Finset ℕ) (sub : s ⊆ members) : grow m lo i s ⊆ members := by
    unfold grow;split
    next gate=>
      have ⟨a,b⟩:=edges B R hi m p t heap i (sub gate.1) gate.2
      exact insertOk _ _ b (insertOk _ _ a sub)
    next=>exact sub
  have small := insertOk p ∅ (node_root ..) (Finset.empty_subset _)
  exact repeated (down m lo hi) (· ⊆ members)
    (fun s sub=>maintain (grow m lo) (· ⊆ members) growth _ _ s sub) h _ small

private theorem driver (B R lo hi p h : ℕ) (m : ℕ→ℕ) (old : Finset ℕ) (t : Bin) (heap : SignatureArena.placed B R hi m p t)
    (range : lo ≤ hi) (cache : previous m lo old p t) (level : depth t ≤ h) :
    let a:=demands m lo hi p h
    let d:=repair m lo hi p h old
    p∈d.done ∧ a ⊆ nodes m p t ∧ Legal m lo hi a old d.callsRev.reverse d.done ∧
    d.callsRev.Nodup ∧ d.callsRev.length ≤ hi-lo ∧ d.done=old∪d.callsRev.toFinset := by
  intro a d
  have seeded : p∈old ∨ p∈ask lo p ∅ := by
    by_cases prev : p<lo
    · exact Or.inl (by cases t <;> simpa [previous,prev] using cache)
    · exact Or.inr (asked lo p _ (by omega))
  have demand:=demand_run B R lo hi m old h t p (ask lo p ∅) heap cache level seeded
  have complete:=filled B R lo hi m old a ⟨old,[]⟩ (fun _ z=>z) h t p heap cache demand level
  obtain ⟨calls,c,legal⟩:=rounds_legal m lo hi (h+1) a ⟨old,[]⟩ range
  change d.callsRev=calls.reverse++[] at c
  simp only [List.append_nil] at c
  change Legal m lo hi a old calls d.done at legal
  obtain ⟨unique,region,final⟩:=once legal
  have bound : calls.toFinset ⊆ Finset.Ico lo hi := by intro x hx;exact (region x (List.mem_toFinset.mp hx)).1
  have extent:=Finset.card_le_card bound
  rw [List.toFinset_card_of_nodup unique,Nat.card_Ico] at extent
  refine ⟨complete,exact_nodes B R lo hi m p h t heap,?_,?_,?_,?_⟩
  · simpa only [c,List.reverse_reverse] using legal
  · simpa only [c,List.nodup_reverse] using unique
  · simpa only [c,List.length_reverse] using extent
  · simpa only [c,List.toFinset_reverse] using final

private theorem native_height {h : ℕ} {t : OrderedNameTable.Node} (g : MeasuredSequence.Good OrderedNameTable.orderOps h t) :
    depth (SignatureArena.encode t) ≤ 2*h := by
  induction g with
  | leaf e=>cases e;exact Nat.zero_le _
  | two _ _ ia ib=>change 1+max _ _ ≤ 2*(_+1);omega
  | three _ _ _ ia ib ic=>change 1+max _ (1+max _ _) ≤ 2*(_+1);omega

theorem solution (B R lo hi p h : ℕ) (m : ℕ→ℕ) (old : Finset ℕ) :
    (∀ (t : SignatureArena.Bin),SignatureArena.placed B R hi m p t → lo ≤ hi → previous m lo old p t → depth t ≤ h →
      let a:=demands m lo hi p h
      let d:=repair m lo hi p h old
      p∈d.done ∧ a ⊆ nodes m p t ∧ Legal m lo hi a old d.callsRev.reverse d.done ∧
      d.callsRev.Nodup ∧ d.callsRev.length ≤ hi-lo ∧ d.done=old∪d.callsRev.toFinset) ∧
    ∀ (t : OrderedNameTable.Node),MeasuredSequence.Good OrderedNameTable.orderOps h t → depth (SignatureArena.encode t) ≤ 2*h := by
  exact ⟨driver B R lo hi p h m old,fun _ g=>native_height g⟩
