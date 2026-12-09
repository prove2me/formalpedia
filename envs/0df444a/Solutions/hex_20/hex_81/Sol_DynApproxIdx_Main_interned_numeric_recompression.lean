-- Prove2me | solution 1 for DynApproxIdx.Main.interned_numeric_recompression
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:12.646266+00:00
-- url     : https://prove2.me/submissions/e5f22910-976f-440d-8741-63a27f0ba448

import Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning
open DynApproxIdx.Main NumericParsePass OrderedNameTable MeasuredSequence
private theorem index_inj {L : List ParseSymbol} (u : L.Nodup) {i j : ℕ} {a b : ParseSymbol}
    (hi : L[i]?=some a) (hj : L[j]?=some b) : i=j ↔ a=b := by
  constructor
  · intro eq;subst j;exact Option.some.inj (hi.symm.trans hj)
  · intro eq;subst b
    obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hi
    exact (List.getElem?_inj len u).mp (hi.trans hj.symm)
private def schema (L : List ParseSymbol) : ParseSymbol → Key
  | .letter c => Key.letter c
  | .power c n => Key.power (L.idxOf c) n
  | .pair c d => Key.pair (L.idxOf c) (L.idxOf d)
private theorem key_inj {L : List ParseSymbol} (u : L.Nodup) (k l : Key) (x : ParseSymbol)
    (a : decode L k=some x) (b : decode L l=some x) : k=l := by
  have inv (k : Key) (a : decode L k=some x) :
      k=schema L x := by
    have name (i : ℕ) (c : ParseSymbol) (e : L[i]?=some c) : L.idxOf c=i := by
      obtain ⟨hi,v⟩ := List.getElem?_eq_some_iff.mp e
      rw [←v];exact u.idxOf_getElem _ hi
    cases k with
    | letter z => cases a;rfl
    | power i n =>
      cases v : L[i]? with
      | none => simp [decode,v] at a
      | some c => simp [decode,v] at a;subst x;simp [schema,name i c v]
    | pair i j =>
      cases v : L[i]? <;> cases w : L[j]? <;> simp [decode,v,w] at a
      subst x;simp [schema,name _ _ v,name _ _ w]
  exact (inv k a).trans (inv l b).symm
private theorem retained {L L' : List ParseSymbol} (prefixes : L <+: L') (i : ℕ) (x : ParseSymbol) (v : L[i]?=some x) :
    L'[i]?=some x := by
  obtain ⟨tail,rfl⟩ := prefixes
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).choose).trans v
private theorem decode_ext {L L' : List ParseSymbol} (pre : L <+: L') (k : Key) (x : ParseSymbol) (v : decode L k=some x) :
    decode L' k=some x := by
  cases k with
  | letter a => exact v
  | power i n =>
    cases a : L[i]? with
    | none => simp [decode,a] at v
    | some c => simpa [decode,retained pre i c a] using (show some (.power c n : ParseSymbol)=some x by simpa [decode,a] using v)
  | pair i j =>
    cases a : L[i]? <;> cases b : L[j]? <;> simp [decode,a,b] at v
    simpa [decode,retained pre _ _ a,retained pre _ _ b] using v
private theorem intern_ok (t : Table) (L : List ParseSymbol) (m : models t L) (k : Key) (x : ParseSymbol) (v : decode L k=some x) :
    let z := intern t k
    ∃ L', L <+: L' ∧ models z.2 L' ∧ L'[z.1]?=some x ∧ L'.length ≤ L.length+1 := by
  intro z
  obtain ⟨table,nodup,len,rows⟩ := m
  obtain ⟨out,hit,mem,preserve,cost,_⟩ := ordered_signature_name_interning t k table
  by_cases existed : ∃ n,(k,n)∈flatten t
  · obtain ⟨n,h⟩ := existed
    obtain ⟨e,same⟩ := preserve n h
    obtain ⟨s,a,b⟩ := rows _ h
    change decode L k=some s at b
    have sx : s=x := Option.some.inj (b.symm.trans v)
    exact ⟨L,by rfl,by rw [same];exact ⟨table,nodup,len,rows⟩,by rw [e,←sx];exact a,by omega⟩
  · have unused : x∉L := by
      intro hx
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hx
      have mi : i∈Names t := table.2.2.mem_iff.mpr (List.mem_range.mpr (by omega))
      obtain ⟨e,he,id⟩ := List.mem_map.mp mi
      obtain ⟨y,ey,dy⟩ := rows e he
      have yy : y=x := by rw [id,List.getElem?_eq_getElem hi] at ey;exact (Option.some.inj ey).symm.trans eq
      subst y;have kk := key_inj nodup e.1 k x dy v
      exact existed ⟨i,by simpa [←id,←kk] using he⟩
    have newID : z.1=count t := by
      change (intern t k).1=_
      cases eq : (lookup k t).found with
      | none => simp [intern,eq]
      | some n =>
        have old : (intern t k).2=t := by simp [intern,eq]
        rw [old] at hit;exact False.elim (existed ⟨_,hit⟩)
    let L' := L++[x]
    have pre : L <+: L' := ⟨[x],rfl⟩
    have named : L'[z.1]?=some x := by simp [L',newID,←len]
    have size : count z.2=L.length+1 := by
      have h : z.1∈Names z.2 := List.mem_map.mpr ⟨_,hit,rfl⟩
      have ub := List.mem_range.mp (out.2.2.mem_iff.mp h);change count z.2 ≤ count t+1 at cost;change z.1 < count z.2 at ub;omega
    refine ⟨L',pre,⟨out,by simp [L',List.nodup_append,nodup];intro y hy eq;exact unused (eq ▸ hy),by simp [L',size],?_⟩,named,by simp [L']⟩
    intro e he
    rcases (mem e).mp he with old|rfl
    · obtain ⟨y,a,b⟩ := rows e old;exact ⟨y,retained pre _ _ a,decode_ext pre _ _ b⟩
    · exact ⟨x,named,decode_ext pre _ _ v⟩
private theorem pack_ok (t : Table) (L : List ParseSymbol) (m : models t L) (xs : List Item) (ss : List ParseSymbol)
    (aligned : List.Forall₂ (fun a s => target L a=some s) xs ss) :
    let z := pack t xs
    ∃ L', L <+: L' ∧ models z.2 L' ∧ spells L' z.1 ss ∧ L'.length ≤ L.length+xs.length := by
  induction xs generalizing t L ss with
  | nil => cases aligned;exact ⟨L,by rfl,m,.nil,by simp⟩
  | cons a aa ih =>
    cases aligned with
    | @cons _ s _ ss h tail =>
      have step : ∃ L', L <+: L' ∧ models (put t a).2 L' ∧ L'[(put t a).1]?=some s ∧ L'.length ≤ L.length+1 := by
        cases a with
        | keep i => exact ⟨L,by rfl,m,h,by omega⟩
        | make k => exact intern_ok t L m k s h
      obtain ⟨ln,pre,model,id,sizes⟩ := step
      have tail' : List.Forall₂ (fun a x => target ln a=some x) aa ss := tail.imp (by
        intro a x eq;cases a with
        | keep i => exact retained pre _ _ eq
        | make k => exact decode_ext pre _ _ eq)
      obtain ⟨fin,pf,md,sm,lim⟩ := ih _ ln model _ tail'
      exact ⟨fin,pre.trans pf,md,.cons (retained pf _ _ id) sm,by simp only [List.length_cons];omega⟩
private def rowRel (L : List ParseSymbol) (r : ℕ×ℕ) (s : FragmentRow) := L[r.1]?=some s.1 ∧ r.2=s.2
private theorem rows_ok (L : List ParseSymbol) (nd : L.Nodup) {ids : List ℕ} {ss : List ParseSymbol}
    (validIds : spells L ids ss) : List.Forall₂ (rowRel L) (rows ids) (parseRuns ss) := by
  induction validIds with
  | nil => exact .nil
  | @cons i x ids ss hi tail ih =>
    cases a : rows ids with
    | nil =>
      rw [a] at ih
      have b : parseRuns ss=[] := List.forall₂_nil_left_iff.mp ih
      simp only [rows,parseRuns,a,b];exact .cons ⟨hi,rfl⟩ .nil
    | cons rr rs =>
      obtain ⟨j,n⟩ := rr
      rw [a] at ih
      cases b : parseRuns ss with
      | nil => rw [b] at ih;cases ih
      | cons q qs =>
        obtain ⟨y,m⟩ := q
        rw [b] at ih
        cases ih with
        | cons h ht =>
          obtain ⟨h0,h1⟩ := h
          change L[j]?=some y at h0
          change n=m at h1
          have same := index_inj nd hi h0
          by_cases eq : i=j
          · have c := same.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_true]
            exact .cons ⟨h0,by simp [h1]⟩ ht
          · have c := same.not.mp eq
            simp only [rows,a,parseRuns,b,eq,c,ite_false]
            exact .cons ⟨hi,rfl⟩ (.cons ⟨h0,h1⟩ ht)
private theorem run_items (L : List ParseSymbol) (nd : L.Nodup) (ids : List ℕ) (ss : List ParseSymbol) (rel : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (runItems ids) (runLevel ss) := by
  have g := rows_ok L nd rel
  unfold runItems runLevel
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply g.imp
  intro r s h
  simp [target,decode,h.1,h.2]
private theorem half_items (L : List ParseSymbol) (side : ℕ → Bool) (S : Finset ParseSymbol)
    (test : ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) (ids : List ℕ) (ss : List ParseSymbol) (g : spells L ids ss) :
    List.Forall₂ (fun a s => target L a=some s) (halfItems side ids) (halfLevel S ss) := by
  induction ids using halfItems.induct side generalizing ss with
  | case1 => cases g;exact .nil
  | case2 x =>
    cases g with
    | cons hi t => cases t;exact .cons hi .nil
  | case3 i j rest pass ih =>
    cases g with
    | cons a t => cases t with
      | cons b t =>
        have yes : side i=true ∧ side j=false := by simpa using pass
        have use := (test _ _ a).mp yes.1
        have no : _ ∉ S := fun h => by have := (test _ _ b).mpr h;rw [yes.2] at this;contradiction
        simp only [halfItems,pass,ite_true,halfLevel,use,no,not_false_eq_true,and_self]
        exact .cons (by simp [target,decode,a,b]) (ih _ t)
  | case4 i j rest fail ih =>
    cases g with
    | cons a t =>
      cases t with
      | cons b t =>
        rename_i y tailS
        rename_i x
        have no : ¬(x∈S ∧ y∉S) := by
          intro h
          have pi := (test _ _ a).mpr h.1
          have pj : side j=false := by cases e : side j <;> simp_all only [Bool.true_eq_false];exact h.2 ((test _ _ b).mp e)
          exact fail (by simp [pi,pj])
        simp only [halfItems,fail,ite_false,halfLevel,no]
        exact .cons a (ih _ (.cons b t))
private theorem rows_length (ids : List ℕ) : (rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : rows xs with
    | nil => simp [rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
theorem solution (t : Table) (L : List ParseSymbol) (model : models t L) (ids : List ℕ) (ss : List ParseSymbol)
    (rel : spells L ids ss) :
    (let z := pack t (runItems ids)
     ∃ L', L <+: L' ∧ models z.2 L' ∧ spells L' z.1 (runLevel ss) ∧ L'.length ≤ L.length+ids.length) ∧
    ∀ (side : ℕ → Bool) (S : Finset ParseSymbol), (∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) →
      let z := pack t (halfItems side ids)
      ∃ L', L <+: L' ∧ models z.2 L' ∧ spells L' z.1 (halfLevel S ss) ∧ L'.length ≤ L.length+ids.length := by
  constructor
  · obtain ⟨fin,pre,md,g,b⟩ := pack_ok t L model _ _ (run_items L model.2.1 ids ss rel)
    have small : (runItems ids).length ≤ ids.length := by simpa [runItems] using rows_length ids
    exact ⟨fin,pre,md,g,by omega⟩
  · intro side S test
    obtain ⟨fin,pre,md,g,b⟩ := pack_ok t L model _ _ (half_items L side S test ids ss rel)
    have := half_length side ids
    exact ⟨fin,pre,md,g,by omega⟩
