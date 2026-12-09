-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_errata_terminal_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:16:25.632015+00:00
-- url     : https://prove2.me/submissions/134ccb42-7353-4ab1-8bcc-6753e60f53f1

import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates
import Theorems.hex_08.hex_43.Thm_DynApproxIdx_Main_prepare_static_errata_catalogs
import Theorems.hex_c2.hex_95.Thm_DynApproxIdx_Main_recursive_errata_terminal_queries
open DynApproxIdx.Main DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.TerminalPairs
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataQueries
open DynApproxIdx.Main.StaticCatalogs PMEdits.Main

private theorem pool_split (db : List Entry) (pool : List (List Entry)) (h : db∈pool) :
    ∃ a b, pool.flatten=a++db++b ∧ offset db pool=a.length := by
  induction pool with
  | nil => simp at h
  | cons c cs ih =>
    by_cases q : db=c
    · subst c;exact ⟨[],cs.flatten,rfl,by simp [offset]⟩
    · obtain ⟨a,b,e,off⟩ := ih ((List.mem_cons.mp h).resolve_left q)
      exact ⟨c++a,b,by simp [e,List.append_assoc],by simp [offset,q,off]⟩

private theorem pos_cat (id off : ℕ) (as bs : List Entry) :
    positions id off (as++bs)=positions id off as ++ positions id (off+as.length) bs := by
  induction as generalizing off with
  | nil => simp [positions]
  | cons e es ih =>
    by_cases h : e.1=id <;> simp [positions,h,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem pos_bound (id off : ℕ) (es : List Entry) :
    ∀ x∈positions id off es, off < x ∧ x ≤ off+es.length := by
  induction es generalizing off with
  | nil => simp [positions]
  | cons e es ih =>
    intro x h
    by_cases yes : e.1=id
    · simp [positions,yes] at h
      rcases h with rfl|h
      · simp
      · have := ih (off+1) x h;simp;omega
    · simp [positions,yes] at h
      have := ih (off+1) x h;simp;omega

private theorem pos_len (id off : ℕ) (es : List Entry) :
    (positions id off es).length=(es.map Prod.fst).count id := by
  induction es generalizing off with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1=id <;> simp [positions,h,ih,List.count_cons]

private theorem window_count (id : ℕ) (s : Slice) (pool : List (List Entry)) (h : s.catalog∈pool) :
    ((positions id 0 pool.flatten).filter (fun x => covers (window pool s) x)).length=(output s).count id := by
  obtain ⟨a,b,ep,off⟩ := pool_split s.catalog pool h
  let before := a ++ s.catalog.take s.lo
  let middle := (s.catalog.drop s.lo).take (s.hi-s.lo)
  let after := (s.catalog.drop s.lo).drop (s.hi-s.lo) ++ b
  have E : pool.flatten=before++middle++after := by
    let u := s.catalog.take s.lo
    let v := s.catalog.drop s.lo
    let z := v.drop (s.hi-s.lo)
    have uv : u++v=s.catalog := List.take_append_drop .. 
    have mz : middle++z=v := List.take_append_drop ..
    change pool.flatten=(a++u)++middle++(z++b)
    calc
      _ = a++s.catalog++b := ep
      _ = a++(u++(middle++z))++b := by rw [mz,uv]
      _ = _ := by simp only [List.append_assoc]
  have W : window pool s=(before.length+1,before.length+middle.length) := by
    simp [window,off,before,middle,List.length_take]
  rw [E,W,pos_cat,pos_cat,List.filter_append,List.filter_append]
  have bef : ((positions id 0 before).filter fun x => covers (before.length+1,before.length+middle.length) x)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx yes
    have := (pos_bound id 0 before x hx).2
    have low := (of_decide_eq_true yes).1
    omega
  have mid : ((positions id (0+before.length) middle).filter fun x => covers (before.length+1,before.length+middle.length) x)=positions id (0+before.length) middle := by
    apply List.filter_eq_self.mpr
    intro x hx
    have ⟨l,u⟩ := pos_bound _ _ _ _ hx
    apply decide_eq_true
    exact ⟨by omega,by omega⟩
  have aft : ((positions id (0+(before++middle).length) after).filter fun x => covers (before.length+1,before.length+middle.length) x)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx yes
    have := (pos_bound _ _ _ _ hx).1
    have high := (of_decide_eq_true yes).2
    simp only [List.length_append,Nat.zero_add] at this
    omega
  rw [bef,mid,aft,List.nil_append,List.append_nil,pos_len]
  rfl
private theorem sum_indices {α : Type} (f : α → ℕ) (xs : List α) :
    ∑ i : Fin xs.length, f xs[i] = (xs.map f).sum := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_map])

private theorem filter_sum (xs : List ℕ) (w : Window) :
    (xs.map (fun x => if covers w x then 1 else 0)).sum =
      (xs.filter (fun x => covers w x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : covers w x <;> simp [h,ih,Nat.add_comm,List.filter_cons]

private theorem incidence (xs : List ℕ) (ws : List Window) :
    (axisHits xs ws).card=(ws.map fun w => (xs.filter (fun x => covers w x)).length).sum := by
  rw [axisHits,Finset.card_filter,Fintype.sum_prod_type_right]
  calc
    _ = ∑ j : Fin ws.length, (xs.filter (fun x => covers ws[j] x)).length := by
      apply Finset.sum_congr rfl
      intro j _
      exact (sum_indices (fun x => if covers ws[j] x then 1 else 0) xs).trans (filter_sum xs ws[j])
    _ = _ := sum_indices (fun w => (xs.filter (fun x => covers w x)).length) ws

theorem solution (k m : ℕ) (db : List Entry) (p : Word) (hp : p.length ≤ m) (id : ℕ) :
    let hits := axisHits (coords k m db id) (windows k m db p)
    (hits.Nonempty ↔ ∃ s, (id,s)∈db ∧ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    hits.card=((locate k p db).flatMap output).count id ∧
    hits.card ≤ (db.map Prod.fst).count id * 3^k := by
  let pool := prepare k m db
  let slices := locate k p db
  have card : (axisHits (coords k m db id) (windows k m db p)).card=(slices.flatMap output).count id := by
    rw [incidence,List.count_flatMap]
    apply congrArg List.sum
    change ((slices.map (window pool)).map _)=_
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    exact window_count id s pool (prepare_static_errata_catalogs k m db p hp s hs)
  obtain ⟨words,_,bound⟩ := recursive_errata_terminal_queries k p db id
  refine ⟨?_,card,card ▸ bound⟩
  rw [←Finset.card_pos,card,List.count_pos_iff]
  exact words
