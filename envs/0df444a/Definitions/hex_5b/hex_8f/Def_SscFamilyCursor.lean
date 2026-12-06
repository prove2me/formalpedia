-- Prove2me | Definitions.hex_5b.hex_8f.Def_SscFamilyCursor
-- name    : SscFamilyCursor
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.033584+00:00
-- url     : https://prove2.me/theorems/5b8ff0ed-355d-520b-8996-8ce6ec698ea5
-- title:
--   Colexicographic successor queries
-- statement:
--   The least feasible pivot gives the next member of a downward-closed family.

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.ByContra

namespace Ssc.FamilyCursor

open Colex

/-- The partial result after scanning the first t indices for a successful query. -/
def first (ok : ℕ→Bool) : ℕ→Option ℕ
  | 0 => none
  | t+1 => match first ok t with
    | some i => some i
    | none => if ok t then some t else none

def FirstSpec (ok : ℕ→Bool) (t : ℕ) : Option ℕ→Prop
  | none => ∀j<t,ok j=false
  | some i => i<t ∧ ok i=true ∧ ∀j< i,ok j=false

theorem firstSpec (ok : ℕ→Bool) (t : ℕ) : FirstSpec ok t (first ok t) := by
  induction t with
  | zero => intro j h; omega
  | succ t ih =>
    cases old : first ok t with
    | none =>
      rw [old] at ih
      change ∀j<t,ok j=false at ih
      cases hit : ok t with
      | false =>
        simp only [first,old,hit,Bool.false_eq_true,if_false,FirstSpec]
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
        · exact ih j h
        · exact h ▸ hit
      | true => simpa only [first,old,hit,if_true,FirstSpec] using
          (show t<t+1 ∧ ok t=true ∧ ∀j<t,ok j=false from ⟨by omega,hit,ih⟩)
    | some i =>
      rw [old] at ih
      obtain ⟨bound,hit,least⟩ := ih
      simpa only [first,old,FirstSpec] using
        (show i<t+1 ∧ ok i=true ∧ ∀j< i,ok j=false from ⟨by omega,hit,least⟩)

/-- Keep the higher bits, set bit i, and clear all lower bits. -/
def pivot {m : ℕ} (S : Finset (Fin m)) (i : ℕ) :=
  Finset.univ.filter (fun j : Fin m=>j.val=i ∨ i<j.val ∧ j∈S)

def test {m : ℕ} (F : Family m) (S : Finset (Fin m)) (i : ℕ) : Bool :=
  if h : i<m then decide ((⟨i,h⟩:Fin m)∉S ∧ pivot S i∈F) else false

def next {m : ℕ} (F : Family m) (S : Finset (Fin m)) := (first (test F S) m).map (pivot S)

theorem pivotMem {m : ℕ} (S : Finset (Fin m)) (i : ℕ) (j : Fin m) :
    j∈pivot S i ↔ j.val=i ∨ i<j.val ∧ j∈S := by simp [pivot]

theorem testAt {m : ℕ} (F : Family m) (S : Finset (Fin m)) (i : Fin m) :
    test F S i.val=true ↔ i∉S ∧ pivot S i.val∈F := by simp [test,i.isLt]

theorem advances {m : ℕ} (S : Finset (Fin m)) (i : Fin m) (absent : i∉S) :
    toColex S < toColex (pivot S i.val) := by
  apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨i,(pivotMem ..).2 (Or.inl rfl),absent,?_⟩
  intro j js omitted
  by_contra! le
  apply omitted
  apply (pivotMem S i.val j).2
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl (congrArg Fin.val eq.symm)
  · exact Or.inr ⟨lt,js⟩

theorem pivotOrder {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) (h : i<j) (fresh : j∉S) :
    toColex (pivot S i.val)<toColex (pivot S j.val) := by
  apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨j,(pivotMem ..).2 (Or.inl rfl),?_,?_⟩
  · intro mem
    rcases (pivotMem ..).1 mem with eq|inS
    · exact (ne_of_lt h) (Fin.ext eq.symm)
    · exact fresh inS.2
  · intro a ai aj
    rcases (pivotMem ..).1 ai with eq|high
    · exact (Fin.ext eq : a=i) ▸ h
    · by_contra! le
      apply aj
      apply (pivotMem S j.val a).2
      rcases le.eq_or_lt with eq|lt
      · exact Or.inl (congrArg Fin.val eq.symm)
      · exact Or.inr ⟨lt,high.2⟩

theorem witness {m : ℕ} (F : Family m) (down : Downward F) (S T : Finset (Fin m))
    (valid : T∈F) (later : toColex S < toColex T) :
    ∃i : Fin m,test F S i.val=true ∧ pivot S i.val⊆T := by
  obtain ⟨i,it,fresh,dominates⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp later
  have sub : pivot S i.val⊆T := by
    intro j hj
    rcases (pivotMem ..).1 hj with eq|high
    · exact (Fin.ext eq : j=i) ▸ it
    · by_contra omitted
      exact (not_lt_of_ge high.1.le) (dominates j high.2 omitted)
  exact ⟨i,(testAt ..).2 ⟨fresh,down _ valid _ sub⟩,sub⟩

theorem nextSpec {m : ℕ} (F : Family m) (down : Downward F) (S : Finset (Fin m)) :
    match next F S with
    | none => ∀T∈F,toColex T≤toColex S
    | some R => R∈F ∧ toColex S<toColex R ∧ ∀T∈F,toColex S<toColex T → toColex R≤toColex T := by
  have spec := firstSpec (test F S) m
  cases h : first (test F S) m with
  | none =>
    rw [h] at spec
    simp only [next,h,Option.map_none]
    intro T valid
    by_contra! later
    obtain ⟨i,ok,_⟩ := witness F down S T valid later
    exact Bool.noConfusion (ok.symm.trans (spec _ i.isLt))
  | some j =>
    rw [h] at spec
    obtain ⟨small,ok,least⟩ := spec
    let i : Fin m := ⟨j,small⟩
    obtain ⟨absent,member⟩ := (testAt F S i).1 ok
    simp only [next,h,Option.map_some]
    refine ⟨member,advances S i absent,?_⟩
    intro T valid after_
    obtain ⟨p,hit,sub⟩ := witness F down S T valid after_
    have ip : i≤p := by
      by_contra! less
      exact Bool.noConfusion (hit.symm.trans (least _ less))
    apply le_trans _ (Finset.Colex.toColex_le_toColex_of_subset sub)
    rcases ip.eq_or_lt with eq|lt
    · exact le_of_eq (congrArg (fun (x : Fin m)=>toColex (pivot S x.val)) eq)
    · exact (pivotOrder S i p lt ((testAt ..).1 hit).1).le

end Ssc.FamilyCursor


