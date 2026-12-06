-- Prove2me | Definitions.hex_59.hex_ba.Def_SscShrink
-- name    : SscShrink
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.914171+00:00
-- url     : https://prove2.me/theorems/59ba72ea-a012-5fb4-8194-4566abcf7c0b
-- title:
--   Selecting the least live degree
-- statement:
--   Define the active mask, fingerprint and minimum-degree shrinking step.

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

namespace Ssc.Shrink

abbrev Window (m : ℕ) := Finset (Fin m) × Finset (Fin m)

def accepts {m : ℕ} (w : Window m) (T : Finset (Fin m)) := w.1⊆T ∧ T⊆w.1∪w.2
instance {m : ℕ} (w : Window m) (T : Finset (Fin m)) : Decidable (accepts w T) :=
  inferInstanceAs (Decidable (w.1⊆T ∧ T⊆w.1∪w.2))

def pool {m : ℕ} (G : Family m) (w : Window m) := G.filter (accepts w)
def degree {m : ℕ} (G : Family m) (i : Fin m) := (G.filter (fun T=>i∈T)).card

/-- Among equal minimum degrees, use the smallest vertex index. -/
def wins {m : ℕ} (A : Finset (Fin m)) (deg : Fin m→ℕ) := A.filter (fun i=>∀j∈A,
  if j< i then deg i<deg j else deg i≤deg j)

theorem winner {m : ℕ} {A : Finset (Fin m)} (ne : A.Nonempty) (deg : Fin m→ℕ) :
    ∃i∈A,wins A deg={i} ∧ ∀j∈A,deg i≤deg j := by
  obtain ⟨v,va,best⟩ := A.exists_min_image deg ne
  let tied := A.filter (fun j=>deg j=deg v)
  have nonempty : tied.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨va,rfl⟩⟩
  let i := tied.min' nonempty
  obtain ⟨ia,equal⟩ := Finset.mem_filter.mp (tied.min'_mem nonempty)
  have low (j : Fin m) (ja : j∈A) : deg i≤deg j := equal ▸ best j ja
  have strict_ (j : Fin m) (ja : j∈A) (below : j< i) : deg i<deg j := by
    apply lt_of_le_of_ne (low j ja)
    intro e
    have jt : j∈tied := Finset.mem_filter.mpr ⟨ja,e.symm.trans equal⟩
    exact (not_lt_of_ge (tied.min'_le j jt)) below
  have win : i∈wins A deg := Finset.mem_filter.mpr ⟨ia,fun j ja=>by
    split
    · exact strict_ j ja (by assumption)
    · exact low j ja⟩
  refine ⟨i,ia,Finset.eq_singleton_iff_unique_mem.mpr ⟨win,?_⟩,low⟩
  intro j hj
  obtain ⟨ja,test⟩ := Finset.mem_filter.mp hj
  rcases lt_trichotomy j i with h|eq|h
  · have back := test i ia
    rw [if_neg (not_lt_of_ge h.le)] at back
    exact (not_lt_of_ge back (strict_ j ja h)).elim
  · exact eq
  · have back := test i ia
    rw [if_pos h] at back
    exact (not_lt_of_ge (low j ja) back).elim

def step {m : ℕ} (G : Family m) (limit : ℕ) (X : Finset (Fin m)) (w : Window m) : Window m :=
  if w.2.card≤limit then w else
    let W := wins w.2 (degree (pool G w))
    (w.1∪(W∩X),w.2\W)

def branch {m : ℕ} (w : Window m) (i : Fin m) (yes : Bool) : Window m :=
  (if yes then insert i w.1 else w.1,w.2.erase i)

theorem branching {m : ℕ} {G : Family m} {w : Window m} {limit : ℕ} (go : limit<w.2.card) :
    ∃i∈w.2,(∀j∈w.2,degree (pool G w) i≤degree (pool G w) j) ∧
      ∀X,step G limit X w=branch w i (decide (i∈X)) := by
  obtain ⟨i,inside,selected,minimum⟩ := winner (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) go)) (degree (pool G w))
  refine ⟨i,inside,minimum,?_⟩
  intro X
  simp only [step,if_neg (not_le_of_gt go),selected,Finset.sdiff_singleton_eq_erase]
  by_cases yes : i∈X
  · simp [branch,yes,Finset.singleton_inter_of_mem yes]
  · simp [branch,yes,Finset.singleton_inter_of_notMem yes]

def start (m : ℕ) : Window m := (∅,Finset.univ)
def atRound {m : ℕ} (G : Family m) (limit : ℕ) (X : Finset (Fin m)) : ℕ→Window m
  | 0 => start m
  | t+1 => step G limit X (atRound G limit X t)

theorem scarce {m ell d : ℕ} {A : Finset (Fin m)} {B : Family m} {i : Fin m}
    (least : ∀j∈A,degree B i≤degree B j) (each : ∀T∈B,T.card≤ell) (positive : B.Nonempty)
    (big : ell*d<A.card) : degree B i*d<B.card := by
  have lower (j : Fin m) (hj : j∈A) : degree B i≤(B.bipartiteAbove (fun a T=>a∈T) j).card := least j hj
  have upper (T : Finset (Fin m)) (hT : T∈B) : (A.bipartiteBelow (fun a T=>a∈T) T).card≤ell :=
    (Finset.card_le_card (show A.bipartiteBelow (fun a T=>a∈T) T⊆T from fun _ h=>(Finset.mem_filter.mp h).2)).trans (each T hT)
  have sum_ := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (fun (a:Fin m) (T:Finset (Fin m))=>a∈T) lower upper
  simp only [nsmul_eq_mul] at sum_
  by_cases z : degree B i=0
  · simpa [z] using positive.card_pos
  · have star := Nat.mul_lt_mul_of_pos_right big (Nat.pos_of_ne_zero z)
    by_contra! contra
    have clash := Nat.mul_le_mul_right ell contra
    nlinarith

end Ssc.Shrink


