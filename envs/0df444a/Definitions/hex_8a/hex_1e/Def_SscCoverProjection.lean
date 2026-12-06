-- Prove2me | Definitions.hex_8a.hex_1e.Def_SscCoverProjection
-- name    : SscCoverProjection
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:39.863419+00:00
-- url     : https://prove2.me/theorems/8a1e3724-4352-5723-83b6-3b7660a6e3da
-- title:
--   Projection of local selections
-- statement:
--   Relate choices of positions in separate blocks to subsets of the original incidence relation.

import Definitions.hex_01.hex_20.Def_SscCoverGrid
import Definitions.hex_a2.hex_f6.Def_SscBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Ssc.CoverProjection

open CoverGrid

variable {n m z : ℕ} (D : CoverGrid.Data n m z)

structure Incidences (sets : Fin m→Finset (Fin n)) (row : Fin m→Fin z) : Prop where
  endpoints (p q : Fin z) (j : Fin (D.sizes p.val q.val)) :
    row (D.edge p.val q.val j).1=p ∧ D.col (D.edge p.val q.val j).2=q ∧ (D.edge p.val q.val j).2∈sets (D.edge p.val q.val j).1
  unique (p q : Fin z) : Function.Injective (D.edge p.val q.val)
  complete_ (i : Fin m) (u : Fin n) : u∈sets i → ∃j,D.edge (row i).val (D.col u).val j=(i,u)

def project (T : Selection D) : Blocks n m z := fun p q=>(T p q).image (D.edge p.val q.val)
def pull (B : Blocks n m z) : Selection D := fun p q=>Finset.univ.filter (fun j=>D.edge p.val q.val j∈B p q)

theorem legal {sets row} (h : Incidences D sets row) (T : Selection D) : admissible sets row D.col (project D T) := by
  intro p q i u he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
  simpa only [hj] using h.endpoints p q j

theorem restore {sets row} (h : Incidences D sets row) (B : Blocks n m z) (legal : admissible sets row D.col B) :
    project D (pull D B)=B := by
  funext p q
  ext e
  constructor
  · rintro he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hj).2
  · rintro he
    obtain ⟨i,u⟩ := e
    obtain ⟨hp,hq,ok⟩ := legal p q i u he
    subst p; subst q
    obtain ⟨j,hj⟩ := h.complete_ i u ok
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj ▸ he⟩,hj⟩

theorem rowMember (T : Selection D) (p : Fin z) (i : Fin m) :
    0<leftCount D T p i.val ↔ i∈usedRow (project D T) p := by
  classical
  have sumPos (a : Fin z→ℕ) : 0<Finset.univ.sum a ↔ ∃q,0<a q := by
    constructor
    · by_contra! fail
      obtain ⟨pos,all_⟩ := fail
      have zero : Finset.univ.sum a=0 := Finset.sum_eq_zero (fun q _=>by have := all_ q;omega)
      omega
    · rintro ⟨q,hq⟩
      exact hq.trans_le (Finset.single_le_sum (f:=a) (fun _ _=>Nat.zero_le _) (Finset.mem_univ q))
  unfold leftCount
  rw [sumPos]
  constructor
  · rintro ⟨q,pos⟩
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    obtain ⟨inT,eq⟩ := Finset.mem_filter.mp hj
    have endpoint : (D.edge p.val q.val j).1=i := Fin.ext eq
    exact Finset.mem_image.mpr ⟨D.edge p.val q.val j,Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,inT,rfl⟩⟩,endpoint⟩
  · intro hi
    obtain ⟨e,he,ai⟩ := Finset.mem_image.mp hi
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hq
    exact ⟨q,Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,by rw [eq,ai]⟩⟩⟩

theorem rowCard (T : Selection D) (p : Fin z) :
    rowOK D T p ↔ (usedRow (project D T) p).card=D.rowQuota p := by
  have sets : Finset.univ.filter (fun i : Fin m=>0<leftCount D T p i.val)=usedRow (project D T) p := by
    ext i; exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))).trans (rowMember D T p i)
  rw [rowOK,sets]

def starts (T : Selection D) (q : Fin z) (u : Fin n) : Finset (Fin m) := Finset.univ.filter
  (fun i=>∃p,(i,u)∈project D T p q)

def incoming (T : Selection D) (q : Fin z) (u : Fin n) :=
  Finset.univ.sigma (fun p : Fin z=>(T p q).filter (fun j=>(D.edge p.val q.val j).2.val=u.val))

theorem rightCard {sets row} (h : Incidences D sets row) (T : Selection D) (q : Fin z) (u : Fin n) :
    rightCount D T q u.val=(starts D T q u).card := by
  classical
  have mass : (incoming D T q u).card=rightCount D T q u.val := Finset.card_sigma ..
  rw [←mass]
  have member (v : (p : Fin z) × Fin (D.sizes p.val q.val)) :
      v∈incoming D T q u ↔ v.2∈T v.1 q ∧ (D.edge v.1.val q.val v.2).2=u := by
    exact Finset.mem_sigma.trans ((and_iff_right (Finset.mem_univ _)).trans
      (Finset.mem_filter.trans (and_congr_right (fun _=>Fin.val_inj))))
  let src (v : (p : Fin z) × Fin (D.sizes p.val q.val)) := (D.edge v.1.val q.val v.2).1
  apply Finset.card_bij (fun v _=>src v)
  · intro v hv
    obtain ⟨inT,ends⟩ := (member v).1 hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.1,Finset.mem_image.mpr ⟨v.2,inT,Prod.ext rfl ends⟩⟩
  · rintro ⟨p,i⟩ hi ⟨a,j⟩ hj eq
    have e1 := (member _).1 hi
    have e2 := (member _).1 hj
    have same : p=a := (h.endpoints p q i).1.symm.trans ((congrArg row eq).trans (h.endpoints a q j).1)
    subst a
    have ij : i=j := h.unique p q (Prod.ext eq (e1.2.trans e2.2.symm))
    subst j; rfl
  · intro i hi
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hp
    exact ⟨⟨p,j⟩,(member _).2 ⟨hj,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩

theorem colCover {sets row} (h : Incidences D sets row) (T : Selection D) :
    (∀q,colOK D T q) ↔ coveredColumns D.col (project D T) := by
  classical
  have startsAt (q : Fin z) (u : Fin n) (i : Fin m) :
      i∈starts D T q u ↔ ∃p,(i,u)∈project D T p q :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
  constructor
  · intro yes u
    have count := yes (D.col u) u
    rw [rightCard D h,if_pos rfl,Finset.card_eq_one_iff_existsUnique] at count
    exact (existsUnique_congr (startsAt (D.col u) u)).mp count
  · intro cover q u
    rw [rightCard D h]
    by_cases eq : D.col u=q
    · subst q
      rw [if_pos rfl,Finset.card_eq_one_iff_existsUnique]
      exact (existsUnique_congr (startsAt (D.col u) u)).mpr (cover u)
    · rw [if_neg eq,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨p,hp⟩ := (startsAt q u i).1 hi
      exact eq ((legal D h T p q i u hp).2.1)

end Ssc.CoverProjection


