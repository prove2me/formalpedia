-- Prove2me | Definitions.hex_93.hex_ef.Def_SscTourTrim
-- name    : SscTourTrim
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:04.730812+00:00
-- url     : https://prove2.me/theorems/93ef947e-9574-581a-ab3a-9b4aec3b5d5f
-- title:
--   Branching at high-degree vertices
-- statement:
--   Choose one outgoing edge at each high-degree vertex and retain every feasible tour in at least one branch.

import Definitions.hex_cf.hex_39.Def_SscTourReach
import Definitions.hex_cc.hex_99.Def_SscTourTuple

namespace Ssc.TourTrim

open D1 WordCode WordFunction SetMask TapeTask TourReach

def heavy {n : ℕ} (E : Arcs n) (d : ℕ) := Finset.univ.filter (fun a=>d<(out E a).card)
def below {n : ℕ} (H : Finset (Fin n)) (a : Fin n) := H.filter (fun b=>b.val<a.val)
def rank {n : ℕ} (H : Finset (Fin n)) (a : Fin n) := (below H a).card

theorem rankLt {n : ℕ} {H : Finset (Fin n)} {a : Fin n} (ha : a∈H) : rank H a<H.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (Finset.filter_subset ..) |>.2
  exact ⟨a,ha,by simp [below]⟩

theorem rankMono {n : ℕ} {H : Finset (Fin n)} {a b : Fin n} (ha : a∈H) (lt : a.val<b.val) : rank H a<rank H b := by
  apply Finset.card_lt_card
  have sub : below H a⊆below H b := fun _ h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,((Finset.mem_filter.mp h).2).trans lt⟩
  exact (Finset.ssubset_iff_of_subset sub).2 ⟨a,Finset.mem_filter.mpr ⟨ha,lt⟩,by simp [below]⟩

theorem rankInj {n : ℕ} (H : Finset (Fin n)) : Function.Injective (fun a : H=>rank H a.val) := by
  intro a b same
  rcases lt_trichotomy a.val.val b.val.val with lt|eq|gt
  · exact ((rankMono a.property lt).ne same).elim
  · exact Subtype.ext (Fin.ext eq)
  · exact ((rankMono b.property gt).ne same.symm).elim

def trim {n : ℕ} (E : Arcs n) (d : ℕ) (w : List Bool) :=
  E.filter (fun e=>e.1∈heavy E d → e.2.val=CoverGuess.value n w (rank (heavy E d) e.1))

theorem degree {n : ℕ} (E : Arcs n) {d : ℕ} (dpos : 0<d) (w : List Bool) (a : Fin n) :
    (out (trim E d w) a).card≤d := by
  by_cases ha : a∈heavy E d
  · have inj : Set.InjOn (fun _ : Fin n=>()) (↑(out (trim E d w) a)) := by
      intro x hx y hy _
      have fx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2 ha
      have fy := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2 ha
      exact Fin.ext (fx.trans fy.symm)
    have h := Finset.card_le_card_of_injOn (fun _ : Fin n=>()) (t:=({()}:Finset Unit))
      (fun _ _=>Finset.mem_singleton_self _) inj
    simp only [Finset.card_singleton] at h
    exact h.trans (by omega)
  · have small : (out E a).card≤d := by simpa [heavy] using ha
    apply (Finset.card_le_card _).trans small
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).1⟩

theorem heavyCost {n : ℕ} (E : Arcs n) (d : ℕ) : (heavy E d).card*d≤E.card := by
  let H := heavy E d
  let F (a : Fin n) := (out E a).image (fun b=>(a,b))
  have count (a : Fin n) : (F a).card=(out E a).card := Finset.card_image_of_injective _ (fun _ _ h=>Prod.mk.inj h |>.2)
  have dis : (↑H : Set (Fin n)).PairwiseDisjoint F := by
    intro a _ b _ neq
    apply Finset.disjoint_left.mpr
    intro e u v
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp u
    obtain ⟨y,_,eq'⟩ := Finset.mem_image.mp v
    exact neq (Prod.mk.inj (eq.trans eq'.symm)).1
  have contained : H.biUnion F⊆E := by
    intro e he
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b,edge,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp edge).2
  calc
    _ = ∑ _a∈H,d := by simp [H]
    _ ≤ ∑ a∈H,(F a).card := Finset.sum_le_sum (fun a ha=>by rw [count];exact ((Finset.mem_filter.mp ha).2).le)
    _ = (H.biUnion F).card := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_card contained

theorem preserved {n : ℕ} (E : Arcs (n+1)) (d : ℕ) :
    let k := TourTuple.width (n+1) (heavy E d).card
    Hamiltonian E ↔ ∃t<2^k,Hamiltonian (trim E d (AssignmentTask.cursor k t)) := by
  intro k
  constructor
  · intro tour
    obtain ⟨p,first,walk⟩ := (RootTour.rooted E 0).mp tour
    let H := heavy E d
    let next (a : Fin (n+1)) := p (finRotate (n+1) (p.symm a))
    let idx (a : H) := rank H a.val
    let f : ℕ→ℕ := Function.extend idx (fun a=>(next a.val).val) (fun _=>0)
    have readsAt (a : H) : f (idx a)=(next a.val).val := (rankInj H).extend_apply _ _ _
    have small (i : ℕ) : f i≤n+1 := by
      by_cases ex : ∃a,idx a=i
      · obtain ⟨a,rfl⟩ := ex;rw [readsAt]; exact (next a.val).isLt.le
      · simp [f,Function.extend,ex]
    obtain ⟨t,ht,reads⟩ := TourTuple.covers (count:=H.card) f (fun j _=>small j)
    refine ⟨t,ht,(RootTour.rooted _ 0).2 ⟨p,first,?_⟩⟩
    intro i
    refine Finset.mem_filter.mpr ⟨walk i,?_⟩
    intro hi
    let a : H := ⟨p i,hi⟩
    have value := reads (idx a) (rankLt hi)
    exact (by simpa only [a,next,Equiv.symm_apply_apply] using (readsAt a).symm.trans value.symm)
  · rintro ⟨t,_,p,path,close⟩
    exact ⟨p,fun i=>(Finset.mem_filter.mp (path i)).1,(Finset.mem_filter.mp close).1⟩

end Ssc.TourTrim


