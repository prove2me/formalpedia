-- Prove2me | Definitions.hex_bd.hex_03.Def_SscTourPart
-- name    : SscTourPart
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:43:29.146063+00:00
-- url     : https://prove2.me/theorems/bd03fcf5-6213-4034-aced-223a59341c14
-- title:
--   Partitioning the selected triples
-- statement:
--   Group triples by two vertex residues and bound the true quotas of a rooted tour in each group.

import Definitions.hex_1f.hex_d9.Def_SscTourPool
import Definitions.hex_44.hex_48.Def_SscCoverCapacity

namespace Ssc.TourPart

open TourWalk TourHierarchy TourPool GridPorts Segments

def bucket {n : ℕ} (Z : Finset (Triple (Fin n))) (z p q : ℕ) :=
  Z.filter (fun t=>t.2.1.val%z=p ∧ t.2.2.val%z=q)
def amount {n : ℕ} (Z : Finset (Triple (Fin n))) (z p q : ℕ) := (bucket Z z p q).card

theorem row {n z : ℕ} (Z : Finset (Triple (Fin n))) (hz : 0<z) (p : ℕ) :
    rowSize z (amount Z z) p=(Z.filter (fun t=>t.2.1.val%z=p)).card := by
  let row := Z.filter (fun t=>t.2.1.val%z=p)
  have split := Finset.card_eq_sum_card_fiberwise (f:=fun t : Triple (Fin n)=>t.2.2.val%z)
    (s:=row) (t:=Finset.range z) (fun _ _=>Finset.mem_range.mpr (Nat.mod_lt _ hz))
  change (∑q∈Finset.range z,(Z.filter (fun t=>t.2.1.val%z=p ∧ t.2.2.val%z=q)).card)=_
  simpa only [row,Finset.filter_filter] using split.symm

theorem col {n z : ℕ} (Z : Finset (Triple (Fin n))) (hz : 0<z) (q : ℕ) :
    offset (fun p=>amount Z z p q) z=(Z.filter (fun t=>t.2.2.val%z=q)).card := by
  let col := Z.filter (fun t=>t.2.2.val%z=q)
  have split := Finset.card_eq_sum_card_fiberwise (f:=fun t : Triple (Fin n)=>t.2.1.val%z)
    (s:=col) (t:=Finset.range z) (fun _ _=>Finset.mem_range.mpr (Nat.mod_lt _ hz))
  simpa only [col,Finset.filter_filter,amount,bucket,offset,and_comm] using split.symm

theorem totalEq {n z : ℕ} (Z : Finset (Triple (Fin n))) (hz : 0<z) : total z (amount Z z)=Z.card := by
  have split := Finset.card_eq_sum_card_fiberwise (f:=fun t : Triple (Fin n)=>t.2.1.val%z)
    (s:=Z) (t:=Finset.range z) (fun _ _=>Finset.mem_range.mpr (Nat.mod_lt _ hz))
  unfold total offset
  simp_rw [row Z hz]
  exact split.symm

theorem cap {h i : ℕ} (E : Arcs (vertices h)) (hi : i≤h) (z p q : ℕ) :
    (pool (vertices h) z h i p q (TourReach.word E)).card=amount (domain E i) z p q := by
  let U := pool (vertices h) z h i p q (TourReach.word E)
  have eq : U.map (index _).symm.toEmbedding=bucket (domain E i) z p q := by
    ext t
    constructor
    · intro ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨p_,q_,dom⟩ := (membership hi E z p q j).1 hj
      exact Finset.mem_filter.mpr ⟨dom,p_,q_⟩
    · intro ht
      obtain ⟨dom,p_,q_⟩ := Finset.mem_filter.mp ht
      let j := index _ t
      have same : (index _).symm j=t := (index _).symm_apply_apply _
      exact Finset.mem_map.mpr ⟨j,(membership hi E z p q j).2 (by rw [same];exact ⟨p_,q_,dom⟩),same⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card eq)

theorem sampleInj {h i : ℕ} (p : Equiv.Perm (Fin (vertices h))) (hi : i≤h) (right : Bool) :
    Set.InjOn (fun j=>if right then (sample (atPos p) i j).2.2 else (sample (atPos p) i j).2.1)
      ↑(Finset.range (TourHierarchy.slots h i)) := by
  intro a ha b hb e
  have topA := fit hi (Finset.mem_range.mp ha)
  have topB := fit hi (Finset.mem_range.mp hb)
  have within (c : ℕ) (hc : (c+1)*stride i≤limit h) : c*stride i+2^i≤limit h := by
    have eq : c*stride i+2^i+2^i=(c+1)*stride i := by rw [Nat.add_assoc,doubleHalf,Nat.add_mul,one_mul]
    exact (Nat.le_add_right _ _).trans (eq.le.trans hc)
  cases right
  · change atPos p (a*stride i+2^i)=atPos p (b*stride i+2^i) at e
    have same := (atPos_inj p (within _ topA) (within _ topB)).mp e
    exact Nat.eq_of_mul_eq_mul_right (stridePos _) (Nat.add_right_cancel same)
  · change atPos p ((a+1)*stride i)=atPos p ((b+1)*stride i) at e
    have same := (atPos_inj p topA topB).mp e
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (stridePos _) same)

theorem layerSize {h i : ℕ} (p : Equiv.Perm (Fin (vertices h))) (hi : i≤h) :
    (layer (atPos p) h i).card=TourHierarchy.slots h i := by
  unfold layer
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb e
  exact sampleInj p hi true ha hb (congrArg (fun t : Triple (Fin (vertices h))=>t.2.2) e)

theorem headInj {h i : ℕ} (p : Equiv.Perm (Fin (vertices h))) (hi : i≤h) (right : Bool) :
    Set.InjOn (fun t : Triple (Fin (vertices h))=>if right then t.2.2 else t.2.1) ↑(layer (atPos p) h i) := by
  intro a ha b hb eq
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg (sample (atPos p) i) (sampleInj p hi right hj hk eq)

theorem groupBound {h i z : ℕ} (p : Equiv.Perm (Fin (vertices h))) (hi : i≤h) (hz : 0<z) (g : Fin z) (right : Bool) :
    ((layer (atPos p) h i).filter (fun t=>(if right then t.2.2 else t.2.1).val%z=g.val)).card≤vertices h/z+1 := by
  let f (t : Triple (Fin (vertices h))) := if right then t.2.2 else t.2.1
  apply le_trans _ (CoverCapacity.groupsSmall (a:=vertices h) hz g)
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (Finset.mem_filter.mp ht).2⟩
  · intro a ha b hb eq
    exact headInj p hi right (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq

def Valid (n h z : ℕ) (size quota : ℕ→Widths) :=
  ∀i≤h,(∀p<z,∀q<z,quota i p q≤size i p q) ∧ total z (quota i)=TourHierarchy.slots h i ∧
    (∀p<z,rowSize z (quota i) p≤n/z+1) ∧ (∀q<z,offset (fun p=>quota i p q) z≤n/z+1)

theorem trueQuotas {h z : ℕ} (E : Arcs (vertices h)) (hz : 0<z) (p : Equiv.Perm (Fin (vertices h)))
    (C : Consistent E (layer (atPos p) h)) :
    Valid (vertices h) h z (fun i=>amount (domain E i) z) (fun i=>amount (layer (atPos p) h i) z) := by
  intro i hi
  refine ⟨?_,(totalEq _ hz).trans (layerSize p hi),?_,?_⟩
  · intro a _ b _
    apply Finset.card_le_card
    intro t ht
    obtain ⟨inside,group⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(memDomain hi E t).2 (C.domain i hi t inside),group⟩
  · intro a ha;rw [row _ hz];exact groupBound p hi hz ⟨a,ha⟩ false
  · intro a ha;rw [col _ hz];exact groupBound p hi hz ⟨a,ha⟩ true

end Ssc.TourPart


