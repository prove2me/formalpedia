-- Prove2me | Definitions.hex_75.hex_22.Def_SscTourWitness
-- name    : SscTourWitness
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:42.772574+00:00
-- url     : https://prove2.me/theorems/7522a5dc-eead-50e7-90ef-63c7bdd0ef71
-- title:
--   Witnesses represented by the network
-- statement:
--   Represent the triples of every tour, extract candidate triples from assignments and prove that an admissible root is nonempty.

import Definitions.hex_8e.hex_a5.Def_SscTourSelection

set_option maxHeartbeats 1200000

namespace Ssc.TourWitness

open D1 WordCode WordFunction WordSelection SetMask TapeTask Segments GridPorts TourHierarchy
open TourPool TourFields TourGate TourWires TourSelection

abbrev Encoder := ∀(n r : ℕ) (T : Finset (Fin n)),T.card=r →
  ∃a : List Bool,a.length=BlockDigits.width n r ∧ BlockChoice.take n r a=T

theorem pack (encode : Encoder) (k : List Bool) (A : ℕ→Finset ℕ)
    (card : ∀i≤height k,∀p<z k,∀q<z k,(wanted k i p q (A i)).card=quota k i p q) :
    ∃xs : ℕ→ℕ→List Bool,(∀p q,(xs p q).length=TourFields.width k p q) ∧
      ∀i≤height k,∀p<z k,∀q<z k,∀t,picked k i p q (xs p q) t=true ↔ t∈A i ∧ t∈labels k i p q := by
  classical
  have choices (i p q : ℕ) : ∃w : List Bool,w.length=unit k i p q ∧
      (i≤height k → p<z k → q<z k → BlockChoice.take (TourFields.sizeOf k i p q) (quota k i p q) w=wanted k i p q (A i)) := by
    by_cases ok : i≤height k ∧ p<z k ∧ q<z k
    · obtain ⟨w,len,h⟩ := encode _ _ _ (card _ ok.1 _ ok.2.1 _ ok.2.2)
      exact ⟨w,len,fun _ _ _=>h⟩
    · exact ⟨List.replicate (unit k i p q) false,by simp,fun a b c=>(ok ⟨a,b,c⟩).elim⟩
  choose piece lengths chosen using choices
  let xs (p q : ℕ) := concat (height k+1) (fun i=>piece i p q)
  have len (p q : ℕ) : (xs p q).length=TourFields.width k p q := by simp only [xs,Segments.length,lengths,TourFields.width,offsetAt]
  refine ⟨xs,len,?_⟩
  intro i hi p hp q hq t
  have slice : inner k i p q (xs p q)=piece i p q := by
    have eq := select (fun s=>piece s p q) (show i<height k+1 by omega)
    simpa only [lengths,inner,offsetAt,xs] using eq
  rw [positions,slice,chosen i p q hi hp hq,listed]
  change (∃j,j∈wanted k i p q (A i) ∧ label k i p q j=t) ↔ t∈A i ∧ ∃j,label k i p q j=t
  simp only [wanted,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,inA,rfl⟩;exact ⟨inA,j,rfl⟩
  · rintro ⟨inA,j,rfl⟩;exact ⟨j,inA,rfl⟩

theorem bitsOf (k : List Bool) (xs : ℕ→ℕ→List Bool) (len : ∀p q,(xs p q).length=TourFields.width k p q) :
    ∃x : Fin (total (z k) (wire k))→Bool,(∀p,leftGate k p.val (rowBits k x p)=true) ∧
      ∀p<z k,∀q<z k,actual k x p q=xs p q := by
  let words := build (z k) xs
  let x := GridBits.assignment (z:=z k) (f:=wire k) words
  have cellEq (p q : Fin (z k)) : bits x p.val q.val=words p.val q.val := GridBits.cell words p q (builtLen xs len ..)
  refine ⟨x,?_,?_⟩
  · intro p
    apply (leftIff k x p).2
    intro q
    rw [cellEq,cellEq]
    exact (primary xs len ..).trans (duplicate xs len q.isLt).symm
  · intro p hp q hq
    rw [actual,cellEq ⟨p,hp⟩ ⟨q,hq⟩]
    exact primary xs len ..

theorem chosenFlag {h i : ℕ} (E : Arcs (vertices h)) (hi : i≤h) (z : ℕ) (w : List Bool)
    (A : ℕ→ℕ→List Bool) (t : Triple (Fin (vertices h))) :
    t∈projection (vertices h) (key (vertices h) h z (TourReach.word E) w) A i → t∈domain E i := by
  let N := vertices h
  let k := key N h z (TourReach.word E) w
  let j := index N t
  have same : (index N).symm j=t := (index N).symm_apply_apply t
  intro ht
  have hit := (has k A i j).1 (same.symm ▸ ht)
  obtain ⟨a,_,eq⟩ := (positions ..).1 hit
  have listed_ := (listed k i _ _ j.val).2 ⟨a,eq⟩
  exact same ▸ ((cells hi E _ _ _ w j).1 listed_).2.2

theorem projectionEq {h : ℕ} (E : Arcs (vertices h)) (z : ℕ) (hz : 0<z) (w : List Bool)
    (Z : ℕ→Finset (Triple (Fin (vertices h)))) (dom : ∀i≤h,Z i⊆domain E i)
    (A : ℕ→ℕ→List Bool) :
    let k := key (vertices h) h z (TourReach.word E) w
    (∀i≤h,∀p<z,∀q<z,∀t,picked k i p q (A p q) t=true ↔ t∈codes (Z i) ∧ t∈labels k i p q) → ∀i≤h,projection (vertices h) k A i=Z i := by
  intro k decode i hi
  ext t
  let N := vertices h
  let j := index N t
  have same : (index N).symm j=t := (index N).symm_apply_apply t
  rw [←same,has,marked]
  have n_ : n k=N := nKey ..
  have z_ : TourFields.z k=z := zKey ..
  rw [n_,z_,decode i hi _ (Nat.mod_lt _ hz) _ (Nat.mod_lt _ hz),code,cells hi E]
  change ((index N).symm j∈Z i ∧ _ ∧ _ ∧ (index N).symm j∈domain E i) ↔ (index N).symm j∈Z i
  exact ⟨And.left,fun mem=>⟨mem,rfl,rfl,dom i hi mem⟩⟩

attribute [local irreducible] TourFields.picked TourFields.sizeOf BlockChoice.take TourFields.inner TourFields.quota TourFields.width TourFields.unit GridPorts.bits TourFields.choices TourSelection.actual TourSelection.projection TourSelection.marked

theorem nonemptyCell {h z : ℕ} (f : ℕ→Widths) (positive : 0<total z (f h)) : ∃p<z,∃q<z,0<f h p q := by
  by_contra! no
  have zero : total z (f h)=0 := by
    unfold total rowSize offset
    apply Finset.sum_eq_zero
    intro p hp
    exact Finset.sum_eq_zero (fun q hq=>Nat.eq_zero_of_le_zero (no p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq)))
  omega

theorem onePick (alu : BinaryMagnitude.Sound) (k : List Bool) (i p q : ℕ) (hi : i≤height k)
    (positive : 0<quota k i p q) (cap : quota k i p q≤TourFields.sizeOf k i p q)
    (raw : List Bool) (len : raw.length=TourFields.width k p q) :
    ∃j : Fin (TourFields.count k), j.val∈labels k i p q ∧ picked k i p q raw j.val=true := by
  let bits := inner k i p q raw
  have bsize := unitLen k i p q hi raw len
  unfold TourFields.unit at bsize
  change bits.length=BlockDigits.width (TourFields.sizeOf k i p q) (quota k i p q) at bsize
  have card := BlockChoice.cardinality alu cap bits bsize
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (positive.trans_le card.ge)
  let j := (choices k i p q).orderEmbOfFin (sizeEq k i p q).symm a
  have lbl : label k i p q a=j.val := rfl
  exact ⟨j,(listed k i p q j.val).2 ⟨a,lbl⟩,(positions k i p q raw j.val).2 ⟨a,ha,lbl⟩⟩

theorem rootFound (alu : BinaryMagnitude.Sound) {h : ℕ} (E : Arcs (vertices h)) (z : ℕ) (w : List Bool)
    : let k := key (vertices h) h z (TourReach.word E) w
      TourPart.Valid (vertices h) h z (TourFields.sizeOf k) (quota k) →
      ∀x : Fin (total (TourFields.z k) (wire k))→Bool,(projection (vertices h) k (actual k x) h).Nonempty := by
  intro k valid x
  obtain ⟨caps,tot,_,_⟩ := valid h le_rfl
  have pos : 0<total z (quota k h) := tot.symm ▸ Nat.two_pow_pos (h-h)
  obtain ⟨p,hp,q,hq,positive⟩ := nonemptyCell (quota k) pos
  have hEq : height k=h := hKey (vertices h) h z (TourReach.word E) w
  have nEq : n k=vertices h := nKey (vertices h) h z (TourReach.word E) w
  have zEq : TourFields.z k=z := zKey (vertices h) h z (TourReach.word E) w
  obtain ⟨id,inBlock,hit⟩ := onePick alu k h p q hEq.ge positive (caps p hp q hq)
    (actual k x p q) (actualLen k x p q)
  have num : TourFields.count k=vertices h*(vertices h*vertices h) := by simp only [TourFields.count,nEq]
  let j := id.cast num
  have groups := (cells (h:=h) (i:=h) le_rfl E z p q w j).1 inBlock
  have gp : middle (n k) j.val%(TourFields.z k)=p := by rw [nEq,zEq];exact groups.1
  have gq : finish (n k) j.val%(TourFields.z k)=q := by rw [nEq,zEq];exact groups.2.1
  have marked_ : marked k (actual k x) h j.val=true := by
    unfold marked;rw [gp,gq];exact hit
  exact ⟨(index (vertices h)).symm j,(has k (actual k x) h j).2 marked_⟩

end Ssc.TourWitness


