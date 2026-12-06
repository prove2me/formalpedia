-- Prove2me | Definitions.hex_1f.hex_d9.Def_SscTourPool
-- name    : SscTourPool
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:07.413026+00:00
-- url     : https://prove2.me/theorems/1fd9b073-8579-58b7-863d-80998842ad53
-- title:
--   Candidate triples at each level
-- statement:
--   Number triples and use exact-length reachability to test candidates and to bound their population.

import Definitions.hex_cf.hex_39.Def_SscTourReach
import Definitions.hex_19.hex_e7.Def_SscTourHierarchy
import Definitions.hex_4f.hex_af.Def_SscCoverPool

namespace Ssc.TourPool

open D1 WordCode WordFunction WordSelection SetMask TapeTask CoverTests TourHierarchy TourReach

def index (n : ℕ) : Triple (Fin n) ≃ Fin (n*(n*n)) :=
  ((Equiv.refl (Fin n)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def source (n t : ℕ) := t/(n*n)
def middle (n t : ℕ) := t%(n*n)/n
def finish (n t : ℕ) := t%(n*n)%n
def lengthAt (n i : ℕ) := min n (2^i)
def good (n h i : ℕ) (data : List Bool) (t : ℕ) :=
  let a := source n t
  let b := middle n t
  let c := finish n t
  let k := lengthAt n i
  reachable n data a b k && reachable n data b c k &&
    (!decide (i=h) || (decide (a=0) && isArc n data c 0))
def flag (n z h i p q : ℕ) (data : List Bool) (t : ℕ) :=
  decide (middle n t%z=p) && decide (finish n t%z=q) && good n h i data t
def pool (n z h i p q : ℕ) (data : List Bool) := members (n*(n*n)) (flag n z h i p q data)
def domain {h : ℕ} (E : Arcs (vertices h)) (i : ℕ) :=
  (members (vertices h*(vertices h*vertices h)) (good (vertices h) h i (word E))).map (index _).symm.toEmbedding

variable {b : ℕ} {n z h i p q t : Store b→ℕ} {v : Store b→List Bool}

def sourceCode (N : Number n) (T : Number t) : Number (fun s=>source (n s) (t s)) := quotient T (times N N)
def middleCode (N : Number n) (T : Number t) : Number (fun s=>middle (n s) (t s)) := quotient (remainder T (times N N)) N
def finishCode (N : Number n) (T : Number t) : Number (fun s=>finish (n s) (t s)) := remainder (remainder T (times N N)) N
def lenCode (N : Number n) (I : Number i) : Number (fun s=>lengthAt (n s) (i s)) := cappedPower (constant 2) I N
noncomputable def test (N : Number n) (H : Number h) (I : Number i) (V : Routine v) (T : Number t) :
    Truth (fun s=>good (n s) (h s) (i s) (v s) (t s)) :=
  let a := sourceCode N T
  let b := middleCode N T
  let c := finishCode N T
  let k := lenCode N I
  conj (conj (TourReach.code N V a b k) (TourReach.code N V b c k))
    (disj (neg (eqTest I H)) (conj (eqTest a (constant 0)) (arcCode N V c (constant 0))))
noncomputable def flagCode (N : Number n) (Z : Number z) (H : Number h) (I : Number i) (P : Number p) (Q : Number q) (V : Routine v) (T : Number t) :
    Truth (fun s=>flag (n s) (z s) (h s) (i s) (p s) (q s) (v s) (t s)) :=
  conj (conj (eqTest (remainder (middleCode N T) Z) P) (eqTest (remainder (finishCode N T) Z) Q)) (test N H I V T)

theorem bounds {i h : ℕ} (hi : i≤h) : lengthAt (vertices h) i=2^i := by
  have b := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ_of_le hi)
  exact Nat.min_eq_right (b.trans (Nat.le_succ _))

theorem semantic {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (t : Fin (vertices h*(vertices h*vertices h))) :
    good (vertices h) h i (word E) t.val=true ↔ Candidate E i ((index _).symm t) := by
  let v := vertices h
  let u := (index v).symm t
  have aa : source v t.val=u.1.val := rfl
  have bb : middle v t.val=u.2.1.val := rfl
  have cc : finish v t.val=u.2.2.val := rfl
  change (reachable v (word E) (source v t.val) (middle v t.val) (lengthAt v i) &&
    reachable v (word E) (middle v t.val) (finish v t.val) (lengthAt v i) &&
    (!decide (i=h) || (decide (source v t.val=0) && isArc v (word E) (finish v t.val) 0)))=true ↔ Candidate E i u
  rw [aa,bb,cc,bounds hi]
  have close : isArc v (word E) u.2.2.val 0=decide ((u.2.2,0)∈E) := arc E u.2.2 0
  rw [close]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    TourReach.correct,Candidate,Fin.val_eq_zero_iff]
  tauto

theorem memDomain {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (t : Triple (Fin (vertices h))) :
    t∈domain E i ↔ Candidate E i t := by
  simp only [domain,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨s,hs,rfl⟩;exact (semantic hi E s).1 ((Finset.mem_filter.mp hs).2)
  · intro ok
    let j := index _ t
    have same : (index _).symm j=t := (index _).symm_apply_apply _
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(semantic hi E j).2 (same.symm ▸ ok)⟩,same⟩

theorem membership {h i : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (z p q : ℕ) (j : Fin (vertices h*(vertices h*vertices h))) :
    j∈pool (vertices h) z h i p q (word E) ↔
      let t := (index _).symm j
      t.2.1.val%z=p ∧ t.2.2.val%z=q ∧ t∈domain E i := by
  have test_ : j∈pool (vertices h) z h i p q (word E) ↔ flag (vertices h) z h i p q (word E) j.val=true := by
    change j∈Finset.univ.filter _ ↔ _
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  rw [test_]
  simp only [flag,Bool.and_eq_true,decide_eq_true_eq,semantic hi,memDomain hi]
  exact and_assoc

def paths {n : ℕ} (E : Arcs n) (k : ℕ) : Finset (Triple (Fin n)) :=
  Finset.univ.biUnion (fun a=>(verticesAt E a k).biUnion (fun b=>(verticesAt E b k).image (fun c=>(a,b,c))))

theorem pathCount {n d : ℕ} (E : Arcs n) (degree : ∀a,(out E a).card≤d) (k : ℕ) :
    (paths E k).card≤n*d^(k+k) := by
  let mid (a b : Fin n) := (verticesAt E b k).image (fun c=>(a,b,c))
  have per (a : Fin n) : ((verticesAt E a k).biUnion (mid a)).card≤d^k*d^k := calc
    _ ≤ ∑ b∈verticesAt E a k,(mid a b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b∈verticesAt E a k,d^k := Finset.sum_le_sum (fun b _=>Finset.card_image_le.trans (TourReach.count E degree b k))
    _ = (verticesAt E a k).card*d^k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (TourReach.count E degree a k)
  calc
    _ ≤ ∑ a : Fin n,((verticesAt E a k).biUnion (mid a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin n,d^k*d^k := Finset.sum_le_sum (fun a _=>per a)
    _ = _ := by simp [pow_add]

theorem domainSize {h i d : ℕ} (hi : i≤h) (E : Arcs (vertices h)) (degree : ∀a,(out E a).card≤d) :
    (domain E i).card≤min ((vertices h)^3) ((vertices h)*d^(stride i)) := by
  apply le_min
  · simpa [pow_succ,Nat.mul_assoc] using Finset.card_le_univ (domain E i)
  · refine (Finset.card_le_card (t:=paths E (2^i)) ?_).trans ?_
    · intro t ht
      obtain ⟨l,r,_⟩ := (memDomain hi E t).1 ht
      exact Finset.mem_biUnion.mpr ⟨t.1,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨t.2.1,
        (iffWalk ..).2 l,Finset.mem_image.mpr ⟨t.2.2,(iffWalk ..).2 r,rfl⟩⟩⟩
    · rw [←doubleHalf];exact pathCount E degree _

end Ssc.TourPool


