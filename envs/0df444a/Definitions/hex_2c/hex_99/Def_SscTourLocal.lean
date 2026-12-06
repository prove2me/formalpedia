-- Prove2me | Definitions.hex_2c.hex_99.Def_SscTourLocal
-- name    : SscTourLocal
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:43.188249+00:00
-- url     : https://prove2.me/theorems/2c99fc9e-51c0-568f-8f84-d70ad7cc421f
-- title:
--   Local predecessor and refinement tests
-- statement:
--   Verify the local predicates equivalent to the bottom and inter-level consistency conditions.

import Definitions.hex_1f.hex_d9.Def_SscTourPool

namespace Ssc.TourLocal

open D1 WordCode WordFunction SetMask TapeTask CoverMasks CoverQueryTask TourHierarchy TourPool

def pairOK (n : ℕ) (parent : Bool) (t a b : ℕ) :=
  if parent then (decide (source n t=a) && decide (middle n t=b)) ||
    (decide (middle n t=a) && decide (finish n t=b))
  else decide (source n t=a) && decide (finish n t=b)
def link (n : ℕ) (mask : List Bool) (parent : Bool) (a b : ℕ) :=
  decide (0<tally (n*(n*n)) (fun t=>atBit mask t && pairOK n parent t a b))
def every (n : ℕ) (f : ℕ→Bool) := decide (tally n (fun j=> !f j)=0)
def level (n : ℕ) (data : List Bool) (i b : ℕ) := every n (fun a=>
  !link n (row data (i+1)) true a b || link n (row data i) false a b)
def vertex (n h : ℕ) (data : List Bool) (b : ℕ) :=
  decide (tally n (fun a=>link n (row data 0) true a b)≤ (if b=0 then 0 else 1)) && every h (fun i=>level n data i b)
def check (n h z g : ℕ) (data : List Bool) := every n (fun b=> !decide (b%z=g) || vertex n h data b)

variable {b : ℕ} {n h z g i u v t : Store b→ℕ} {x : Store b→List Bool}
def pairCode (N : Number n) (parent : Bool) (T : Number t) (A : Number u) (B : Number v) :
    Truth (fun s=>pairOK (n s) parent (t s) (u s) (v s)) := by
  let a := sourceCode N T
  let b := middleCode N T
  let c := finishCode N T
  cases parent
  · exact conj (eqTest a A) (eqTest c B)
  · exact disj (conj (eqTest a A) (eqTest b B)) (conj (eqTest b A) (eqTest c B))
noncomputable def linkCode (N : Number n) (X : Routine x) (parent : Bool) (A : Number u) (B : Number v) :
    Truth (fun s=>link (n s) (x s) parent (u s) (v s)) := by
  let j := headIndex b
  apply (any (conj (get (lift X) j) (pairCode (lift N) parent j (lift A) (lift B))) (times N (times N N))).convert
  intro s;simp only [link,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def allCode {f : Store (b+1)→Bool} (N : Number n) (F : Truth f) :
    Truth (fun s=>every (n s) (fun j=>f (Fin.cons (natWord j) s))) := none (neg F) N
noncomputable def levelCode (N : Number n) (X : Routine x) (I : Number i) (B : Number v) :
    Truth (fun s=>level (n s) (x s) (i s) (v s)) := by
  let a := headIndex b
  let old := linkCode (lift N) (lift (indexWord X (plus I (constant 1)))) true a (lift B)
  let new_ := linkCode (lift N) (lift (indexWord X I)) false a (lift B)
  apply (allCode N (disj (neg old) new_)).convert
  intro s;simp only [level,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def vertexCode (N : Number n) (H : Number h) (X : Routine x) (B : Number v) :
    Truth (fun s=>vertex (n s) (h s) (x s) (v s)) := by
  let a := headIndex b
  let count := number (linkCode (lift N) (lift (indexWord X (constant 0))) true a (lift B)) N
  let cap : Number (fun s=>if v s=0 then 0 else 1) := by
    apply (whenTrue (eqTest B (constant 0)) (constant 0) (constant 1)).convert
    intro s;by_cases eq : v s=0 <;> simp [eq]
  apply (conj (leTest count cap) (allCode H (levelCode (lift N) (lift X) a (lift B)))).convert
  intro s;simp only [vertex,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def checkCode (N : Number n) (H : Number h) (Z : Number z) (G : Number g) (X : Routine x) :
    Truth (fun s=>check (n s) (h s) (z s) (g s) (x s)) := by
  let j := headIndex b
  let sameGroup := eqTest (remainder j (lift Z)) (lift G)
  apply (allCode N (disj (neg sameGroup) (vertexCode (lift N) (lift H) (lift X) j))).convert
  intro s;simp only [check,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem all {n : ℕ} (f : ℕ→Bool) : every n f=true ↔ ∀i : Fin n,f i.val=true := by simp [every,tallyZero]

def Pair {V : Type*} (Z : Finset (Triple V)) (parent : Bool) (a b : V) :=
  ∃t∈Z, if parent then ∃side,half t side=(a,b) else ends t=(a,b)

theorem parent {V : Type*} (Z : Finset (Triple V)) (a b : V) : Pair Z true a b ↔ Selected Z a b := Iff.rfl

theorem child {V : Type*} (Z : Finset (Triple V)) (a b : V) : Pair Z false a b ↔ ∃t∈Z,ends t=(a,b) := Iff.rfl

def Visible {n : ℕ} (z g : ℕ) (t : Triple (Fin n)) := t.2.1.val%z=g ∨ t.2.2.val%z=g

def Represents {n : ℕ} (Z : Finset (Triple (Fin n))) (z g : ℕ) (w : List Bool) :=
  ∀j : Fin (n*(n*n)),Visible z g ((index n).symm j)→(atBit w j.val=true ↔ (index n).symm j∈Z)

theorem localPair {n z g : ℕ} (Z : Finset (Triple (Fin n))) (w : List Bool) (repr : Represents Z z g w)
    (mode : Bool) (a b : Fin n) (group : b.val%z=g) : link n w mode a.val b.val=true ↔ Pair Z mode a b := by
  let admits (t : Triple (Fin n)) := if mode then ∃s,half t s=(a,b) else ends t=(a,b)
  have same (j : Fin (n*(n*n))) : pairOK n mode j.val a.val b.val=true ↔ admits ((index n).symm j) := by
    let t := (index n).symm j
    cases mode
    · change (decide (t.1.val=a.val) && decide (t.2.2.val=b.val))=true ↔ (t.1,t.2.2)=(a,b)
      simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,Prod.mk.injEq]
    · change ((decide (t.1.val=a.val) && decide (t.2.1.val=b.val)) ||
        (decide (t.2.1.val=a.val) && decide (t.2.2.val=b.val)))=true ↔ ∃s,half t s=(a,b)
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,Bool.exists_bool,half,
        Bool.false_eq_true,if_false,if_true,Prod.mk.injEq]
  have visible (t : Triple (Fin n)) (ht : admits t) : Visible z g t := by
    cases mode
    · change (t.1,t.2.2)=(a,b) at ht;exact Or.inr ((congrArg (fun l : Fin n=>l.val%z) (Prod.mk.inj ht).2).trans group)
    · obtain ⟨s,eq⟩ := ht
      cases s
      · change (t.1,t.2.1)=(a,b) at eq;exact Or.inl ((congrArg (fun l : Fin n=>l.val%z) (Prod.mk.inj eq).2).trans group)
      · change (t.2.1,t.2.2)=(a,b) at eq;exact Or.inr ((congrArg (fun l : Fin n=>l.val%z) (Prod.mk.inj eq).2).trans group)
  simp only [link,decide_eq_true_eq,tallyPos,Bool.and_eq_true,same]
  constructor
  · rintro ⟨j,bit,ok⟩;exact ⟨_,(repr _ (visible _ ok)).1 bit,ok⟩
  · rintro ⟨t,member,ok⟩
    let j := index n t
    have restore : (index n).symm j=t := (index n).symm_apply_apply _
    exact ⟨j,(repr _ (restore.symm ▸ visible t ok)).2 (restore.symm ▸ member),restore.symm ▸ ok⟩

def Local {n : ℕ} (Z : ℕ→Finset (Triple (Fin n))) (h z g : ℕ) :=
  ∀v : Fin n,v.val%z=g →
    ((v.val=0 → ∀a,¬Selected (Z 0) a v) ∧ (∀a b,Selected (Z 0) a v→Selected (Z 0) b v→a=b)) ∧
    ∀i<h,∀a,Selected (Z (i+1)) a v→∃t∈Z i,ends t=(a,v)

theorem capIff {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    S.card≤(if v.val=0 then 0 else 1) ↔ (v.val=0 → ∀a,a∉S) ∧ (∀a b,a∈S→b∈S→a=b) := by
  by_cases zero : v.val=0
  · simp only [zero,if_true,Nat.le_zero_eq,Finset.card_eq_zero,true_implies]
    constructor
    · rintro rfl;simp
    · rintro ⟨empty,_⟩;exact Finset.eq_empty_iff_forall_notMem.mpr empty
  · simp only [zero,if_false,false_implies,true_and,Finset.card_le_one]
    tauto

theorem checkIff {n h z g : ℕ} (Z : ℕ→Finset (Triple (Fin n))) (data : List Bool)
    (eligible : ∀i≤h,Represents (Z i) z g (row data i)) : check n h z g data=true ↔ Local Z h z g := by
  classical
  have per (v : Fin n) (hit : v.val%z=g) :
      vertex n h data v.val=true ↔
       ((v.val=0 → ∀a,¬Selected (Z 0) a v) ∧ (∀a b,Selected (Z 0) a v→Selected (Z 0) b v→a=b)) ∧
       ∀i<h,∀a,Selected (Z (i+1)) a v→∃t∈Z i,ends t=(a,v) := by
    let S := Finset.univ.filter (fun a=>Selected (Z 0) a v)
    have num := tallyCard (fun a=>link n (row data 0) true a v.val) S (fun a=>by
      simpa [S,parent] using localPair (Z 0) _ (eligible 0 (Nat.zero_le _)) true a v hit)
    simp only [vertex,Bool.and_eq_true,decide_eq_true_eq,num,capIff,all]
    constructor
    · rintro ⟨deg,steps⟩
      refine ⟨by simpa [S] using deg,?_⟩
      intro i hi a old
      have yes := (localPair _ _ (eligible (i+1) hi) true a v hit).2 old
      have test := (all _).1 (steps ⟨i,hi⟩) a
      change (!link n (row data (i+1)) true a.val v.val || link n (row data i) false a.val v.val)=true at test
      rw [yes] at test
      exact (localPair _ _ (eligible i hi.le) false a v hit).1 (by simpa using test)
    · rintro ⟨deg,steps⟩
      refine ⟨by simpa [S] using deg,?_⟩
      intro i
      apply (all _).2
      intro a
      have yes := localPair _ _ (eligible (i.val+1) i.isLt) true a v hit
      have new_ := localPair _ _ (eligible i.val i.isLt.le) false a v hit
      change (!link n (row data (i.val+1)) true a.val v.val || link n (row data i.val) false a.val v.val)=true
      cases e : link n (row data (i.val+1)) true a.val v.val
      · rfl
      · simpa using new_.2 (steps _ i.isLt a (yes.1 e))
  rw [check,all]
  constructor
  · intro good v hv
    have hv' := good v;change (!decide (v.val%z=g) || vertex n h data v.val)=true at hv'
    exact (per v hv).1 (by simpa [hv] using hv')
  · intro good v
    by_cases hv : v.val%z=g
    · simpa [hv] using (per v hv).2 (good v hv)
    · simp [hv]

theorem fromHierarchy {h z : ℕ} {E : Arcs (vertices h)} {Z : ℕ→Finset (Triple (Fin (vertices h)))}
    (C : Consistent E Z) (g : ℕ) : Local Z h z g := by
  intro v _
  refine ⟨⟨?_,fun a b=>C.pred a b v⟩,?_⟩
  · intro hv a;exact (Fin.ext hv : v=0).symm ▸ C.first a
  · rintro i hi a ⟨t,ht,side,e⟩
    obtain ⟨u,hu,eq⟩ := C.halves i hi t ht side
    exact ⟨u,hu,eq.trans e⟩

theorem toHierarchy {h z : ℕ} (E : Arcs (vertices h)) (Z : ℕ→Finset (Triple (Fin (vertices h)))) (hz : 0<z)
    (rt : (Z h).Nonempty) (dom : ∀i≤h,∀t∈Z i,Candidate E i t) (all_ : ∀g<z,Local Z h z g) : Consistent E Z := by
  have atV (v : Fin (vertices h)) := all_ _ (Nat.mod_lt v.val hz) v rfl
  refine ⟨rt,dom,?_,?_,?_⟩
  · intro i hi t ht s
    let e := half t s
    exact (atV e.2).2 i hi e.1 ⟨t,ht,s,rfl⟩
  · exact (atV 0).1.1 rfl
  · exact fun a b v=>(atV v).1.2 a b

end Ssc.TourLocal


