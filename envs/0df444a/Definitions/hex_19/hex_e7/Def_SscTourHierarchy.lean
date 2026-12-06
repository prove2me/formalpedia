-- Prove2me | Definitions.hex_19.hex_e7.Def_SscTourHierarchy
-- name    : SscTourHierarchy
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.087508+00:00
-- url     : https://prove2.me/theorems/19e7e61c-f566-5ea3-a7be-d673e979a5ee
-- title:
--   Hierarchical witnesses for a tour
-- statement:
--   Extract triples from a rooted permutation and recover a spanning directed cycle from consistent layers.

import Definitions.hex_7c.hex_de.Def_SscTourWalk

namespace Ssc.TourHierarchy

open TourWalk

abbrev Triple (V : Type*) := V × V × V
def half {V : Type*} (t : Triple V) (right : Bool) : V×V :=
  if right then (t.2.1,t.2.2) else (t.1,t.2.1)
def ends {V : Type*} (t : Triple V) := (t.1,t.2.2)

def stride (i : ℕ) := 2^(i+1)
def slots (h i : ℕ) := 2^(h-i)
def limit (h : ℕ) := stride h
abbrev vertices (h : ℕ) := limit h+1
def sample {V : Type*} (w : ℕ→V) (i j : ℕ) : Triple V :=
  (w (j*stride i), w (j*stride i+2^i),w ((j+1)*stride i))
def layer {V : Type*} [DecidableEq V] (w : ℕ→V) (h i : ℕ) : Finset (Triple V) :=
  (Finset.range (slots h i)).image (sample w i)

theorem stridePos (i : ℕ) : 0<stride i := Nat.two_pow_pos _
theorem strideSucc (i : ℕ) : stride (i+1)=2*stride i := by unfold stride;rw [pow_succ (2:ℕ) (i+1),Nat.mul_comm]
theorem doubleHalf (i : ℕ) : 2^i+2^i=stride i := by unfold stride;rw [pow_succ];omega
theorem slotsMul {i h : ℕ} (within : i≤h) : slots h i*stride i=limit h := by
  simp only [slots,stride,limit,←pow_add]
  congr 1;omega
theorem slotsNext {i h : ℕ} (within : i<h) : slots h i=2*slots h (i+1) := by
  have e : h-i=(h-(i+1))+1 := by omega
  simp only [slots,e,pow_succ,Nat.mul_comm]
theorem fit {i j h : ℕ} (hi : i≤h) (hj : j<slots h i) : (j+1)*stride i≤limit h :=
  (Nat.mul_le_mul_right _ hj).trans_eq (slotsMul hi)

def Candidate {h : ℕ} (E : Arcs (vertices h)) (i : ℕ) (t : Triple (Fin (vertices h))) :=
  Reaches (fun a b=>(a,b)∈E) (2^i) t.1 t.2.1 ∧
  Reaches (fun a b=>(a,b)∈E) (2^i) t.2.1 t.2.2 ∧
  (i=h → t.1=0 ∧ (t.2.2,0)∈E)

def Selected {V : Type*} (Z : Finset (Triple V)) (a b : V) := ∃t∈Z,∃side : Bool,half t side=(a,b)

structure Consistent {h : ℕ} (E : Arcs (vertices h)) (Z : ℕ→Finset (Triple (Fin (vertices h)))) : Prop where
  root : (Z h).Nonempty
  domain : ∀i≤h,∀t∈Z i,Candidate E i t
  halves : ∀i<h,∀t∈Z (i+1),∀side,∃u∈Z i,ends u=half t side
  first : ∀a,¬Selected (Z 0) a 0
  pred : ∀a b v,Selected (Z 0) a v→Selected (Z 0) b v→a=b

theorem bottom {h : ℕ} {E : Arcs (vertices h)} {Z : ℕ→Finset (Triple (Fin (vertices h)))}
    (C : Consistent E Z) (a b) (selected : Selected (Z 0) a b) : (a,b)∈E := by
  obtain ⟨t,mem,s,eq⟩ := selected
  have dom := C.domain 0 (Nat.zero_le _) t mem
  cases s
  · change (t.1,t.2.1)=(a,b) at eq
    exact eq ▸ (single (E:=fun x y=>(x,y)∈E)).mp dom.1
  · change (t.2.1,t.2.2)=(a,b) at eq
    exact eq ▸ (single (E:=fun x y=>(x,y)∈E)).mp dom.2.1

theorem expands {h : ℕ} {E : Arcs (vertices h)} {Z : ℕ→Finset (Triple (Fin (vertices h)))}
    (C : Consistent E Z) : ∀i≤h,∀t∈Z i,Reaches (Selected (Z 0)) (stride i) t.1 t.2.2 := by
  intro i
  induction i with
  | zero =>
    intro _ t ht
    exact join (k:=1) (l:=1) (one ⟨t,ht,false,rfl⟩) (one ⟨t,ht,true,rfl⟩)
  | succ i ih =>
    intro within t ht
    obtain ⟨l,hl,el⟩ := C.halves i (by omega) t ht false
    obtain ⟨r,hr,er⟩ := C.halves i (by omega) t ht true
    have left := ih (by omega) l hl
    have right := ih (by omega) r hr
    change (l.1,l.2.2)=(t.1,t.2.1) at el
    change (r.1,r.2.2)=(t.2.1,t.2.2) at er
    rw [Prod.mk.injEq] at el er
    rw [el.1,el.2] at left
    rw [er.1,er.2] at right
    simpa only [strideSucc,two_mul] using join left right

theorem sound {h : ℕ} {E : Arcs (vertices h)} {Z : ℕ→Finset (Triple (Fin (vertices h)))}
    (C : Consistent E Z) : Hamiltonian E := by
  obtain ⟨t,ht⟩ := C.root
  obtain ⟨r,close⟩ := (C.domain h le_rfl _ ht).2.2 rfl
  have walk := expands C h le_rfl t ht
  rw [r] at walk
  exact (RootTour.path E).1 (tour E _ walk C.first C.pred (bottom C) close)

theorem leftChild {V : Type*} (w : ℕ→V) (i j : ℕ) :
    ends (sample w i (2*j))=half (sample w (i+1) j) false := by
  simp only [ends,half,sample,strideSucc,Bool.false_eq_true,if_false]
  congr 1 <;> congr 1 <;> simp only [stride] <;> ring

theorem rightChild {V : Type*} (w : ℕ→V) (i j : ℕ) :
    ends (sample w i (2*j+1))=half (sample w (i+1) j) true := by
  simp only [ends,half,sample,strideSucc,if_true]
  congr 1 <;> congr 1 <;> simp only [stride] <;> ring

theorem actualDomain {h : ℕ} (E : Arcs (vertices h)) (p : Equiv.Perm (Fin (vertices h)))
    (root : p 0=0) (path : pathAlong E p) (close : (p (Fin.last (limit h)),0)∈E)
    {i j : ℕ} (hi : i≤h) (hj : j<slots h i) : Candidate E i (sample (atPos p) i j) := by
  have top := fit hi hj
  have endIndex : j*stride i+2^i+2^i=(j+1)*stride i := by rw [Nat.add_assoc,doubleHalf,Nat.add_mul,one_mul]
  have endFit : j*stride i+2^i+2^i≤limit h := by rw [endIndex];exact top
  have midFit := (Nat.le_add_right (j*stride i+2^i) (2^i)).trans endFit
  have walk : ∀k<limit h,(atPos p k,atPos p (k+1))∈E := atPos_path path
  refine ⟨segment (E:=fun x y=>(x,y)∈E) (w:=atPos p) walk (j*stride i) (2^i) midFit,?_,?_⟩
  · have seg := segment (E:=fun x y=>(x,y)∈E) (w:=atPos p) walk (j*stride i+2^i) (2^i) endFit
    simpa only [sample,←endIndex] using seg
  · rintro rfl
    have j0 : j=0 := by simpa only [slots,Nat.sub_self,pow_zero,Nat.lt_one_iff] using hj
    subst j
    have start : atPos p 0=0 := (atPos_val p 0).trans root
    have last : atPos p (limit i)=p (Fin.last (limit i)) := atPos_val p (Fin.last (limit i))
    have closed : (atPos p (limit i),0)∈E := by rw [last];exact close
    simp only [sample,zero_mul,zero_add,one_mul]
    constructor
    · exact start
    · exact closed

theorem bottomStep {V : Type*} [DecidableEq V] {w : ℕ→V} {h : ℕ} {a b : V}
    (sel : Selected (layer w h 0) a b) : ∃k<limit h,w k=a ∧ w (k+1)=b := by
  obtain ⟨t,ht,s,e⟩ := sel
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  have upper := fit (i:=0) (Nat.zero_le h) (Finset.mem_range.mp hj)
  change (j+1)*2≤limit h at upper
  cases s
  · change (w (j*2),w (j*2+1))=(a,b) at e
    exact ⟨_,by omega,Prod.mk.inj e⟩
  · change (w (j*2+1),w ((j+1)*2))=(a,b) at e
    have same : (j+1)*2=j*2+1+1 := by omega
    exact ⟨_,by omega,(Prod.mk.inj e).1,by rw [←same];exact (Prod.mk.inj e).2⟩

theorem complete {h : ℕ} (E : Arcs (vertices h)) (p : Equiv.Perm (Fin (vertices h)))
    (root : p 0=0) (path : pathAlong E p) (close : (p (Fin.last (limit h)),0)∈E) :
    Consistent E (layer (atPos p) h) := by
  let w := atPos p
  have first : w 0=0 := (atPos_val p 0).trans root
  constructor
  · exact ⟨sample w h 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.two_pow_pos _),rfl⟩⟩
  · intro i hi t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact actualDomain E p root path close hi (Finset.mem_range.mp hj)
  · intro i hi t ht side
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have small := Finset.mem_range.mp hj
    have twice := slotsNext hi
    cases side
    · exact ⟨_,Finset.mem_image.mpr ⟨2*j,Finset.mem_range.mpr (by omega),rfl⟩,leftChild ..⟩
    · exact ⟨_,Finset.mem_image.mpr ⟨2*j+1,Finset.mem_range.mpr (by omega),rfl⟩,rightChild ..⟩
  · intro a inRoot
    obtain ⟨j,small,_,eq⟩ := bottomStep inRoot
    have same := (atPos_inj p (by omega : j+1≤limit h) (Nat.zero_le _)).mp (eq.trans first.symm)
    omega
  · intro a b v sa sb
    obtain ⟨i,hi,ai,iv⟩ := bottomStep sa
    obtain ⟨j,hj,bj,jv⟩ := bottomStep sb
    have eq := (atPos_inj p (by omega : i+1≤limit h) (by omega : j+1≤limit h)).1 (iv.trans jv.symm)
    have same : i=j := by omega
    subst j
    exact ai.symm.trans bj

end Ssc.TourHierarchy


