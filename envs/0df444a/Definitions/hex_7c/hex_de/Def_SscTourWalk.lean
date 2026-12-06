-- Prove2me | Definitions.hex_7c.hex_de.Def_SscTourWalk
-- name    : SscTourWalk
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:07.615838+00:00
-- url     : https://prove2.me/theorems/7cdef8c1-1c87-5437-b522-39515e6313ad
-- title:
--   Rooted walks with unique predecessors
-- statement:
--   Show that a walk of the required length with the stated indegree conditions visits all vertices.

import Definitions.hex_1b.hex_f8.Def_SscRootTour

namespace Ssc.TourWalk

variable {V : Type*}

def Reaches (E : V→V→Prop) (k : ℕ) (a b : V) : Prop :=
  ∃f : ℕ→V,f 0=a ∧ f k=b ∧ ∀i<k,E (f i) (f (i+1))

theorem zero (E : V→V→Prop) (a : V) : Reaches E 0 a a := ⟨fun _=>a,rfl,rfl,by omega⟩

theorem one {E : V→V→Prop} {a b : V} (e : E a b) : Reaches E 1 a b :=
  ⟨fun i=>if i=0 then a else b,by simp,by simp,by
    intro i h
    obtain rfl : i=0 := by omega
    simpa using e⟩

theorem single {E : V→V→Prop} {a b : V} : Reaches E 1 a b ↔ E a b := by
  constructor
  · rintro ⟨f,rfl,rfl,h⟩;exact h 0 (by omega)
  · exact one

theorem join {E : V→V→Prop} {a b c : V} {k l : ℕ}
    (left : Reaches E k a b) (right : Reaches E l b c) : Reaches E (k+l) a c := by
  obtain ⟨f,f0,fk,ef⟩ := left
  obtain ⟨g,g0,gl,eg⟩ := right
  let w (i : ℕ) := if i≤k then f i else g (i-k)
  have leftVal (i : ℕ) (hi : i≤k) : w i=f i := if_pos hi
  have rightVal (i : ℕ) (hi : k≤ i) : w i=g (i-k) := by
    rcases hi.eq_or_lt with eq|lt
    · subst i;simp [w,fk,g0]
    · exact if_neg (by omega)
  refine ⟨w,(leftVal 0 (by omega)).trans f0,?_,?_⟩
  · rw [rightVal _ (by omega),Nat.add_sub_cancel_left,gl]
  · intro i hi
    by_cases before : i<k
    · rw [leftVal _ before.le,leftVal _ (by omega)]
      exact ef i before
    · have idx : i+1-k=(i-k)+1 := by omega
      rw [rightVal _ (by omega),rightVal _ (by omega),idx]
      exact eg _ (by omega)

theorem segment {E : V→V→Prop} {w : ℕ→V} {m : ℕ} (walk : ∀i<m,E (w i) (w (i+1)))
    (a k : ℕ) (bound : a+k≤m) : Reaches E k (w a) (w (a+k)) :=
  ⟨fun i=>w (a+i),by simp,rfl,fun i hi=>by simpa only [Nat.add_assoc] using walk (a+i) (by omega)⟩

theorem distinct {m : ℕ} {w : ℕ→V} {R : V→V→Prop}
    (step : ∀i<m,R (w i) (w (i+1))) (first : ∀a,¬R a (w 0))
    (pred : ∀a b v,R a v→R b v→a=b) :
    ∀j≤m,∀i<j,w i≠w j := by
  intro j
  induction j with
  | zero => intros;omega
  | succ j ih =>
    intro hj i hi e
    cases i with
    | zero => exact first _ (e.symm ▸ step j (by omega) : R (w j) (w 0))
    | succ i =>
      have back : R (w i) (w (j+1)) := e ▸ step i (by omega)
      exact ih (by omega) i (by omega) (pred _ _ _ back (step j (by omega)))

theorem tour {m : ℕ} (E : Arcs (m+1)) {r last : Fin (m+1)} (R : Fin (m+1)→Fin (m+1)→Prop)
    (walk : Reaches R m r last) (first : ∀a,¬R a r) (pred : ∀a b v,R a v→R b v→a=b)
    (edges : ∀a b,R a b→(a,b)∈E) (close : (last,r)∈E) : RootTour.initial E r := by
  obtain ⟨w,rfl,rfl,steps⟩ := walk
  have dis := distinct steps first pred
  let f (i : Fin (m+1)) := w i.val
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a.val b.val with lt|same|gt
    · exact False.elim (dis _ (by have := b.isLt;omega) _ lt eq)
    · exact Fin.ext same
    · exact False.elim (dis _ (by have := a.isLt;omega) _ gt eq.symm)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  exact ⟨p,rfl,fun i=>edges _ _ (steps i.val i.isLt),close⟩

def atPos {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (i : ℕ) := p ⟨min i m,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem atPos_val {m : ℕ} (p : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) : atPos p i.val=p i := by
  unfold atPos;congr 1;apply Fin.ext;exact min_eq_left (by have := i.isLt;omega)

theorem atPos_inj {m : ℕ} (p : Equiv.Perm (Fin (m+1))) {i j : ℕ} (hi : i≤m) (hj : j≤m) :
    atPos p i=atPos p j ↔ i=j := by
  constructor
  · intro eq
    have v := congrArg Fin.val (p.injective eq)
    change min i m=min j m at v
    simpa only [min_eq_left hi,min_eq_left hj] using v
  · rintro rfl;rfl

theorem atPos_path {m : ℕ} {E : Arcs (m+1)} {p : Equiv.Perm (Fin (m+1))} (path : pathAlong E p) :
    ∀i<m,(atPos p i,atPos p (i+1))∈E := by
  intro i hi
  let j : Fin m := ⟨i,hi⟩
  exact (atPos_val p j.castSucc).symm ▸ (atPos_val p j.succ).symm ▸ path j

end Ssc.TourWalk


