-- Prove2me | Definitions.hex_b8.hex_68.Def_SscTourPlan
-- name    : SscTourPlan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:41:06.293074+00:00
-- url     : https://prove2.me/theorems/b868bd02-7e38-5c85-803f-ea4880671643
-- title:
--   Preparing a sparse tour instance
-- statement:
--   Build the bounded-degree graph on a power of two plus one vertices and bound its size and branching.

import Definitions.hex_cc.hex_06.Def_SscTourPrepare
import Definitions.hex_3d.hex_7e.Def_SscTourFields

namespace Ssc.TourPlan

open D1 WordCode WordFunction SetMask TapeTask CoverTests CoverQueryTask TourPrepare

def levels (n : ℕ) := CoverGuess.precision n
def height (n : ℕ) := levels n-1
def size (n : ℕ) := 2^(levels n)+1
def extra (n : ℕ) := size n-n
def delta (n : ℕ) := max 1 ((levels n)^4)
def env (n : ℕ) (data : List Bool) := rawWords (natWord n) data []
def nodes (e : List Bool) := (entry e 0).length
def data (e : List Bool) := entry e 1
def guessWidth (e : List Bool) := TourTuple.width (nodes e) (heavyCount (nodes e) (delta (nodes e)) (data e))
def child (e w : List Bool) :=
  let n := nodes e
  let N := size n
  TourFields.key N (height n) (CoverParameters.groups N) (padded n (extra n) N (pruned n (delta n) (data e) w)) []

theorem sizeLow (n : ℕ) : n+1≤size n := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans (Nat.le_succ _)
theorem sizeHigh (n : ℕ) : size n≤2*(n+1)+1 := Nat.add_le_add_right (by simpa only [levels,CoverGuess.precision,two_mul] using ModulusParameters.population n) 1
theorem levelPos {n : ℕ} (pos : 0<n) : 0<levels n := by
  by_contra! no
  have l : levels n=0 := by omega
  have above := Nat.le_pow_clog (by decide : 1<2) (n+1)
  change n+1≤2^levels n at above
  rw [l,pow_zero] at above;omega
theorem dimension {n : ℕ} (pos : 0<n) : size n=TourHierarchy.vertices (height n) := by
  have e : height n+1=levels n := by unfold height;have := levelPos pos;omega
  simp only [size,TourHierarchy.vertices,TourHierarchy.limit,TourHierarchy.stride,e]
theorem fitSize (n : ℕ) : size (n+1)=extra (n+1)+n+1 := by
  unfold extra;have := sizeLow (n+1);omega

variable {b : ℕ} {n : Store b→ℕ} {v w : Store b→List Bool}
def sizeCode (N : Number n) : Number (fun s=>size (n s)) := by
  let p := CoverGuess.precisionCode N
  let cap := times (constant 2) (plus N (constant 1))
  apply (plus (cappedPower (constant 2) p cap) (constant 1)).convert
  intro s;apply congrArg natWord
  change min (2*(n s+1)) (2^levels (n s))+1=size (n s)
  have h := sizeHigh (n s)
  unfold size at *;rw [Nat.min_eq_right (by omega)]
def heightCode (N : Number n) : Number (fun s=>height (n s)) := ChildMembership.minus (CoverGuess.precisionCode N) (constant 1)
def deltaCode (N : Number n) : Number (fun s=>delta (n s)) := larger (constant 1) (fixedPower (CoverGuess.precisionCode N) 4)
noncomputable def childCode (V : Routine v) (W : Routine w) : Routine (fun s=>child (v s) (w s)) := by
  let n := WordFunction.size (arg V 0)
  let bits := arg V 1
  let N := sizeCode n
  let d := deltaCode n
  let pad := padCode n (ChildMembership.minus N n) N (pruneCode n d bits W)
  exact triple N (heightCode n) (triple (CoverParameters.groupsCode N) pad (literal []))
noncomputable def widthCode (V : Routine v) : Number (fun s=>guessWidth (v s)) :=
  let n := WordFunction.size (arg V 0)
  times (countCode n (deltaCode n) (arg V 1)) (CoverGuess.precisionCode n)

theorem widthEq {n : ℕ} (E : Arcs n) : guessWidth (env n (TourReach.word E))=TourTuple.width n (TourTrim.heavy E (delta n)).card := by
  simp only [guessWidth,nodes,env,atZero,lengthNat,data,atOne,TourPrepare.count]

def graph {n : ℕ} (E : Arcs (n+1)) (w : List Bool) : Arcs (TourHierarchy.vertices (height (n+1))) :=
  grown (TourTrim.trim E (delta (n+1)) w) (extra (n+1)) _

theorem childEq {n : ℕ} (E : Arcs (n+1)) (w : List Bool) : child (env (n+1) (TourReach.word E)) w=
    TourFields.key (TourHierarchy.vertices (height (n+1))) (height (n+1)) (CoverParameters.groups (TourHierarchy.vertices (height (n+1)))) (TourReach.word (graph E w)) [] := by
  simp only [child,nodes,env,atZero,lengthNat,data,atOne,prunedWord,dimension (Nat.succ_pos n)]
  rw [paddedWord _ _ _ ((dimension (Nat.succ_pos n)).symm.trans (fitSize n))];rfl

theorem preserves {n : ℕ} (E : Arcs (n+1)) (w : List Bool) : Hamiltonian (graph E w) ↔ Hamiltonian (TourTrim.trim E (delta (n+1)) w) :=
  TourPrepare.preserved _ _ _ ((dimension (Nat.succ_pos n)).symm.trans (fitSize n))

theorem paddedDegree {n d : ℕ} (E : Arcs (n+1)) (h v : ℕ) (len : v=h+n+1) (pos : 0<d) (deg : ∀a,(TourReach.out E a).card≤d)
    (a : Fin v) : (TourReach.out (grown E h v) a).card≤d := by
  subst v
  let S := TourReach.out (grown E h (h+n+1)) a
  have edge (b : Fin (h+n+1)) (hb : b∈S) : TourPad.edge E h a.val b.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
  by_cases early : a.val<h
  · let v : Fin (h+n+1) := ⟨a.val+1,by omega⟩
    have sub : S⊆{v} := by
      intro b hb
      obtain ⟨_,dst⟩|⟨i,j,_,src,_⟩ := edge b hb
      · exact Finset.mem_singleton.mpr (Fin.ext dst)
      · omega
    exact (Finset.card_le_card sub).trans (by simp;omega)
  · let u : Fin (n+1) := ⟨a.val-h,by have := a.isLt;omega⟩
    let f (j : Fin (n+1)) : Fin (h+n+1) := if j.val=0 then 0 else TourPad.shift h j
    have sub : S⊆(TourReach.out E u).image f := by
      intro b hb
      obtain ⟨bad,_⟩|⟨i,j,ok,src,dst⟩ := edge b hb
      · exact (early bad).elim
      · have same : i=u := Fin.ext (by change i.val=a.val-h;omega)
        subst i
        refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,?_⟩
        apply Fin.ext
        by_cases z : j.val=0
        · rw [show f j=0 from if_pos z,Fin.val_zero];simpa only [z,ite_true] using dst.symm
        · rw [show f j=TourPad.shift h j from if_neg z];simpa only [z,if_false,TourPad.shift] using dst.symm
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (deg _))

theorem degree {n : ℕ} (E : Arcs (n+1)) (w : List Bool) (a : Fin (TourHierarchy.vertices (height (n+1)))) :
    (TourReach.out (graph E w) a).card≤delta (n+1) := by
  have pos : 0<delta (n+1) := Nat.zero_lt_one.trans_le (le_max_left ..)
  exact paddedDegree _ _ _ ((dimension (Nat.succ_pos n)).symm.trans (fitSize n)) pos (TourTrim.degree E pos w) a

end Ssc.TourPlan


