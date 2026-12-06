-- Prove2me | Definitions.hex_cc.hex_06.Def_SscTourPrepare
-- name    : SscTourPrepare
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:36.619514+00:00
-- url     : https://prove2.me/theorems/cc0645af-cbb8-557c-b6f8-8d14d87b8315
-- title:
--   Preparing the adjacency matrix
-- statement:
--   Compute high-degree choices and generate the adjacency matrix of the graph padded by a directed path.

import Definitions.hex_93.hex_ef.Def_SscTourTrim
import Definitions.hex_11.hex_62.Def_SscTourPad
import Definitions.hex_4f.hex_af.Def_SscCoverPool

namespace Ssc.TourPrepare

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverTests TourReach TourTrim

def degree (n : ℕ) (data : List Bool) (a : ℕ) := tally n (fun b=>isArc n data a b)
def high (n d : ℕ) (data : List Bool) (a : ℕ) := decide (d<degree n data a)
def heavyCount (n d : ℕ) (data : List Bool) := tally n (high n d data)
def prior (n d : ℕ) (data : List Bool) (a : ℕ) := tally n (fun b=>high n d data b && decide (b<a))
def prunedArc (n d : ℕ) (data guess : List Bool) (a b : ℕ) :=
  isArc n data a b && (!high n d data a || decide (b=CoverGuess.value n guess (prior n d data a)))
def matrix (n : ℕ) (e : ℕ→ℕ→Bool) := make (n*n) (fun i=>e (i/n) (i%n))
def pruned (n d : ℕ) (data guess : List Bool) := matrix n (prunedArc n d data guess)
def newArc (n h : ℕ) (data : List Bool) (a b : ℕ) :=
  (decide (a<h) && decide (b=a+1)) ||
  (decide (h≤a) && (decide (b=0) || decide (h<b)) && isArc n data (a-h) (b-h))
def padded (n h m : ℕ) (data : List Bool) := matrix m (newArc n h data)

variable {b : ℕ} {n d a c h m : Store b→ℕ} {v w : Store b→List Bool}
noncomputable def degreeCode (N : Number n) (V : Routine v) (A : Number a) :
    Number (fun s=>degree (n s) (v s) (a s)) := by
  apply (number (arcCode (lift N) (lift V) (lift A) (headIndex b)) N).convert
  intro s;simp only [degree,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def highCode (N : Number n) (D : Number d) (V : Routine v) (A : Number a) :
    Truth (fun s=>high (n s) (d s) (v s) (a s)) := strict D (degreeCode N V A)
noncomputable def countCode (N : Number n) (D : Number d) (V : Routine v) : Number (fun s=>heavyCount (n s) (d s) (v s)) := by
  apply (number (highCode (lift N) (lift D) (lift V) (headIndex b)) N).convert
  intro s;simp only [heavyCount,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def priorCode (N : Number n) (D : Number d) (V : Routine v) (A : Number a) :
    Number (fun s=>prior (n s) (d s) (v s) (a s)) := by
  let i := headIndex b
  apply (number (conj (highCode (lift N) (lift D) (lift V) i) (strict i (lift A))) N).convert
  intro s;simp only [prior,Fin.cons_zero,Fin.tail_cons,lengthNat]
noncomputable def pruneTest (N : Number n) (D : Number d) (V : Routine v) (W : Routine w) (A : Number a) (B : Number c) :
    Truth (fun s=>prunedArc (n s) (d s) (v s) (w s) (a s) (c s)) :=
  conj (arcCode N V A B) (disj (neg (highCode N D V A)) (eqTest B (CoverGuess.valueCode N W (priorCode N D V A))))
noncomputable def pruneCode (N : Number n) (D : Number d) (V : Routine v) (W : Routine w) :
    Routine (fun s=>pruned (n s) (d s) (v s) (w s)) := by
  let i := headIndex b
  let z := lift N
  apply (tab (pruneTest z (lift D) (lift V) (lift W) (quotient i z) (remainder i z)) (times N N)).convert
  intro s;simp only [pruned,matrix,Fin.cons_zero,Fin.tail_cons,lengthNat]
def padTest (N : Number n) (H : Number h) (V : Routine v) (A : Number a) (B : Number c) :
    Truth (fun s=>newArc (n s) (h s) (v s) (a s) (c s)) :=
  disj (conj (strict A H) (eqTest B (plus A (constant 1))))
    (conj (conj (leTest H A) (disj (eqTest B (constant 0)) (strict H B))) (arcCode N V (ChildMembership.minus A H) (ChildMembership.minus B H)))
noncomputable def padCode (N : Number n) (H : Number h) (M : Number m) (V : Routine v) :
    Routine (fun s=>padded (n s) (h s) (m s) (v s)) := by
  let i := headIndex b
  let z := lift M
  apply (tab (padTest (lift N) (lift H) (lift V) (quotient i z) (remainder i z)) (times M M)).convert
  intro s;simp only [padded,matrix,Fin.cons_zero,Fin.tail_cons,lengthNat]

theorem degrees {n : ℕ} (E : Arcs n) (a : Fin n) : degree n (word E) a.val=(out E a).card := by
  apply tallyCard
  intro j;simp [arc,out]

theorem heavyEq {n : ℕ} (E : Arcs n) (d : ℕ) (a : Fin n) : high n d (word E) a.val=true ↔ a∈heavy E d := by
  simp [high,degrees,heavy]

theorem count {n : ℕ} (E : Arcs n) (d : ℕ) : heavyCount n d (word E)=(heavy E d).card :=
  tallyCard _ _ (heavyEq E d)
theorem priorEq {n : ℕ} (E : Arcs n) (d : ℕ) (a : Fin n) : prior n d (word E) a.val=rank (heavy E d) a := by
  apply tallyCard
  intro j;simp [heavyEq,below]

theorem wordEq {n : ℕ} (E : Arcs n) (f : ℕ→ℕ→Bool) (hf : ∀a b : Fin n,f a.val b.val=true ↔ (a,b)∈E) :
    matrix n f=word E := by
  apply same
  intro j
  let a := HamExternal.src n j
  let b := HamExternal.dst n j
  have eq : j∈HamExternal.labels E ↔ (a,b)∈E := by
    have edge := arc E a b
    have idx : a.val*n+b.val=j.val := by change j.val/n*n+j.val%n=j.val;rw [Nat.mul_comm,Nat.div_add_mod]
    rw [isArc,idx,TourReach.word,written] at edge
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp edge
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,eq];exact hf a b

theorem prunedWord {n : ℕ} (E : Arcs n) (d : ℕ) (w : List Bool) : pruned n d (word E) w=word (trim E d w) := by
  apply wordEq
  intro a b
  simp only [prunedArc,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',arc,priorEq,decide_eq_true_eq,trim,Finset.mem_filter]
  have eq := heavyEq E d a
  cases x : high n d (word E) a.val <;> simp_all

def grown {n : ℕ} (E : Arcs (n+1)) (h v : ℕ) : Arcs v := Finset.univ.filter (fun e=>TourPad.edge E h e.1.val e.2.val)

theorem padEq {n : ℕ} (E : Arcs (n+1)) (h : ℕ) (a b : Fin (h+n+1)) :
    newArc (n+1) h (word E) a.val b.val=true ↔ TourPad.edge E h a.val b.val := by
  simp only [newArc,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,TourPad.edge]
  apply or_congr_right
  constructor
  · rintro ⟨⟨src,tar⟩,edge⟩
    let i : Fin (n+1) := ⟨a.val-h,by have := a.isLt;omega⟩
    let j : Fin (n+1) := ⟨b.val-h,by have := b.isLt;omega⟩
    have ok := (Bool.eq_iff_iff.mp (arc E i j)).1 edge
    exact ⟨i,j,of_decide_eq_true ok,by change a.val=h+(a.val-h);omega,by change b.val=(if b.val-h=0 then 0 else h+(b.val-h));split <;> omega⟩
  · rintro ⟨i,j,inE,src,tar⟩
    have dst : b.val-h=j.val := by split at tar <;> omega
    have a' : a.val-h=i.val := by omega
    refine ⟨⟨by omega,by split at tar <;> omega⟩,?_⟩
    rw [a',dst,arc,decide_eq_true_eq];exact inE

theorem paddedWord {n : ℕ} (E : Arcs (n+1)) (h v : ℕ) (size : v=h+n+1) :
    padded (n+1) h v (word E)=word (grown E h v) := by
  subst v
  apply wordEq
  intro a b
  simpa only [grown,Finset.mem_filter,Finset.mem_univ,true_and] using padEq E h a b

theorem preserved {n : ℕ} (E : Arcs (n+1)) (h v : ℕ) (size : v=h+n+1) :
    Hamiltonian (grown E h v) ↔ Hamiltonian E := by
  subst v;exact TourPad.iff E h

end Ssc.TourPrepare


