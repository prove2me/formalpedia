-- Prove2me | Definitions.hex_9f.hex_40.Def_SscTourGate
-- name    : SscTourGate
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:41:09.834489+00:00
-- url     : https://prove2.me/theorems/9f40c246-8f7f-58d4-9f4c-c2aa9389a893
-- title:
--   Physical evaluators for the tour predicates
-- statement:
--   Build the local Boolean predicates and prove that their evaluated networks enforce the stated row and column tests.

import Definitions.hex_3d.hex_7e.Def_SscTourFields
import Definitions.hex_2c.hex_99.Def_SscTourLocal
import Definitions.hex_60.hex_64.Def_SscHamCompetitor

set_option maxHeartbeats 1200000

namespace Ssc.TourGate

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask GridWireWord Segments GridPorts TourFields TourWires TourLocal

def equal (a b : List Bool) := decide (a.length=b.length) &&
  every a.length (fun i=>decide (atBit a i=atBit b i))
theorem equality (a b : List Bool) : equal a b=true ↔ a=b := by
  simp only [equal,Bool.and_eq_true,decide_eq_true_eq,all]
  constructor
  · rintro ⟨len,bits⟩
    exact List.ext_getElem len (fun i ha hb=>by simpa only [atList _ _ ha,atList _ _ hb] using bits ⟨i,ha⟩)
  · rintro rfl;simp

def leftGate (k : List Bool) (g : ℕ) (w : List Bool) :=
  let z := z k
  let f := TourFields.width k
  every z (fun q=>equal (direct f g q (left z f g q w)) (copy z f g q (left z f g g w)))
def incoming (k : List Bool) (g p q : ℕ) (w : List Bool) :=
  let z := z k
  let f := TourFields.width k
  if q=g then direct f p q (right z f p q w) else copy z f g q (right z f g g w)
def localMask (k : List Bool) (g i : ℕ) (w : List Bool) := make (count k) (fun t=>
  let p := TourPool.middle (n k) t%(z k)
  let q := TourPool.finish (n k) t%(z k)
  picked k i p q (incoming k g p q w) t)
def allMasks (k : List Bool) (g : ℕ) (w : List Bool) := arrayWords (height k+1) (fun i=>localMask k g i w)
def rightGate (k : List Bool) (g : ℕ) (w : List Bool) := check (n k) (height k) (z k) g (allMasks k g w)
def desc (rhs : Bool) (k : List Bool) (g : ℕ) := rawWords [rhs] (natWord g) k
def gate (d w : List Bool) := if BinaryMagnitude.top (entry d 0) then rightGate (entry d 2) (entry d 1).length w else leftGate (entry d 2) (entry d 1).length w

attribute [local irreducible] picked TourFields.width

variable {b : ℕ} {k w a v : Store b→List Bool} {p q g i : Store b→ℕ}
noncomputable def equalCode (A : Routine a) (B : Routine v) : Truth (fun x=>equal (a x) (v x)) := by
  let j := headIndex b
  let eq := neg (HamCompetitor.diff (get (lift A) j) (get (lift B) j))
  apply (conj (eqTest (size A) (size B)) (allCode (size A) eq)).convert
  have boolean (a b : Bool) : (!decide (a≠b))=decide (a=b) := by cases a <;> cases b <;> rfl
  intro x;simp only [equal,Fin.cons_zero,Fin.tail_cons,lengthNat,boolean]

noncomputable def leftCode (alu : BinaryMagnitude.Sound) (K : Routine k) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun x=>left (z (k x)) (TourFields.width (k x)) (p x) (q x) (w x)) :=
  BlockDigits.sliceCode W (rowWidth (wireCode alu) K P Q) (wireCode alu K P Q)
noncomputable def rightCode (alu : BinaryMagnitude.Sound) (K : Routine k) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun x=>right (z (k x)) (TourFields.width (k x)) (p x) (q x) (w x)) :=
  BlockDigits.sliceCode W (colWidth (wireCode alu) K Q P) (wireCode alu K P Q)
noncomputable def leftGateCode (alu : BinaryMagnitude.Sound) (K : Routine k) (G : Number g) (W : Routine w) :
    Truth (fun x=>leftGate (k x) (g x) (w x)) := by
  let q := headIndex b
  let d := lift K
  let p := lift G
  let a := directCode (widthCode alu) d p q (leftCode alu d p q (lift W))
  let b := copyCode (widthCode alu) d p q (lift (leftCode alu K G G W))
  apply (allCode (zCode K) (equalCode a b)).convert
  intro x;simp only [leftGate,Fin.tail_cons,Fin.cons_zero,lengthNat];rfl
noncomputable def incomingCode (alu : BinaryMagnitude.Sound) (K : Routine k) (G : Number g) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun x=>incoming (k x) (g x) (p x) (q x) (w x)) := by
  let a := directCode (widthCode alu) K P Q (rightCode alu K P Q W)
  let b := copyCode (widthCode alu) K G Q (rightCode alu K G G W)
  apply (whenTrue (eqTest Q G) a b).convert
  intro s;by_cases eq : q s=g s <;> simp [incoming,eq,TourWires.copy]
noncomputable def maskCode (alu : BinaryMagnitude.Sound) (K : Routine k) (G : Number g) (I : Number i) (W : Routine w) :
    Routine (fun s=>localMask (k s) (g s) (i s) (w s)) := by
  let j := headIndex b
  let d := lift K
  let z := zCode d
  let n := nCode d
  let p := remainder (TourPool.middleCode n j) z
  let q := remainder (TourPool.finishCode n j) z
  let bits := incomingCode alu d (lift G) p q (lift W)
  apply (tab (pickedCode alu d (lift I) p q bits j) (countCode K)).convert
  intro s;simp only [localMask,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def masksCode (alu : BinaryMagnitude.Sound) (K : Routine k) (G : Number g) (W : Routine w) :
    Routine (fun s=>allMasks (k s) (g s) (w s)) := by
  apply (writeArray (maskCode alu (lift K) (lift G) (headIndex b) (lift W)) (plus (hCode K) (constant 1))).convert
  intro s;simp only [allMasks,Fin.tail_cons,Fin.cons_zero,lengthNat]
def branch {d a c : Store b→Bool} (D : Truth d) (A : Truth a) (C : Truth c) :
    Truth (fun s=>if d s then a s else c s) :=
  (whenTrue D A C).convert (fun s=>by cases h : d s <;> simp [h])

noncomputable def rightGateCode (alu : BinaryMagnitude.Sound) (K : Routine k) (G : Number g) (W : Routine w) :
    Truth (fun s=>rightGate (k s) (g s) (w s)) :=
  checkCode (nCode K) (hCode K) (zCode K) G (masksCode alu K G W)

attribute [local irreducible] leftGate rightGate
noncomputable def routine (alu : BinaryMagnitude.Sound) : PredicateVertex.Gate gate :=
  let d := argument (0:Fin 2)
  let w := argument (1:Fin 2)
  let k := arg d 2
  let g := size (arg d 1)
  branch (BinaryMagnitude.front (arg d 0)) (rightGateCode alu k g w) (leftGateCode alu k g w)

@[simp] theorem rowEval (k w : List Bool) (g : ℕ) : gate (desc false k g) w=leftGate k g w := by simp [gate,desc,BinaryMagnitude.top]
@[simp] theorem colEval (k w : List Bool) (g : ℕ) : gate (desc true k g) w=rightGate k g w := by simp [gate,desc,BinaryMagnitude.top]

def network (k : List Bool) (s : ℕ) := input s (z k) (wire k) (fun p=>desc false k p.val) (fun q=>desc true k q.val)
def rowBits (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p : Fin (z k)) :=
  (ports _ (row (z k) (wire k) p.val)).map x
def colBits (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (q : Fin (z k)) :=
  (ports _ (column (z k) (wire k) q.val)).map x

theorem checks (k : List Bool) (s : ℕ) (x : Fin (total (z k) (wire k))→Bool) :
    PredicateNetwork.check gate (network k s) x=true ↔
      (∀p,leftGate k p.val (rowBits k x p)=true) ∧ ∀q,rightGate k q.val (colBits k x q)=true := by
  simp only [PredicateNetwork.check,network,input,Bool.and_eq_true,decide_eq_true_eq,rowEval,colEval,rowBits,colBits,List.all_eq_true,List.mem_finRange,forall_true_left]

theorem sourceBits (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p q : Fin (z k)) :
    left (z k) (TourFields.width k) p.val q.val (rowBits k x p)=bits x p.val q.val := TourWires.source x p q
theorem targetBits (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p q : Fin (z k)) :
    right (z k) (TourFields.width k) p.val q.val (colBits k x q)=bits x p.val q.val := TourWires.target x p q

theorem leftIff (k : List Bool) (x : Fin (total (z k) (wire k))→Bool) (p : Fin (z k)) :
    leftGate k p.val (rowBits k x p)=true ↔ ∀q : Fin (z k),direct (TourFields.width k) p.val q.val (bits x p.val q.val)=
      copy (z k) (TourFields.width k) p.val q.val (bits x p.val p.val) := by
  simp only [leftGate,all,equality]
  apply forall_congr';intro q
  rw [sourceBits,sourceBits]

theorem rightReads (k : List Bool) (x : Fin (total (z k) (wire k))→Bool)
    (ok : ∀p,leftGate k p.val (rowBits k x p)=true) (g p q : Fin (z k)) (visible : p=g ∨ q=g) :
    incoming k g.val p.val q.val (colBits k x g)=direct (TourFields.width k) p.val q.val (bits x p.val q.val) := by
  by_cases eq : q=g
  · subst q;simp only [incoming,ite_true,targetBits]
  · have same : p=g := visible.resolve_right eq
    subst p
    have ne : q.val≠g.val := fun e=>eq (Fin.ext e)
    rw [incoming,if_neg ne,targetBits]
    exact ((leftIff k x g).1 (ok g) q).symm

end Ssc.TourGate


