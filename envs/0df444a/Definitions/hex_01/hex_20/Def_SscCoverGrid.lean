-- Prove2me | Definitions.hex_01.hex_20.Def_SscCoverGrid
-- name    : SscCoverGrid
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:21.494217+00:00
-- url     : https://prove2.me/theorems/0120295b-c744-5522-b4f2-adf73f5bf129
-- title:
--   The bipartite network for a guessed cover
-- statement:
--   Define the Boolean block variables, the row and column constraints, and the selected incidences.

import Definitions.hex_f5.hex_81.Def_SscCoverGate
import Definitions.hex_1b.hex_98.Def_SscGridBits
import Definitions.hex_84.hex_ea.Def_SscBlockChoice

namespace Ssc.CoverGrid

open D1 WordCode WordFunction SetMask Segments GridPorts CoverPiece

structure Data (n m z : ℕ) where
  sizes : ℕ→ℕ→ℕ
  edge : (p q : ℕ)→Fin (sizes p q)→Fin m×Fin n
  quota : ℕ→ℕ→ℕ
  rowQuota : Fin z→ℕ
  col : Fin n→Fin z

variable {n m z : ℕ} (D : Data n m z)

def width (p q : ℕ) := BlockDigits.width (D.sizes p q) (D.quota p q)
def leftPiece (p q : ℕ) : Piece := ⟨D.sizes p q,D.quota p q,offset (width D p) q,fun i=>(D.edge p q i).1.val⟩
def rightPiece (p q : ℕ) : Piece := ⟨D.sizes p q,D.quota p q,offset (fun j=>width D j q) p,fun i=>(D.edge p q i).2.val⟩
def rowView (p : Fin z) : CoverGate.View := ⟨false,List.replicate m false,D.rowQuota p,z,fun q=>leftPiece D p.val q.val⟩
def colView (q : Fin z) : CoverGate.View := ⟨true,List.ofFn (fun u=>decide (D.col u=q)),0,z,fun p=>rightPiece D p.val q.val⟩
def network (s : ℕ) := input s z (width D) (fun p=>(rowView D p).encode) (fun q=>(colView D q).encode)

abbrev Selection := (p q : Fin z)→Finset (Fin (D.sizes p.val q.val))

def selected (x : Fin (total z (width D))→Bool) : Selection D := fun p q=>
  BlockChoice.take (D.sizes p.val q.val) (D.quota p.val q.val) (bits x p.val q.val)

def leftCount (T : Selection D) (p : Fin z) (i : ℕ) :=
  Finset.univ.sum (fun q=>((T p q).filter (fun j=>(D.edge p.val q.val j).1.val=i)).card)

def rightCount (T : Selection D) (q : Fin z) (u : ℕ) :=
  Finset.univ.sum (fun p=>((T p q).filter (fun j=>(D.edge p.val q.val j).2.val=u)).card)

def rowOK (T : Selection D) (p : Fin z) :=
  (Finset.univ.filter (fun i : Fin m=>0<leftCount D T p i.val)).card=D.rowQuota p

def colOK (T : Selection D) (q : Fin z) := ∀u : Fin n,rightCount D T q u.val=if D.col u=q then 1 else 0

theorem leftSelect (x : Fin (total z (width D))→Bool) (p q : Fin z) :
    chosen (leftPiece D p.val q.val) ((ports _ (row z (width D) p.val)).map x)=selected D x p q := by
  rw [BlockChoice.piece]
  exact congrArg (BlockChoice.take (D.sizes p.val q.val) (D.quota p.val q.val)) (GridBits.rowSlice x p q)

theorem rightSelect (x : Fin (total z (width D))→Bool) (p q : Fin z) :
    chosen (rightPiece D p.val q.val) ((ports _ (column z (width D) q.val)).map x)=selected D x p q := by
  rw [BlockChoice.piece]
  exact congrArg (BlockChoice.take (D.sizes p.val q.val) (D.quota p.val q.val)) (GridBits.columnSlice x p q)

theorem leftCounts (x : Fin (total z (width D))→Bool) (p : Fin z) (u : ℕ) :
    CoverGate.count (rowView D p) ((ports _ (row z (width D) p.val)).map x) u=leftCount D (selected D x) p u := by
  unfold CoverGate.count leftCount
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun a : Finset (Fin (D.sizes p.val q.val))=>(a.filter (fun j=>(D.edge p.val q.val j).1.val=u)).card) (leftSelect D x p q)

theorem rightCounts (x : Fin (total z (width D))→Bool) (q : Fin z) (u : ℕ) :
    CoverGate.count (colView D q) ((ports _ (column z (width D) q.val)).map x) u=rightCount D (selected D x) q u := by
  unfold CoverGate.count rightCount
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun a : Finset (Fin (D.sizes p.val q.val))=>(a.filter (fun j=>(D.edge p.val q.val j).2.val=u)).card) (rightSelect D x p q)

theorem rowTest (x : Fin (total z (width D))→Bool) (p : Fin z) :
    CoverGate.gate (rowView D p).encode ((ports _ (row z (width D) p.val)).map x)=true ↔ rowOK D (selected D x) p := by
  rw [CoverGate.rowTally _ rfl,funext (leftCounts D x p)]
  have size : (rowView D p).target.length=m := by simp [rowView]
  rw [size]
  have num := tallyCard (fun i=>decide (0<leftCount D (selected D x) p i))
    (Finset.univ.filter (fun i : Fin m=>0<leftCount D (selected D x) p i.val)) (by simp)
  rw [num]; rfl

theorem maskBit (q : Fin z) (u : Fin n) :
    atBit (List.ofFn (fun j=>decide (D.col j=q))) u.val=decide (D.col u=q) := by
  rw [atList _ _ (by simpa using u.isLt)]; simp

theorem colTest (x : Fin (total z (width D))→Bool) (q : Fin z) :
    CoverGate.gate (colView D q).encode ((ports _ (column z (width D) q.val)).map x)=true ↔ colOK D (selected D x) q := by
  rw [CoverGate.colNat _ rfl,funext (rightCounts D x q)]
  have len : (colView D q).target.length=n := by simp [colView]
  rw [len]
  have eq (u : Fin n) : (if atBit (colView D q).target u.val then 1 else 0 : ℕ)=(if D.col u=q then 1 else 0) := by
    change (if atBit (List.ofFn (fun j=>decide (D.col j=q))) u.val then 1 else 0)=_
    rw [maskBit]; simp
  exact ⟨fun h u=>(h u.val u.isLt).trans (eq u),fun h i hi=>(h ⟨i,hi⟩).trans (eq ⟨i,hi⟩).symm⟩

theorem checks (s : ℕ) (x : Fin (total z (width D))→Bool) :
    PredicateNetwork.check CoverGate.gate (network D s) x=true ↔
      (∀p,rowOK D (selected D x) p) ∧ ∀q,colOK D (selected D x) q := by
  change ((_ && _) = true) ↔ _
  rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  simp only [network,input,rowTest,colTest]
  exact ⟨fun ⟨l,r⟩=>⟨fun p=>l p (List.mem_finRange _),fun q=>r q (List.mem_finRange _)⟩,
    fun ⟨l,r⟩=>⟨fun p _=>l p,fun q _=>r q⟩⟩

end Ssc.CoverGrid


