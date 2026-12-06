-- Prove2me | Definitions.hex_d3.hex_1f.Def_SscGridExternal
-- name    : SscGridExternal
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:30:47.315159+00:00
-- url     : https://prove2.me/theorems/d31f74cb-7a38-557e-9987-2d7935321a9c
-- title:
--   External encoding of a bipartite network
-- statement:
--   Write the vertex descriptors, dimensions, variable identifiers and neighboring ports.

import Definitions.hex_6b.hex_b7.Def_SscGridWireWord

namespace Ssc.GridExternal

open D1 WordCode WordFunction GridWireWord GridPorts Segments

def encode (s z : ℕ) (f : Widths) (L R : ℕ→List Bool) :=
  field s++field (total z f+1)++field 1++field z++field z++field (total z f)++
    concat z (fun p=>rowWord (row z f p) (L p))++concat z (fun q=>rowWord (column z f q) (R q))

theorem portIndices (e : ℕ) (ls : List ℕ) (ok : ∀i∈ls,i<e) : (GridPorts.ports e ls).map Fin.val=ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have ha := ok a (List.mem_cons_self ..)
    have tail := ih (fun i hi=>ok i (List.mem_cons_of_mem _ hi))
    simpa only [GridPorts.ports,List.filterMap_cons,promote,dif_pos ha,List.map_cons] using congrArg (List.cons a) tail

theorem vertex {e : ℕ} (ids : List ℕ) (ok : ∀i∈ids,i<e) (d : List Bool) :
    (encodeTensorVertex (GridPorts.ports e ids) d).flatMap symbolBits=rowWord ids d := by
  have eq := portIndices e ids ok
  have len := congrArg List.length eq
  rw [List.length_map] at len
  unfold encodeTensorVertex rowWord
  simp only [List.flatMap_append,field,externalBits,len]
  have ports : (GridPorts.ports e ids).flatMap (fun i=>unary i.val)=ids.flatMap unary := by
    calc
      _ = ((GridPorts.ports e ids).map Fin.val).flatMap unary := by rw [List.flatMap_map]
      _ = _ := congrArg (fun ns : List ℕ=>ns.flatMap unary) eq
  rw [ports,List.flatMap_assoc]; rfl

theorem exactInput (s z : ℕ) (f : Widths) (L R : ℕ→List Bool) :
    (D1.encode (GridPorts.input s z f (fun p=>L p.val) (fun q=>R q.val))).flatMap symbolBits=encode s z f L R := by
  let e := total z f
  have inRows (p : Fin z) (j : ℕ) (hj : j∈row z f p.val) : j<e := by
    apply List.mem_range.mp
    rw [←allRows]
    exact List.mem_flatMap.mpr ⟨p.val,List.mem_range.mpr p.isLt,hj⟩
  have inCols (q : Fin z) (j : ℕ) (hj : j∈column z f q.val) : j<e :=
    List.mem_range.mp ((allColumns z f).mem_iff.mp (List.mem_flatMap.mpr ⟨q.val,List.mem_range.mpr q.isLt,hj⟩))
  have left : (List.finRange z).flatMap (fun p=>(encodeTensorVertex (GridPorts.ports e (row z f p.val)) (L p.val)).flatMap symbolBits)=
      concat z (fun p=>rowWord (row z f p) (L p)) := by
    unfold concat; rw [show List.range z=(List.finRange z).map Fin.val by simp,List.flatMap_map]
    exact List.flatMap_congr (fun p _=>vertex _ (inRows p) _)
  have right : (List.finRange z).flatMap (fun q=>(encodeTensorVertex (GridPorts.ports e (column z f q.val)) (R q.val)).flatMap symbolBits)=
      concat z (fun q=>rowWord (column z f q) (R q)) := by
    unfold concat; rw [show List.range z=(List.finRange z).map Fin.val by simp,List.flatMap_map]
    exact List.flatMap_congr (fun q _=>vertex _ (inCols q) _)
  simp only [D1.encode,GridPorts.input,encodePortNetwork,List.flatMap_append,List.flatMap_assoc,encode,field]
  rw [left,right]

abbrev DescCode (f : List Bool→ℕ→List Bool) := ∀{b : ℕ} {d : Store b→List Bool} {j : Store b→ℕ},
  Routine d→Number j→Routine (fun x=>f (d x) (j x))

variable {f : List Bool→Widths} {l r : List Bool→ℕ→List Bool} (W : WidthCode f) (L : DescCode l) (R : DescCode r)
variable {b : ℕ} {d : Store b→List Bool} {z p q s : Store b→ℕ}

noncomputable def writeLeft (D : Routine d) (Z : Number z) (P : Number p) :
    Routine (fun x=>rowWord (row (z x) (f (d x)) (p x)) (l (d x) (p x))) := by
  let desc := L D P
  let port := rowPorts W D Z P
  apply (join (join (join (writeField (rowWidth W D P Z)) port) (writeField (size desc))) (writeBits desc)).convert
  intro x; simp only [rowWord,GridPorts.rowEq,List.length_map,List.length_range]

noncomputable def writeRight (D : Routine d) (Z : Number z) (Q : Number q) :
    Routine (fun x=>rowWord (column (z x) (f (d x)) (q x)) (r (d x) (q x))) := by
  let desc := R D Q
  let port := colPorts W D Z Q
  apply (join (join (join (writeField (colWidth W D Q Z)) port) (writeField (size desc))) (writeBits desc)).convert
  intro x; simp only [rowWord,column,Segments.length,unitSlots,List.length_map,List.length_range]

noncomputable def writer (D : Routine d) (Z : Number z) (S : Number s) :
    Routine (fun x=>encode (s x) (z x) (f (d x)) (l (d x)) (r (d x))) := by
  let e := rowOffset W D Z Z
  let h := join (join (join (join (join (writeField S) (writeField (plus e (constant 1)))) (writeField (constant 1))) (writeField Z)) (writeField Z)) (writeField e)
  let a := concatCode (f:=fun x p=>rowWord (row (z x) (f (d x)) p) (l (d x) p)) Z (writeLeft W L (lift D) (lift Z) (SetMask.headIndex b))
  let v := concatCode (f:=fun x q=>rowWord (column (z x) (f (d x)) q) (r (d x) q)) Z (writeRight W R (lift D) (lift Z) (SetMask.headIndex b))
  exact join (join h a) v

end Ssc.GridExternal


