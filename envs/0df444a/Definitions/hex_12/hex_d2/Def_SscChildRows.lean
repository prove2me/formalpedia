-- Prove2me | Definitions.hex_12.hex_d2.Def_SscChildRows
-- name    : SscChildRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:39.424388+00:00
-- url     : https://prove2.me/theorems/12d21a39-b66f-575f-aa13-81a35af3385b
-- title:
--   Correctness of retained and packet rows
-- statement:
--   Checks the exact port sequence and entry tag emitted for each child vertex, preserving the bit order used by its entry evaluator.

import Definitions.hex_dd.hex_dd.Def_SscChildGeometry

namespace Ssc.D1.ChildRows

open WordCode WordFunction WordRecords WordSelection ChildGeometry PortDirectory EndpointMachine ChildFrame ChildMembership

def rewriteRow (f : ℕ→ℕ) (r : List Bool) :=
  framed (framed (natWord (degree r)) (arrayWords (degree r) (fun j=>natWord (f (portAt r j))))) (rest r)

theorem rewritten {n m : ℕ} (ps : List (Fin n)) (tag : List Bool) (f : ℕ→ℕ) (fn : {i // i∈ps}→Fin m)
    (agree : ∀i : {j // j∈ps},f i.val.val=(fn i).val) :
    rewriteRow f (row ps tag)=row (ps.attach.map fn) tag := by
  let qs := ps.attach.map fn
  have h := rowFields ps tag
  have len : qs.length=ps.length := by simp [qs]
  change framed (framed _ _) _=framed (portList qs) tag
  simp only [h.1,h.2.1,portList]
  rw [←len]
  apply congrArg (fun z=>framed (framed (natWord qs.length) z) tag)
  apply arrayEq
  intro j
  let i : Fin ps.length := ⟨j.val,len ▸ j.isLt⟩
  have port := h.2.2 i
  have member : ps[i.val]∈ps := List.getElem_mem i.isLt
  have key := agree ⟨ps[i.val],member⟩
  change natWord (f (portAt (row ps tag) i.val))=_
  rw [port,key]
  simp [qs,i]

theorem portListData {n} (ps : List (Fin n)) :
    portList ps=framed (natWord ps.length) (stream (ps.map (fun j=>natWord j.val)) []) := by
  change framed _ (stream (List.ofFn _) [])=_
  exact congrArg (fun ls=>framed (natWord ps.length) (stream ls [])) (List.ofFn_getElem_eq_map ps (fun j : Fin n=>natWord j.val))

section Network

variable {l r e a : ℕ} (B : Group l r e a) (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e))
variable (ld : Fin l→List Bool) (rd : Fin r→List Bool)

def dir := envelope e l r (side lp ld) (side rp rd)

theorem leftRow (v : Fin l) (keep : ∀j∈lp v,B.layout.rowSide j=B.target) :
    retained false (dir lp rp ld rd) B.tape a B.coord.val B.target.val v.val=
      row (B.layout.rowPortList B.target (lp v) keep) (ld v) := by
  let d := dir lp rp ld rd
  have fields := EndpointMachine.fields e l r (side lp ld) (side rp rd)
  have idx : PackingPair.index v.val (side lp ld)=row (lp v) (ld v) := PackingScore.atIndex _ v
  change rewriteRow (childId false B.tape a B.coord.val B.target.val (edges d)) (PackingPair.index v.val (ltape d))=_
  rw [show edges d=e from fields.1,show ltape d=side lp ld from fields.2.2.2.1,idx]
  apply rewritten
  intro j
  exact B.rowId j.val (keep j.val j.property)

theorem rightRow (v : Fin r) (keep : ∀j∈rp v,B.layout.colSide j=B.target) :
    retained true (dir lp rp ld rd) B.tape a B.coord.val B.target.val v.val=
      row (B.layout.colPortList B.target (rp v) keep) (rd v) := by
  let d := dir lp rp ld rd
  have fields := EndpointMachine.fields e l r (side lp ld) (side rp rd)
  have idx : PackingPair.index v.val (side rp rd)=row (rp v) (rd v) := PackingScore.atIndex _ v
  change rewriteRow (childId true B.tape a B.coord.val B.target.val (edges d)) (PackingPair.index v.val (rtape d))=_
  rw [show edges d=e from fields.1,show rtape d=side rp rd from fields.2.2.2.2,idx]
  apply rewritten
  intro j
  exact B.colId j.val (keep j.val j.property)

theorem packetIndices (k : Group.Key (e:=e) (a:=a)) :
    indices (B.layout.edgeCount B.target) (inPacket B.tape a B.coord.val B.target.val e (PlacementDigits.keyNumber k))=
      (B.layout.packetPortList B.target k).map Fin.val := by
  unfold indices TileLayout.packetPortList
  rw [show List.range (B.layout.edgeCount B.target)=(List.finRange (B.layout.edgeCount B.target)).map Fin.val by simp,List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro j _
  exact Bool.eq_iff_iff.mpr ((B.packetPred k j).trans (by simp))

theorem packetRow (k : Group.Key (e:=e) (a:=a)) (table : List Bool) :
    packet (dir lp rp ld rd) B.tape table a B.coord.val B.target.val (PlacementDigits.keyNumber k)=
      row (B.layout.packetPortList B.target k) (PackingPair.index (PlacementDigits.keyNumber k) table) := by
  let d := dir lp rp ld rd
  have len : edges d=e := (EndpointMachine.fields e l r (side lp ld) (side rp rd)).1
  dsimp only [packet]
  rw [show edges (dir lp rp ld rd)=e from len,B.edgeCount]
  unfold WordSelection.table row
  rw [packetIndices B k,portListData,List.length_map,List.map_map]
  rfl

end Network
end Ssc.D1.ChildRows


