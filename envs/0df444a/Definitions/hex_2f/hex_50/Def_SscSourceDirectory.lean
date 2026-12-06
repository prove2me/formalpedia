-- Prove2me | Definitions.hex_2f.hex_50.Def_SscSourceDirectory
-- name    : SscSourceDirectory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:37.989092+00:00
-- url     : https://prove2.me/theorems/2f5008b4-729c-501c-b3ed-3db24c3188f4
-- title:
--   Reading port directories from original vertex records
-- statement:
--   Reads each unary incidence address directly from the external two-bit encoding and emits the canonical port records.

import Definitions.hex_f0.hex_83.Def_SscWordArray
import Definitions.hex_ed.hex_11.Def_SscWordIteration
import Definitions.hex_2f.hex_d0.Def_SscPortDirectory
import Definitions.hex_5d.hex_45.Def_SscOriginalRows

namespace Ssc.D1.SourceDirectory

open WordCode WordCode.WordFunction WordCode.WordProcedure WordCode.WordRecords WordIteration

def number (x : List Bool) := (ExternalFields.number x).length

def countNumber {n} {x : Store n→List Bool} (X : Routine x) : Number (fun s=>number (x s)) :=
  size (one (checked ExternalFields.valueOp) X)

def restAt (x : List Bool) (i : ℕ) := repeated ExternalFields.rest x.length i x

def skipFields {n} {x : Store n→List Bool} {i : Store n→ℕ} (X : Routine x) (I : Number i) :
    Routine (fun s=>restAt (x s) (i s)) := iterateWithin (checked ExternalFields.restOp) X (size X) I

def atPort (x : List Bool) (i : ℕ) := number (restAt x (i+1))

def sourcePorts (x : List Bool) := framed (natWord (number x)) (arrayWords (number x) (fun i=>natWord (atPort x i)))

noncomputable def readPorts {n} {x : Store n→List Bool} (X : Routine x) : Routine (fun s=>sourcePorts (x s)) :=
  let cnt := countNumber X
  let base := lift X
  let pos := plus (size (argument 0)) (constant 1)
  let value := countNumber (skipFields base pos)
  (framedWord cnt (writeArray value cnt)).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,sourcePorts,atPort])

def entryTag (side : Bool) (v : ℕ) := [false,side]++(natWord v++[false])
def tagWord {n} {v : Store n→ℕ} (side : Bool) (V : Number v) : Routine (fun s=>entryTag side (v s)) :=
  join (literal [false,side]) (join V (literal [false]))

private theorem unaryShort (n : ℕ) (tail : List Bool) : tail.length≤(UnaryReader.encoded n tail).length := by
  rw [OriginalPorts.fieldLength]; omega

theorem exactPorts {e : ℕ} (ps : List (Fin e)) (desc tail : List Bool) :
    sourcePorts (OriginalRows.raw (ps.map Fin.val,desc) tail)=PortDirectory.portList ps := by
  let ns := ps.map Fin.val
  let suffix := UnaryReader.encoded desc.length (OriginalRows.bits desc++tail)
  let raw := OriginalRows.raw (ps.map Fin.val,desc) tail
  have size : number raw=ps.length := by
    change (ExternalFields.number (UnaryReader.encoded ns.length (OriginalPorts.external ns suffix))).length=_
    rw [(ExternalFields.split ..).1,List.length_replicate,List.length_map]
  have read (j : Fin ps.length) : atPort raw j.val=ps[j.val].val := by
    have valid : j.val+1≤(ns.length::ns).length := by simp [ns]
    have next := WordIteration.suffix ExternalFields.rest UnaryReader.encoded (fun i t=>(ExternalFields.split i t).2) unaryShort
      (ns.length::ns) suffix (j.val+1) raw.length valid (by rfl)
    change number (restAt raw (j.val+1))=_
    change restAt raw (j.val+1)=_ at next
    rw [next,List.drop_succ_cons]
    have hn : j.val<ns.length := by simpa [ns] using j.isLt
    rw [List.drop_eq_getElem_cons hn,List.foldr_cons]
    change (ExternalFields.number (UnaryReader.encoded ns[j.val] _)).length=_
    rw [(ExternalFields.split ..).1,List.length_replicate]; simp [ns]
  change framed (natWord (number raw)) (arrayWords (number raw) (fun i=>natWord (atPort raw i)))=_
  rw [size,arrayEq (fun i=>natWord (atPort raw i)) (fun j : Fin ps.length=>natWord ps[j.val].val) (fun j=>congrArg natWord (read j))]
  rfl

def afterRow (x : List Bool) := OriginalRows.skipRow.eval ![x]

def rowsFrom (x : List Bool) (i : ℕ) := repeated afterRow x.length i x

def skipRows {n} {x : Store n→List Bool} {i : Store n→ℕ} (X : Routine x) (I : Number i) : Routine (fun s=>rowsFrom (x s) (i s)) :=
  iterateWithin ((checked OriginalRows.skipRow).convert (fun s=>congrArg _ (unaryStore s))) X (size X) I

theorem afterRows (vs : List OriginalRows.Descriptor) (tail : List Bool) (i : ℕ) (valid : i≤vs.length) :
    rowsFrom (OriginalRows.stream vs tail) i=OriginalRows.stream (vs.drop i) tail :=
  WordIteration.suffix afterRow OriginalRows.raw OriginalRows.skipped
    (fun v t=>(Nat.le_add_left t.length (OriginalRows.ports v).length).trans (OriginalRows.rowRoom v t)) vs tail i _ valid le_rfl

def indexedSide (side : Bool) (raw : List Bool) (n : ℕ) := arrayWords n
  (fun i=>framed (sourcePorts (rowsFrom raw i)) (entryTag side i))

noncomputable def readSide {n} {x : Store n→List Bool} {v : Store n→ℕ} (side : Bool) (X : Routine x) (V : Number v) :
    Routine (fun s=>indexedSide side (x s) (v s)) :=
  let pos := size (argument (0:Fin (n+1)))
  let ps := readPorts (skipRows (lift X) pos)
  (writeArray (framedWord ps (tagWord side pos)) V).convert (fun s=>by
    simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,indexedSide])

end Ssc.D1.SourceDirectory


