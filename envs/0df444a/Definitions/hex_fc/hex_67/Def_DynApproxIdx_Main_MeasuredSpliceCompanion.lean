-- Prove2me | Definitions.hex_fc.hex_67.Def_DynApproxIdx_Main_MeasuredSpliceCompanion
-- name    : DynApproxIdx_Main_MeasuredSpliceCompanion
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:24:46.948438+00:00
-- url     : https://prove2.me/theorems/fc67dfd7-3dda-5e35-ab47-927546ac5c39
-- title:
--   Measured companion records for the native rank-splice arena
-- statement:
--   Decode run rows in the physical sequence representation, and install their raw/ordinal/live navigation fields in a disjoint companion plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena
import Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes

namespace DynApproxIdx.Main.MeasuredSpliceCompanion
open RangeTree.RAM MeasuredAnchorRAMLookup
open RangeTree.RAM.Expr (reg)
open OrderedNameTable NativeOrderedLookup
open SignatureArena (Bin cell emitFields)

def base (C p : ℕ) := C+32*p
def viewPtr (C p : ℕ) := base C p+1

/-- Two payload coordinates (arity and child raw width) occupy the key's
two numerical fields. The entry value holds the stable canonical token ID.
Power and pair labels distinguish the two possible side bits of this pass. -/
def entry (id arity childWidth : ℕ) (side : Bool) : OrderedNameTable.Entry :=
  (if side then .pair arity childWidth else .power arity childWidth,id)
def decode (k : OrderedNameTable.Key) : IndexedAnchorRows.NumericRow :=
  let v:=NativeOrderedLookup.parts k;(v.2.1,v.2.2)

def weighted : SignatureArena.Bin→Tree
  | .tip k _=>.leaf (rowPayload (decode k))
  | .fork _ a b=>.fork (weighted a) (weighted b)

def rowTree : OrderedNameTable.Node→IndexedAnchorRows.RowTree
  | .leaf (k,_) _=>MeasuredSequence.tip IndexedAnchorRows.operations (decode k)
  | .two _ _ _ a b=>MeasuredSequence.pair IndexedAnchorRows.operations (rowTree a) (rowTree b)
  | .three _ _ _ a b c=>MeasuredSequence.triple IndexedAnchorRows.operations (rowTree a) (rowTree b) (rowTree c)

/-- A single companion record is independently meaningful regardless of
the physical addresses of its siblings or its own source node. -/
def record (m : ℕ→ℕ) (dst left right : ℕ) (t : Tree) :=
  ∀ j : Fin 9,m (dst+j)=(MeasuredAnchorArena.fields left right t)[j.val]!

def allRecords (C : ℕ) (source plane : ℕ→ℕ) (p : ℕ) (t : SignatureArena.Bin) : Prop :=
  record plane (viewPtr C p) (viewPtr C (source (p+5))) (viewPtr C (source (p+6))) (weighted t) ∧
  match t with
  | .tip ..=>True
  | .fork _ a b=>allRecords C source plane (source (p+5)) a ∧ allRecords C source plane (source (p+6)) b

def leafFields : List Expr := [0,0,0,0,cell 23 3,cell 23 4,1,cell 23 3*cell 23 4,1]
def forkFields : List Expr := [1,cell 25 7,cell 25 8,cell 25 9,reg 25+1,reg 26+1,
  cell 25 7+cell 26 7,cell 25 8+cell 26 8,cell 25 9+cell 26 9]
def leafCmd := emitFields 24 1 leafFields
def forkCmd := emitFields 24 1 forkFields

def Wrote (R dst l r : ℕ) (cmd : Cmd) (s : NatState) (t : Tree) :=
  ∃ d,BEval R cmd s 9 d ∧ d.input=s.input ∧ d.output=s.output ∧ record d.mem (dst+1) l r t ∧
    ∀ j,j<dst+1 ∨ dst+10 ≤ j → d.mem j=s.mem j

end DynApproxIdx.Main.MeasuredSpliceCompanion


