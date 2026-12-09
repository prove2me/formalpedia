-- Prove2me | Definitions.hex_04.hex_a3.Def_DynApproxIdx_Main_MeasuredAnchorPathCopy
-- name    : DynApproxIdx_Main_MeasuredAnchorPathCopy
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:58:07.515839+00:00
-- url     : https://prove2.me/theorems/04a3eb0c-8c51-5959-8e91-226eb3d2147b
-- title:
--   Single-path persistent edits of measured anchor records
-- statement:
--   Copy the search path in a nine-word immutable numeric record tree, replacing the located leaf and updating each ancestor cache.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena
import Definitions.hex_15.hex_c6.Def_DynApproxIdx_Main_FrozenAnchorDirectory

namespace DynApproxIdx.Main.MeasuredAnchorPathCopy
open MeasuredAnchorRAMLookup
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell emitFields)

/-- Replace precisely the leaf found by a measured search. The other
child of every visited fork is shared with the earlier tree. -/
def replaceAt (axis : Axis) (q : ℕ) (u : Payload) : Tree → Tree
  | .leaf _ => .leaf u
  | .fork a b => if q<weight axis a then .fork (replaceAt axis q u a) b
    else .fork a (replaceAt axis (q-weight axis a) u b)

def pathNodes (axis : Axis) (q : ℕ) : Tree → ℕ
  | .leaf _ => 1
  | .fork a b => 1+(if q<weight axis a then pathNodes axis q a else pathNodes axis (q-weight axis a) b)

def target (axis : Axis) (q : ℕ) : Tree → Payload
  | .leaf u => u
  | .fork a b => if q<weight axis a then target axis q a else target axis (q-weight axis a) b

def shiftedItem (ins : Bool) (x : Payload) : Payload :=
  let v:=if ins then x.letters+1 else x.letters-1
  {x with letters:=v,first:=v}

def retiredItem (x : Payload) : Payload := {x with live:=0,second:=0}

def shiftShape (ins : Bool) (pivot : ℕ) (t : Tree) :=
  if pivot<weight .letters t then replaceAt .letters pivot (shiftedItem ins (target .letters pivot t)) t else t

def retireShape (rank : ℕ) (t : Tree) :=
  replaceAt .rows rank (retiredItem (target .rows rank t)) t

/-- Cache the old and new selected leaf masses in registers 11/12 and
7/8 respectively. Registers 9/10 contain the replacement leaf payload. -/
def revised (raw : Bool) (e : Expr) := e-reg (if raw then 11 else 12)+reg (if raw then 7 else 8)

def nodeFields (left : Bool) : List Expr :=
  [1,cell 50 1,if left then revised true (cell 50 2) else cell 50 2,
   if left then revised false (cell 50 3) else cell 50 3,
   if left then reg 6+9 else cell 50 4,if left then cell 50 5 else reg 6+9,
   cell 50 6,revised true (cell 50 7),revised false (cell 50 8)]

def bump := Cmd.set 6 (reg 6+9)
def residualCmd (axis : Axis) (left : Bool) :=
  if left then Cmd.skip else Cmd.set 51 (reg 51-cell 50 axis.field)
def walkNode (axis : Axis) (left : Bool) :=
  Cmd.seq (emitFields 6 0 (nodeFields left)) (.seq (residualCmd axis left)
    (.seq (.set 50 (cell 50 (if left then 4 else 5))) bump))
def copyLoop (axis : Axis) := Cmd.whileLt 0 (cell 50 0)
  (.ifLt (reg 51) (cell 50 axis.field) (walkNode axis true) (walkNode axis false))
def copyLeaf := Cmd.seq MeasuredAnchorArena.leafCmd bump
def copyCmd (axis : Axis) := Cmd.seq (copyLoop axis) copyLeaf

def arguments (m : ℕ→ℕ) (old new : Payload) :=
  m 7=new.letters ∧ m 8=new.live ∧ m 9=new.first ∧ m 10=new.second ∧
  m 11=old.letters ∧ m 12=old.live

/-- The allocator and two navigation registers can change. Outside the
newly allocated spine all heap words and all other registers are preserved. -/
def unchanged (s out : NatState) (lo hi : ℕ) :=
  out.input=s.input ∧ out.output=s.output ∧
    ∀ i,i≠6 → i≠50 → i≠51 → (i<lo ∨ hi ≤ i) → out.mem i=s.mem i

def Ready (R top p q : ℕ) (s : NatState) (axis : Axis) (u : Payload) (t : Tree) :=
  MeasuredAnchorArena.placed R top s.mem p t ∧ s.mem 6=top ∧ s.mem 50=p ∧ s.mem 51=q ∧
  top+9*pathNodes axis q t<R ∧ q<R ∧ arguments s.mem (target axis q t) u ∧
  u.letters<R ∧ u.live<R ∧ u.first<R ∧ u.second<R ∧ ∀ x,weight x (replaceAt axis q u t)<R

def Copied (R top q : ℕ) (s : NatState) (axis : Axis) (u : Payload) (t : Tree) :=
  let finish:=top+9*pathNodes axis q t
  ∃ k d,BEval R (copyCmd axis) s k d ∧ k ≤ 14*pathNodes axis q t+10 ∧ unchanged s d top finish ∧
    d.mem 6=finish ∧ MeasuredAnchorArena.placed R finish d.mem top (replaceAt axis q u t)

end DynApproxIdx.Main.MeasuredAnchorPathCopy


