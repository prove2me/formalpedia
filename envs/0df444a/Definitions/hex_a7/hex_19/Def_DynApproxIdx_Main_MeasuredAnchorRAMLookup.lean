-- Prove2me | Definitions.hex_a7.hex_19.Def_DynApproxIdx_Main_MeasuredAnchorRAMLookup
-- name    : DynApproxIdx_Main_MeasuredAnchorRAMLookup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:44:13.129057+00:00
-- url     : https://prove2.me/theorems/a719ff3c-669e-5c10-813b-e7c9e2839dcc
-- title:
--   Native measured navigation for the anchor catalogue and stable identifier directory
-- statement:
--   A persistent numeric tree caches ordinal count, raw-letter width, and live-ID count. Linked RAM instructions descend by any of these measures and accumulate a chosen second measure.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates

namespace DynApproxIdx.Main.MeasuredAnchorRAMLookup
open RangeTree.RAM MeasuredSequence
open RangeTree.RAM.Expr (reg)

/-- The same descent works for a row ordinal, a raw-letter offset, or a
rank among live immutable identifiers. -/
inductive Axis where | rows | letters | live deriving DecidableEq

def Axis.field : Axis → ℕ | .rows=>1 | .letters=>2 | .live=>3

structure Payload where
  letters : ℕ
  live : ℕ
  first : ℕ
  second : ℕ
  deriving Inhabited, DecidableEq

inductive Tree where
  | leaf (item : Payload)
  | fork (left right : Tree)

def weight (axis : Axis) : Tree→ℕ
  | .leaf p=>match axis with | .rows=>1 | .letters=>p.letters | .live=>p.live
  | .fork a b=>weight axis a+weight axis b

def height : Tree→ℕ | .leaf _=>0 | .fork a b=>1+max (height a) (height b)

def contents : Tree→List Payload
  | .leaf p=>[p]
  | .fork a b=>contents a++contents b

def total (axis : Axis) (xs : List Payload) := (xs.map (fun x=>weight axis (.leaf x))).sum

structure Answer where
  skipped : ℕ
  residual : ℕ
  item : Payload

def choose (axis tally : Axis) (prefixValue q : ℕ) : Tree → Answer
  | .leaf p=>⟨prefixValue,q,p⟩
  | .fork a b=>if q<weight axis a then choose axis tally prefixValue q a
    else choose axis tally (prefixValue+weight tally a) (q-weight axis a) b

def encode {α β : Type} (payload : α→Payload) : MeasuredSequence.Tree α β → Tree
  | .leaf x _=>.leaf (payload x)
  | .two _ _ _ a b=>.fork (encode payload a) (encode payload b)
  | .three _ _ _ a b c=>.fork (encode payload a) (.fork (encode payload b) (encode payload c))

def rowPayload (r : IndexedAnchorRows.NumericRow) : Payload := ⟨r.1*r.2,1,r.1,r.2⟩
def gapPayload (g : FrozenAnchorCoordinates.Gap) : Payload := ⟨g.delta,if g.alive then 1 else 0,g.delta,if g.alive then 1 else 0⟩

/-- Fields 1--3 cache the left child's ordinal, raw-letter and live counts.
Internal fields 4--5 are pointers, while a leaf uses them for its payload.
The final three words cache the current node's whole-subtree measures. -/
def stored (R : ℕ) (m : ℕ→ℕ) (p : ℕ) (t : Tree) : Prop :=
  (128≤p ∧ p+8<R ∧ ∀ axis, m (p+5+axis.field)=weight axis t ∧ weight axis t<R) ∧
  match t with
  | .leaf x=>m p=0 ∧ m (p+4)=x.first ∧ m (p+5)=x.second ∧ x.first<R ∧ x.second<R
  | .fork a b=>m p=1 ∧ (∀ axis,m (p+axis.field)=weight axis a) ∧
      stored R m (m (p+4)) a ∧ stored R m (m (p+5)) b

def field (d : ℕ) := Expr.load (reg 50+Expr.lit d)
def leftChild := Cmd.set 50 (field 4)
def rightChild (axis tally : Axis) := Cmd.seq (.set 51 (reg 51-field axis.field))
  (.seq (.set 52 (reg 52+field tally.field)) (.set 50 (field 5)))
def path (axis tally : Axis) := Cmd.whileLt 0 (field 0) (.ifLt (reg 51) (field axis.field) leftChild (rightChild axis tally))
def program (axis tally : Axis) := Cmd.seq (.set 52 0) (path axis tally)

end DynApproxIdx.Main.MeasuredAnchorRAMLookup


