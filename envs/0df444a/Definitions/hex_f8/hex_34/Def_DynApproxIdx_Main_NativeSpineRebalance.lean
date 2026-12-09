-- Prove2me | Definitions.hex_f8.hex_34.Def_DynApproxIdx_Main_NativeSpineRebalance
-- name    : DynApproxIdx_Main_NativeSpineRebalance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:35:18.332115+00:00
-- url     : https://prove2.me/theorems/f834f8e8-0ea9-5bd9-9112-91e8ef0eaea3
-- title:
--   Persistent balanced-tree reassembly for two or three children and an overflowing recursive result
-- statement:
--   At one level of a balanced signature tree, let one or two sibling subtrees precede the recursive result in a chosen orientation. A fixed sequence of native record operations gives exactly the joined one- or two-node fragment at the next height, preserves total population, takes at most 39 bounded command steps and allocates at most 26 words. The construction preserves all preexisting arena records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path copying and ordered signature dictionaries.

import Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeSpineDescent
import Definitions.hex_ef.hex_c5.Def_DynApproxIdx_Main_NativeSignatureAssembly

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

abbrev Fragment := Pack Entry Measure

/-- Siblings precede the recursive spine in its chosen orientation. A three-node
contributes two siblings, including the middle subtree. -/
inductive Sides where | one (a : Node) | two (a b : Node)

def Sides.good (h : ℕ) : Sides → Prop
  | .one a => Good orderOps h a
  | .two a b => Good orderOps h a ∧ Good orderOps h b

def Sides.weight : Sides → ℕ | .one a => a.count | .two a b => a.count+b.count
def fragWeight : Fragment → ℕ | .one a => a.count | .two a b => a.count+b.count

def merged (rev : Bool) : Sides → Fragment → Fragment
  | .one a,.one z => .one (pairAt orderOps rev a z)
  | .one a,.two z y => .one (tripleAt orderOps rev a z y)
  | .two a b,.one z => .one (tripleAt orderOps rev a b z)
  | .two a b,.two z y => .two (pairAt orderOps rev a b) (pairAt orderOps rev z y)

def packPlaced (B R top : ℕ) (s : NatState) : Fragment → Prop
  | .one z => placed B R top s.mem (s.mem 20) (encode z) ∧ s.mem 21=0
  | .two z y => placed B R top s.mem (s.mem 20) (encode z) ∧ placed B R top s.mem (s.mem 21) (encode y)

def sidesPlaced (B R top : ℕ) (s : NatState) : Sides → Prop
  | .one a => placed B R top s.mem (s.mem 26) (encode a)
  | .two a b => placed B R top s.mem (s.mem 26) (encode a) ∧ placed B R top s.mem (s.mem 27) (encode b)

/-- Orientation is static, so reversing a construction only exchanges input
registers. A ternary node uses register 28 for its intermediate record. -/
def pairAction (rev : Bool) (a b dst : ℕ) := if rev then NodeAction.link b a 2 dst else .link a b 2 dst
def tripleActions (rev : Bool) (a b c dst : ℕ) : List NodeAction :=
  if rev then [.link b a 2 28,.link c 28 3 dst] else [.link b c 2 28,.link a 28 3 dst]
def mergePlan (rev triple two : Bool) : List NodeAction :=
  match triple,two with
  | false,false => [pairAction rev 26 20 20,.clear 21]
  | false,true => tripleActions rev 26 20 21 20++[.clear 21]
  | true,false => tripleActions rev 26 27 20 20++[.clear 21]
  | true,true => [pairAction rev 26 27 28,pairAction rev 20 21 21,.move 28 20]
def Sides.isTwo : Sides → Bool | .one _ => false | .two .. => true
def fragTwo : Fragment → Bool | .one _ => false | .two .. => true

def mergeRegs : Finset ℕ := {6,7,8,9,14,20,21,28}

def NativeSpineRebalanceSpec : Prop :=
  (∀ (rev : Bool) (R B top h : ℕ) (a : Sides) (z : Fragment) (s : NatState),
    B<R → top+26<R → h<R → a.weight+fragWeight z<R → a.good h → z.good orderOps h → s.mem 6=top →
    sidesPlaced B R top s a → packPlaced B R top s z →
    let cmd := Assembly.emit (mergePlan rev a.isTwo (fragTwo z))
    ∃ (cost words : ℕ) (d : NatState), cost≤39 ∧ words≤26 ∧ BEval R cmd s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev a z) ∧
      (merged rev a z).good orderOps (h+1) ∧ fragWeight (merged rev a z)=a.weight+fragWeight z ∧
      ∀j,j∉mergeRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀ rev triple two,(Assembly.emit (mergePlan rev triple two)).room)

end DynApproxIdx.Main.SignatureArena


