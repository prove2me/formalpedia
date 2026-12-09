-- Prove2me | Definitions.hex_c4.hex_d6.Def_DynApproxIdx_Main_NativeBalancedSpineJoin
-- name    : DynApproxIdx_Main_NativeBalancedSpineJoin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:36:45.339079+00:00
-- url     : https://prove2.me/theorems/c4d6cec8-a5bc-5fa6-8cc0-e25f55263485
-- title:
--   Persistent balanced signature join by runtime height dispatch and native parent-stack reconstruction
-- statement:
--   Let two encoded balanced signature trees have heights $h_a,h_b$ and total population fitting a native word. One fixed register program computes the exact ordered measured-tree join, preserving both inputs and every previously allocated record. Writing $f=|h_a-h_b|$, the program uses at most $54f+29$ bounded command steps and allocates at most $28f+13$ words. It returns a valid balanced root and leaves the input and output tapes untouched.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path copying for dynamic signature dictionaries and sequence updates.

import Definitions.hex_f8.hex_34.Def_DynApproxIdx_Main_NativeSpineRebalance

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM MeasuredSequence OrderedNameTable NativeOrderedLookup
open RangeTree.RAM.Expr (reg)

def siblings (rev : Bool) : Node → Sides
  | t@(.leaf ..) => .one t
  | .two _ _ _ a b => .one (if rev then b else a)
  | .three _ _ _ a b c => .two (if rev then c else a) b

def firstSibling (rev ar : Bool) : Expr :=
  if rev then if ar then .load (cell 22 6+6) else cell 22 6 else cell 22 5
def middleSibling : Expr := .load (cell 22 6+5)
def gather (rev ar : Bool) : Cmd :=
  if ar then .seq (.set 26 (firstSibling rev true)) (.set 27 middleSibling) else .set 26 (firstSibling rev false)
def rebuildBranch (rev ar : Bool) : Cmd := .seq (gather rev ar)
  (.ifLt 0 (reg 21) (Assembly.emit (mergePlan rev ar true)) (Assembly.emit (mergePlan rev ar false)))
def popFrame (rev : Bool) : Cmd :=
  .seq (.set 22 (.load (reg 19+1))) (.seq (.set 19 (.load (reg 19)))
    (.ifLt (cell 22 7) 3 (rebuildBranch rev false) (rebuildBranch rev true)))
def popRegs : Finset ℕ := {6,7,8,9,14,19,20,21,22,26,27,28}

/-- The native parent-stack operation follows the saved pointer, obtains the
untouched siblings from the original node, dispatches on the actual arity and
pack marker, and rebalances one whole level. -/
def NativeSpinePopSpec : Prop :=
  (∀ (rev : Bool) (R B top h : ℕ) (tree : Node) (parents : List Node) (z : Fragment) (s : NatState),
    B<R → top+26<R → h<R → (siblings rev tree).weight+fragWeight z<R → Good orderOps (h+1) tree →
    z.good orderOps h → s.mem 6=top → stacked B R top s.mem (s.mem 19) (tree::parents) → packPlaced B R top s z →
    ∃ (cost words : ℕ) (d : NatState), cost≤45 ∧ words≤26 ∧ BEval R (popFrame rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (merged rev (siblings rev tree) z) ∧
      stacked B R (top+words) d.mem (d.mem 19) parents ∧
      (merged rev (siblings rev tree) z).good orderOps (h+1) ∧
      fragWeight (merged rev (siblings rev tree) z)=(siblings rev tree).weight+fragWeight z ∧
      ∀j,j∉popRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀rev,(popFrame rev).room)

def ascend (rev : Bool) : Cmd := .whileLt 0 (reg 19) (popFrame rev)
def joinedSpine (rev : Bool) : Cmd := .seq (descend rev)
  (.seq (.set 20 (reg 15)) (.seq (.set 21 (reg 16)) (ascend rev)))
def spineWorkRegs : Finset ℕ := {6,7,8,9,14,15,17,19,20,21,22,26,27,28}

/-- Root 15 is the taller tree, root 16 is its equal-height join operand,
register 17 holds the height difference, and register 19 initially denotes
an empty parent stack. The result is the exact one- or two-tree fragment of
the mathematical spine join. -/
def NativeBalancedSpineJoinSpec : Prop :=
  (∀ (rev : Bool) (R B top h f : ℕ) (large small : Node) (s : NatState),
    B<R → top+28*f<R → h+f<R → large.count+small.count<R → Good orderOps (h+f) large → Good orderOps h small →
    s.mem 6=top → s.mem 17=f → s.mem 19=0 → placed B R top s.mem (s.mem 15) (encode large) →
    placed B R top s.mem (s.mem 16) (encode small) →
    ∃ (cost words : ℕ) (d : NatState),cost≤54*f+4 ∧ words≤28*f ∧ BEval R (joinedSpine rev) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+words ∧ packPlaced B R (top+words) d (spine orderOps rev f large small) ∧
      (spine orderOps rev f large small).good orderOps (h+f) ∧ fragWeight (spine orderOps rev f large small)=large.count+small.count ∧
      ∀j,j∉spineWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧
  (∀rev,(joinedSpine rev).room)

/-- A one-node fragment already occupies the output register. A two-node
fragment is combined into its final binary root, in the chosen orientation. -/
def finishRoot (rev : Bool) : Cmd := .ifLt 0 (reg 21)
  (.seq (if rev then combineCall 21 20 2 else combineCall 20 21 2) (.set 20 (reg 14))) .skip

def joinCase (rev : Bool) (large small : ℕ) : Cmd :=
  .seq (.set 15 (reg large)) (.seq (.set 16 (reg small)) (.seq (.set 17 (cell 15 11-cell 16 11))
    (.seq (.set 19 0) (.seq (joinedSpine rev) (finishRoot rev)))))

def nativeJoin := Cmd.ifLt (cell 30 11) (cell 31 11) (joinCase true 31 30) (joinCase false 30 31)
def joinWorkRegs : Finset ℕ := {6,7,8,9,14,15,16,17,19,20,21,22,26,27,28}

def heightDistance (a b : Node) := max (a.height-b.height) (b.height-a.height)

/-- Reload the cached heights of roots 30 and 31, join in the appropriate
orientation and return the new root in register 20. Both operands remain
intact. The allocation and instruction bounds are uniform in the tree sizes. -/
def NativePersistentJoinSpec : Prop :=
  (∀ (R B top : ℕ) (a b : Node) (s : NatState),
    B<R → top+28*heightDistance a b+13<R → max a.height b.height<R → a.count+b.count<R →
    Good orderOps a.height a → Good orderOps b.height b → s.mem 6=top →
    placed B R top s.mem (s.mem 30) (encode a) → placed B R top s.mem (s.mem 31) (encode b) →
    ∃ (cost words : ℕ) (d : NatState),cost≤54*heightDistance a b+29 ∧ words≤28*heightDistance a b+13 ∧
      BEval R nativeJoin s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧
      placed B R (top+words) d.mem (d.mem 20) (encode (join orderOps a b)) ∧
      Good orderOps (join orderOps a b).height (join orderOps a b) ∧
      ∀j,j∉joinWorkRegs → (j<top ∨ top+words≤j) → d.mem j=s.mem j) ∧ nativeJoin.room

end DynApproxIdx.Main.SignatureArena


