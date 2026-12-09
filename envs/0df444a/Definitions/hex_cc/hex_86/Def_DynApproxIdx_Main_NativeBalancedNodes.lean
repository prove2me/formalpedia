-- Prove2me | Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes
-- name    : DynApproxIdx_Main_NativeBalancedNodes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:39:56.133608+00:00
-- url     : https://prove2.me/theorems/cc8609c8-6a21-538b-b654-e709774f76fa
-- title:
--   Persistent binary and ternary constructors for the native balanced signature tree
-- statement:
--   A fixed native command constructs the two-child or three-child encoding of an ordered measured signature tree. It preserves all existing records and all caller data outside its five explicit registers and the newly allocated words. The tree encoding preserves the logical key order, height and population used by native ordered lookup.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path copying for balanced signature dictionaries and sequence updates.

import Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena

namespace DynApproxIdx.Main.SignatureArena

open MeasuredSequence OrderedNameTable NativeOrderedLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- The physical binary encoding of a balanced two- or three-child logical
node. The second record of a three-node is a two-node for the final children. -/
def encode : Node → Bin
  | .leaf (k,n) _ => .tip k n
  | .two _ _ _ a b => .fork 2 (encode a) (encode b)
  | .three _ _ _ a b c => .fork 3 (encode a) (.fork 2 (encode b) (encode c))

/-- The immediate cursor-advancing parent call. Source registers above 10 can
hold persistent old child pointers. Register 14 returns the fresh record
pointer, and register 6 advances past its thirteen words. -/
def combineCall (left right arity : ℕ) : Cmd :=
  .seq (.set 7 (reg left)) (.seq (.set 8 (reg right)) (.seq (.set 9 (.lit arity))
    (.seq parentCmd (.seq (.set 14 (reg 6)) (.set 6 (reg 6+13))))))

def pairCall := combineCall 11 12 2
def tripleCall := Cmd.seq (combineCall 12 13 2) (combineCall 11 14 3)
def joinRegisters : Finset ℕ := {6,7,8,9,14}

/-- A successful immutable balanced-node construction includes the returned root
and allocation position, all old child heaps, and unmodified caller words. -/
structure Constructed (B R top records ticks : ℕ) (cmd : Cmd) (s d : NatState) (a : Bin) : Prop where
  trace : BEval R cmd s ticks d
  input : d.input=s.input
  output : d.output=s.output
  cursor : d.mem 6=top+13*records
  root : d.mem 14=top+13*(records-1)
  layout : placed B R (top+13*records) d.mem (d.mem 14) a
  frame : ∀j,j∉joinRegisters → (j<top ∨ top+13*records≤j) → d.mem j=s.mem j

/-- Installs both balanced constructor forms on the actual native signature
arena and ties the binary records to ordered search and the measured sequence. -/
def NativeBalancedNodesSpec : Prop :=
  (∀ t : Node,(encode t).raw=layout t) ∧
  (∀ (h : ℕ) (t : Node), Good orderOps h t → (encode t).height=h ∧ (encode t).raw.entries=t.contents ∧
    (encode t).raw.entries.length=t.count) ∧
  (∀ (B R top left right arity : ℕ) (s : NatState) (a b : Bin),
    11≤left → left<64 → 11≤right → right<64 → B<R → arity<R → top+13<R → a.height<R →
    a.raw.entries.length+b.raw.entries.length<R → s.mem 6=top →
    placed B R top s.mem (s.mem left) a → placed B R top s.mem (s.mem right) b →
    ∃d, Constructed B R top 1 18 (combineCall left right arity) s d (.fork arity a b)) ∧
  (∀ (B R top : ℕ) (s : NatState) (a b c : Bin), B<R → 3<R → top+26<R → a.height<R → b.height<R →
    a.raw.entries.length+b.raw.entries.length+c.raw.entries.length<R → s.mem 6=top →
    placed B R top s.mem (s.mem 11) a → placed B R top s.mem (s.mem 12) b →
    placed B R top s.mem (s.mem 13) c →
    ∃d, Constructed B R top 2 36 tripleCall s d (.fork 3 a (.fork 2 b c))) ∧
  pairCall.room ∧ tripleCall.room

end DynApproxIdx.Main.SignatureArena


