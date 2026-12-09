-- Prove2me | Definitions.hex_e6.hex_78.Def_DynApproxIdx_Main_NativeOrderedLookup
-- name    : DynApproxIdx_Main_NativeOrderedLookup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:26:32.776368+00:00
-- url     : https://prove2.me/theorems/e67869d9-1638-5923-b4d9-0ef1de1be21b
-- title:
--   Physical layout and native lookup for three-word signature keys
-- statement:
--   A fixed native word-RAM loop finds the rank and optional identifier of a three-word signature key in a represented balanced name table in time linear in its height. Raw key fields are stored separately and compared by an order-preserving radix expression. The routine preserves the physical tree, input, output and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, signature naming, recompression and bounded-key dictionary access.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
import Definitions.hex_c0.hex_cb.Def_DynApproxIdx_Main_OrderedNameTable
namespace DynApproxIdx.Main.NativeOrderedLookup
open OrderedNameTable MeasuredSequence RangeTree.RAM
def parts : Key → ℕ×ℕ×ℕ
  | .letter x => (0,x,0)
  | .power i n => (1,i,n)
  | .pair i j => (2,i,j)
def below (B : ℕ) (k : Key) := (parts k).1<B ∧ (parts k).2.1<B ∧ (parts k).2.2<B
def number (B : ℕ) (k : Key) := let p := parts k;(p.1*B+p.2.1)*B+p.2.2
inductive Shape where
  | leaf (key : Key) (name : ℕ)
  | fork (left right : Shape)
def Shape.entries : Shape → List Entry
  | .leaf k i => [(k,i)]
  | .fork a b => a.entries++b.entries
def Shape.last : Shape → Key
  | .leaf k _ => k
  | .fork _ b => b.last
def layout : Node → Shape
  | .leaf e _ => .leaf e.1 e.2
  | .two _ _ _ a b => .fork (layout a) (layout b)
  | .three _ _ _ a b c => .fork (layout a) (.fork (layout b) (layout c))
/-- Node words are tag, left population/leaf value, three boundary-key words,
and pointers to the two children. Children may live at arbitrary addresses. -/
def stored (B R : ℕ) (m : ℕ → ℕ) (p : ℕ) : Shape → Prop
  | .leaf k n =>
    128 ≤ p ∧ p < R ∧ m p=0 ∧ m (p+1)=n ∧ n+1 < R ∧
    m (p+2)=(parts k).1 ∧ m (p+3)=(parts k).2.1 ∧ m (p+4)=(parts k).2.2 ∧ below B k
  | .fork a b =>
    128 ≤ p ∧ p < R ∧ m p=1 ∧ m (p+1)=a.entries.length ∧
    m (p+2)=(parts a.last).1 ∧ m (p+3)=(parts a.last).2.1 ∧ m (p+4)=(parts a.last).2.2 ∧ below B a.last ∧
    stored B R m (m (p+5)) a ∧ stored B R m (m (p+6)) b
def route (B : ℕ) (k : Key) : Shape → ℕ×Option ℕ×ℕ
  | .leaf x n => if number B x < number B k then (1,none,1)
    else (0,if number B k < number B x then none else some n,1)
  | .fork a b => if number B a.last < number B k then
      let z := route B k b;(a.entries.length+z.1,z.2.1,1+z.2.2)
    else let z := route B k a;(z.1,z.2.1,1+z.2.2)
def nameWord (n : Option ℕ) := (n.map Nat.succ).getD 0
open RangeTree.RAM.Expr (reg)
def field (i : ℕ) := Expr.load (reg 0+Expr.lit i)
def label := ((field 2*reg 1+field 3)*reg 1+field 4)
def terminal : Cmd := .seq
  (.ifLt label (reg 2) (.seq (.set 3 (reg 3+1)) (.set 4 0))
    (.ifLt (reg 2) label (.set 4 0) (.set 4 (field 1+1))))
  (.set 5 0)
def path : Cmd := .whileLt 0 (reg 5)
  (.ifLt 0 (field 0)
    (.ifLt label (reg 2) (.seq (.set 3 (reg 3+field 1)) (.set 0 (field 6))) (.set 0 (field 5)))
    terminal)
def command : Cmd := .seq (.set 3 0) (.seq (.set 5 1) path)
end DynApproxIdx.Main.NativeOrderedLookup


