-- Prove2me | Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena
-- name    : DynApproxIdx_Main_SignatureArena
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:28:09.538571+00:00
-- url     : https://prove2.me/theorems/07930e9f-72b2-5140-be8b-94c58f164349
-- title:
--   A persistent signature-node arena with cached populations, heights and boundary keys
-- statement:
--   A leaf with three key words and an identifier, or a branching record for any two already allocated subtrees, can be built with thirteen bounded stores. The native fragment preserves earlier allocated nodes, exposes the new root to the native name search, and records the child pointers, subtree population, height and last key. The number of native steps per record is bounded by an absolute constant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent signature dictionaries and their balanced branching representation.

import Definitions.hex_e6.hex_78.Def_DynApproxIdx_Main_NativeOrderedLookup
namespace DynApproxIdx.Main.SignatureArena
open NativeOrderedLookup OrderedNameTable RangeTree.RAM
open RangeTree.RAM.Expr (reg)
inductive Bin where
  | tip (k : Key) (n : ℕ)
  | fork (arity : ℕ) (a b : Bin)
def Bin.raw : Bin → Shape
  | .tip k n => .leaf k n
  | .fork _ a b => .fork a.raw b.raw
def Bin.height : Bin → ℕ
  | .tip .. => 0
  | .fork _ a _ => a.height+1
def Bin.fields (l r : ℕ) (t : Bin) : List ℕ :=
  let last := parts t.raw.last
  let trail := [last.1,last.2.1,last.2.2,t.height,t.raw.entries.length]
  match t with
  | .tip k n => let x := parts k;[0,n,x.1,x.2.1,x.2.2,l,r,1]++trail
  | .fork ar a _ => let x := parts a.raw.last;[1,a.raw.entries.length,x.1,x.2.1,x.2.2,l,r,ar]++trail
/-- Each child address and all thirteen words precede the current allocation cursor. -/
def placed (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) (t : Bin) : Prop :=
  128 ≤ p ∧ p+13 ≤ top ∧ (∀ i : Fin 13,m (p+i)=(t.fields (m (p+5)) (m (p+6)))[i.val]!) ∧
  match t with
  | .tip k n => below B k ∧ n+1 < R
  | .fork _ a b => placed B R top m (m (p+5)) a ∧ placed B R top m (m (p+6)) b
def pointer (r j : ℕ) := reg r + Expr.lit j
def cell (r j : ℕ) := Expr.load (pointer r j)
/-- Sequential stores of a statically compiled record. -/
def emitFields (dst j : ℕ) : List Expr → Cmd
  | [] => .skip
  | e::es => .seq (.store (pointer dst j) e) (emitFields dst (j+1) es)
/-- Registers 6, 7, 8 and 9 contain the allocation cursor, left child,
right child and logical degree. Input children are shared with all earlier roots. -/
def parentFields : List Expr :=
  [1,cell 7 12,cell 7 8,cell 7 9,cell 7 10,reg 7,reg 8,reg 9,
   cell 8 8,cell 8 9,cell 8 10,cell 7 11+1,cell 7 12+cell 8 12]
def parentCmd := emitFields 6 0 parentFields
/-- Addresses read by these pure expressions before allocating a record. -/
def SafeRead (top : ℕ) (m : ℕ → ℕ) : Expr → Prop
  | .lit _ => True
  | .reg i => i < top
  | .load e => SafeRead top m e ∧ e.eval m < top
  | .bin _ a b => SafeRead top m a ∧ SafeRead top m b
def extend (m : ℕ → ℕ) (p : ℕ) (row : List ℕ) (i : ℕ) :=
  if p ≤ i then row[i-p]?.getD (m i) else m i
/-- Registers 7, 8, 9 contain the three key words and 10 contains the name. -/
def leafFields : List Expr :=
  [0,reg 10,reg 7,reg 8,reg 9,0,0,1,reg 7,reg 8,reg 9,0,1]
def leafCmd := emitFields 6 0 leafFields
def Built (B R top : ℕ) (cmd : Cmd) (s : NatState) (a : Bin) :=
  ∃ t, BEval R cmd s 13 t ∧ t.input=s.input ∧ t.output=s.output ∧
    placed B R (top+13) t.mem top a ∧ ∀ i, i<top ∨ top+13 ≤ i → t.mem i=s.mem i
end DynApproxIdx.Main.SignatureArena


