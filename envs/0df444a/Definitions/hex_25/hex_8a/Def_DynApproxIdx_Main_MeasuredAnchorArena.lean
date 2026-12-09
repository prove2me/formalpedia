-- Prove2me | Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena
-- name    : DynApproxIdx_Main_MeasuredAnchorArena
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:50:35.645998+00:00
-- url     : https://prove2.me/theorems/258a3291-b936-5714-9b81-a242e3221f25
-- title:
--   Physical records for persistent measured anchor trees
-- statement:
--   Construct a numeric leaf or internal record in nine fresh words, preserving every older subtree and all its data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_a7.hex_19.Def_DynApproxIdx_Main_MeasuredAnchorRAMLookup
import Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena

namespace DynApproxIdx.Main.MeasuredAnchorArena
open MeasuredAnchorRAMLookup RangeTree.RAM SignatureArena
open RangeTree.RAM.Expr (reg)

def fields (l r : ℕ) : Tree→List ℕ
  | .leaf x=>[0,0,0,0,x.first,x.second,1,x.letters,x.live]
  | .fork a b=>[1,weight .rows a,weight .letters a,weight .live a,l,r,
      weight .rows a+weight .rows b,weight .letters a+weight .letters b,weight .live a+weight .live b]

/-- The allocated record and every pointed-to child are in the immutable
arena region below the current fresh cursor. -/
def placed (R top : ℕ) (m : ℕ→ℕ) (p : ℕ) (t : Tree) : Prop :=
  128≤p ∧ p+9≤top ∧ (∀ j : Fin 9, m (p+j)=(fields (m (p+4)) (m (p+5)) t)[j.val]!) ∧
  (∀ a,weight a t<R) ∧ match t with
  | .leaf x=>x.first<R ∧ x.second<R
  | .fork a b=>placed R top m (m (p+4)) a ∧ placed R top m (m (p+5)) b

def leafFields : List Expr := [0,0,0,0,reg 9,reg 10,1,reg 7,reg 8]
def forkFields : List Expr := [1,cell 7 6,cell 7 7,cell 7 8,reg 7,reg 8,
  cell 7 6+cell 8 6,cell 7 7+cell 8 7,cell 7 8+cell 8 8]
def leafCmd := emitFields 6 0 leafFields
def forkCmd := emitFields 6 0 forkFields

def Built (R top : ℕ) (cmd : Cmd) (s : NatState) (t : Tree) :=
  ∃ d, BEval R cmd s 9 d ∧ d.input=s.input ∧ d.output=s.output ∧ placed R (top+9) d.mem top t ∧
    ∀ i,i<top ∨ top+9 ≤ i → d.mem i=s.mem i

end DynApproxIdx.Main.MeasuredAnchorArena


