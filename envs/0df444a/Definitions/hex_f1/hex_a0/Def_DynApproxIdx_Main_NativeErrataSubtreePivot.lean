-- Prove2me | Definitions.hex_f1.hex_a0.Def_DynApproxIdx_Main_NativeErrataSubtreePivot
-- name    : DynApproxIdx_Main_NativeErrataSubtreePivot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:35:48.399063+00:00
-- url     : https://prove2.me/theorems/f1a0a568-51eb-5df4-aa0d-91cebd1a6bc4
-- title:
--   Read the pivot bucket of a stored nonempty routing subtree
-- statement:
--   The RAM uses the stored right-child address to recover the exact bucket index of the pivot in constant time.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d9.hex_e4.Def_DynApproxIdx_Main_NativeErrataRoutingShape

namespace DynApproxIdx.Main.NativeErrataSubtreePivot
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataRoutingNode (Task)
open NativeErrataRoutingShape (Shape AtRank)
open NativeNumericFormation (wordsAt)
open WeightedGroups (Item Tree)

def program := Cmd.set 41 (reg 10+(Expr.load (reg 12+3)-(reg 12+8))/8)

def Spec : Prop :=
  (∀ (R start : ℕ) (bs : List Item) (t : Task) (tree : Tree) (s : NatState),
    Shape start bs t tree → 0 < t.count → 128 ≤ t.node → t.endAt < R →
    s.mem 10=t.low → s.mem 12=t.node → t.low < R →
    wordsAt s.mem t.node (NativeErrataRouting.image t.node tree) →
    ∃ (i : ℕ) (d : NatState),i < bs.length ∧ AtRank start bs t i ∧ d.mem 41=i ∧
      BEval R program s 1 d ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠41 → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataSubtreePivot


