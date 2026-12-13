-- Prove2me | Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows
-- name    : DynApproxIdx_Main_NativeConcretePlanPatchRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:27:10.817319+00:00
-- url     : https://prove2.me/theorems/bca825e0-1fd9-550d-b2c2-a7bc00c72819
-- title:
--   Concrete old and new plan row arrays
-- statement:
--   Each executable edit plan determines a concrete old replacement row list and a new replacement row list. The old rows are interned against the current dictionary; the new rows are interned against the dictionary after the old-side pack. Their payload and identifier sequences match the corresponding ordered-name packing operations exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch executor and its ordered-name dictionary representation.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_a0.hex_b9.Def_DynApproxIdx_Main_NativeConcreteReplacementRows

namespace DynApproxIdx.Main.NativeConcretePlanPatchRows
open NativeExecuteEditLayer NativeExecutePatchPair NativeReplacementTree
open NativeConcreteReplacementRows NumericParsePass

def oldRows (p : Plan) : List NativeReplacementTree.Row :=
  NativeReplacementTree.namedRows p.dictionary (p.left.rows p.edges p.current.sides)

def newRows (p : Plan) : List NativeReplacementTree.Row :=
  NativeReplacementTree.namedRows p.middleTable (p.right.rows p.edges p.current.sides)

/-- A patch plan determines the actual interned row arrays on both sides. The new rows are
interned into the dictionary produced by the old-side pack, so their handles match the paired
publication sequence exactly. -/
def Spec : Prop :=
  ∀ p : Plan,
    (oldRows p).length = (p.left.rows p.edges p.current.sides).length ∧
    (oldRows p).map Prod.fst = p.left.rows p.edges p.current.sides ∧
    (oldRows p).map Prod.snd = (pack p.dictionary (p.left.rows p.edges p.current.sides)).1 ∧
    (newRows p).length = (p.right.rows p.edges p.current.sides).length ∧
    (newRows p).map Prod.fst = p.right.rows p.edges p.current.sides ∧
    (newRows p).map Prod.snd =
      (pack (pack p.dictionary (p.left.rows p.edges p.current.sides)).2
        (p.right.rows p.edges p.current.sides)).1

end DynApproxIdx.Main.NativeConcretePlanPatchRows


