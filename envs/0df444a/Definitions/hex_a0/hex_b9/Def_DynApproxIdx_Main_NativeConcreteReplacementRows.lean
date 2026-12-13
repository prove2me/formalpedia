-- Prove2me | Definitions.hex_a0.hex_b9.Def_DynApproxIdx_Main_NativeConcreteReplacementRows
-- name    : DynApproxIdx_Main_NativeConcreteReplacementRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:24:30.097661+00:00
-- url     : https://prove2.me/theorems/a0b99fba-4fcc-5f5e-b5eb-59beeff52e18
-- title:
--   Concrete packed replacement row correspondence
-- statement:
--   For a table and any list of emitted parse items, interning those items as physical replacement rows yields exactly one row per item, preserves the item sequence in row payloads, and stores the same handles returned by the packed dictionary update.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-maintenance construction and its ordered-name dictionary representation.

import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree

namespace DynApproxIdx.Main.NativeConcreteReplacementRows
open NativeReplacementTree NumericParsePass

/-- Exact accounting for the physical row list produced by interning a sequence of emitted
parse items: every item appears once, and the stored row handles are exactly `pack`'s IDs. -/
def Spec : Prop :=
  ∀ (t : OrderedNameTable.Table) (xs : List NumericParsePass.Item),
    (NativeReplacementTree.namedRows t xs).length = xs.length ∧
    (NativeReplacementTree.namedRows t xs).map Prod.fst = xs ∧
    (NativeReplacementTree.namedRows t xs).map Prod.snd = (NumericParsePass.pack t xs).1

end DynApproxIdx.Main.NativeConcreteReplacementRows


