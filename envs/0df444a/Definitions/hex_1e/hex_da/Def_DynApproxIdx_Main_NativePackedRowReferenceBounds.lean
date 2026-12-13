-- Prove2me | Definitions.hex_1e.hex_da.Def_DynApproxIdx_Main_NativePackedRowReferenceBounds
-- name    : DynApproxIdx_Main_NativePackedRowReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:27:10.027244+00:00
-- url     : https://prove2.me/theorems/1edabffc-16d7-5239-9202-25d9d56ff43b
-- title:
--   Spelled replacement rows use valid vocabulary identifiers
-- statement:
--   If the IDs produced by packing a sequence of parse items spell a sequence of symbols in a vocabulary, then each physical replacement row refers to an index within that vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_a0.hex_b9.Def_DynApproxIdx_Main_NativeConcreteReplacementRows

namespace DynApproxIdx.Main.NativePackedRowReferenceBounds
open NativeReplacementTree NumericParsePass

/-- When every packed row identifier spells a symbol in a vocabulary, every physical
replacement row refers to a valid entry of that vocabulary. -/
def Spec : Prop :=
  ∀ (t : OrderedNameTable.Table) (xs : List NumericParsePass.Item)
    (L symbols : List ParseSymbol),
    NumericParsePass.spells L (NumericParsePass.pack t xs).1 symbols →
    ∀ r ∈ NativeReplacementTree.namedRows t xs, r.2 < L.length

end DynApproxIdx.Main.NativePackedRowReferenceBounds


