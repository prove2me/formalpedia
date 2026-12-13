-- Prove2me | Definitions.hex_9b.hex_bb.Def_DynApproxIdx_Main_NativeConcreteRowsDecodeSpelling
-- name    : DynApproxIdx_Main_NativeConcreteRowsDecodeSpelling
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:33:19.419218+00:00
-- url     : https://prove2.me/theorems/9bbb5297-5529-5bce-96d0-2fc2ad12c800
-- title:
--   Decode the physical row handles by their spelling relation
-- statement:
--   If the identifiers produced by packing a list of parse items spell a symbol sequence in a vocabulary, then the handles stored in the concrete interned row list decode to that same sequence in order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing ordered-name row interning and vocabulary-spelling representation.

import Definitions.hex_a0.hex_b9.Def_DynApproxIdx_Main_NativeConcreteReplacementRows
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeConcreteRowsDecodeSpelling
open NativeConcreteReplacementRows NativeReplacementTree NativeFaithfulExtend NumericParsePass

/-- If the packed handles spell a semantic word, decoding the handles on the concrete physical
rows recovers that same word in the original sequence order. -/
def Spec : Prop :=
  ∀ (t : OrderedNameTable.Table) (xs : List NumericParsePass.Item)
    (L symbols : List ParseSymbol),
    NumericParsePass.spells L (NumericParsePass.pack t xs).1 symbols →
    (NativeReplacementTree.namedRows t xs).map (fun r => vocDec L r.2) = symbols

end DynApproxIdx.Main.NativeConcreteRowsDecodeSpelling


