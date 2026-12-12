-- Prove2me | Definitions.hex_6a.hex_44.Def_DynApproxIdx_Main_NativeParsePackCountGrowth
-- name    : DynApproxIdx_Main_NativeParsePackCountGrowth
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:42:17.288583+00:00
-- url     : https://prove2.me/theorems/6a44e030-d07e-55fd-97ce-ced8f23c0113
-- title:
--   Dictionary growth under parse-item packing
-- statement:
--   For a valid ordered signature table, packing a list of parse items increases the table count by at most the length of that list.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from ordered_signature_name_interning, which bounds each individual intern operation.

import Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass

namespace DynApproxIdx.Main.NativeParsePackCountGrowth
open OrderedNameTable NumericParsePass

/-- Packing a list of parse items inserts at most one dictionary entry per item. -/
def Spec : Prop :=
  ∀ (t : Table) (xs : List Item), valid t → count (pack t xs).2 ≤ count t + xs.length

end DynApproxIdx.Main.NativeParsePackCountGrowth


