-- Prove2me | Definitions.hex_f4.hex_29.Def_DynApproxIdx_Main_NativePairedParsePackCountGrowth
-- name    : DynApproxIdx_Main_NativePairedParsePackCountGrowth
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:59:05.702241+00:00
-- url     : https://prove2.me/theorems/f42976e7-3840-5203-ba50-9de1fba54a4a
-- title:
--   Dictionary growth under paired publications
-- statement:
--   If the original signature table and its old-side published form are valid, packing the old-side rows and then the new-side rows increases the count by at most the combined number of rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by applying native_parse_pack_count_growth to the old and new publication lists.

import Definitions.hex_6a.hex_44.Def_DynApproxIdx_Main_NativeParsePackCountGrowth

namespace DynApproxIdx.Main.NativePairedParsePackCountGrowth
open OrderedNameTable NumericParsePass

/-- Two sequential publications add no more names than the combined row count. The intermediate
validity premise is exactly the invariant carried by the ready-after-old state. -/
def Spec : Prop :=
  ∀ (t : Table) (oldRows newRows : List Item),
    valid t → valid (pack t oldRows).2 →
    count (pack (pack t oldRows).2 newRows).2 ≤
      count t + oldRows.length + newRows.length

end DynApproxIdx.Main.NativePairedParsePackCountGrowth


