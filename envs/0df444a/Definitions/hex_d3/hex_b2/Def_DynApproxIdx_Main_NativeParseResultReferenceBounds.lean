-- Prove2me | Definitions.hex_d3.hex_b2.Def_DynApproxIdx_Main_NativeParseResultReferenceBounds
-- name    : DynApproxIdx_Main_NativeParseResultReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:34:49.207551+00:00
-- url     : https://prove2.me/theorems/d3b2a6ff-48ca-5e1b-9f74-a7e79b58f587
-- title:
--   Parse-level splicing preserves global vocabulary reference bounds
-- statement:
--   If an old parse table's IDs refer into a vocabulary that prefixes an extension, and the replacement rows refer into the extension, then the parse table obtained by splicing those rows into the old table also uses only valid indices in the extended vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_1e.hex_da.Def_DynApproxIdx_Main_NativePackedRowReferenceBounds
import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows

namespace DynApproxIdx.Main.NativeParseResultReferenceBounds
open MeasuredSequence OrderedNameTable NativeReplacementTree NativeFaithfulRows

/-- A parse-level replacement assembled from a previously bounded table and emitted rows
continues to use only indices in the extended vocabulary. -/
def Spec : Prop :=
  ∀ (old : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (t : OrderedNameTable.Table) (items : List NumericParsePass.Item)
    (L L' : List ParseSymbol),
    Sound orderOps old →
    (∀ e ∈ flatten old, e.2 < L.length) →
    L <+: L' →
    (∀ r ∈ NativeReplacementTree.namedRows t items, r.2 < L'.length) →
    ∀ e ∈ flatten (splice orderOps old i n
      (build width side (NativeReplacementTree.namedRows t items))), e.2 < L'.length

end DynApproxIdx.Main.NativeParseResultReferenceBounds


