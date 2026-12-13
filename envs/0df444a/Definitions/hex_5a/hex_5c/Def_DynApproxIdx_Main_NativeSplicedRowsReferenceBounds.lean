-- Prove2me | Definitions.hex_5a.hex_5c.Def_DynApproxIdx_Main_NativeSplicedRowsReferenceBounds
-- name    : DynApproxIdx_Main_NativeSplicedRowsReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:00:26.078217+00:00
-- url     : https://prove2.me/theorems/5a5cfdac-0fcf-5805-99de-3362e60d42a5
-- title:
--   Bounded replacement rows preserve a parse table's vocabulary index bound
-- statement:
--   If the IDs in an old parse table lie in a vocabulary that prefixes an extension, and every replacement row uses an in-range ID in the extension, then the table formed by splicing the replacement rows into the old table also uses only in-range IDs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_9a.hex_ad.Def_DynApproxIdx_Main_NativeFaithfulRows

namespace DynApproxIdx.Main.NativeSplicedRowsReferenceBounds
open MeasuredSequence OrderedNameTable NativeReplacementTree

/-- A measured replacement assembled from rows whose IDs are bounded preserves the ID bound
when spliced into an old table whose IDs are bounded by a prefix vocabulary. -/
def Spec : Prop :=
  ∀ (old : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rows : List NativeReplacementTree.Row) (L L' : List ParseSymbol),
    Sound orderOps old →
    (∀ e ∈ flatten old, e.2 < L.length) →
    L <+: L' →
    (∀ r ∈ rows, r.2 < L'.length) →
    ∀ e ∈ flatten (splice orderOps old i n (build width side rows)), e.2 < L'.length

end DynApproxIdx.Main.NativeSplicedRowsReferenceBounds


