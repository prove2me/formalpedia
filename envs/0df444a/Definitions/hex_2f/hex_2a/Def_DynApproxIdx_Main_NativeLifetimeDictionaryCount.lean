-- Prove2me | Definitions.hex_2f.hex_2a.Def_DynApproxIdx_Main_NativeLifetimeDictionaryCount
-- name    : DynApproxIdx_Main_NativeLifetimeDictionaryCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:50:50.956036+00:00
-- url     : https://prove2.me/theorems/2f2a80d3-3bd6-55a6-824b-939715e08c21
-- title:
--   Lifetime bound for dictionary names
-- statement:
--   For a sequence of valid dictionary tables where each next table packs rows from the preceding table, if every edit packs at most one row, then after n edits the table count is at most the initial count plus n.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by induction from native_parse_pack_count_growth.

import Definitions.hex_6a.hex_44.Def_DynApproxIdx_Main_NativeParsePackCountGrowth

namespace DynApproxIdx.Main.NativeLifetimeDictionaryCount
open OrderedNameTable NumericParsePass

/-- Across a lifetime of table publications, each one-item pack can add at most one
dictionary name. The bound is independent of the shape of the table tree. -/
def Spec : Prop :=
  ∀ (n : ℕ) (t : ℕ → Table) (rows : ℕ → List Item),
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → t (i+1) = (pack (t i) (rows i)).2) →
    (∀ i, i < n → (rows i).length ≤ 1) →
    count (t n) ≤ count (t 0) + n

end DynApproxIdx.Main.NativeLifetimeDictionaryCount


