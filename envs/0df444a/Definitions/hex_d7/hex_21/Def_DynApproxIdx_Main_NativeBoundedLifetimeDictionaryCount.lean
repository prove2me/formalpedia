-- Prove2me | Definitions.hex_d7.hex_21.Def_DynApproxIdx_Main_NativeBoundedLifetimeDictionaryCount
-- name    : DynApproxIdx_Main_NativeBoundedLifetimeDictionaryCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:55:31.1714+00:00
-- url     : https://prove2.me/theorems/d721bb4b-70eb-5a30-b9a1-a3e71dfbe76f
-- title:
--   Bounded lifetime dictionary growth
-- statement:
--   For a sequence of valid dictionary tables where each next table packs rows from the preceding table, if every edit packs at most q rows, then after n edits the table count is at most the initial count plus n times q.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by induction from native_parse_pack_count_growth.

import Definitions.hex_6a.hex_44.Def_DynApproxIdx_Main_NativeParsePackCountGrowth

namespace DynApproxIdx.Main.NativeBoundedLifetimeDictionaryCount
open OrderedNameTable NumericParsePass

/-- A uniform row bound controls the increase of a valid dictionary across repeated packs. -/
def Spec : Prop :=
  ∀ (n q : ℕ) (t : ℕ → Table) (rows : ℕ → List Item),
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → t (i+1) = (pack (t i) (rows i)).2) →
    (∀ i, i < n → (rows i).length ≤ q) →
    count (t n) ≤ count (t 0) + n*q

end DynApproxIdx.Main.NativeBoundedLifetimeDictionaryCount


