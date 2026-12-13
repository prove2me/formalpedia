-- Prove2me | Definitions.hex_b3.hex_de.Def_DynApproxIdx_Main_NativePairedLifetimeDictionaryCount
-- name    : DynApproxIdx_Main_NativePairedLifetimeDictionaryCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T00:14:13.671155+00:00
-- url     : https://prove2.me/theorems/b3dee172-e856-59cc-9c5a-d80b6d27b8a5
-- title:
--   Lifetime count for paired dictionary publications
-- statement:
--   Across a sequence of valid dictionary states, each transition that packs old rows and then new rows increases the count by at most the combined number of those rows. If each pair has at most two rows, n edits increase the count by at most 2*n.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived by induction from native_paired_parse_pack_count_growth.

import Definitions.hex_f4.hex_29.Def_DynApproxIdx_Main_NativePairedParsePackCountGrowth

namespace DynApproxIdx.Main.NativePairedLifetimeDictionaryCount
open OrderedNameTable NumericParsePass

/-- Repeated paired publications, old side then new side, increase a valid base dictionary by at
most the total number of rows published. -/
def Spec : Prop :=
  ∀ (n : ℕ) (t : ℕ → Table)
    (oldRows newRows : ℕ → List Item),
    (∀ i, i ≤ n → valid (t i)) →
    (∀ i, i < n → valid (pack (t i) (oldRows i)).2) →
    (∀ i, i < n → t (i+1) = (pack (pack (t i) (oldRows i)).2 (newRows i)).2) →
    (∀ i, i < n → (oldRows i).length + (newRows i).length ≤ 2) →
    count (t n) ≤ count (t 0) + 2*n

end DynApproxIdx.Main.NativePairedLifetimeDictionaryCount


