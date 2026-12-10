-- Prove2me | Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace
-- name    : DynApproxIdx_Main_CatalogComparisonTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T08:06:17.615593+00:00
-- url     : https://prove2.me/theorems/a10272cf-25a0-54c1-b85c-d64bfcf9a075
-- title:
--   Physical representation and comparison traces for piecewise dictionary keys
-- statement:
--   Two vectors of literal text slices describe the compared keys in forward or reverse order. The native RAM returns their longest common prefix and the exact predicate needed for either endpoint of a sorted prefix range. If a single cursor step costs at most B and the vectors have p and q entries, execution uses at most 16+(B+4)(p+q) abstract commands. It preserves the input catalog descriptors, external streams, and other caller-owned memory and admits an explicit linked word-machine execution.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_44.hex_3a.Def_DynApproxIdx_Main_NativeRopePrefix
namespace DynApproxIdx.Main.CatalogComparisonTrace
open ErrataDivergence NativeAnchorKeyCompare
abbrev Chunks:=List (List ℕ)
def after (a:List ℕ) (as:Chunks) (d:ℕ):Chunks:=if d<a.length then a.drop d::as else as
/-- Each constructor records one physical comparison or the reason for stopping.
The indices give the returned common length, prefix-test bit and number of probes. -/
inductive Trace (strict:Bool):Chunks→Chunks→ℕ→Bool→ℕ→Prop where
  | left (ys):Trace strict [] ys 0 (!strict) 0
  | right (a as):Trace strict (a::as) [] 0 (if (a::as).flatten.isEmpty then !strict else false) 0
  | mismatch (a b as bs d) (common:d=lcp a b) (early:d < min a.length b.length):
      Trace strict (a::as) (b::bs) d (testKey strict a b) 1
  | step (a b as bs d z result probes) (common:d=lcp a b) (full:d=min a.length b.length)
      (remaining:Trace strict (after a as d) (after b bs d) z result probes):
      Trace strict (a::as) (b::bs) (d+z) result (probes+1)
open RangeTree.RAM NativeCatalogSlice NativeAnchorKeyCompare NativeLiteralSliceEqual
/-- Each physical array entry is a six-word slice descriptor. Its text version,
including the tree used to recover the original alphabet, sits below scratch. -/
structure Catalog (back:Bool) (R q base:ℕ) (xs:List Slice) (m:ℕ→ℕ):Prop where
  low:128 ≤ base
  extent:base+6*xs.length ≤ q
  record:∀i x,xs[i]?=some x → atSlice m (base+6*i) x
  fit:∀x∈xs,∀v∈words x,v<R
  valid:∀x∈xs,endpoint back x.doc.word.length x.start x.size
  text:∀x∈xs,Source R q x.doc m
end DynApproxIdx.Main.CatalogComparisonTrace


