-- Prove2me | Definitions.hex_53.hex_ff.Def_DynApproxIdx_Main_NativeCatalogProbes
-- name    : DynApproxIdx_Main_NativeCatalogProbes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T22:03:06.619112+00:00
-- url     : https://prove2.me/theorems/53ff7e29-1342-58fc-a486-1506047af110
-- title:
--   Physical comparison of the remaining pieces of immutable catalog keys
-- statement:
--   Read two stored text-slice descriptors, skip the consumed portions, and compare the remaining pieces on the physical machine. Return both the exact common-prefix length and the chosen lexicographic-prefix Boolean. The bound includes loading the descriptors, searching the persistent parse directories, and the two ordinal-to-original-letter reads.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice
namespace DynApproxIdx.Main.NativeCatalogProbes
open RangeTree.RAM NativeCatalogSlice NativeAnchorKeyCompare NativeLiteralSliceEqual
def probe (back strict:Bool):=Cmd.seq (loadPair back) (prefixCmp back strict)
def scratch:=NativeCatalogSlice.scratch ∪ NativePersistentLCE.scratch ∪ ([7,22,38,39,46,48,56]:List ℕ).toFinset
def work (x y:Slice) (u v:ℕ) (rs:List Round):=
  NativePersistentLCE.work (min (x.size-u) (y.size-v)) rs+4*(x.doc.height+y.doc.height)+33
end DynApproxIdx.Main.NativeCatalogProbes


