-- Prove2me | Definitions.hex_c8.hex_f3.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryStable
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T08:12:52.586947+00:00
-- url     : https://prove2.me/theorems/c8f30260-2c4a-5e31-ae70-03b280fceac6
-- title:
--   Stable scans preserve the global dictionary image
-- statement:
--   A stable scan preserves the persistent global name dictionary: its cursor and root are header cells in the preserved region, and every record reachable from the root lies in the preserved high-memory region.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendix B. This is the stable-scan preservation step for the persistent global name-table invariant used in the proof of Theorem 1.1.

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryStable
open NativeGoodGlobalDictionaryImage NativeRunEditDirectory

/-- Stable scans preserve the global dictionary image: its root and cursor are in the stable
header, while every record reachable from the root lies in the preserved high memory region. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ B top : ℕ) (s d : DynBrooks.Config w),
    Holds σ B top (SignatureArena.observe s) →
    Stable s d →
    Holds σ B top (SignatureArena.observe d)

end DynApproxIdx.Main.NativeGoodGlobalDictionaryStable


